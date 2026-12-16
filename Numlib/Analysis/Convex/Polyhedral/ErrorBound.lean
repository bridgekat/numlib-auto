/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Hoffman's error bound for linear constraints

For a finite collection of fixed constraint normals, distance to a nonempty
intersection of their halfspaces is bounded by a constant times the maximum
constraint violation, uniformly in the right hand sides. Equality constraints
can be replaced by opposite inequalities.
-/

open Set Filter
open scoped BigOperators Topology

namespace ConvexAnalysis

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite ι] [Finite κ]

omit [Finite κ] in
/-- Hoffman's bound for halfspaces. For fixed normals, a single positive constant works for
every feasible system of right hand sides. A nonnegative scalar dominating all constraint
violations bounds the distance to the feasible set after multiplication by this constant. -/
theorem exists_pos_infDist_halfspaces_le (a : ι → E) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ι → ℝ,
      ({y : E | ∀ i, inner ℝ y (a i) ≤ b i}).Nonempty →
      ∀ (x : E) (r : ℝ), 0 ≤ r → (∀ i, inner ℝ x (a i) - b i ≤ r) →
        Metric.infDist x {y : E | ∀ i, inner ℝ y (a i) ≤ b i} ≤ c * r := by
  classical
  let := FiniteDimensional.completeSpace ℝ E
  let := Fintype.ofFinite ι
  have : IsCompatiblePairing (innerₗ E).flip := by rw [flip_innerₗ]; infer_instance
  let aI (I : Set ι) (i : ι) := if i ∈ I then a i else 0
  let U (I : Set ι) :=
    Metric.sphere (0 : E) 1 ∩ (PointedCone.hull ℝ (Set.range (aI I)) : Set E)
  let φ (I : Set ι) (v : E) := ∑ i, max 0 (inner ℝ v (aI I i))
  have hφpos (I : Set ι) (v : E) (hv : v ∈ U I) : 0 < φ I v := by
    obtain ⟨l, hl, hsum⟩ := mem_pointedCone_hull_range_iff.mp hv.2
    have hn (i : ι) : 0 ≤ max 0 (inner ℝ v (aI I i)) := le_max_left _ _
    have hv1 : ‖v‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hv.1
    by_contra! hnonpos
    have hz : φ I v = 0 := le_antisymm hnonpos (Finset.sum_nonneg fun i _ => hn i)
    have hi (i : ι) : inner ℝ v (aI I i) ≤ 0 :=
      (le_max_right _ _).trans_eq
        ((Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ => hn i)).mp hz i
          (Finset.mem_univ _))
    have hself : inner ℝ v v ≤ 0 := by
      calc
        inner ℝ v v = inner ℝ v (∑ i, l i • aI I i) := congrArg (inner ℝ v) hsum.symm
        _ ≤ 0 := by
          rw [inner_sum]
          simpa only [real_inner_smul_right] using
            (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i) (hi i))
    rw [real_inner_self_nonpos.mp hself, norm_zero] at hv1
    exact zero_ne_one hv1
  have hlower (I : Set ι) : ∃ δ > 0, ∀ v ∈ U I, δ ≤ φ I v := by
    by_cases hne : (U I).Nonempty
    · have hc : IsCompact (U I) := (isCompact_sphere (0 : E) 1).inter_right
        (isClosed_coe_pointedCone_hull_range (aI I))
      have hcont : Continuous (φ I) := by
        exact continuous_finsetSum _ fun i _ => continuous_const.max
          (continuous_id.inner continuous_const)
      obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
      exact ⟨φ I v, hφpos I v hv, hmin⟩
    · exact ⟨1, zero_lt_one, fun v hv => (hne ⟨v, hv⟩).elim⟩
  have hlower_event : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ I : Set ι, ∀ v ∈ U I, δ ≤ φ I v := by
    refine eventually_all.mpr fun I => ?_
    obtain ⟨δ, hδ, hlow⟩ := hlower I
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t < δ := Iio_mem_nhds hδ
    exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht v hv =>
      (le_of_lt ht).trans (hlow v hv)
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hlow⟩ := (hpos.and hlower_event).exists
  refine ⟨(Fintype.card ι + 1) / δ, by positivity, ?_⟩
  intro b hne x r hr hx
  let P := {y : E | ∀ i, inner ℝ y (a i) ≤ b i}
  have hPe : P = ⋂ i, {y : E | inner ℝ y (a i) ≤ b i} := by ext y; simp [P]
  have hcl : IsClosed P := by
    rw [hPe]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hconv : Convex ℝ P := by
    rw [hPe]
    exact convex_iInter fun i => convex_halfSpace_le ((innerₗ E).flip (a i)).isLinear (b i)
  obtain ⟨q, hq⟩ := exists_isBestApprox_of_isClosed hne hcl hconv x
  change Metric.infDist x P ≤ (Fintype.card ι + 1) / δ * r
  have hdist := (isBestApprox_iff_norm_sub_eq_infDist hq.1).mp hq
  rw [← hdist]
  by_cases hxq : x = q
  · rw [hxq, sub_self, norm_zero]
    positivity
  let v := x - q
  let I : Set ι := {i | inner ℝ q (a i) = b i}
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxq)
  have hn : v ∈ normalCone (innerₗ E) P q := by
    refine mem_normalCone.mpr fun y hy => ?_
    rw [innerₗ_apply_apply, real_inner_comm]
    exact (isBestApprox_iff_inner_le_zero hconv hq.1).mp hq y hy
  have hnormal := (mem_normalCone_halfspaces_iff (B := innerₗ E) (v := v) hq.1).mp hn
  obtain ⟨l, hl, hlv, hc⟩ := hnormal
  have hvC : v ∈ PointedCone.hull ℝ (Set.range (aI I)) := by
    refine mem_pointedCone_hull_range_iff.mpr ⟨l, hl, ?_⟩
    rw [← hlv]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · simp [aI, hi]
    · have hli : l i = 0 := (mul_eq_zero.mp (hc i)).resolve_right
        (sub_ne_zero.mpr (Ne.symm hi))
      simp [hli]
  have hvU : ‖v‖⁻¹ • v ∈ U I := by
    refine ⟨?_, (PointedCone.hull ℝ (Set.range (aI I))).smul_mem (inv_nonneg.mpr hv0.le) hvC⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne']
  have hterm (i : ι) : max 0 (inner ℝ (‖v‖⁻¹ • v) (aI I i)) ≤ r / ‖v‖ := by
    apply max_le (div_nonneg hr hv0.le)
    rw [real_inner_smul_left, ← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ hv0.le
    by_cases hi : i ∈ I
    · have hi' : inner ℝ q (a i) = b i := hi
      have ha : aI I i = a i := ite_eq_left hi
      rw [ha, show v = x - q from rfl, inner_sub_left, hi']
      exact hx i
    · simpa [aI, hi] using hr
  have hsum : φ I (‖v‖⁻¹ • v) ≤ (Fintype.card ι : ℝ) * (r / ‖v‖) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i)
  have hfin := (le_div_iff₀ hv0).mp ((hlow I _ hvU).trans (by
    rwa [mul_div_assoc]))
  change ‖v‖ ≤ (Fintype.card ι + 1) / δ * r
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hδ).mpr
  calc
    ‖v‖ * δ = δ * ‖v‖ := mul_comm _ _
    _ ≤ (Fintype.card ι : ℝ) * r := hfin
    _ ≤ (Fintype.card ι + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr

/-- Hoffman's bound with both equalities and inequalities. The constant depends only on
the two families of constraint normals. -/
theorem exists_pos_infDist_linearConstraints_le (a : ι → E) (c : κ → E) :
    ∃ L : ℝ, 0 < L ∧ ∀ (b : ι → ℝ) (d : κ → ℝ),
      ({y : E | (∀ i, inner ℝ y (a i) ≤ b i) ∧ ∀ j, inner ℝ y (c j) = d j}).Nonempty →
      ∀ (x : E) (r : ℝ), 0 ≤ r → (∀ i, inner ℝ x (a i) - b i ≤ r) →
        (∀ j, |inner ℝ x (c j) - d j| ≤ r) →
        Metric.infDist x {y : E | (∀ i, inner ℝ y (a i) ≤ b i) ∧
          ∀ j, inner ℝ y (c j) = d j} ≤ L * r := by
  let a' : ι ⊕ (κ ⊕ κ) → E := Sum.elim a (Sum.elim c fun j => -c j)
  obtain ⟨L, hL, hbound⟩ := exists_pos_infDist_halfspaces_le a'
  refine ⟨L, hL, fun b d hne x r hr hb hd => ?_⟩
  let b' : ι ⊕ (κ ⊕ κ) → ℝ := Sum.elim b (Sum.elim d fun j => -d j)
  have hset : {y : E | ∀ i, inner ℝ y (a' i) ≤ b' i} =
      {y : E | (∀ i, inner ℝ y (a i) ≤ b i) ∧ ∀ j, inner ℝ y (c j) = d j} := by
    ext y
    simp only [mem_ofPred_eq, Sum.forall, a', b', Sum.elim_inl, Sum.elim_inr, inner_neg_right,
      neg_le_neg_iff]
    exact and_congr_right fun _ => ⟨fun h j => le_antisymm (h.1 j) (h.2 j),
      fun h => ⟨fun j => (h j).le, fun j => (h j).ge⟩⟩
  rw [← hset]
  refine hbound b' (hset.symm ▸ hne) x r hr ?_
  rintro (i | (j | j))
  · exact hb i
  · exact (le_abs_self _).trans (hd j)
  · change inner ℝ x (-c j) - -d j ≤ r
    rw [inner_neg_right]
    calc
      -inner ℝ x (c j) - -d j = -(inner ℝ x (c j) - d j) := by ring
      _ ≤ r := (neg_le_abs _).trans (hd j)

end ConvexAnalysis
