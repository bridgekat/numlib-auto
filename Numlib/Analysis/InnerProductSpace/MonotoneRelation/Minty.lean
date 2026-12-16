/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Monoid
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Resolvent
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# Minty's theorem for finite-dimensional monotone relations

A finite family of compatibility constraints has a solution given by
a variational inequality on the simplex of weights. The constraints
are compact balls, so the general family has a common point. Maximality
places the resulting pair in the graph.
-/

open Set Finset
open scoped InnerProductSpace BigOperators

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : SetRel E E} {c : ℝ}

private theorem weighted_covariance_nonneg {ι : Type*} [Fintype ι]
    (x u : ι → E) (μ : ι → ℝ) (hn : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    (hm : ∀ i j, 0 ≤ ⟪u i - u j, x i - x j⟫_ℝ) :
    ⟪∑ i, μ i • u i, ∑ i, μ i • x i⟫_ℝ ≤ ∑ i, μ i * ⟪u i, x i⟫_ℝ := by
  let X := ∑ i, μ i • x i
  let U := ∑ i, μ i • u i
  let S := ∑ i, μ i * ⟪u i, x i⟫_ℝ
  have hleft (a : E) : ⟪U, a⟫_ℝ = ∑ j, μ j * ⟪u j, a⟫_ℝ := by
    simp [U, sum_inner, real_inner_smul_left]
  have hright (a : E) : ⟪a, X⟫_ℝ = ∑ j, μ j * ⟪a, x j⟫_ℝ := by
    simp [X, inner_sum, real_inner_smul_right]
  have hp (i : ι) :
      0 ≤ ⟪u i, x i⟫_ℝ - ⟪u i, X⟫_ℝ - ⟪U, x i⟫_ℝ + S := by
    have hpair : 0 ≤ ∑ j, μ j * ⟪u i - u j, x i - x j⟫_ℝ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hn j) (hm i j)
    have he (j : ι) : μ j * ⟪u i - u j, x i - x j⟫_ℝ =
        μ j * ⟪u i, x i⟫_ℝ - μ j * ⟪u i, x j⟫_ℝ -
        μ j * ⟪u j, x i⟫_ℝ + μ j * ⟪u j, x j⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    simp only [he, sum_add_distrib, sum_sub_distrib] at hpair
    rw [← sum_mul, hs, one_mul, ← hleft, ← hright] at hpair
    linarith only [hpair]
  have hh : 0 ≤ ∑ i, μ i * (⟪u i, x i⟫_ℝ - ⟪u i, X⟫_ℝ - ⟪U, x i⟫_ℝ + S) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hn i) (hp i)
  simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at hh
  rw [← hleft, ← hright, ← sum_mul, hs, one_mul] at hh
  change ⟪U, X⟫_ℝ ≤ S
  linarith only [hh, show S = ∑ i, μ i * ⟪u i, x i⟫_ℝ from rfl]

set_option maxHeartbeats 500000 in
-- The compact simplex argument elaborates mixed Euclidean and function-space sums.
private theorem exists_finite_compatibility {ι : Type*} [Finite ι] [Nonempty ι]
    (a : ι → E × E) (ha : ∀ i, a i ∈ T) (hT : IsMonotoneRel (innerₗ E) T)
    (hc : 0 ≤ c) (p : E) : ∃ y, ∀ i, 0 ≤ ⟪y + c • (a i).2 - p, (a i).1 - y⟫_ℝ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S : Set (ι → ℝ) := {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1}
  let K : Set (EuclideanSpace ℝ ι) := (WithLp.ofLp) ⁻¹' S
  let x (i : ι) := (a i).1
  let u (i : ι) := (a i).2
  let X (μ : EuclideanSpace ℝ ι) := ∑ i, μ i • x i
  let g (μ : EuclideanSpace ℝ ι) (i : ι) := ⟪X μ + c • u i - p, x i - X μ⟫_ℝ
  let G (μ : EuclideanSpace ℝ ι) := WithLp.toLp 2 (g μ)
  let : CompleteSpace (EuclideanSpace ℝ ι) := FiniteDimensional.completeSpace ℝ _
  have hS : Convex ℝ S := by
    intro a ha b hb r s hr hs hrs
    change (∀ i, 0 ≤ r * a i + s * b i) ∧ ∑ i, (r * a i + s * b i) = 1
    refine ⟨fun i ↦ add_nonneg (mul_nonneg hr (ha.1 i)) (mul_nonneg hs (hb.1 i)), ?_⟩
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha.2, hb.2, mul_one, mul_one, hrs]
  have hK : Convex ℝ K := hS.linear_preimage (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  have hcomp : IsCompact K := by
    have he : K = (WithLp.toLp 2) '' S := by
      ext μ
      change (WithLp.ofLp μ) ∈ S ↔ _
      exact ⟨fun hμ ↦ ⟨WithLp.ofLp μ, hμ, rfl⟩, by rintro ⟨f, hf, rfl⟩; exact hf⟩
    rw [he]
    apply IsCompact.image _ (PiLp.continuous_toLp 2 _)
    apply isCompact_Icc.of_isClosed_subset (t := S) (s := Icc 0 1)
    · have heS : S = (⋂ i : ι, {μ | 0 ≤ μ i}) ∩ {μ | ∑ i, μ i = 1} := by
        ext μ
        simp [S]
      rw [heS]
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
    · intro μ hμ
      refine ⟨hμ.1, fun i ↦ ?_⟩
      change μ i ≤ 1
      rw [← hμ.2]
      exact single_le_sum (f := μ) (fun j _ ↦ hμ.1 j) (mem_univ i)
  have heMem (i : ι) : EuclideanSpace.single i (1 : ℝ) ∈ K := by
    change (∀ j, 0 ≤ (EuclideanSpace.single i (1 : ℝ)) j) ∧
      ∑ j, (EuclideanSpace.single i (1 : ℝ)) j = 1
    simp only [EuclideanSpace.single, PiLp.single_apply]
    exact ⟨fun j ↦ by split <;> norm_num, by simp⟩
  have hKne : K.Nonempty := ⟨_, heMem (Classical.arbitrary ι)⟩
  have hX : Continuous X := by
    exact continuous_finsetSum _ fun i _ ↦ (PiLp.continuous_apply 2 _ i).smul continuous_const
  have hG : Continuous G := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i ↦
      ((hX.add continuous_const).sub continuous_const).inner (continuous_const.sub hX)
  obtain ⟨μ, hμ⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution hKne hcomp hK
    hG.continuousOn).1
  obtain ⟨hμK, hVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hμ
  change (WithLp.ofLp μ) ∈ S at hμK
  have hnonneg (i : ι) : 0 ≤ μ i := hμK.1 i
  have hsum : ∑ i, μ i = 1 := hμK.2
  have haverage : 0 ≤ ∑ i, μ i * g μ i := by
    let U := ∑ i, μ i • u i
    have hcov : ⟪U, X μ⟫_ℝ ≤ ∑ i, μ i * ⟪u i, x i⟫_ℝ :=
      weighted_covariance_nonneg x u μ hnonneg hsum fun i j ↦ by
        rw [real_inner_comm]
        exact hT (a i) (ha i) (a j) (ha j)
    have he (i : ι) : g μ i =
        ⟪X μ - p, x i - X μ⟫_ℝ + c * (⟪u i, x i⟫_ℝ - ⟪u i, X μ⟫_ℝ) := by
      dsimp only [g]
      rw [show X μ + c • u i - p = (X μ - p) + c • u i by abel, inner_add_left,
        real_inner_smul_left, inner_sub_right (u i)]
    have hcancel : (∑ i, μ i * ⟪X μ - p, x i - X μ⟫_ℝ) = 0 := by
      simp_rw [inner_sub_right, mul_sub, sum_sub_distrib]
      rw [← sum_mul, hsum, one_mul]
      conv_lhs =>
        lhs
        rw [show (∑ i, μ i * ⟪X μ - p, x i⟫_ℝ) = ⟪X μ - p, X μ⟫_ℝ by
          simp [X, inner_sum, real_inner_smul_right]]
      exact sub_self _
    simp_rw [he, mul_add, sum_add_distrib]
    rw [hcancel, zero_add]
    simp_rw [mul_left_comm (μ _) c, ← Finset.mul_sum, mul_sub, sum_sub_distrib]
    have hU : (∑ i, μ i * ⟪u i, X μ⟫_ℝ) = ⟪U, X μ⟫_ℝ := by
      simp [U, sum_inner, real_inner_smul_left]
    rw [hU]
    exact mul_nonneg hc (sub_nonneg.mpr hcov)
  refine ⟨X μ, fun i ↦ ?_⟩
  have hcoord := hVI (EuclideanSpace.single i 1) (heMem i)
  rw [inner_sub_right, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hcoord
  have he : ⟪G μ, μ⟫_ℝ = ∑ j, μ j * g μ j := by simp [G, PiLp.inner_apply]
  rw [he] at hcoord
  exact haverage.trans (sub_nonneg.mp hcoord)

/-- Every monotone relation has a compatible pair whose affine sum is the prescribed point. -/
theorem IsMonotoneRel.exists_compatible_add_smul [FiniteDimensional ℝ E]
    (h : IsMonotoneRel (innerₗ E) T) (hc : 0 < c) (p : E) :
    ∃ y u, p = y + c • u ∧ ∀ q ∈ T, 0 ≤ ⟪y - q.1, u - q.2⟫_ℝ := by
  classical
  by_cases hT : (T : Set (E × E)).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hT
    let S (q : T) := {y | 0 ≤ ⟪y + c • q.1.2 - p, q.1.1 - y⟫_ℝ}
    have hclosed (q : T) : IsClosed (S q) :=
      isClosed_le continuous_const
        (((continuous_id.add continuous_const).sub continuous_const).inner
          (continuous_const.sub continuous_id))
    have hcompact (q : T) : IsCompact (S q) := by
      let w := q.1.1
      let d := w + c • q.1.2 - p
      apply (isCompact_closedBall w ‖d‖).of_isClosed_subset (hclosed q)
      intro y hy
      change 0 ≤ ⟪y + c • q.1.2 - p, w - y⟫_ℝ at hy
      rw [show y + c • q.1.2 - p = -(w - y) + d by dsimp [d]; abel,
        inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq] at hy
      have hh := real_inner_le_norm d (w - y)
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      rcases eq_or_lt_of_le (norm_nonneg (w - y)) with h0 | hp
      · rw [← h0]
        exact norm_nonneg _
      have hbound : ‖w - y‖ * ‖w - y‖ ≤ ‖d‖ * ‖w - y‖ := by linarith
      exact le_of_mul_le_mul_right hbound hp
    let qref : T := ⟨q₀, hq₀⟩
    have hinter := (hcompact qref).inter_iInter_nonempty S hclosed (fun f ↦ by
      let J := insert qref f
      have : Nonempty ↥J := ⟨⟨qref, Finset.mem_insert_self _ _⟩⟩
      obtain ⟨y, hy⟩ := exists_finite_compatibility
        (T := T) (c := c) (ι := ↑J) (fun i ↦ (i.1 : T).1)
          (fun i ↦ (i.1 : T).2) h hc.le p
      refine ⟨y, hy ⟨qref, Finset.mem_insert_self _ _⟩, ?_⟩
      simp only [mem_iInter]
      exact fun i hi ↦ hy ⟨i, Finset.mem_insert_of_mem hi⟩)
    obtain ⟨y, -, hy⟩ := hinter
    let u := c⁻¹ • (p - y)
    have hu : c • u = p - y := by
      change c • (c⁻¹ • (p - y)) = p - y
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    refine ⟨y, u, by rw [hu]; abel, fun q hq ↦ ?_⟩
    have hyq : y ∈ S ⟨q, hq⟩ := mem_iInter.mp hy ⟨q, hq⟩
    change 0 ≤ ⟪y + c • q.2 - p, q.1 - y⟫_ℝ at hyq
    rw [show y + c • q.2 - p = -(c • (u - q.2)) by rw [smul_sub, hu]; abel,
      show q.1 - y = -(y - q.1) by abel, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, real_inner_comm (y - q.1) (u - q.2)] at hyq
    exact nonneg_of_mul_nonneg_right hyq hc
  · exact ⟨p, 0, by simp, fun q hq ↦ (hT ⟨q, hq⟩).elim⟩

/-- A maximal monotone graph has full affine range at every positive step. -/
theorem IsMaximalMonotoneRel.surjOn_add_smul [FiniteDimensional ℝ E]
    (h : IsMaximalMonotoneRel (innerₗ E) T) (hc : 0 < c) :
    Set.SurjOn (fun p : E × E ↦ p.1 + c • p.2) T Set.univ := by
  intro p _
  obtain ⟨y, u, he, hu⟩ := h.1.exists_compatible_add_smul hc p
  exact ⟨(y, u), h.mem_iff_forall_inner_nonneg.mpr hu, he.symm⟩

/-- For every target, a maximal monotone graph contains a unique affine decomposition. -/
theorem IsMaximalMonotoneRel.existsUnique_add_smul [FiniteDimensional ℝ E]
    (h : IsMaximalMonotoneRel (innerₗ E) T) (hc : 0 < c) (z : E) :
    ∃! p : E × E, p ∈ T ∧ p.1 + c • p.2 = z := by
  obtain ⟨p, hp, he⟩ := h.surjOn_add_smul hc (mem_univ z)
  exact ⟨p, ⟨hp, he⟩, fun q hq ↦ h.1.injOn_add_smul hc hq.1 hp (hq.2.trans he.symm)⟩

/-- The single-valued resolvent of a maximal monotone relation at a positive step. -/
noncomputable def IsMaximalMonotoneRel.resolvent [FiniteDimensional ℝ E]
    (h : IsMaximalMonotoneRel (innerₗ E) T) (hc : 0 < c) (z : E) : E :=
  (h.existsUnique_add_smul hc z).exists.choose.1

/-- The value of the single-valued resolvent is characterized by its graph. -/
theorem IsMaximalMonotoneRel.mem_resolventRel_iff [FiniteDimensional ℝ E]
    (h : IsMaximalMonotoneRel (innerₗ E) T) (hc : 0 < c) (z x : E) :
    (z, x) ∈ resolventRel T c ↔ h.resolvent hc z = x := by
  let p := (h.existsUnique_add_smul hc z).exists.choose
  have hp : p ∈ T ∧ p.1 + c • p.2 = z := (h.existsUnique_add_smul hc z).exists.choose_spec
  change (z, x) ∈ resolventRel T c ↔ p.1 = x
  constructor
  · rintro ⟨u, hu, he⟩
    exact congrArg Prod.fst (h.1.injOn_add_smul hc hp.1 hu (hp.2.trans he))
  · rintro rfl
    exact ⟨p.2, hp.1, hp.2.symm⟩

/-- Zeros of a maximal monotone relation are exactly fixed points of its resolvent. -/
theorem IsMaximalMonotoneRel.resolvent_eq_self_iff [FiniteDimensional ℝ E]
    (h : IsMaximalMonotoneRel (innerₗ E) T) (hc : 0 < c) (x : E) :
    h.resolvent hc x = x ↔ (x, 0) ∈ T := by
  rw [← h.mem_resolventRel_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    have hz : c • u = 0 := by
      apply add_left_cancel (a := x)
      simpa using he.symm
    rwa [(smul_eq_zero.mp hz).resolve_left hc.ne'] at hu
  · intro hx
    exact ⟨0, hx, by simp⟩

end ConvexAnalysis
