/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Graph
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.NCPAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.DoubleBarrier

/-!
# The modified potential reduction method for nonlinear complementarity
-/

open Set Filter Bornology Topology Complementarity Complementarity.InteriorPoint InteriorPoint
open scoped Topology RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup Z]
  [InnerProductSpace ℝ Z] [Subsingleton Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "T" => WithLp 2 (EuclideanSpace ℝ (ι ⊕ ι) × Z)
local notation "P" => V × V × Z
local notation "K" => nonnegOrthant ι
local notation "D" => domain ι Z
local notation "S" => orthantLogTarget (ι ⊕ ι) Z
local notation "X" => doubleBarrierTriple ⁻¹' D

omit [Nonempty ι] in
private theorem isBounded_ncpGraphLevels_of_comparison {F : V → V}
    (hm : IsMonotoneOperatorOn F (interior K)) {a q₀ : V} (ha : a ∈ interior K)
    (hq₀ : ∀ i, 0 < (F a + q₀) i) (R : ℝ) :
    IsBounded {p ∈ positivePairs ι | (∀ i, q₀ i ≤ (p.2 - F p.1) i) ∧
      ‖p.2 - F p.1‖ ≤ R ∧ ∀ i, p.1 i * p.2 i ≤ R} := by
  obtain ⟨δ, hδ, hlo⟩ := exists_pos_le_coordinates hq₀ (mem_interior_nonnegOrthant_iff.mp ha)
  let M := Fintype.card ι * R + ‖a‖ * (‖F a‖ + R)
  refine isBounded_iff_forall_norm_le.mpr
    ⟨‖(WithLp.toLp 2 (fun _ : ι => M / δ) : V)‖, fun p hp => ?_⟩
  let b := F a + (p.2 - F p.1)
  have hb (i : ι) : δ ≤ b i := (hlo i).1.trans
    (add_le_add_right (hp.2.1 i) (F a i))
  have hy : p.2 - b = F p.1 - F a := by dsimp [b]; abel
  have hmono : 0 ≤ ⟪p.1 - a, p.2 - b⟫ := by
    rw [hy, real_inner_comm]
    exact (isMonotoneOperatorOn_iff.mp hm) hp.1.1 ha
  have hprod : ⟪p.1, p.2⟫ ≤ Fintype.card ι * R := inner_le_card_mul_of_coordProduct_le hp.2.2.2
  have hin : ⟪a, b⟫ ≤ ‖a‖ * (‖F a‖ + R) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add_right hp.2.2.1 (‖F a‖))) (norm_nonneg _))
  refine norm_pair_le_of_nonneg_cross_bound (interior_subset hp.1.1) (interior_subset hp.1.2)
    hδ hb (fun i => (hlo i).2) ?_
  rw [real_inner_comm a p.2]
  simp only [inner_sub_left, inner_sub_right] at hmono
  linarith only [hmono, hprod, hin]

omit [Fintype ι] [Nonempty ι] [InnerProductSpace ℝ Z] [Subsingleton Z] in
private theorem ncpGraphLevels_lowerOnCompact [Finite ι] {C : Set T} (hC : IsCompact C)
    (hpos : C ⊆ interior S) :
    ∃ δ > (0 : ℝ), ∀ t ∈ C, ∀ i : ι, δ ≤ t.fst (Sum.inr i) := by
  let B : Set ℝ := ⋃ i : ι, (fun t : T => t.fst (Sum.inr i)) '' C
  have hcont (i : ι) : Continuous (fun t : T => t.fst (Sum.inr i)) :=
    (PiLp.continuous_apply 2 (fun _ : ι ⊕ ι => ℝ) _).comp
      (WithLp.continuous_fst 2 (EuclideanSpace ℝ (ι ⊕ ι)) Z)
  have hb : IsCompact B := isCompact_iUnion fun i => hC.image (hcont i)
  by_cases hne : B.Nonempty
  · obtain ⟨δ, hδ, hm⟩ := hb.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨i, hi⟩ := mem_iUnion.mp hδ
    obtain ⟨t, ht, he⟩ := hi
    have hp : 0 < δ := he ▸ mem_interior_orthantLogTarget_iff.mp (hpos ht) (Sum.inr i)
    refine ⟨δ, hp, fun u hu j => ?_⟩
    have hmem : u.fst (Sum.inr j) ∈ B := mem_iUnion.mpr ⟨j, u, hu, rfl⟩
    exact hm hmem
  · refine ⟨1, one_pos, fun u hu i => (hne ⟨u.fst (Sum.inr i), ?_⟩).elim⟩
    exact mem_iUnion.mpr ⟨i, u, hu, rfl⟩

omit [Nonempty ι] [Subsingleton Z] in
private theorem norm_ncpSlack_le_modOutput {F : V → V} (t : T) :
    ‖(doubleBarrierTriple t).2.1 - F (doubleBarrierTriple t).1‖ ≤
      ‖doubleBarrierIPMap (ncpInteriorField F) t‖ := by
  let u := mixedIPMap (ncpInteriorField F) (doubleBarrierCoordinates.symm t)
  change ‖u.snd.fst‖ ≤ ‖doubleBarrierCoordinates u‖
  rw [LinearIsometryEquiv.norm_map]
  exact (WithLp.norm_fst_le _ u.snd).trans (WithLp.norm_snd_le _ u)

omit [Nonempty ι] in
private theorem tendsto_ncpMinimum_of_residuals {F : V → V} {x y : ℕ → V}
    (hx : ∀ k, x k ∈ K) (hy : ∀ k, y k ∈ K)
    (hprod : Tendsto (fun k => coordProduct (x k) (y k)) atTop (𝓝 0))
    (hgraph : Tendsto (fun k => y k - F (x k)) atTop (𝓝 0)) :
    Tendsto (fun k => coordMin (x k) (F (x k))) atTop (𝓝 0) := by
  have ht₀ : Tendsto (fun k => coordMin (x k) (y k)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k => Real.sqrt ‖coordProduct (x k) (y k)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto ‖(0 : V)‖).comp hprod.norm
    have hi (i : ι) : Tendsto (fun k => min (x k i) (y k i)) atTop (𝓝 0) := by
      apply squeeze_zero (fun k => le_min (hx k i) (hy k i)) _ hsqrt
      intro k
      apply Real.le_sqrt_of_sq_le
      have h := mul_le_mul (min_le_left (x k i) (y k i)) (min_le_right _ _)
        (le_min (hx k i) (hy k i)) (hx k i)
      exact ((pow_two _).trans_le h).trans ((le_abs_self _).trans
        (PiLp.norm_apply_le (coordProduct (x k) (y k)) i))
    have ht' : Tendsto (fun k i => min (x k i) (y k i)) atTop (𝓝 (0 : ι → ℝ)) :=
      tendsto_pi_nhds.mpr hi
    exact ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).tendsto (0 : ι → ℝ)).comp ht'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht₁ := ht₀.norm.add hgraph.norm
  rw [norm_zero, zero_add] at ht₁
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht₁
  intro k
  have h := norm_add_le (coordMin (x k) (y k))
    (coordMin (x k) (F (x k)) - coordMin (x k) (y k))
  rw [add_sub_cancel] at h
  have hsub := (norm_coordMin_sub_le (x k) (F (x k)) (y k)).trans_eq
    (norm_sub_rev (F (x k)) (y k))
  exact h.trans (add_le_add (le_refl _) hsub)

set_option maxHeartbeats 800000 in
-- The proof switches between ordinary graph pairs and the regrouped Hilbert output.
/-- Proposition 11.5.8 of [facchinei2003finite]. The modified method with
the two logarithmic blocks has complementary accumulation points.
Feasibility gives convergence of both residual blocks, and strict
feasibility gives bounded iterates. The centering sequence has the
uniform gap used by the underlying convergence theorem. -/
theorem proposition_11_5_8 {F : V → V} {ζ γ : ℝ}
    (hF : ContinuousOn F K) (hFd : ContDiffOn ℝ 1 F (interior K))
    (hm : IsMonotoneOperatorOn F (interior K))
    {σ : ℕ → ℝ} {x d : ℕ → T} {i : ℕ → ℕ}
    (hAlg : modifiedPotentialReduction (ncpInteriorField F) ζ γ σ x d i)
    (hσ : limsup (fun k => (σ k : EReal)) atTop < (1 : EReal)) :
    let p := doubleBarrierTriple ∘ x
    let xy (k : ℕ) := ((p k).1, (p k).2.1)
    (∀ (b : V × V) (φ : ℕ → ℕ), StrictMono φ → Tendsto (xy ∘ φ) atTop (𝓝 b) →
      b.1 ∈ K ∧ F b.1 ∈ K ∧ coordProduct b.1 (F b.1) = 0) ∧
    (0 ∈ nonnegativeGraphRange F →
      Tendsto (fun k => coordProduct (xy k).1 (xy k).2) atTop (𝓝 0) ∧
      Tendsto (fun k => (xy k).2 - F (xy k).1) atTop (𝓝 0) ∧
      Tendsto (fun k => coordMin (xy k).1 (F (xy k).1)) atTop (𝓝 0)) ∧
    (0 ∈ positiveGraphRange F → IsBounded (range xy)) := by
  let Ψ : T ≃L[ℝ] P := doubleBarrierTriple
  let H : P → W := ncpInteriorField F
  let G := doubleBarrierIPMap H
  let p : ℕ → P := Ψ ∘ x
  let xy (k : ℕ) := ((p k).1, (p k).2.1)
  let L : V × V →L[ℝ] P :=
    (ContinuousLinearMap.fst ℝ V V).prod
      ((ContinuousLinearMap.snd ℝ V V).prod (0 : (V × V) →L[ℝ] Z))
  let : FiniteDimensional ℝ Z := inferInstance
  let : FiniteDimensional ℝ T := FiniteDimensional.of_injective Ψ.toLinearMap Ψ.injective
  obtain ⟨hH, hHd, hP⟩ := ncpInteriorField_hypotheses (Z := Z) hF hFd hm
  have h := modifiedIP_hasPotentialReductionHypotheses hAlg.1 hH hHd hP
  obtain ⟨hbo, ⟨hacc, _⟩, hconv⟩ := theorem_11_3_4 h hAlg.2 hσ
  have hp (k : ℕ) : p k ∈ interior D := (hAlg.2.2 k).1.1
  have hp₀ (k : ℕ) : p k ∈ D := interior_subset (hp k)
  have hz₁ (t : T) (j : ι) :
      (G t).fst (Sum.inl j) = (Ψ t).1 j * (Ψ t).2.1 j := rfl
  have hz₂ (t : T) (j : ι) :
      (G t).fst (Sum.inr j) = ((Ψ t).2.1 - F (Ψ t).1) j := rfl
  have htoLp (w : P) : L (w.1, w.2.1) = w :=
    Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
  have hpos (t : T) (ht : Ψ t ∈ interior D) : ((Ψ t).1, (Ψ t).2.1) ∈ positivePairs ι :=
    ⟨mem_interior_nonnegOrthant_iff.mpr (mem_interior_domain_iff.mp ht).1,
      mem_interior_nonnegOrthant_iff.mpr (mem_interior_domain_iff.mp ht).2⟩
  have hprodBound (t : T) (j : ι) : (Ψ t).1 j * (Ψ t).2.1 j ≤ ‖G t‖ := by
    rw [← hz₁ t j]
    exact (le_abs_self _).trans ((PiLp.norm_apply_le (G t).fst (Sum.inl j)).trans
      (WithLp.norm_fst_le _ (G t)))
  refine ⟨?_, ?_, ?_⟩
  · intro b φ hφ ht
    have hxlim : Tendsto (x ∘ φ) atTop (𝓝 (Ψ.symm (L b))) := by
      refine (((Ψ.symm.toContinuousLinearMap.comp L).continuous.tendsto b).comp ht).congr
        (fun k => ?_)
      change Ψ.symm (L ((p (φ k)).1, (p (φ k)).2.1)) = x (φ k)
      rw [htoLp]
      exact Ψ.symm_apply_apply _
    obtain ⟨hb, hr⟩ := hacc _ φ hφ hxlim
    have hb' : L b ∈ D := by
      change Ψ (Ψ.symm (L b)) ∈ D at hb
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hb
    have hprod : coordProduct b.1 b.2 = 0 := by
      ext j
      have he := congrArg (fun t : T => t.fst (Sum.inl j)) hr
      rw [hz₁, ContinuousLinearEquiv.apply_symm_apply] at he
      exact he
    have hres : b.2 - F b.1 = 0 := by
      ext j
      have he := congrArg (fun t : T => t.fst (Sum.inr j)) hr
      rw [hz₂, ContinuousLinearEquiv.apply_symm_apply] at he
      exact he
    have he := sub_eq_zero.mp hres
    exact ⟨hb'.1, he ▸ hb'.2.1, he ▸ hprod⟩
  · intro hFeas
    have hproper : IsProperOver (Set.domRestrict X G) (S ∩ interior S) := by
      intro C hsub hC
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      have hclosed : IsClosed (X : Set T) := isClosed_domain.preimage Ψ.continuous
      refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed.isClosedMap_subtype_val _
        (hC.isClosed.preimage h.continuousOn_map.domRestrict), ?_⟩
      obtain ⟨δ, hδ, hlo⟩ := ncpGraphLevels_lowerOnCompact hC (fun _ ht => (hsub ht).2)
      let q₀ : V := WithLp.toLp 2 (fun _ => δ)
      have hq₀ : q₀ ∈ interior K := mem_interior_nonnegOrthant_iff.mpr (fun _ => hδ)
      obtain ⟨a, ha, he⟩ := positiveOrthant_subset_positiveGraphRange hF hFeas hq₀
      have he' : a.2 = F a.1 + q₀ := by
        have ee : a.2 - F a.1 = q₀ := he
        rw [← ee]
        abel
      have hstrict (i : ι) : 0 < (F a.1 + q₀) i :=
        he' ▸ mem_interior_nonnegOrthant_iff.mp ha.2 i
      obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
      apply ((Ψ.symm.toContinuousLinearMap.comp L).lipschitzWith.isBounded_image
        (isBounded_ncpGraphLevels_of_comparison hm ha.1 hstrict R)).subset
      rintro _ ⟨u, hu, rfl⟩
      have huC : G u.1 ∈ C := hu
      have hui := (hsub huC).2
      have hu₀ := (h.preimage_interior_target u.1 u.2 hui).1
      refine ⟨((Ψ u.1).1, (Ψ u.1).2.1), ⟨hpos _ hu₀, fun j => ?_, ?_, fun j => ?_⟩, ?_⟩
      · exact hlo _ huC j
      · exact (norm_ncpSlack_le_modOutput u.1).trans (hR _ huC)
      · exact (hprodBound u.1 j).trans (hR _ huC)
      · change Ψ.symm (L ((Ψ u.1).1, (Ψ u.1).2.1)) = u.1
        rw [htoLp]
        exact Ψ.symm_apply_apply _
    have hlim := (hconv S isClosed_orthantLogTarget
      (by rintro _ ⟨k, rfl⟩; exact interior_subset (hAlg.2.2 k).1.2)).1 hproper
    let C := (doubleBarrierCoordinates : WithLp 2 (V × W) ≃ₗᵢ[ℝ] T).symm
    have hPlim : Tendsto (fun k => coordProduct (xy k).1 (xy k).2) atTop (𝓝 0) := by
      exact ((WithLp.continuous_fst 2 V W).comp C.continuous).tendsto (0 : T) |>.comp hlim
    have hHlim : Tendsto (fun k => (xy k).2 - F (xy k).1) atTop (𝓝 0) := by
      exact (((WithLp.continuous_fst 2 V Z).comp (WithLp.continuous_snd 2 V W)).comp
        C.continuous).tendsto (0 : T) |>.comp hlim
    exact ⟨hPlim, hHlim, tendsto_ncpMinimum_of_residuals (fun k => (hp₀ k).1)
      (fun k => (hp₀ k).2.1) hPlim hHlim⟩
  · rintro ⟨a, ha, he⟩
    have he' : a.2 = F a.1 := sub_eq_zero.mp he
    have hs (j : ι) : 0 < (F a.1 + (0 : V)) j := by
      rw [add_zero, ← he']
      exact mem_interior_nonnegOrthant_iff.mp ha.2 j
    obtain ⟨M, hM⟩ := hbo.exists_norm_le
    apply (isBounded_ncpGraphLevels_of_comparison (q₀ := 0) hm ha.1 hs M).subset
    rintro _ ⟨k, rfl⟩
    refine ⟨hpos _ (hp k), fun j => ?_, (norm_ncpSlack_le_modOutput (x k)).trans
      (hM _ (mem_range_self k)), fun j => (hprodBound (x k) j).trans (hM _ (mem_range_self k))⟩
    exact (mem_interior_orthantLogTarget_iff.mp (hAlg.2.2 k).1.2 (Sum.inr j)).le

end FacchineiPang.Chapter11
