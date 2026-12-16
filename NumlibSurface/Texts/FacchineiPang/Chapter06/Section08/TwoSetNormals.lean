/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.MetricRegularity

/-!
# Normal cones for two linearly regular convex sets

Lemma 6.8.2 of [facchinei2003finite] specializes the convex constraint
normal formula to two constraint representations or to set distances.
-/

open ConvexAnalysis Filter InnerProductSpace Metric Optimization Set
open scoped NNReal Pointwise Topology

namespace FacchineiPang.Chapter06

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def twoConstraint (g₁ g₂ : E → ℝ) : Bool → E → ℝ := Bool.rec g₁ g₂

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem twoResidual_eq (g₁ g₂ : E → ℝ) (x : E) :
    maxConstraintResidual (twoConstraint g₁ g₂) x = max (max 0 (g₁ x)) (max 0 (g₂ x)) := by
  let p : Option Bool → ℝ := fun i ↦ i.elim 0 (fun b ↦ twoConstraint g₁ g₂ b x)
  change Finset.univ.sup' Finset.univ_nonempty p = _
  apply le_antisymm
  · apply Finset.sup'_le Finset.univ_nonempty _
    intro i _
    rcases i with _ | (_ | _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · apply max_le <;> apply max_le
    · exact Finset.le_sup' p (Finset.mem_univ (none : Option Bool))
    · exact Finset.le_sup' p (Finset.mem_univ (some false))
    · exact Finset.le_sup' p (Finset.mem_univ (none : Option Bool))
    · exact Finset.le_sup' p (Finset.mem_univ (some true))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem twoConstraintSet_eq (g₁ g₂ : E → ℝ) :
    convexConstraintSet (twoConstraint g₁ g₂) = {x | g₁ x ≤ 0} ∩ {x | g₂ x ≤ 0} := by
  ext x
  refine ⟨fun hx ↦ ⟨hx false, hx true⟩, fun hx i ↦ ?_⟩
  cases i
  · exact hx.1
  · exact hx.2

private theorem normalCone_inter_eq_hull_constraintSubgradients {g₁ g₂ : E → ℝ}
    (hg₁ : ConvexOn ℝ univ g₁) (hg₂ : ConvexOn ℝ univ g₂)
    {S₁ S₂ : Set E} (hS₁ : S₁ = {x | g₁ x ≤ 0}) (hS₂ : S₂ = {x | g₂ x ≤ 0})
    {c : ℝ} (hc : 0 < c)
    (h : ∀ y, infDist y (S₁ ∩ S₂) ≤ c * max (max 0 (g₁ y)) (max 0 (g₂ y)))
    {x : E} (hx : x ∈ S₁ ∩ S₂) (hx₁ : g₁ x = 0) (hx₂ : g₂ x = 0) :
    normalCone (innerₗ E) (S₁ ∩ S₂) x =
      (PointedCone.hull ℝ (clarkeSubgradient g₁ x) : Set E) +
        (PointedCone.hull ℝ (clarkeSubgradient g₂ x) : Set E) := by
  let g := twoConstraint g₁ g₂
  have hS : convexConstraintSet g = S₁ ∩ S₂ := by rw [hS₁, hS₂]; exact twoConstraintSet_eq _ _
  have hg (i : Bool) : ConvexOn ℝ univ (g i) := by cases i <;> assumption
  have hb (y : E) : infDist y (convexConstraintSet g) ≤ c * maxConstraintResidual g y := by
    rw [hS, twoResidual_eq]
    exact h y
  have H := (normalCone_eq_hull_and_unit_support_of_metric_bound hg hc hb).1 x (hS.symm ▸ hx)
  change normalCone (innerₗ E) (convexConstraintSet g) x =
      (PointedCone.hull ℝ (activeConstraintSubgradients g x) : Set E) at H
  have hU : activeConstraintSubgradients g x =
      clarkeSubgradient g₁ x ∪ clarkeSubgradient g₂ x := by
    ext w
    constructor
    · intro hw
      obtain ⟨⟨i, _⟩, hi⟩ := mem_iUnion.mp hw
      cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hw | hw)
      · exact mem_iUnion.mpr ⟨⟨false, hx₁⟩, hw⟩
      · exact mem_iUnion.mpr ⟨⟨true, hx₂⟩, hw⟩
  rw [hS, hU] at H
  rw [H]
  change (Submodule.span ℝ≥0 (clarkeSubgradient g₁ x ∪ clarkeSubgradient g₂ x) : Set E) = _
  rw [Submodule.span_union, Submodule.coe_sup]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem coe_hull_eq_nonneg_smul_of_convex {A : Set E}
    (hA : Convex ℝ A) (hne : A.Nonempty) :
    (PointedCone.hull ℝ A : Set E) = (univ : Set ℝ≥0) • A := by
  let C : PointedCone ℝ E :=
    { carrier := (univ : Set ℝ≥0) • A
      zero_mem' := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨0, mem_univ _, x, hx, zero_smul _ _⟩
      add_mem' := by
        rintro _ _ ⟨a, _, u, hu, rfl⟩ ⟨b, _, v, hv, rfl⟩
        obtain ⟨z, hz, he⟩ := hA.exists_mem_add_smul_eq hu hv a.coe_nonneg b.coe_nonneg
        exact ⟨a + b, mem_univ _, z, hz, he⟩
      smul_mem' := by
        rintro a _ ⟨b, _, u, hu, rfl⟩
        change ℝ≥0 at a
        exact ⟨a * b, mem_univ _, u, hu, mul_smul _ _ _⟩ }
  change (PointedCone.hull ℝ A : Set E) = (C : Set E)
  refine subset_antisymm (Submodule.span_le.mpr fun w hw ↦ ?_) ?_
  · exact ⟨1, mem_univ _, w, hw, one_smul _ _⟩
  · rintro _ ⟨a, _, w, hw, rfl⟩
    exact (PointedCone.hull ℝ A).smul_mem a.coe_nonneg (PointedCone.subset_hull hw)

private theorem convex_subgradient_nonempty {f : E → ℝ} (hf : ConvexOn ℝ univ f) (x : E) :
    (clarkeSubgradient f x).Nonempty := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, U, hU, hLip⟩ := hf.locallyLipschitzOn isOpen_univ (mem_univ x)
  exact (hasClarkeSupport_of_lipschitzOnWith
    (by simpa only [nhdsWithin_univ] using hU) hLip).nonempty

/-- **Lemma 6.8.2**, for constraint representations. The normal cone
is the sum of nonnegative multiples of the active subgradients. -/
theorem lemma_6_8_2_constraints {g₁ g₂ : E → ℝ}
    (hg₁ : ConvexOn ℝ univ g₁) (hg₂ : ConvexOn ℝ univ g₂)
    {S₁ S₂ : Set E} (hS₁ : S₁ = {x | g₁ x ≤ 0}) (hS₂ : S₂ = {x | g₂ x ≤ 0})
    {c : ℝ} (hc : 0 < c)
    (h : ∀ y, infDist y (S₁ ∩ S₂) ≤ c * max (max 0 (g₁ y)) (max 0 (g₂ y)))
    {x : E} (hx : x ∈ S₁ ∩ S₂) (hx₁ : g₁ x = 0) (hx₂ : g₂ x = 0) :
    normalCone (innerₗ E) (S₁ ∩ S₂) x =
      ((univ : Set ℝ≥0) • clarkeSubgradient g₁ x) +
        ((univ : Set ℝ≥0) • clarkeSubgradient g₂ x) := by
  rw [← coe_hull_eq_nonneg_smul_of_convex (convex_clarkeSubgradient g₁ x)
    (convex_subgradient_nonempty hg₁ x),
    ← coe_hull_eq_nonneg_smul_of_convex (convex_clarkeSubgradient g₂ x)
      (convex_subgradient_nonempty hg₂ x)]
  exact normalCone_inter_eq_hull_constraintSubgradients hg₁ hg₂ hS₁ hS₂ hc h hx hx₁ hx₂

private theorem convexOn_dist_to_closedConvex {K : Set E} (hne : K.Nonempty)
    (hK : IsClosed K) (hcv : Convex ℝ K) : ConvexOn ℝ univ (fun x ↦ infDist x K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := hK.exists_infDist_eq_dist hne x
  obtain ⟨q, hq, hyq⟩ := hK.exists_infDist_eq_dist hne y
  have hz := hcv hp hq ha hb hab
  change infDist (a • x + b • y) K ≤ a * infDist x K + b * infDist y K
  rw [hxp, hyq]
  calc
    _ ≤ dist (a • x + b • y) (a • p + b • q) := infDist_le_dist_of_mem hz
    _ = ‖a • (x - p) + b • (y - q)‖ := by rw [dist_eq_norm, smul_sub, smul_sub]; abel_nf
    _ ≤ _ := by
      simpa only [dist_eq_norm, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        using norm_add_le (a • (x - p)) (b • (y - q))

private theorem hull_distance_subgradient_eq_normal {K : Set E} (hK : IsClosed K)
    (hcv : Convex ℝ K) {x : E} (hx : x ∈ K) :
    (PointedCone.hull ℝ (clarkeSubgradient (fun y ↦ infDist y K) x) : Set E) =
      normalCone (innerₗ E) K x := by
  let f (y : E) := infDist y K
  have hne : K.Nonempty := ⟨x, hx⟩
  let N := polarPointedCone (innerₗ E) (posTangentConeAt K x)
  have hN : normalCone (innerₗ E) K x = (N : Set E) :=
    normalCone_eq_polarCone_posTangentConeAt hcv hx
  have hLip : LipschitzOnWith 1 f univ := (lipschitz_infDist_pt (s := K)).lipschitzOnWith
  have hc := convexOn_dist_to_closedConvex hne hK hcv
  rw [hN]
  refine subset_antisymm (Submodule.span_le.mpr ?_) (fun v hv ↦ ?_)
  · intro v hv
    change v ∈ (N : Set E)
    rw [← hN, mem_normalCone]
    intro y hy
    have h := clarkeSubgradient_subset_subdifferential hc (continuous_infDist_pt K)
      univ_mem hLip hv y
    apply EReal.coe_le_coe_iff.mp
    simpa only [innerₗ_apply_apply, f, infDist_zero_of_mem hx, infDist_zero_of_mem hy,
      EReal.coe_zero, zero_add] using h
  · by_cases hz : v = 0
    · subst v
      exact Submodule.zero_mem _
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hz
      let u := ‖v‖⁻¹ • v
      have hu : u ∈ normalCone (innerₗ E) K x :=
        hN.symm ▸ N.smul_mem (inv_nonneg.mpr hpos.le) hv
      have hu₁ : ‖u‖ = 1 := by
        rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hs : u ∈ clarkeSubgradient f x := by
        intro d
        apply le_clarkeDerivative_of_eventually_base_quotient_ge univ_mem hLip
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
        have htp : 0 < t := ht
        let y := x + t • d
        obtain ⟨z, hzK, hzy⟩ := hK.exists_infDist_eq_dist hne y
        have hn := (mem_normalCone.mp hu) z hzK
        change inner ℝ (z - x) u ≤ 0 at hn
        have h₀ : inner ℝ (y - z) u ≤ f y := by
          rw [show f y = dist y z from hzy, dist_eq_norm]
          simpa only [hu₁, mul_one] using real_inner_le_norm (y - z) u
        have h₁ : inner ℝ (y - x) u ≤ f y := by
          rw [show y - x = (y - z) + (z - x) by abel, inner_add_left]
          linarith only [h₀, hn]
        change inner ℝ (x + t • d - x) u ≤ f (x + t • d) at h₁
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm u d] at h₁
        rw [show f x = 0 from infDist_zero_of_mem hx, sub_zero]
        exact (le_div_iff₀ htp).mpr (by simpa only [mul_comm] using h₁)
      have hm := (PointedCone.hull ℝ (clarkeSubgradient f x)).smul_mem hpos.le
        (PointedCone.subset_hull hs)
      change ‖v‖ • (‖v‖⁻¹ • v) ∈ PointedCone.hull ℝ (clarkeSubgradient f x) at hm
      rw [smul_inv_smul₀ hpos.ne'] at hm
      exact hm

/-- **Lemma 6.8.2**, for distance residuals. The normal cone to the
intersection of two linearly regular sets is the sum of their normal cones. -/
theorem lemma_6_8_2_distances {S₁ S₂ : Set E} (h₁ : IsClosed S₁) (h₂ : IsClosed S₂)
    (hc₁ : Convex ℝ S₁) (hc₂ : Convex ℝ S₂) {c : ℝ} (hc : 0 < c)
    (h : ∀ y, infDist y (S₁ ∩ S₂) ≤ c * max (infDist y S₁) (infDist y S₂))
    {x : E} (hx : x ∈ S₁ ∩ S₂) :
    normalCone (innerₗ E) (S₁ ∩ S₂) x =
      normalCone (innerₗ E) S₁ x + normalCone (innerₗ E) S₂ x := by
  have hn₁ : S₁.Nonempty := ⟨x, hx.1⟩
  have hn₂ : S₂.Nonempty := ⟨x, hx.2⟩
  have hs₁ : S₁ = {y | infDist y S₁ ≤ 0} := Set.ext fun _ ↦
    (h₁.mem_iff_infDist_zero hn₁).trans ⟨fun h ↦ h.le, fun h ↦ le_antisymm h infDist_nonneg⟩
  have hs₂ : S₂ = {y | infDist y S₂ ≤ 0} := Set.ext fun _ ↦
    (h₂.mem_iff_infDist_zero hn₂).trans ⟨fun h ↦ h.le, fun h ↦ le_antisymm h infDist_nonneg⟩
  have H := normalCone_inter_eq_hull_constraintSubgradients
    (convexOn_dist_to_closedConvex hn₁ h₁ hc₁)
    (convexOn_dist_to_closedConvex hn₂ h₂ hc₂) hs₁ hs₂ hc
    (fun y ↦ by simpa only [max_eq_right infDist_nonneg] using h y)
    hx (infDist_zero_of_mem hx.1) (infDist_zero_of_mem hx.2)
  rwa [hull_distance_subgradient_eq_normal h₁ hc₁ hx.1,
    hull_distance_subgradient_eq_normal h₂ hc₂ hx.2] at H

end FacchineiPang.Chapter06
