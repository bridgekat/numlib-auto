/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Scalar
import Numlib.Optimization.Optimality.ClarkeMeanValue

/-!
# Secants in convex bounds on the generalized Jacobian
-/

open Filter Optimization Set
open scoped RealInnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {G : E → F} {U : Set E} {x y : E}

/-- If a closed convex set contains the directional evaluations of all the
Clarke Jacobians on the open segment, it contains the vector secant. -/
theorem sub_mem_of_clarkeJacobianWithin_apply_subset
    (hU : IsOpen U) (hG : LocallyLipschitzOn U G) (hxy : segment ℝ x y ⊆ U)
    {S : Set F} (hS : IsClosed S) (hSv : Convex ℝ S)
    (hsub : ∀ z ∈ openSegment ℝ x y, ∀ A ∈ clarkeJacobianWithin G U z, A (y - x) ∈ S) :
    G y - G x ∈ S := by
  by_contra hn
  obtain ⟨L, c, hL, hsep⟩ := geometric_hahn_banach_closed_point hSv hS hn
  have hc : LocallyLipschitzOn U (L ∘ G) := by
    intro z hz
    obtain ⟨K, W, hW, hK⟩ := hG hz
    exact ⟨_, W, hW, L.lipschitzWith.comp_lipschitzOnWith hK⟩
  obtain ⟨z, hz, ξ, hξ, hv⟩ := exists_clarkeSubgradient_meanValue hU hxy hc
  have hzU := hxy (openSegment_subset_segment ℝ x y hz)
  obtain ⟨K, W, hW, hK⟩ := hG hzU
  rw [hU.nhdsWithin_eq hzU] at hW
  let B := InnerProductSpace.toDual ℝ E ξ
  have hB : B ∈ clarkeJacobianWithin (L ∘ G) U z := by
    rw [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient hU hzU hW
      (L.lipschitzWith.comp_lipschitzOnWith hK)]
    exact mem_image_of_mem _ hξ
  rw [clarkeJacobianWithin_linear_comp_eq L hU hzU hW hK] at hB
  obtain ⟨A, hA, heq⟩ := hB
  have he : L (G y - G x) = L (A (y - x)) := by
    rw [map_sub]
    change L (G y) = L (G x) + ⟪ξ, y - x⟫ at hv
    have he' := congrArg (fun J : E →L[ℝ] ℝ => J (y - x)) heq
    change L (A (y - x)) = ⟪ξ, y - x⟫ at he'
    linarith
  exact (hL _ (hsub z hz A hA)).not_ge (he ▸ hsep.le)

/-- If the generalized Jacobians on the open segment lie in a compact
convex set of operators, one operator in that set realizes the vector secant. -/
theorem exists_apply_eq_sub_of_clarkeJacobianWithin_subset
    (hU : IsOpen U) (hG : LocallyLipschitzOn U G) (hxy : segment ℝ x y ⊆ U)
    {C : Set (E →L[ℝ] F)} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hsub : ∀ z ∈ openSegment ℝ x y, clarkeJacobianWithin G U z ⊆ C) :
    ∃ A ∈ C, A (y - x) = G y - G x := by
  let P := ContinuousLinearMap.apply ℝ F (y - x)
  exact sub_mem_of_clarkeJacobianWithin_apply_subset hU hG hxy (hC.image P.continuous).isClosed
    (hCv.linear_image P.toLinearMap) (fun z hz A hA => mem_image_of_mem P (hsub z hz hA))
