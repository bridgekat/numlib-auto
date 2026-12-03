/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Secant

/-!
# Section 7.1. A closed-convex-hull vector mean-value formula
-/

open Set

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- A closed-convex-hull consequence of **Proposition 7.1.16** of
[facchinei2003finite]. All the evaluated generalized Jacobians use points
of the open segment. The bound on the number of terms is separate. -/
theorem proposition_7_1_16_closedConvexHull {G : E → F} {U : Set E} {x y : E}
    (hU : IsOpen U) (hG : LocallyLipschitzOn U G) (hxy : segment ℝ x y ⊆ U) :
    G y - G x ∈ closure (convexHull ℝ (⋃ z ∈ openSegment ℝ x y,
      (fun A : E →L[ℝ] F => A (y - x)) '' clarkeJacobianWithin G U z)) := by
  apply sub_mem_of_clarkeJacobianWithin_apply_subset hU hG hxy isClosed_closure
    (convex_convexHull ℝ _).closure
  intro z hz A hA
  exact subset_closure (subset_convexHull ℝ _
    (mem_iUnion₂.mpr ⟨z, hz, mem_image_of_mem _ hA⟩))

end FacchineiPang.Chapter07
