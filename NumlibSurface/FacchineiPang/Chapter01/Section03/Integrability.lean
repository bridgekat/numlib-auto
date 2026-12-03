/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.VectorField.Potential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Integrability of a Euclidean vector field

Section 1.3.1 of [facchinei2003finite] characterizes the gradients of scalar functions by
Jacobian symmetry and path independence. The straight segment formula gives the potential
normalized to vanish at a chosen base point.
-/

namespace FacchineiPang.Chapter01

open InnerProductSpace
open scoped Interval

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 1.3.1** of [facchinei2003finite]. A continuously differentiable field on an open
convex set is a gradient field exactly when its Jacobian is symmetric everywhere, and exactly
when its line integral is independent of the piecewise smooth path. -/
theorem theorem_1_3_1 {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {F : E → E} (hF : ContDiffOn ℝ 1 F U) :
    ((∃ θ : E → ℝ, ∀ x ∈ U, HasGradientAt θ (F x) x) ↔
        ∀ x ∈ U, (fderiv ℝ F x : E →ₗ[ℝ] E).IsSymmetric) ∧
      ((∃ θ : E → ℝ, ∀ x ∈ U, HasGradientAt θ (F x) x) ↔
        IsPathIndependentOn (fun x => toDual ℝ E (F x)) U) :=
  ⟨exists_hasGradientAt_iff_fderiv_isSymmetric hc ho hF,
    exists_hasGradientAt_iff_isPathIndependentOn hc ho hF.continuousOn⟩

/-- **Theorem 1.3.1** of [facchinei2003finite] gives the potential by a straight-segment formula.
The integral along the segment from any $x^0 \in U$ has gradient equal to the conservative field. -/
theorem theorem_1_3_1_potential {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {F : E → E} (hF : ContDiffOn ℝ 1 F U)
    (hi : IsPathIndependentOn (fun x => toDual ℝ E (F x)) U)
    {x₀ x : E} (h₀ : x₀ ∈ U) (hx : x ∈ U) :
    HasGradientAt (fun y => ∫ t : ℝ in 0..1, inner ℝ (F (x₀ + t • (y - x₀))) (y - x₀))
      (F x) x := by
  have hω := (toDual ℝ E).continuous.comp_continuousOn hF.continuousOn
  have h := hi.hasFDerivAt_curveIntegral_segment hc ho hω h₀ hx
  apply hasGradientAt_iff_hasFDerivAt.2
  simpa only [curveIntegral_segment, AffineMap.lineMap_apply_module', add_comm, toDual_apply_apply]
    using h

end FacchineiPang.Chapter01
