/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.OrthantNewtonModels

/-!
# Coordinate selections for the nonnegative orthant
-/

open Complementarity Constrained Set

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Example 10.4.5** of [facchinei2003finite]. In the orthant case the
projector models are diagonal coordinate projections. The natural residual
models choose a row of the identity or a row of the field Jacobian,
with both choices available at equality. -/
theorem example_10_4_5 {F : E → E} (_hF : ContDiff ℝ 1 F) (x : E) :
    (∀ J : Finset (Fin n), J ∈ supportedProjectionBlocks orthantLinearConstraint x ↔
      (∀ i, x i < 0 → i ∈ J) ∧ (∀ i ∈ J, x i ≤ 0)) ∧
    (∀ A : E →L[ℝ] E, A ∈ projectionNewtonOperators orthantLinearConstraint_contDiff
      orthantLinearConstraint_convexOn x ↔
      ∃ J : Finset (Fin n), (∀ i, x i < 0 → i ∈ J) ∧ (∀ i ∈ J, x i ≤ 0) ∧
        ∀ v : E, ∀ i, A v i = if i ∈ J then 0 else v i) ∧
    (∀ M : E →L[ℝ] E, M ∈ (fun A : E →L[ℝ] E => ContinuousLinearMap.id ℝ E -
      A.comp (ContinuousLinearMap.id ℝ E - fderiv ℝ F x)) ''
      projectionNewtonOperators orthantLinearConstraint_contDiff orthantLinearConstraint_convexOn
        (x - F x) ↔
      ∃ J : Finset (Fin n), (∀ i, x i < F x i → i ∈ J) ∧ (∀ i ∈ J, x i ≤ F x i) ∧
        ∀ v : E, ∀ i, M v i = if i ∈ J then v i else fderiv ℝ F x v i) :=
  ⟨mem_supportedProjectionBlocks_orthantLinearConstraint x,
    mem_projectionNewtonOperators_orthantLinearConstraint x, mem_orthantNaturalNewtonModels F x⟩

end FacchineiPang.Chapter10
