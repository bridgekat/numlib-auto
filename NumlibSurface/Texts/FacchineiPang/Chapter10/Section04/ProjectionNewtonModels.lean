/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.SchurModel

/-!
# Positivity of the projection Newton models
-/

open Constrained Set

namespace FacchineiPang.Chapter10

/-- **Proposition 10.4.3** of [facchinei2003finite]. For each supported
projection Newton matrix the matrix and its complement are symmetric
positive semidefinite, and its Euclidean operator norm is at most one. -/
theorem proposition_10_4_3 {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (x : EuclideanSpace ℝ (Fin n)) {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ projectionNewtonOperators hg hcv x) :
    A.IsPositive ∧ ‖A‖ ≤ 1 ∧ (ContinuousLinearMap.id ℝ _ - A).IsPositive :=
  projectionNewtonOperators_properties hg hcv x hA

end FacchineiPang.Chapter10
