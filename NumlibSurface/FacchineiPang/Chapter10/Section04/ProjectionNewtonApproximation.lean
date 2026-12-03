/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation

/-!
# First-order approximation by the projection Newton models
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

/-- The uniform first-order estimate in **Proposition 10.4.2** of [facchinei2003finite].
The printed feasible-neighborhood CRCQ guarantees this estimate on all existing
models. Existence of models requires a multiplier existence condition, as the
singleton constraint in this section shows. -/
theorem proposition_10_4_2_first_order {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    {x : EuclideanSpace ℝ (Fin n)}
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    {ε : ℝ} (hε : 0 < ε) :
    let P := bestApprox (inequalityFeasible g)
    ∀ᶠ y in 𝓝 x, ∀ A ∈ projectionNewtonOperators hg hcv y,
      ‖P y + A (x - y) - P x‖ ≤ ε * ‖y - x‖ :=
  projectionNewtonOperators_eventually_first_order hg hcv hc hε

/-- The first-order Newton scheme in **Proposition 10.4.2** of
[facchinei2003finite], with local existence of projection multipliers stated
explicitly. The models are the Schur-complement operators from (10.4.3). -/
theorem proposition_10_4_2_of_eventually_hasProjectionMultiplier
    {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    {x : EuclideanSpace ℝ (Fin n)}
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hM : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    Newton.ApproximationAt (bestApprox (inequalityFeasible g))
      (fun y => (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ''
          projectionNewtonOperators hg hcv y) x :=
  projectionNewtonOperators_approximationAt_of_eventually_hasProjectionMultiplier hg hcv hc hM

end FacchineiPang.Chapter10
