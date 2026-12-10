/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.PiecewiseSmooth

/-!
# Local smooth selection of Euclidean projector charts
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter04

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 4.5.2** of [facchinei2003finite] with the multiplier existence
needed for the feasible-relative formulation of CRCQ. -/
theorem theorem_4_5_2_of_eventually_hasProjectionMultiplier {g : Fin m → E → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j)) (x : E)
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hm : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    definition_4_5_1 univ (bestApprox (inequalityFeasible g)) x := by
  obtain ⟨hcont, U, hU, hxU, k, hk, P, hP⟩ :=
    exists_piecewiseC1WithOn_bestApprox_of_eventually_hasProjectionMultiplier hg hcv hc hm
  exact ⟨hcont.continuousOn, U, subset_univ _, hU, hxU, k, hk, P, hP⟩

end FacchineiPang.Chapter04
