/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultiplierContinuity

/-!
# Nonemptiness and lower semicontinuity of relaxed projection multipliers
-/

open Constrained Filter Metric Set Topology

namespace FacchineiPang.Chapter04

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 4.5.4** of [facchinei2003finite] with the original projection multiplier
existence needed by the feasible-neighborhood CRCQ. The distance uses the standard
finite-product norm on multiplier coordinates. -/
theorem lemma_4_5_4_of_eventually_hasProjectionMultiplier
    {g : Fin m → E → ℝ} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (x : E) (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hm : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    (∀ᶠ y in 𝓝 x, (relaxedProjectionMultiplierSet g x y).Nonempty) ∧
      ∀ l ∈ projectionMultiplierSet g x,
        Tendsto (fun y ↦ infDist l (relaxedProjectionMultiplierSet g x y)) (𝓝 x) (𝓝 0) :=
  ⟨eventually_nonempty_relaxedProjectionMultiplierSet g x hm,
    fun _ hl ↦ tendsto_infDist_relaxedProjectionMultiplierSet hg hcv hc hm hl⟩

end FacchineiPang.Chapter04
