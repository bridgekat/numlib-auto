/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability

/-!
# Supported multiplier stability for the Euclidean projection
-/

open Constrained Set Topology

namespace FacchineiPang.Chapter10

/-- **Lemma 10.4.1** of [facchinei2003finite]. Near a projection input with a
CRCQ projection, the supported independent blocks form a subfamily of the
base family. The unique multipliers on each such block obey a common
Lipschitz estimate with respect to the base input. -/
theorem lemma_10_4_1 {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x)) :
    ∃ η > 0, ∀ᶠ y in 𝓝 x, supportedProjectionBlocks g y ⊆ supportedProjectionBlocks g x ∧
      ∀ J ∈ supportedProjectionBlocks g y, ∀ l : EuclideanSpace ℝ J,
        IsSupportedProjectionMultiplier g J y l →
        ∃ l₀, IsSupportedProjectionMultiplier g J x l₀ ∧ ‖l - l₀‖ ≤ η * ‖y - x‖ :=
  exists_eventually_supportedProjectionBlocks_subset_lipschitz hg hcv hc

end FacchineiPang.Chapter10
