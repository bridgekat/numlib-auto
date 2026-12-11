/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricLocal
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section07

/-!
# Local continuity at the reference projection

The proof of Theorem 4.7.5 of [facchinei2003finite] first uses joint
continuity at the reference projection. Local smoothness there suffices
for this step.
-/

open Constrained Set Filter
open scoped Topology ContDiff

namespace FacchineiPang.Chapter04

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ (Fin k)

/-- The joint continuity step in the proof of Theorem 4.7.5 of
[facchinei2003finite] follows from MFCQ and local $C^1$ smoothness at the
reference projection. -/
theorem continuousAt_parametric_projector_of_local_mfcq {P : Set X}
    (g : Fin m → E × X → ℝ) (p : P) (z₀ : E)
    (hcs : ∀ (q : P) (j : Fin m), Continuous (fun y => g j (y, q)))
    (hcv : ∀ (q : P) (j : Fin m), ConvexOn ℝ univ (fun y => g j (y, q)))
    (hgd : ∀ j, ContDiffAt ℝ 1 (g j) (bestApprox (equation_4_7_1 g p) z₀, (p : X)))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, p))
      (bestApprox (equation_4_7_1 g p) z₀)) :
    ContinuousAt (fun r : E × P => bestApprox (equation_4_7_1 g r.2) r.1) (z₀, p) := by
  have h := continuousAt_bestApprox_parametricInequalities_of_local_isMFCQPoint hcs hcv hgd hM
  have hswap : Tendsto (fun r : E × P => r.swap) (𝓝 (z₀, p)) (𝓝 (p, z₀)) :=
    continuous_swap.continuousAt.tendsto
  exact h.tendsto.comp hswap

end FacchineiPang.Chapter04
