/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DirectionRates
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 7.5. Superlinear directions
-/

open Filter Topology Newton

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The superlinear direction condition **(7.5.2)** of [facchinei2003finite]. -/
abbrev equation_7_5_2 (x d : ℕ → E) (a : E) : Prop := SuperlinearDirections x d a

/-- **Lemma 7.5.7** of [facchinei2003finite]. The ratio of the direction
norm to the distance from the iterate to the limit tends to one. -/
theorem lemma_7_5_7 {x d : ℕ → E} {a : E} (_hx : Tendsto x atTop (𝓝 a))
    (hne : ∀ᶠ k in atTop, x k ≠ a) (h : equation_7_5_2 x d a) :
    Tendsto (fun k ↦ ‖d k‖ / ‖x k - a‖) atTop (𝓝 1) :=
  h.tendsto_norm_ratio hne

end FacchineiPang.Chapter07
