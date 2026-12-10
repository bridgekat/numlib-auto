/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ImplicitLagrangianBounds

/-!
# Level-set comparison for the implicit Lagrangian
-/

open Bornology Complementarity Complementarity.ImplicitLagrangian Filter Set

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The level-set comparison after Theorem 10.3.15 of [facchinei2003finite].
The D-gap bounds and is bounded by positive multiples of the squared norm
of the componentwise minimum residual. The source's displayed unsquared
norms are replaced by squares as required by Proposition 10.3.7. -/
theorem implicitLagrangian_comparison_sq_minResidual {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (F : E → E) :
    (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x : E,
      c * ‖minResidual id F x‖ ^ 2 ≤ merit a b F x ∧
        merit a b F x ≤ C * ‖minResidual id F x‖ ^ 2) ∧
    (Tendsto (merit a b F) (cobounded E) atTop ↔
      Tendsto (fun x => ‖minResidual id F x‖) (cobounded E) atTop) :=
  merit_comparison_sq_minResidual ha hab F

end FacchineiPang.Chapter10
