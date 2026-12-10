/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.SuperlinearProduct

/-!
# Coercivity from the maximum coordinate product

Source: [facchinei2003finite], Volume II, Exercise 9.5.5, printed page 878.
-/

open Bornology Complementarity Filter Numlib.Optimization

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Exercise 9.5.5. The eventual maximum condition is expressed by a
coordinate exceeding each fixed threshold. Both the minimum residual
norm and the Chen–Chen–Kanzow merit then tend to infinity. -/
theorem exercise_9_5_5 {F : E → E}
    (h : ∀ y : E, ∀ C : ℝ, ∀ᶠ x in cobounded E, ∃ i,
      C < ((x i - y i) * (F x i - F y i)) / ‖x - y‖) :
    Tendsto (fun x ↦ ‖minResidual id F x‖) (cobounded E) atTop ∧
      ∀ q : ℝ, 0 ≤ q →
        Tendsto (euclideanResidualMerit (fun p ↦ chenChenKanzow q p.1 p.2) F)
          (cobounded E) atTop := by
  have hm := tendsto_norm_minResidual_of_superlinear_maxProducts h
  exact ⟨hm, fun _ hq ↦ tendsto_euclideanResidualMerit_chenChenKanzow_of_tendsto_norm_minResidual
    hq hm⟩

end FacchineiPang.Chapter09
