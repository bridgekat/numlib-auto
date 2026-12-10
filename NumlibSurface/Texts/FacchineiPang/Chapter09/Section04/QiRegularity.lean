/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Box.QiRegularity

/-!
# Box regularity at a stationary Qi merit point

Source: [facchinei2003finite], Volume II, printed pages 876–877 (PDF pages 287–288).
-/

open BoxVI InnerProductSpace

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K[" l "," u "]" => euclideanBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))

/-- Definition 9.4.8. The three index sets are the zero, strictly positive
and strictly negative coordinate sets of the Qi residual. -/
def definition_9_4_8 (l u : E) (F : E → E) (x : E) : Prop :=
  IsQiBoxRegular l u F x

/-- Theorem 9.4.9. At a stationary point of the Qi merit, box regularity
characterizes solutions of the box variational inequality. -/
theorem theorem_9_4_9 {l u : E} (hlu : ∀ i, l i < u i) {F : E → E}
    (hF : ContDiff ℝ 1 F) {x : E} (hS : gradient (qiBoxMerit l u F) x = 0) :
    IsVariationalInequalitySolution F 0 0 (K[l,u]) x ↔ definition_9_4_8 l u F x :=
  qiBoxSolution_iff_regular_of_stationary hlu (hF.differentiable one_ne_zero x) hS

end FacchineiPang.Chapter09
