/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.StrongStability

/-!
# Strong stability of VI solutions and normal equations
-/

open Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 5.3.6** of [facchinei2003finite] in its local-ball
formulation. The normal equation is expressed as a VI on the whole space,
whose solutions are precisely the zeros of the field. -/
theorem proposition_5_3_6_local {K : Set E} {F : E → E} {a : E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (ha : IsVariationalInequalitySolution F 0 0 K a)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball a δ)) :
    definition_5_3_1_stronglyStable K F a ↔
      IsVIStronglyStableSolution univ (variationalInequalityNormalMap K F) (a - F a) :=
  isVIStronglyStableSolution_iff_normalMap hcl hK hF ha hδ hL

end FacchineiPang.Chapter05
