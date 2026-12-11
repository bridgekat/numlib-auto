/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.Equation
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.Regularity
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.NormalStability

/-!
# Strong stability of the normal equation
-/

open Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 5.3.6** of [facchinei2003finite]. For a continuous field
that is Lipschitz near the reference solution, strong stability of the VI
is equivalent to strong stability of the corresponding normal-map zero. -/
theorem proposition_5_3_6 {K : Set E} {F : E → E} {a : E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (ha : IsVariationalInequalitySolution F 0 0 K a)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball a δ)) :
    definition_5_3_1_stronglyStable K F a ↔
      definition_5_2_6 univ (variationalInequalityNormalMap K F) (a - F a) := by
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha).1⟩
  have hP := (lipschitzWith_bestApprox hne hcl hK).continuous
  have hN : Continuous (variationalInequalityNormalMap K F) :=
    ((hF.comp hP).add continuous_id).sub hP
  exact (proposition_5_3_6_local hcl hK hF ha hδ hL).trans
    (isVIStronglyStableSolution_univ_iff_isEquationStronglyStableZero hN)

end FacchineiPang.Chapter05
