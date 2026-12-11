/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.PseudomonotoneStability
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.StrongStability

/-!
# Pointwise stability for pseudomonotone variational inequalities
-/

open FacchineiPang.Chapter01 Set

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 5.3.4** of [facchinei2003finite]. A regular solution of a
pseudomonotone VI is unique and stable. Semiregularity already suffices,
by applying a radial homotopy at the isolated solution. -/
theorem proposition_5_3_4 {K : Set E} {F : E → E} {a : E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (hP : IsPseudoMonotoneOn F K) (ha : definition_5_3_2_regular K F a) :
    solutionSet K F = {a} ∧ definition_5_3_1_stable K F a :=
  ha.1.unique_and_isVIStableSolution_of_isPseudoMonotoneOn hcl hK hF hP

end FacchineiPang.Chapter05
