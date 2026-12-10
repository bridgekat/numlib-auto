/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.CoerciveMin
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Existence for continuous P₀ complementarity fields

Source: [facchinei2003finite], Volume II, §9.1.5, p. 833.
-/

open Bornology Complementarity Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Corollary 9.1.31. Norm coercivity of the minimum residual of a continuous P₀ field
ensures that the NCP solution set is nonempty and bounded. -/
theorem corollary_9_1_31 {F : E → E} (hF : Continuous F)
    (hP : ProductVI.IsPZeroOn F univ)
    (hco : IsNormCoerciveOn (euclideanResidual (fun p ↦ min p.1 p.2) F) univ) :
    {x | Chapter01.definition_1_1_5 F x}.Nonempty ∧
      IsBounded {x | Chapter01.definition_1_1_5 F x} :=
  nonempty_bounded_solutions_of_coercive_min_of_isPZeroOn hF hP hco

end FacchineiPang.Chapter09
