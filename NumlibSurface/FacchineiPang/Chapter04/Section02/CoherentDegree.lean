/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.CoherentDegree

/-!
# Surjectivity and openness of coherently oriented maps
-/

namespace FacchineiPang.Chapter04

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 4.2.12** of [facchinei2003finite], with a Brouwer degree assignment. -/
theorem proposition_4_2_12 (d : BrouwerDegree E) {f : E → E} (hf : IsCoherentlyOriented f) :
    Function.Surjective f :=
  hf.surjective_of_degree d

/-- The coherent-orientation-to-openness direction of **Proposition 4.2.15**
of [facchinei2003finite], with a Brouwer degree assignment. -/
theorem proposition_4_2_15_isOpenMap (d : BrouwerDegree E) {f : E → E}
    (hf : IsCoherentlyOriented f) : IsOpenMap f :=
  hf.isOpenMap_of_degree d

end FacchineiPang.Chapter04
