/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.CoherentDegree
import Numlib.Topology.Degree.JacobianConservation
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section02.SubdivisionOrientation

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

/-- The coherent orientation in Proposition 4.2.12 implies surjectivity. -/
theorem proposition_4_2_12_concrete {f : E → E} (hf : IsCoherentlyOriented f) :
    Function.Surjective f :=
  proposition_4_2_12 (BrouwerDegree.euclidean (Fin n)) hf

/-- Proposition 4.2.15. A continuous piecewise affine self-map of
Euclidean space is coherently oriented precisely when it is open. -/
theorem proposition_4_2_15 {f : E → E} (hf : IsPiecewiseAffine f) :
    IsCoherentlyOriented f ↔ IsOpenMap f :=
  ⟨proposition_4_2_15_isOpenMap (BrouwerDegree.euclidean (Fin n)),
    proposition_4_2_15_of_isOpenMap hf⟩

end FacchineiPang.Chapter04
