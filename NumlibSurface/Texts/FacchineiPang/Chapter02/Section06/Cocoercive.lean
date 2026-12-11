/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Cocoercive
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section04.StrictFeasibility

/-!
# Cocoercive complementarity

Corollary 2.6.3 of [facchinei2003finite] characterizes compact nonempty
solvability by an interior-dual field value at an ambient point.
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Corollary 2.6.3** of [facchinei2003finite]. A continuous globally cocoercive
field on a pointed closed convex cone has a nonempty compact complementarity
solution set exactly when it takes a value in the interior of the dual cone. -/
theorem corollary_2_6_3 (K : PointedCone ℝ E) (hpoint : definition_2_4_2_pointed K)
    (hcl : IsClosed (K : Set E)) (F : E → E) (hF : Continuous F)
    (hco : IsCocoerciveOn F univ) :
    ({x | definition_1_1_2 (K : Set E) F x}.Nonempty ∧
      IsCompact {x | definition_1_1_2 (K : Set E) F x}) ↔
        ∃ u, F u ∈ interior (PointedCone.dual (innerₗ E) (K : Set E) : Set E) := by
  constructor
  · rintro ⟨hne, hc⟩
    have hmono : IsMonotoneOperatorOn F (K : Set E) := by
      have h := isMonotoneOperatorOn_iff.mp hco.isMonotonePlusOn.1
      exact isMonotoneOperatorOn_iff.mpr fun x _ y _ => h (mem_univ x) (mem_univ y)
    have hsolid := (proposition_2_4_3 K hcl).2.mp hpoint
    have harg : (interior (PointedCone.dual (innerₗ E) (K : Set E) : Set E)).Nonempty ∧
        {x | definition_1_1_2 (K : Set E) F x}.Nonempty ∧
        IsCompact {x | definition_1_1_2 (K : Set E) F x} := ⟨hsolid, hne, hc⟩
    have hex : ∃ x, IsStrictlyFeasible (K : Set E) F x :=
      ((theorem_2_4_4 K hcl F hF.continuousOn hmono.isPseudoMonotoneOn).out 2 1).mp harg
    obtain ⟨x, _, hx⟩ := hex
    exact ⟨x, hx⟩
  · rintro ⟨u, hu⟩
    exact Complementarity.compact_nonempty_solutions_of_cocoercive_of_mem_interior_dual
      K hcl hF.continuousOn hco hu

end FacchineiPang.Chapter02
