/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.SolutionBoundedness
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.PointwiseStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section05.Semistability

/-!
# Solution boundedness for small field shifts
-/

open Bornology Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The definition of ε-solution boundedness in §5.5 of
[facchinei2003finite]. -/
abbrev isSolutionBounded (K : Set E) (F : E → E) (ε : ℝ) : Prop :=
  IsBounded (variationalInequalityShiftedSolutionUnion K F ε)

/-- The definition of pointwise semiregularity in §5.5 of
[facchinei2003finite]. -/
def pointwiseSemiregular (K : Set E) (F : E → E) : Prop :=
  ∀ a ∈ solutionSet K F, definition_5_3_2_semiregular K F a

/-- **Theorem 5.5.6** of [facchinei2003finite]. Semistability with bounded base
solutions implies uniform solution boundedness for small shifts. Uniform
solution boundedness and pointwise semiregularity imply finiteness of the
base solution set and semistability. -/
theorem theorem_5_5_6 {K : Set E} {F : E → E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : Continuous F) (hne : (solutionSet K F).Nonempty) :
    (IsBounded (solutionSet K F) → definition_5_5_1_semistable K F →
      ∃ ε > (0 : ℝ), isSolutionBounded K F ε) ∧
    ((∃ ε > (0 : ℝ), isSolutionBounded K F ε) → pointwiseSemiregular K F →
      (solutionSet K F).Finite ∧ definition_5_5_1_semistable K F) :=
  ⟨fun hb h => h.exists_pos_isBounded_shiftedSolutionUnion hcl hK hF hne hb,
    fun ⟨_ε, hε, hb⟩ hs =>
      finite_solutions_and_isVariationalInequalitySemistable_of_isBounded_shiftedSolutionUnion
        hcl hK hF hne hε hb hs⟩

end FacchineiPang.Chapter05
