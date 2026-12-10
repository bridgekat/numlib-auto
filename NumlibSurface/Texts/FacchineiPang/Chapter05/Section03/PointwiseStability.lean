/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Variational.Inequality.Sensitivity.PointwiseStability

/-!
# Semistability and semiregularity of a VI solution

The local estimates use one sufficiently small ball about the solution.
As in the proof of Proposition 5.3.7 of [facchinei2003finite], the
localization in Definition 5.3.1 is shrunk to the neighborhood on which
the natural-map bound holds.
-/

open Filter Metric Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 5.3.1** of [facchinei2003finite], pointwise semistability
on a sufficiently small neighborhood. -/
abbrev definition_5_3_1_semistable (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVISemistableSolution K F a

/-- **Definition 5.3.2(a)** of [facchinei2003finite], semiregularity. The
small-shift estimate is stated for each solution in the localization. -/
abbrev definition_5_3_2_semiregular (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVISemiregularSolution K F a

/-- The equivalence of solution semistability and semiregularity described
after Definition 5.3.2 of [facchinei2003finite]. -/
theorem semistableSolution_iff_semiregularSolution {K : Set E} {F : E → E}
    (hF : Continuous F) (a : E) :
    definition_5_3_1_semistable K F a ↔ definition_5_3_2_semiregular K F a :=
  isVISemistableSolution_iff_isVISemiregularSolution hF

/-- **Proposition 5.3.7** of [facchinei2003finite]. Pointwise semistability
is equivalent to a linear natural residual bound near the reference solution. -/
theorem proposition_5_3_7 {K : Set E} {F : E → E} {a : E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : Continuous F) (ha : IsVariationalInequalitySolution F 0 0 K a)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hlip : LipschitzOnWith L F (ball a δ)) :
    definition_5_3_1_semistable K F a ↔
      ∃ η > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ η * ‖variationalInequalityNaturalMap K F x‖ :=
  isVISemistableSolution_iff_eventually_norm_sub_le_mul_norm_naturalMap hcl hK hF ha hδ hlip

end FacchineiPang.Chapter05
