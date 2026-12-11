/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.PointwiseStability

/-!
# Stability and error bounds near an isolated solution
-/

open Filter Metric Set FacchineiPang.Chapter01 FacchineiPang.Chapter05
open scoped NNReal Topology

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 6.2.4** of [facchinei2003finite]. Pointwise semistability
of an isolated solution is equivalent to a natural residual bound on the
distance to the solution set near that point. -/
theorem proposition_6_2_4 {K : Set E} {F : E → E} {a : E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : Continuous F) (ha : a ∈ solutionSet K F)
    (hi : ∀ᶠ x in 𝓝 a, x ∈ solutionSet K F → x = a)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hlip : LipschitzOnWith L F (ball a δ)) :
    definition_5_3_1_semistable K F a ↔
      ∃ η > (0 : ℝ), ∀ᶠ x in 𝓝 a,
        infDist x (solutionSet K F) ≤ η * ‖variationalInequalityNaturalMap K F x‖ := by
  rw [proposition_5_3_7 hcl hK hF ha hδ hlip]
  have he := eventually_infDist_solutionSet_eq_dist_of_isolated_solution ha hi
  simp only [dist_eq_norm] at he
  refine exists_congr fun η => and_congr_right fun _ => eventually_congr (he.mono fun x hx => ?_)
  change infDist x (solutionSet K F) = ‖x - a‖ at hx
  rw [hx]

end FacchineiPang.Chapter06
