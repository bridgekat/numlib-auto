/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.SetStability
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Semistability of a VI solution set

The perturbation bounds in Section 5.5 of [facchinei2003finite] are stated
as distances, with the radius-zero case included.
-/

open Metric Set FacchineiPang.Chapter01
open scoped Pointwise

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 5.5.1** of [facchinei2003finite], semistability of a solution set. -/
abbrev definition_5_5_1_semistable (K : Set E) (F : E → E) : Prop :=
  IsVariationalInequalitySemistable K F

/-- **Definition 5.5.1** of [facchinei2003finite], stability of a solution set. -/
abbrev definition_5_5_1_stable (K : Set E) (F : E → E) : Prop :=
  IsVariationalInequalityStable K F

/-- **Proposition 5.5.5** of [facchinei2003finite]. Semistability is equivalent to
the constant-shift error bound and to the normal residual error bound. -/
theorem proposition_5_5_5 {K : Set E} {F : E → E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : Continuous F) (hne : (solutionSet K F).Nonempty) :
    List.TFAE [definition_5_5_1_semistable K F,
      ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ q : E, ‖q‖ < ε → ∀ x ∈ solutionSet K (fun y => q + F y),
        infDist x (solutionSet K F) ≤ c * ‖q‖,
      ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ z : E, ‖variationalInequalityNormalMap K F z‖ < ε →
        infDist (bestApprox K z) (solutionSet K F) ≤ c * ‖variationalInequalityNormalMap K F z‖] :=
  variationalInequalitySemistable_tfae
    (hne.mono fun _ hx => (isVariationalInequalitySolution_zero_zero_iff.mp hx).1) hcl hK hF

/-- For every nonempty solution set, the printed open-ball condition in
Proposition 5.5.5(b) fails at the admissible shift $q=0$. -/
theorem proposition_5_5_5_b_open_ball_zero_counterexample {K : Set E} {F : E → E}
    (hne : (solutionSet K F).Nonempty) :
    ¬∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ q : E, ‖q‖ < ε →
      solutionSet K (fun y => q + F y) ⊆ solutionSet K F + ball 0 (c * ‖q‖) := by
  rintro ⟨c, _, ε, hε, h⟩
  obtain ⟨x, hx⟩ := hne
  have hzero : (fun y => (0 : E) + F y) = F := by funext y; simp
  have he := h 0 (by simpa only [norm_zero] using hε)
  rw [hzero, norm_zero, mul_zero, ball_zero, add_empty] at he
  exact (he hx).elim

end FacchineiPang.Chapter05
