/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.ExtragradientRate

/-!
# Section 12.6.1. Linear convergence of the extragradient method

The fixed-point map is the second projection from Algorithm 12.1.9.
The displacement from that projection is the extragradient residual.
-/

open Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set E} {F : E → E} {x : E} {τ : ℝ} {L : ℝ≥0}

/-- **Proposition 12.6.2** of [facchinei2003finite]. The squared distance to the VI
solution set decreases by at least half of (1 - τL) times the squared step. -/
theorem proposition_12_6_2 (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : IsPseudoMonotoneOnSolutions F K) (hlip : LipschitzOnWith L F K)
    (hτ : 0 < τ) (hτL : τ * (L : ℝ) < 1) (hx : x ∈ K) :
    let S := {a | IsVariationalInequalitySolution F 0 0 K a}
    infDist x S ^ 2 - infDist (extragradientStep K F τ x) S ^ 2 ≥
      ((1 - τ * (L : ℝ)) / 2) * dist x (extragradientStep K F τ x) ^ 2 := by
  let _ := FiniteDimensional.proper ℝ E
  dsimp only
  exact le_sub_comm.mp (infDist_sq_extragradientStep_decrease hcl hK hF hlip hτ.le hτL hx)

/-- **Proposition 12.6.3** of [facchinei2003finite]. The extragradient and scaled
natural residuals satisfy the two stated comparisons. -/
theorem proposition_12_6_3 (hcl : IsClosed K) (hK : Convex ℝ K)
    (hlip : LipschitzOnWith L F K) (hτ : 0 < τ) (hx : x ∈ K) :
    let r := ‖variationalInequalityNaturalMap K (fun z ↦ τ • F z) x‖
    (1 - τ * (L : ℝ)) * r ≤ dist x (extragradientStep K F τ x) ∧
      dist x (extragradientStep K F τ x) ≤ (1 + τ * (L : ℝ)) * r := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact extragradientStep_residual_bounds hcl hK hlip hτ.le hx

/-- **Theorem 12.6.4** of [facchinei2003finite]. A local error bound with the
unscaled natural residual yields an R-linear rate for Algorithm 12.1.9. -/
theorem theorem_12_6_4 (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : IsPseudoMonotoneOnSolutions F K) (hlip : LipschitzOnWith L F K)
    (hτL : τ * (L : ℝ) < 1) {u v : ℕ → E} (hiter : IsExtragradientIteration K F τ u v)
    (herror : ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ y ∈ K,
      ‖variationalInequalityNaturalMap K F y‖ ≤ ε →
        infDist y {a | IsVariationalInequalitySolution F 0 0 K a} ≤
          C * ‖variationalInequalityNaturalMap K F y‖) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ IsRLinearConvergence u a := by
  let _ := FiniteDimensional.proper ℝ E
  exact hiter.exists_rLinear_solution hcl hK hF hlip hτL herror

end FacchineiPang.Chapter12
