/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.NaturalErrorBound

/-!
# Residual bounds on bounded feasible sets
-/

open Bornology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A global linear error bound for the natural VI residual. -/
def HasGlobalNaturalErrorBound (K : Set E) (F : E → E) : Prop :=
  ∃ c > (0 : ℝ), ∀ x,
    infDist x {y | IsVariationalInequalitySolution F 0 0 K y} ≤
      c * ‖variationalInequalityNaturalMap K F x‖

/-- On a bounded closed convex feasible set, a natural residual
sublevel bound extends to the entire ambient space. -/
theorem HasLocalNaturalErrorBound.hasGlobalNaturalErrorBound_of_isBounded
    [CompleteSpace E] {K : Set E} {F : E → E}
    (h : HasLocalNaturalErrorBound K F) (hcl : IsClosed K) (hK : Convex ℝ K)
    (hB : IsBounded K) {a : E} (ha : IsVariationalInequalitySolution F 0 0 K a) :
    HasGlobalNaturalErrorBound K F := by
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  obtain ⟨R, hR, hR'⟩ := hB.exists_pos_norm_le
  obtain ⟨c, hc, ε, hε, h⟩ := h
  refine ⟨max c (1 + 2 * R / ε), hc.trans_le (le_max_left _ _), fun x => ?_⟩
  let r := variationalInequalityNaturalMap K F x
  by_cases hr : ‖r‖ ≤ ε
  · exact (h x hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hy := bestApprox_mem ⟨a, haK⟩ hcl hK (x - F x)
    have hpbound : ‖bestApprox K (x - F x)‖ + ‖a‖ ≤ 2 * R := by
      linarith only [hR' _ hy, hR' _ haK]
    have hdist : infDist x {y | IsVariationalInequalitySolution F 0 0 K y} ≤
        ‖r‖ + 2 * R := by
      refine (infDist_le_dist_of_mem (show a ∈ {y | IsVariationalInequalitySolution F 0 0 K y}
        from ha)).trans ?_
      rw [dist_eq_norm, show x - a = r + (bestApprox K (x - F x) - a) by
        dsimp only [r, variationalInequalityNaturalMap]; abel]
      exact (norm_add_le _ _).trans (add_le_add_right
        ((norm_sub_le _ _).trans hpbound) _)
    have he := mul_le_mul_of_nonneg_left (le_of_not_ge hr)
      (show 0 ≤ 2 * R / ε from by positivity)
    have hmul : 2 * R / ε * ε = 2 * R := by field_simp
    rw [hmul] at he
    exact hdist.trans ((show ‖r‖ + 2 * R ≤ (1 + 2 * R / ε) * ‖r‖ by
      linarith only [he]).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
