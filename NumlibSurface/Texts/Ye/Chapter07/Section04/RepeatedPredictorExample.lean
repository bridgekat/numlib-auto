/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section04.RepeatedPredictor

/-!
# Ye, Section 7.4.1: Finite termination in Variant 1

A scalar strictly complementary LCP reaches zero gap in one predictor step, from any positive
gap. The average order of Theorem 7.14 of [ye1997interior], which is defined for positive
residuals, therefore has to treat finite termination separately.

## Main results

* `Ye.theorem_7_14_finite_termination_example`: for $M=0$ and $q=1$, which satisfy
  Assumption 7.1, one predictor step from a pair in $\mathcal N_2(1/4)$ with gap $u>0$ reaches
  an exact solution.
-/

open Matrix Set
open scoped Matrix

namespace Ye

private theorem repeatedUnitMonotone (w : Unit → ℝ) :
    0 ≤ w ⬝ᵥ (0 : Matrix Unit Unit ℝ) *ᵥ w := by simp

/-- A strictly complementary scalar problem can terminate in one
predictor, even with arbitrarily small positive initial gap. -/
theorem theorem_7_14_finite_termination_example {u : ℝ} (hu : 0 < u) :
    let M : Matrix Unit Unit ℝ := 0
    let q : Unit → ℝ := fun _ => 1
    assumption_7_1 M q ∧
    ∃ (a : LCPPathFollowingState M q) (ha : a ∈ lcpCentralNeighborhoodTwo (1 / 4)),
      a.gap = u ∧
      (lcpScheduledPredictorStep repeatedUnitMonotone (τ := 1 / 4)
        (by norm_num) (by norm_num) (.interior a ha)).gap = 0 := by
  let M : Matrix Unit Unit ℝ := 0
  let q : Unit → ℝ := fun _ => 1
  have hstar : assumption_7_1 M q := by
    refine ⟨0, q, ⟨?_, fun i => ?_⟩⟩
    · exact ⟨⟨by simp [M], fun _ => le_rfl, fun _ => zero_le_one⟩, fun _ => zero_mul _⟩
    · norm_num [q]
  let a : LCPPathFollowingState M q :=
    ⟨fun _ => u, q, by simp [M], fun _ => hu, fun _ => zero_lt_one⟩
  have ha : a ∈ lcpCentralNeighborhoodTwo (1 / 4) := by
    have he : pathFollowingResidual a.x a.s = 0 := by
      funext i
      cases i
      simp [pathFollowingResidual, pathFollowingMean, a, q, dotProduct]
    change ‖WithLp.toLp 2 (pathFollowingResidual a.x a.s)‖ ≤ (1 / 4 : ℝ) * a.mean
    simp only [he, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (by norm_num) a.mean_pos.le
  refine ⟨hstar, a, ha, by simp [LCPPathFollowingState.gap, a, q, dotProduct], ?_⟩
  let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} Unit :=
    lcpNewtonDirection M repeatedUnitMonotone a.primal_pos a.slack_pos 0
  have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
    lcpNewtonDirection_spec M repeatedUnitMonotone a.primal_pos a.slack_pos 0
  have hz : d.slack = 0 := by simpa only [M, zero_mulVec] using hd.affine.symm
  have hθ : 1 ∈ lcpPredictorDomain a d ((1 / 4 : ℝ) + 1 / 4) := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun t ht => ?_⟩
    have hre : pathFollowingResidual (lcpNewtonRay a.x a.s d t).1
        (lcpNewtonRay a.x a.s d t).2 = 0 := by
      funext i
      cases i
      simp [pathFollowingResidual, pathFollowingMean, dotProduct]
    have hme : 0 ≤ pathFollowingMean (lcpNewtonRay a.x a.s d t).1
        (lcpNewtonRay a.x a.s d t).2 := by
      rw [(hd.mean_residual t).1]
      simp only [hz, pathFollowingMean, dotProduct_zero, zero_div, mul_zero, add_zero]
      exact mul_nonneg (sub_nonneg.mpr ht.2) a.mean_pos.le
    simp only [hre, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (by norm_num) hme
  let b := lcpScheduledPredictorStep repeatedUnitMonotone (ρ := 1 / 4) (τ := 1 / 4)
    (by norm_num) (by norm_num) (.interior a ha)
  have hb := lcpScheduledPredictorStep_spec repeatedUnitMonotone (ρ := 1 / 4) (τ := 1 / 4)
    (by norm_num) (by norm_num) (.interior a ha)
  obtain ⟨θ, hbθ, hg⟩ := hb.gap_eq_ray
  have he : θ = 1 := le_antisymm hbθ.1.1.2 (hbθ.2 hθ)
  have hbzero : b.gap = 0 := by
    change b.gap = (1 - θ) * a.gap + θ ^ 2 * (d.primal ⬝ᵥ d.slack) at hg
    simpa only [he, sub_self, zero_mul, hz, dotProduct_zero, mul_zero, add_zero] using hg
  exact hbzero

end Ye
