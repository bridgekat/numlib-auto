/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.RootStability
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# Stable zeros with an outward radial bound
-/

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {H : E → E} {a : E}

/-- A positive quadratic lower bound on the radial pairing yields a stable
zero. Small perturbations still point outward on a sufficiently small
sphere, so their variational inequalities over the ball have interior
solutions that are zeros of the perturbed equations. -/
theorem IsEquationStableZero.of_eventually_inner_lower_bound
    (hD : D ∈ 𝓝 a) (hH : ContinuousOn H D) (ha : H a = 0)
    {c : ℝ} (hc : 0 < c)
    (hRad : ∀ᶠ x in 𝓝 a, c * ‖x - a‖ ^ 2 ≤ inner ℝ (H x) (x - a)) :
    IsEquationStableZero D H a := by
  have hb : ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c⁻¹ * ‖H x‖ := by
    filter_upwards [hRad] with x hx
    rcases eq_or_ne x a with rfl | hne
    · simp [ha]
    · have hpos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have he := hx.trans (real_inner_le_norm (H x) (x - a))
      rw [pow_two, ← mul_assoc] at he
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm ‖x - a‖ c]
      exact (mul_le_mul_iff_of_pos_right hpos).mp he
  refine ⟨IsEquationSemistableZero.of_eventually_error_bound hD hH ha
    ⟨c⁻¹, inv_pos.mpr hc, hb⟩, ?_⟩
  intro U hU
  have hUnear : ∀ᶠ x in 𝓝 a, x ∈ U := hU.isOpen.mem_nhds hU.mem
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hRad.and hUnear)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let C := closedBall a r
  have hCR : C ⊆ ball a R := closedBall_subset_ball (half_lt_self hR)
  have hCU : C ⊆ U := fun x hx => (hball x (hCR hx)).2
  have hCD := hCU.trans (subset_closure.trans hU.closure_subset)
  refine ⟨c * r / 2, by positivity, fun G hG => ?_⟩
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨x, hx⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution
    (K := C) ⟨a, mem_closedBall_self hr.le⟩ (isCompact_closedBall _ _) (convex_closedBall _ _)
    (hG.1.mono hCD)).1
  obtain ⟨hxC, hxVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  have hxint : x ∈ ball a r := by
    rw [mem_ball, dist_eq_norm]
    by_contra! hn
    have hn' : ‖x - a‖ ≤ r := by simpa only [C, mem_closedBall, dist_eq_norm] using hxC
    have hxn := le_antisymm hn' hn
    have he := hxVI a (mem_closedBall_self hr.le)
    rw [← neg_sub x a, inner_neg_right, neg_nonneg] at he
    have hR := (hball x (hCR hxC)).1
    rw [hxn] at hR
    have ht := real_inner_le_norm (H x - G x) (x - a)
    rw [inner_sub_left, hxn] at ht
    have hp := hG.2 x (subset_closure (hCU hxC))
    rw [norm_sub_rev] at hp
    have hlt := mul_lt_mul_of_pos_right hp hr
    nlinarith only [he, hR, ht, hlt, mul_pos hc (sq_pos_of_pos hr)]
  have hx' : IsVariationalInequalitySolution G 0 0 (univ ∩ C) x := by
    simpa only [univ_inter] using (show IsVariationalInequalitySolution G 0 0 C x from hx)
  exact ⟨x, hCU hxC,
    isVariationalInequalitySolution_zero_zero_univ_iff.mp
      (hx'.of_inter_of_mem_interior convex_univ (ball_subset_interior_closedBall hxint))⟩
