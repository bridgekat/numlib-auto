/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-!
# Nonunique roots of a small perturbation of the identity
-/

open Filter Metric Set Topology

namespace FacchineiPang.Chapter05

/-- **Example 5.2.5** of [facchinei2003finite]. The identity has arbitrarily
small continuous perturbations with two nearby zeros. The bounded tent
perturbation gives a uniform bound over the whole line. -/
theorem example_5_2_5 {N : Set ℝ} (hN : N ∈ 𝓝 (0 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ t, |G t - t| < ε) ∧
      G 0 = 0 ∧ ∃ t ∈ N, t ≠ 0 ∧ G t = 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hN
  let r := min (ε / 2) (ρ / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hρ)
  have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hrρ : r < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  let G (t : ℝ) := t - max 0 (r - |t - r|)
  have hG : Continuous G := continuous_id.sub
    (continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs))
  refine ⟨G, hG, fun t ↦ ?_, ?_, r, hball (mem_ball_zero_iff.mpr ?_), hr.ne', ?_⟩
  · have he : G t - t = -(max 0 (r - |t - r|)) := by dsimp [G]; ring
    rw [he, abs_neg, abs_of_nonneg (le_max_left _ _)]
    exact (max_le hr.le (sub_le_self _ (abs_nonneg _))).trans_lt hrε
  · simp [G, abs_of_pos hr]
  · rwa [Real.norm_eq_abs, abs_of_pos hr]
  · simp [G, max_eq_right hr.le]

end FacchineiPang.Chapter05
