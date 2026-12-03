/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Numlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform first-order remainders

A continuous derivative on a compact convex set gives a uniform Taylor remainder
controlled by a modulus of continuity of the derivative.
-/

open Set Metric Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a nonempty compact convex set, a continuous derivative supplies a nondecreasing
uniform remainder modulus that is continuous at zero and vanishes there. -/
theorem Convex.exists_modulus_norm_image_sub_sub_le {S : Set E} (hcv : Convex ℝ S)
    (hS : IsCompact S) (hne : S.Nonempty) {G : E → F} {J : E → E →L[ℝ] F}
    (hderiv : ∀ x ∈ S, HasFDerivAt G (J x) x) (hJ : ContinuousOn J S) :
    ∃ Δ : ℝ → ℝ, Monotone Δ ∧ (∀ t, 0 ≤ Δ t) ∧ Δ 0 = 0 ∧ ContinuousAt Δ 0 ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖G y - G x - J x (y - x)‖ ≤ ‖y - x‖ * Δ ‖y - x‖ := by
  let D (t : ℝ) := {v : ℝ | ∃ x ∈ S, ∃ y ∈ S, ‖y - x‖ ≤ max t 0 ∧ v = ‖J y - J x‖}
  rcases hne with ⟨a, ha⟩
  have hzero (t : ℝ) : 0 ∈ D t :=
    ⟨a, ha, a, ha, by simp, by simp⟩
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hJ
  have hB (t : ℝ) : BddAbove (D t) := by
    refine ⟨C + C, ?_⟩
    rintro v ⟨x, hx, y, hy, _, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hC y hy) (hC x hx))
  let Δ (t : ℝ) := sSup (D t)
  have hΔ (t : ℝ) : 0 ≤ Δ t := le_csSup (hB t) (hzero t)
  have hΔ0 : Δ 0 = 0 := le_antisymm (csSup_le ⟨0, hzero 0⟩ (by
    rintro v ⟨x, hx, y, hy, hxy, rfl⟩
    have hyx : y = x := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hxy))
    simp [hyx])) (hΔ 0)
  have hmono : Monotone Δ := by
    intro t u htu
    refine csSup_le_csSup (hB u) ⟨0, hzero t⟩ ?_
    rintro v ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, hx, y, hy, hxy.trans (max_le_max htu le_rfl), rfl⟩
  have hcont : ContinuousAt Δ 0 := by
    change Tendsto Δ (𝓝 0) (𝓝 (Δ 0))
    rw [hΔ0, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp
      (hS.uniformContinuousOn_of_continuous hJ) (ε / 2) (half_pos hε)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have hmax : max t 0 < δ := max_lt ((le_abs_self t).trans_lt
      (by simpa [Real.dist_0_eq_abs] using ht)) hδ
    have hub : Δ t ≤ ε / 2 := by
      refine csSup_le ⟨0, hzero t⟩ ?_
      rintro v ⟨x, hx, y, hy, hd, rfl⟩
      have hdist : dist y x < δ := by
        rw [dist_eq_norm]
        exact hd.trans_lt hmax
      exact (by simpa only [dist_eq_norm] using hUC y hy x hx hdist :
        ‖J y - J x‖ < ε / 2).le
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (hΔ t)] using hub.trans_lt (half_lt_self hε)
  refine ⟨Δ, hmono, hΔ, hΔ0, hcont, fun x hx y hy ↦ ?_⟩
  have hseg : segment ℝ x y ⊆ S := hcv.segment_subset hx hy
  have hj (z : E) (hz : z ∈ segment ℝ x y) : ‖J z - J x‖ ≤ Δ ‖y - x‖ :=
    le_csSup (hB _)
      ⟨x, hx, z, hseg hz, (norm_sub_le_of_mem_segment hz).trans (le_max_left _ _), rfl⟩
  have hb := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun t ↦ G t - J x t) (f' := fun t ↦ J t - J x)
    (fun t ht ↦ ((hderiv t (hseg ht)).sub (J x).hasFDerivAt).hasFDerivWithinAt)
    hj (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [show G y - J x y - (G x - J x x) = G y - G x - J x (y - x) by rw [map_sub]; abel,
    mul_comm] at hb
  exact hb
