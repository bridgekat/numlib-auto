/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.Basic

/-!
# A reversed Taylor estimate from an anchored derivative bound
-/

open Asymptotics ContinuousLinearMap Filter Metric Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : E}

/-- A derivative whose difference from its value at the base is bounded
linearly in the displacement gives a uniform quadratic Taylor remainder
using the derivative at the trial point. -/
theorem Differentiable.exists_eventually_norm_reversed_taylor_le_sq
    (hf : Differentiable ℝ f)
    (hD : (fun y => fderiv ℝ f y - fderiv ℝ f a) =O[𝓝 a] (fun y => y - a)) :
    ∃ C > (0 : ℝ), ∀ᶠ y in 𝓝 a,
      ‖f y + fderiv ℝ f y (a - y) - f a‖ ≤ C * ‖y - a‖ ^ 2 := by
  obtain ⟨L, hL, he⟩ := hD.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he.bound
  refine ⟨2 * L, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds a hr] with y hy
  let D := fderiv ℝ f
  let V := closedBall a ‖y - a‖
  let q (z : E) := f z - D y z
  have ha : a ∈ V := mem_closedBall_self (norm_nonneg _)
  have hyV : y ∈ V := by simp [V, dist_eq_norm]
  have hV : V ⊆ ball a r :=
    closedBall_subset_ball (by simpa only [mem_ball, dist_eq_norm] using hy)
  have hd (z : E) : HasFDerivAt q (D z - D y) z :=
    (hf z).hasFDerivAt.sub (D y).hasFDerivAt
  have hq (z : E) (hz : z ∈ V) : ‖fderiv ℝ q z‖ ≤ 2 * L * ‖y - a‖ := by
    rw [(hd z).fderiv]
    have hz' : ‖z - a‖ ≤ ‖y - a‖ := by simpa only [V, mem_closedBall, dist_eq_norm] using hz
    calc
      ‖D z - D y‖ = ‖(D z - D a) - (D y - D a)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖D z - D a‖ + ‖D y - D a‖ := norm_sub_le _ _
      _ ≤ L * ‖y - a‖ + L * ‖y - a‖ := add_le_add
        ((hball (hV hz)).trans (mul_le_mul_of_nonneg_left hz' hL.le)) (hball hy)
      _ = _ := by ring
  have hm := (convex_closedBall a ‖y - a‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd z).differentiableAt) hq ha hyV
  have hEq : f y + D y (a - y) - f a = q y - q a := by
    simp only [q, map_sub]
    abel
  rw [hEq]
  exact hm.trans_eq (by ring)
