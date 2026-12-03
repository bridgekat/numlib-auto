/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform local first-order and derivative bounds
-/

open Set Filter Metric
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {a : E}

/-- Continuous differentiability at a point gives a uniform first-order
remainder on some closed ball around it. -/
theorem ContDiffAt.exists_pos_uniform_fderiv_remainder (hf : ContDiffAt ℝ 1 f a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hcon := hf.continuousAt_fderiv one_ne_zero
  have hend : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x :=
    (hf.eventually (by norm_num)).mono (fun _ hx => hx.differentiableAt_one)
  have hder : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ f x - fderiv ℝ f a‖ < ε / 2 := by
    have hh : ∀ᶠ x in 𝓝 a, fderiv ℝ f x ∈ ball (fderiv ℝ f a) (ε / 2) :=
      hcon.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hε)))
    exact hh.mono (fun _ hx => by simpa only [mem_ball, dist_eq_norm] using hx)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hend.and hder)
  refine ⟨r / 2, half_pos hr, fun x hx y hy => ?_⟩
  have hloc (y : E) (hy : y ∈ closedBall a (r / 2)) :
      DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y - fderiv ℝ f a‖ < ε / 2 :=
    hb ((closedBall_subset_ball (half_lt_self hr)) hy)
  let g (y : E) := f y - fderiv ℝ f x y
  have hg (u : E) (hu : u ∈ closedBall a (r / 2)) :
      HasFDerivAt g (fderiv ℝ f u - fderiv ℝ f x) u :=
    (hloc u hu).1.hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
  have hbound (u : E) (hu : u ∈ closedBall a (r / 2)) : ‖fderiv ℝ g u‖ ≤ ε := by
    rw [(hg u hu).fderiv]
    have hh := norm_sub_le (fderiv ℝ f u - fderiv ℝ f a) (fderiv ℝ f x - fderiv ℝ f a)
    rw [sub_sub_sub_cancel_right] at hh
    linarith only [hh, (hloc u hu).2, (hloc x hx).2]
  have hm := (convex_closedBall a (r / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hg u hu).differentiableAt) hbound hx hy
  convert hm using 1
  simp only [g, map_sub]
  abel_nf

/-- A continuous derivative that is invertible at the center admits a
common positive lower norm bound throughout a neighborhood. -/
theorem ContDiffAt.exists_pos_fderiv_lowerBound (hf : ContDiffAt ℝ 1 f a)
    (A : E ≃L[ℝ] F) (hA : fderiv ℝ f a = A.toContinuousLinearMap) :
    ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ d, c * ‖d‖ ≤ ‖fderiv ℝ f x d‖ := by
  let R := ‖A.symm.toContinuousLinearMap‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let c := 1 / (2 * R)
  have hc : 0 < c := div_pos one_pos (mul_pos two_pos hR)
  refine ⟨c, hc, ?_⟩
  have he : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c := by
    have hcon := hf.continuousAt_fderiv one_ne_zero
    have hh : ∀ᶠ x in 𝓝 a, fderiv ℝ f x ∈ ball (fderiv ℝ f a) c :=
      hcon.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self hc))
    exact hh.mono fun _ hx => by
      have hx' := (mem_ball.mp hx).le
      simpa only [dist_eq_norm] using hx'
  filter_upwards [he] with x hx d
  have hAd : ‖d‖ ≤ R * ‖A d‖ := by
    have hh := A.symm.toContinuousLinearMap.le_opNorm (A d)
    change ‖A.symm (A d)‖ ≤ _ at hh
    rw [A.symm_apply_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hcd : 2 * c * ‖d‖ ≤ ‖A d‖ := by
    have hh : ‖d‖ / R ≤ ‖A d‖ := (div_le_iff₀ hR).mpr (by rwa [mul_comm])
    have hc' : 2 * c * ‖d‖ = ‖d‖ / R := by dsimp [c]; field_simp
    rw [hc']
    exact hh
  have htri := norm_sub_le (fderiv ℝ f x d) ((fderiv ℝ f x - fderiv ℝ f a) d)
  have hnorm : ‖(fderiv ℝ f x - fderiv ℝ f a) d‖ ≤ c * ‖d‖ :=
    ((fderiv ℝ f x - fderiv ℝ f a).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg d))
  rw [sub_apply, sub_sub_cancel, hA] at htri
  rw [sub_apply, hA] at hnorm
  change ‖A d‖ ≤ ‖fderiv ℝ f x d‖ + ‖fderiv ℝ f x d - A d‖ at htri
  change ‖fderiv ℝ f x d - A d‖ ≤ c * ‖d‖ at hnorm
  linarith only [htri, hnorm, hcd]
