/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# Scalar derivative lower bounds and distance to the zero set
-/

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_le_of_local_drop_bound {f : E → ℝ} {y : E} {D : E →L[ℝ] ℝ}
    {σ : ℝ} (hσ : 0 ≤ σ) (hD : HasFDerivAt f D y)
    (h : ∀ᶠ z in 𝓝 y, f y - f z ≤ σ * ‖z - y‖) : ‖D‖ ≤ σ := by
  have hlower (d : E) : -(σ * ‖d‖) ≤ D d := by
    apply ge_of_tendsto (hasRightLineDerivAt_iff_tendsto.mp (hD.hasRightLineDerivAt d))
    have hId : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0) := tendsto_id
    have hRay : Tendsto (fun t : ℝ ↦ y + t • d) (𝓝 0) (𝓝 y) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := y)).add (hId.smul (tendsto_const_nhds (x := d)))
    filter_upwards [(hRay.mono_left nhdsWithin_le_nhds).eventually h,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht'
    have ht₀ : 0 < t := ht'
    change f y - f (y + t • d) ≤ σ * ‖y + t • d - y‖ at ht
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le] at ht
    change -(σ * ‖d‖) ≤ t⁻¹ * (f (y + t • d) - f y)
    rw [← div_eq_inv_mul, le_div_iff₀ ht₀]
    linarith only [ht, show -(σ * ‖d‖) * t = -(σ * (t * ‖d‖)) by ring]
  apply ContinuousLinearMap.opNorm_le_bound _ hσ
  intro d
  have hlo := hlower d
  have hhi := hlower (-d)
  rw [map_neg, norm_neg] at hhi
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hlo, (neg_le_neg_iff.mp hhi)⟩

/-- A nonnegative continuous function admits a global error bound if its
derivative norm is bounded below at positive points in a set and an
error bound already holds outside that set. -/
theorem exists_infDist_le_mul_of_norm_fderiv_lower_bound [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    (_hne : {x | f x = 0}.Nonempty) {W : Set E} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hD : ∀ x ∈ W, f x ≠ 0 → DifferentiableAt ℝ f x ∧ δ ≤ ‖fderiv ℝ f x‖)
    (hout : ∀ x ∉ W, infDist x {y | f y = 0} ≤ C * f x) :
    ∃ C' > (0 : ℝ), ∀ x, infDist x {y | f y = 0} ≤ C' * f x := by
  let S := {x | f x = 0}
  let σ := δ / 2
  have hσ : 0 < σ := half_pos hδ
  refine ⟨1 / σ + C, by positivity, fun x ↦ ?_⟩
  by_contra! hn
  have hfx : 0 < f x := lt_of_le_of_ne (hpos x) fun he ↦ by
    rw [← he, mul_zero, infDist_zero_of_mem (show x ∈ S from he.symm)] at hn
    exact (lt_irrefl _ hn)
  let r := f x / σ
  have hr : 0 < r := div_pos hfx hσ
  have hfn {z : E} (hz : z ∈ closedBall x r) : 0 < f z := by
    apply lt_of_le_of_ne (hpos z)
    intro he
    have hdist := infDist_le_dist_of_mem (x := x) (show z ∈ S from he.symm)
    have hz' : dist x z ≤ r := dist_comm z x ▸ hz
    have hle : r ≤ (1 / σ + C) * f x := by
      dsimp [r]
      rw [add_mul, one_div_mul_eq_div]
      exact le_add_of_nonneg_right (mul_nonneg hC.le hfx.le)
    exact hn.not_ge (hdist.trans (hz'.trans hle))
  let g := fun z ↦ f z + σ * dist z x
  have hg : Continuous g := hf.add (continuous_const.mul (continuous_id.dist continuous_const))
  have hxb : x ∈ closedBall x r := mem_closedBall_self hr.le
  obtain ⟨y, hy, hmin⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x, hxb⟩ hg.continuousOn
  have hminx : f y + σ * dist y x ≤ f x := by simpa [g] using hmin hxb
  have hy' : y ∈ ball x r := by
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp hy)
    intro he
    have hh : σ * r = f x := by dsimp [r]; rw [mul_div_cancel₀ _ hσ.ne']
    rw [he, hh] at hminx
    linarith [(hfn hy)]
  have hyW : y ∈ W := by
    by_contra h
    have hyf : f y ≤ f x := le_trans (le_add_of_nonneg_right
      (mul_nonneg hσ.le dist_nonneg)) hminx
    have hdis : infDist x S ≤ C * f y + r := by
      apply (infDist_le_infDist_add_dist (y := y)).trans
      rw [dist_comm x y]
      exact add_le_add (hout y h) (mem_closedBall.mp hy)
    apply hn.not_ge (hdis.trans ?_)
    rw [add_mul, add_comm, one_div_mul_eq_div]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hyf hC.le) _
  obtain ⟨hdy, hlo⟩ := hD y hyW (hfn hy).ne'
  have hsmall : ‖fderiv ℝ f y‖ ≤ σ := by
    apply norm_le_of_local_drop_bound hσ.le hdy.hasFDerivAt
    filter_upwards [isOpen_ball.mem_nhds hy'] with z hz
    have hminz := hmin (ball_subset_closedBall hz)
    change f y + σ * dist y x ≤ f z + σ * dist z x at hminz
    have hdist := mul_le_mul_of_nonneg_left (dist_triangle z y x) hσ.le
    rw [mul_add, dist_eq_norm z y] at hdist
    linarith only [hminz, hdist]
  exact (half_lt_self hδ).not_ge (hlo.trans hsmall)
