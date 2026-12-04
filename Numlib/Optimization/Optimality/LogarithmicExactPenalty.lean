/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.LocalExtr

/-!
# Local exact penalization from a Hölder bound
-/

open Filter Metric Set
open scoped NNReal Topology

private theorem eventually_mul_rpow_le_negative_log_inv (C : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → C * t ^ γ ≤ -(Real.log t)⁻¹ := by
  have hl : Tendsto (fun t : ℝ => C * (-Real.log t * t ^ γ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_mul, neg_zero, mul_zero] using
      (tendsto_log_mul_rpow_nhdsGT_zero hγ).neg.const_mul C
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * (-Real.log t * t ^ γ) < 1 :=
    hl.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_nhdsWithin_iff.mp hs, gt_mem_nhds (by norm_num : (0 : ℝ) < 1)]
    with t ht ht₁ ht₀
  rcases ht₀.eq_or_lt with h | h
  · subst t
    simp [Real.zero_rpow hγ.ne']
  · have hp : 0 < -Real.log t := neg_pos.mpr (Real.log_neg h ht₁)
    have he := (le_div_iff₀ hp).mpr
      (show C * t ^ γ * -Real.log t ≤ 1 by
        convert (ht h).le using 1
        ring)
    simpa only [one_div, inv_neg] using he

variable {E : Type*} [MetricSpace E] [ProperSpace E]

/-- A local Hölder error bound gives an exact logarithmic penalty with coefficient
one. The objective is Lipschitz near the reference point, and the residual is
nonnegative on the test set, continuous at the reference point, and zero on the
feasible set. -/
theorem isLocalMinOn_iff_logarithmicExactPenalty
    {S X : Set E} {θ r : E → ℝ} {a : E} (ha : a ∈ S)
    (hS : IsClosed S) (hSX : S ⊆ X) {L : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hθ : LipschitzOnWith L θ (X ∩ ball a δ))
    (hr : ContinuousAt r a) (hr₀ : ∀ x ∈ X, 0 ≤ r x) (hzero : ∀ x ∈ S, r x = 0)
    {c γ : ℝ} (hγ : 0 < γ)
    (hb : ∀ᶠ x in 𝓝[X] a, infDist x S ≤ c * r x ^ γ) :
    IsLocalMinOn θ S a ↔ IsLocalMinOn (fun x => θ x - (Real.log (r x))⁻¹) X a := by
  have hr' : Tendsto r (𝓝 a) (𝓝 0) := (hzero a ha) ▸ hr.tendsto
  have hs := hr'.eventually (eventually_mul_rpow_le_negative_log_inv ((L : ℝ) * c) hγ)
  have hdom : ∀ᶠ x in 𝓝[X] a, (L : ℝ) * infDist x S ≤ -(Real.log (r x))⁻¹ := by
    filter_upwards [hb, hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (a := a) (s := X)]
      with x hx hs hxX
    calc
      _ ≤ (L : ℝ) * (c * r x ^ γ) := mul_le_mul_of_nonneg_left hx L.coe_nonneg
      _ = ((L : ℝ) * c) * r x ^ γ := by ring
      _ ≤ _ := hs (hr₀ x hxX)
  constructor
  · intro hmin
    change ∀ᶠ x in 𝓝[S] a, θ a ≤ θ x at hmin
    obtain ⟨R, hR, hmin⟩ :=
      Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hmin)
    let ε := min R δ / 2
    have hε : 0 < ε := half_pos (lt_min hR hδ)
    have hBall : ∀ᶠ x in 𝓝 a, x ∈ ball a ε := ball_mem_nhds a hε
    have hnear := hBall.filter_mono (nhdsWithin_le_nhds (s := X))
    change ∀ᶠ x in 𝓝[X] a, θ a - (Real.log (r a))⁻¹ ≤ θ x - (Real.log (r x))⁻¹
    filter_upwards [hnear, hdom, self_mem_nhdsWithin (a := a) (s := X)] with x hx hd hxX
    obtain ⟨z, hz, hzx⟩ := hS.exists_infDist_eq_dist ⟨a, ha⟩ x
    have hxa := mem_ball.mp hx
    have hxa' : 2 * dist x a < min R δ := by dsimp [ε] at hxa; linarith
    have hzNear : dist z a < min R δ := by
      have ht := dist_triangle z x a
      rw [dist_comm z x, ← hzx] at ht
      exact (ht.trans (add_le_add (infDist_le_dist_of_mem ha) le_rfl)).trans_lt
        (by rw [← two_mul]; exact hxa')
    have hzxδ : dist x a < δ := by
      have h := hxa'.trans_le (min_le_right R δ)
      linarith only [h, dist_nonneg (x := x) (y := a)]
    have hLip := hθ.dist_le_mul z ⟨hSX hz, mem_ball.mpr (hzNear.trans_le (min_le_right _ _))⟩
      x ⟨hxX, mem_ball.mpr hzxδ⟩
    rw [Real.dist_eq, dist_comm z x, ← hzx] at hLip
    have hθz := hmin z (mem_ball.mpr (hzNear.trans_le (min_le_left _ _))) hz
    rw [hzero a ha, Real.log_zero, inv_zero, sub_zero]
    linarith only [hθz, hd, (le_abs_self _).trans hLip]
  · intro hmin
    change ∀ᶠ x in 𝓝[X] a, θ a - (Real.log (r a))⁻¹ ≤ θ x - (Real.log (r x))⁻¹ at hmin
    change ∀ᶠ x in 𝓝[S] a, θ a ≤ θ x
    filter_upwards [hmin.filter_mono (nhdsWithin_mono a hSX),
      self_mem_nhdsWithin (a := a) (s := S)] with x hx hxS
    simpa only [hzero a ha, hzero x hxS, Real.log_zero, inv_zero, sub_zero] using hx
