/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Numlib.Analysis.Sobolev.WeakDeriv.RemovableSingularity

/-!
# Radial power integrals outside balls
-/

open MeasureTheory Metric Set
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A power of the norm is integrable off any positive-radius ball
when its exponent is strictly below minus the dimension. -/
theorem integrableOn_norm_rpow_compl_ball_zero {s δ : ℝ}
    (hs : s < -(Module.finrank ℝ E : ℝ)) (hδ : 0 < δ) :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (ball 0 δ)ᶜ μ := by
  have hs' : s ≤ 0 := hs.le.trans (neg_nonpos.mpr (Nat.cast_nonneg _))
  let k := 1 + δ⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have h : Integrable (fun x : E => (1 + ‖x‖) ^ s) μ := by
    simpa only [neg_neg] using integrable_one_add_norm (μ := μ) (r := -s) (by linarith)
  refine ((h.const_mul (k ^ (-s))).integrableOn).mono'
    ((measurable_norm.pow measurable_const).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
  have hnorm : δ ≤ ‖x‖ := le_of_not_gt (by
    simpa only [mem_compl_iff, mem_ball, dist_zero_right] using hx)
  have hxdiv : 1 ≤ ‖x‖ / δ := (le_div_iff₀ hδ).mpr (by simpa using hnorm)
  have hkx : (1 + ‖x‖) / k ≤ ‖x‖ := by
    apply (div_le_iff₀ hk).mpr
    change 1 + ‖x‖ ≤ ‖x‖ * (1 + δ⁻¹)
    rw [mul_add, mul_one, ← div_eq_mul_inv]
    linarith only [hxdiv]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]
  calc
    _ ≤ ((1 + ‖x‖) / k) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) hkx hs'
    _ = k ^ (-s) * (1 + ‖x‖) ^ s := by
      rw [Real.div_rpow (by positivity) hk.le, Real.rpow_neg hk.le, div_eq_mul_inv, mul_comm]

/-- The integral of a power of the norm outside a ball scales with
the exponent plus the ambient dimension. -/
theorem setIntegral_norm_rpow_compl_ball_zero {s δ : ℝ} (hδ : 0 < δ) :
    ∫ x in (ball (0 : E) δ)ᶜ, ‖x‖ ^ s ∂μ =
      δ ^ Module.finrank ℝ E * (δ ^ s * ∫ x in (ball (0 : E) 1)ᶜ, ‖x‖ ^ s ∂μ) := by
  have hset : δ • ((ball (0 : E) 1)ᶜ : Set E) = (ball (0 : E) δ)ᶜ := by
    ext x
    simp only [mem_smul_set, mem_compl_iff, mem_ball, dist_zero_right, not_lt]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hδ.le
    · intro hx
      refine ⟨δ⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hδ,
          ← div_eq_inv_mul]
        exact (le_div_iff₀ hδ).mpr (by simpa using hx)
      · rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have hne : (δ : ℝ) ^ Module.finrank ℝ E ≠ 0 := by positivity
  have h := Measure.setIntegral_comp_smul_of_pos μ (fun y : E => ‖y‖ ^ s)
    (ball (0 : E) 1)ᶜ hδ
  rw [hset] at h
  have hlhs : ∫ x in (ball (0 : E) 1)ᶜ, ‖δ • x‖ ^ s ∂μ =
      δ ^ s * ∫ x in (ball (0 : E) 1)ᶜ, ‖x‖ ^ s ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball.compl fun x _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, Real.mul_rpow hδ.le (norm_nonneg x)]
  rw [hlhs, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
