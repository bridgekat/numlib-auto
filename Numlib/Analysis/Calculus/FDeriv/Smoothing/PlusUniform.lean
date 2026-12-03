/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Numlib.Analysis.Calculus.FDeriv.Smoothing.PlusDeriv

/-!
# Positive-part smoothing by a uniform interval density
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Smoothing

/-- The uniform probability density on an interval of length one. -/
noncomputable def unitIntervalDensity (a : ℝ) : ℝ → ℝ :=
  (Icc a (a + 1)).indicator (fun _ => 1)

/-- The uniform interval density is admissible for positive-part smoothing. -/
theorem isPlusSmoothingDensity_unitIntervalDensity (a : ℝ) :
    IsPlusSmoothingDensity (unitIntervalDensity a) := by
  refine ⟨fun t => indicator_nonneg (fun _ _ => zero_le_one) _, ?_, ?_, ?_⟩
  · exact (continuous_const.integrableOn_Icc (a := a) (b := a + 1)).integrable_indicator
      measurableSet_Icc
  · rw [unitIntervalDensity, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith : a ≤ a + 1), smul_eq_mul, mul_one]
    ring
  · have he : (fun t => |t| * unitIntervalDensity a t) =
        (Icc a (a + 1)).indicator (fun t => |t|) := by
      funext t
      by_cases ht : t ∈ Icc a (a + 1) <;> simp [unitIntervalDensity, ht]
    rw [he]
    exact (continuous_abs.integrableOn_Icc (a := a) (b := a + 1)).integrable_indicator
      measurableSet_Icc

private theorem Iic_inter_uniform (a b : ℝ) :
    Iic b ∩ Icc a (a + 1) = Icc a (min (a + 1) b) := by
  ext t
  simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
  tauto

/-- The cumulative mass of the uniform interval density is a truncated
interval length. -/
theorem densityCDF_unitIntervalDensity (a x : ℝ) :
    densityCDF (unitIntervalDensity a) x = max (min (a + 1) x - a) 0 := by
  rw [densityCDF, unitIntervalDensity, setIntegral_indicator measurableSet_Icc,
    Iic_inter_uniform, setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one]

/-- Smoothing with the uniform interval density integrates an affine
function over the retained part of its support. -/
theorem plus_unitIntervalDensity (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    let b := max a (min (a + 1) (x / ε))
    plus (unitIntervalDensity a) ε x = x * (b - a) - ε * ((b ^ 2 - a ^ 2) / 2) := by
  dsimp only
  rw [plus_eq_setIntegral hε]
  have he : (fun t => (x - ε * t) * unitIntervalDensity a t) =
      (Icc a (a + 1)).indicator (fun t => x - ε * t) := by
    funext t
    by_cases ht : t ∈ Icc a (a + 1) <;> simp [unitIntervalDensity, ht]
  rw [he, setIntegral_indicator measurableSet_Icc, Iic_inter_uniform]
  let b := min (a + 1) (x / ε)
  change (∫ t in Icc a b, x - ε * t) =
    x * (max a b - a) - ε * ((max a b ^ 2 - a ^ 2) / 2)
  by_cases hb : a ≤ b
  · rw [max_eq_right hb, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
    have hlin : Continuous (fun t : ℝ => ε * t) := by fun_prop
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hlin.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul, mul_comm (b - a) x]
  · rw [max_eq_left (le_of_not_ge hb), Icc_eq_empty hb]
    simp

/-- The uniform density on the unit interval shows that the smoothing
need not be twice differentiable at the edge of the support. -/
theorem not_contDiff_two_plus_unitIntervalDensity_zero :
    ¬ ContDiff ℝ 2 (plus (unitIntervalDensity 0) 1) := by
  intro h
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h
  have hd := (h.2.2.differentiable_one 0).const_mul (2 : ℝ)
  have he := hd.sub (differentiableAt_id (𝕜 := ℝ) (x := 0))
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := Iio_mem_nhds zero_lt_one
  apply not_differentiableAt_abs_zero
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hlocal] with t ht
  change |t| = 2 * deriv (plus (unitIntervalDensity 0) 1) t - t
  rw [(hasDerivAt_plus (isPlusSmoothingDensity_unitIntervalDensity 0) zero_lt_one t).deriv,
    densityCDF_unitIntervalDensity, zero_add, div_one, sub_zero, min_eq_right ht.le]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_left ht]
    ring
  · rw [abs_of_nonpos ht, max_eq_right ht]
    ring

end Smoothing
