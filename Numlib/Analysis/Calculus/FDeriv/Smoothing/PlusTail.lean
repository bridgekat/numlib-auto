/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Smoothing.PlusDeriv

/-!
# Tail estimates and limits for positive-part smoothing

The first absolute moment controls the mass of either tail without
pointwise assumptions on the decay of the density.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Smoothing

variable {ρ : ℝ → ℝ}

/-- On a measurable region where `a ≤ ε * |t|`, the mass times `a`
is bounded by `ε` times the full absolute first moment. -/
theorem mul_setIntegral_le_absoluteMean (hρ : IsPlusSmoothingDensity ρ)
    {s : Set ℝ} (hs : MeasurableSet s) {a ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ t ∈ s, a ≤ ε * |t|) :
    a * (∫ t in s, ρ t) ≤ ε * absoluteMean ρ := by
  have hsub : (∫ t in s, |t| * ρ t) ≤ absoluteMean ρ := by
    exact setIntegral_le_integral hρ.firstMoment
      (Eventually.of_forall fun t => mul_nonneg (abs_nonneg t) (hρ.nonneg t))
  calc
    _ = ∫ t in s, a * ρ t := (integral_const_mul _ _).symm
    _ ≤ ∫ t in s, ε * (|t| * ρ t) :=
      setIntegral_mono_on (hρ.integrable.const_mul a).integrableOn
        (hρ.firstMoment.const_mul ε).integrableOn hs (fun t ht => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (ha t ht) (hρ.nonneg t))
    _ = ε * (∫ t in s, |t| * ρ t) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsub hε

/-- The truncated signed first moment has absolute value at most the full
absolute first moment. -/
theorem abs_setIntegral_mul_id_le_absoluteMean (hρ : IsPlusSmoothingDensity ρ) (s : Set ℝ) :
    |∫ t in s, t * ρ t| ≤ absoluteMean ρ := by
  have hnorm := norm_integral_le_integral_norm (μ := volume.restrict s) (fun t => t * ρ t)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg _)] at hnorm
  refine hnorm.trans ?_
  exact setIntegral_le_integral hρ.firstMoment
    (Eventually.of_forall fun t => mul_nonneg (abs_nonneg t) (hρ.nonneg t))

/-- For evaluation points close to a nonzero target, the wrong-sign tail
mass multiplied by the target is controlled by the first moment. -/
theorem abs_densityCDF_linearization_le (hρ : IsPlusSmoothingDensity ρ)
    {x a ε : ℝ} (hε : 0 < ε) (hx : a = 0 ∨ |x - a| ≤ |a| / 2) :
    |a * densityCDF ρ (x / ε) - max a 0| ≤ 2 * ε * absoluteMean ρ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul, max_self, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (absoluteMean_nonneg hρ)
  have hclose := abs_le.mp (hx.resolve_left ha)
  by_cases ha0 : 0 < a
  · rw [abs_of_pos ha0] at hclose
    have htail : 0 ≤ ∫ t in Ioi (x / ε), ρ t := integral_nonneg hρ.nonneg
    have he : a * densityCDF ρ (x / ε) - a = -(a * ∫ t in Ioi (x / ε), ρ t) := by
      linear_combination a * densityCDF_add_tail hρ (x / ε)
    rw [max_eq_left ha0.le, he, abs_neg, abs_of_nonneg (mul_nonneg ha0.le htail)]
    refine mul_setIntegral_le_absoluteMean hρ measurableSet_Ioi (by positivity) fun t ht => ?_
    have ht' : x < ε * t := by
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp ht
    nlinarith only [hclose.1, ht', mul_le_mul_of_nonneg_left (le_abs_self t) hε.le]
  · have ha1 : a < 0 := lt_of_le_of_ne (le_of_not_gt ha0) ha
    rw [abs_of_neg ha1] at hclose
    rw [max_eq_right ha1.le, sub_zero, abs_mul, abs_of_neg ha1,
      abs_of_nonneg (densityCDF_mem_Icc hρ (x / ε)).1, densityCDF]
    refine mul_setIntegral_le_absoluteMean hρ measurableSet_Iic (by positivity) fun t ht => ?_
    have ht' : ε * t ≤ x := by simpa only [mul_comm] using (le_div_iff₀ hε).mp ht
    nlinarith only [hclose.2, ht', mul_le_mul_of_nonneg_left (neg_le_abs t) hε.le]

/-- A uniform local affine-model error bound for positive-part smoothing.
The scale is bounded by three times the absolute first moment. -/
theorem abs_linearized_plus_error_le (hρ : IsPlusSmoothingDensity ρ)
    {x a ε : ℝ} (hε : 0 < ε) (hx : a = 0 ∨ |x - a| ≤ |a| / 2) :
    |plus ρ ε x + deriv (plus ρ ε) x * (a - x) - max a 0| ≤
      3 * ε * absoluteMean ρ := by
  have he : plus ρ ε x = x * densityCDF ρ (x / ε) - ε * ∫ t in Iic (x / ε), t * ρ t := by
    rw [plus_eq_setIntegral hε, densityCDF]
    simp only [sub_mul, mul_assoc]
    rw [integral_sub ((hρ.integrable.const_mul x).integrableOn)
      ((hρ.integrable_mul_id.const_mul ε).integrableOn), integral_const_mul, integral_const_mul]
  rw [he, (hasDerivAt_plus hρ hε x).deriv]
  rw [show x * densityCDF ρ (x / ε) - ε * (∫ t in Iic (x / ε), t * ρ t) +
    densityCDF ρ (x / ε) * (a - x) - max a 0 =
      (a * densityCDF ρ (x / ε) - max a 0) - ε * (∫ t in Iic (x / ε), t * ρ t) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hε]
  have h1 := abs_densityCDF_linearization_le hρ hε hx
  have h2 := mul_le_mul_of_nonneg_left
    (abs_setIntegral_mul_id_le_absoluteMean hρ (Iic (x / ε))) hε.le
  linarith only [h1, h2]

/-- Away from the corner, the derivatives of the smoothing converge to
the derivative of the scalar positive part as the scale tends to zero. -/
theorem tendsto_deriv_plus_of_ne_zero (hρ : IsPlusSmoothingDensity ρ)
    {ι : Type*} {l : Filter ι} {ε u : ι → ℝ} {a : ℝ} (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε l (𝓝 0)) (hu : Tendsto u l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun n => deriv (plus ρ (ε n)) (u n)) l
      (𝓝 (if 0 < a then 1 else 0)) := by
  let k : ℝ := if 0 < a then 1 else 0
  have hk : a * k = max a 0 := by
    by_cases h : 0 < a
    · simp [k, h, max_eq_left h.le]
    · simp [k, h, max_eq_right (le_of_not_gt h)]
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have hn : Tendsto (fun n => |u n - a|) l (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hu.sub_const a).abs
  have hlocal : ∀ᶠ n in l, |u n - a| ≤ |a| / 2 :=
    (hn.eventually (gt_mem_nhds (by positivity : 0 < |a| / 2))).mono fun _ hn => hn.le
  have hlim : Tendsto (fun n => 2 * ε n * absoluteMean ρ / |a|) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using
      (((hε0.const_mul 2).mul_const (absoluteMean ρ)).div_const |a|)
  change Tendsto _ l (𝓝 k)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [hlocal] with n hn
  rw [Real.dist_eq, (hasDerivAt_plus hρ (hε n) _).deriv, le_div_iff₀ ha0]
  rw [mul_comm _ |a|, ← abs_mul, mul_sub, hk]
  exact abs_densityCDF_linearization_le hρ (hε n) (Or.inr hn)

/-- At a positive limiting argument the smoothing derivatives tend to one. -/
theorem tendsto_deriv_plus_of_pos (hρ : IsPlusSmoothingDensity ρ)
    {ι : Type*} {l : Filter ι} {ε u : ι → ℝ} {a : ℝ} (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε l (𝓝 0)) (hu : Tendsto u l (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n => deriv (plus ρ (ε n)) (u n)) l (𝓝 1) := by
  simpa only [ite_eq_left ha] using tendsto_deriv_plus_of_ne_zero hρ hε hε0 hu ha.ne'

/-- At a negative limiting argument the smoothing derivatives tend to zero. -/
theorem tendsto_deriv_plus_of_neg (hρ : IsPlusSmoothingDensity ρ)
    {ι : Type*} {l : Filter ι} {ε u : ι → ℝ} {a : ℝ} (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε l (𝓝 0)) (hu : Tendsto u l (𝓝 a)) (ha : a < 0) :
    Tendsto (fun n => deriv (plus ρ (ε n)) (u n)) l (𝓝 0) := by
  simpa only [ite_eq_right ha.asymm] using tendsto_deriv_plus_of_ne_zero hρ hε hε0 hu ha.ne

end Smoothing
