/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Plus

/-!
# Differentiability of the density-smoothed positive part

The first derivative is the cumulative density. A second continuous
derivative follows when the density is continuous.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Smoothing

variable {ρ : ℝ → ℝ}

/-- A difference of cumulative masses is the integral over the interval
between their endpoints. -/
theorem densityCDF_sub_densityCDF (hρ : Integrable ρ) (a b : ℝ) :
    densityCDF ρ b - densityCDF ρ a = ∫ t in a..b, ρ t :=
  intervalIntegral.integral_Iic_sub_Iic hρ.integrableOn hρ.integrableOn

/-- The cumulative mass and complementary tail mass add to one. -/
theorem densityCDF_add_tail (hρ : IsPlusSmoothingDensity ρ) (x : ℝ) :
    densityCDF ρ x + (∫ t in Ioi x, ρ t) = 1 :=
  (intervalIntegral.integral_Iic_add_Ioi hρ.integrable.integrableOn
    hρ.integrable.integrableOn).trans hρ.mass

/-- The cumulative mass of a probability density lies in the unit interval. -/
theorem densityCDF_mem_Icc (hρ : IsPlusSmoothingDensity ρ) (x : ℝ) :
    densityCDF ρ x ∈ Icc (0 : ℝ) 1 := by
  have htail : 0 ≤ ∫ t in Ioi x, ρ t := integral_nonneg hρ.nonneg
  exact ⟨integral_nonneg hρ.nonneg, by linarith only [densityCDF_add_tail hρ x, htail]⟩

private theorem densityCDF_eq_primitive (hρ : Integrable ρ) :
    densityCDF ρ = fun x => densityCDF ρ 0 + ∫ t in (0 : ℝ)..x, ρ t := by
  funext x
  rw [← densityCDF_sub_densityCDF hρ 0 x, add_sub_cancel]

/-- The cumulative mass of an integrable density is continuous. -/
theorem continuous_densityCDF (hρ : Integrable ρ) : Continuous (densityCDF ρ) := by
  rw [densityCDF_eq_primitive hρ]
  exact continuous_const.add (hρ.continuous_primitive 0)

/-- The cumulative mass differentiates to a continuous density. -/
theorem hasDerivAt_densityCDF (hρ : Integrable ρ) (hc : Continuous ρ) (x : ℝ) :
    HasDerivAt (densityCDF ρ) (ρ x) x := by
  rw [densityCDF_eq_primitive hρ]
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

/-- The derivative of the smoothed positive part equals the cumulative
mass evaluated at the scaled point. Integrability suffices for this result. -/
theorem hasDerivAt_plus (hρ : IsPlusSmoothingDensity ρ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (plus ρ ε) (densityCDF ρ (x / ε)) x := by
  let D : ℝ → ℝ := (Iio (x / ε)).indicator ρ
  have hmeas : AEStronglyMeasurable D volume :=
    hρ.integrable.aestronglyMeasurable.indicator measurableSet_Iio
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ x / ε := by
    rw [ae_iff]
    simp
  have hdiff : ∀ᵐ t : ℝ ∂volume,
      HasDerivAt (fun y => max (y - ε * t) 0 * ρ t) (D t) x := by
    filter_upwards [hne] with t ht
    by_cases htx : t < x / ε
    · have hlt : ε * t < x := by simpa only [mul_comm] using (lt_div_iff₀ hε).mp htx
      have hd := ((hasDerivAt_id x).sub_const (ε * t)).mul_const (ρ t)
      dsimp only [D]
      rw [indicator_of_mem (mem_Iio.mpr htx)]
      simp only [one_mul] at hd
      refine hd.congr_of_eventuallyEq ?_
      have he : ∀ᶠ y in 𝓝 x, y ∈ Ioi (ε * t) := Ioi_mem_nhds hlt
      filter_upwards [he] with y hy
      simp only [id_eq, max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hy).le)]
    · have hlt : x < ε * t := by
        simpa only [mul_comm] using (div_lt_iff₀ hε).mp (lt_of_le_of_ne (le_of_not_gt htx) ht.symm)
      dsimp only [D]
      rw [indicator_of_notMem (notMem_Iio.mpr (le_of_not_gt htx))]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      have he : ∀ᶠ y in 𝓝 x, y ∈ Iio (ε * t) := Iio_mem_nhds hlt
      filter_upwards [he] with y hy
      simp only [max_eq_right (sub_nonpos.mpr (mem_Iio.mp hy).le), zero_mul]
  have hlip : ∀ᵐ t : ℝ ∂volume,
      LipschitzOnWith (Real.nnabs (ρ t)) (fun y => max (y - ε * t) 0 * ρ t) univ := by
    refine Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_
    simp only [Real.dist_eq, Real.coe_nnabs, ← sub_mul, abs_mul]
    have h := abs_max_sub_max_le_abs (y - ε * t) (z - ε * t) (0 : ℝ)
    rw [sub_sub_sub_cancel_right] at h
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg (ρ t))).trans_eq (mul_comm _ _)
  have H := (hasDerivAt_integral_of_dominated_loc_of_lip (F' := D) (s := univ)
    (bound := ρ) univ_mem
    (Eventually.of_forall fun y => (hρ.integrable_plus ε y).aestronglyMeasurable)
    (hρ.integrable_plus ε x) hmeas hlip hρ.integrable hdiff).2
  unfold D at H
  rw [integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio] at H
  exact H

/-- A positive-part smoothing is continuously differentiable for an
integrable density with finite absolute first moment. -/
theorem contDiff_one_plus (hρ : IsPlusSmoothingDensity ρ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (plus ρ ε) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_plus hρ hε x).differentiableAt, ?_⟩
  rw [show deriv (plus ρ ε) = fun x => densityCDF ρ (x / ε) from
    funext fun x => (hasDerivAt_plus hρ hε x).deriv]
  exact (continuous_densityCDF hρ.integrable).comp (continuous_id.div_const ε)

/-- For a continuous density, the second derivative of the smoothing is
the density evaluated at the scaled point and divided by the scale. -/
theorem hasDerivAt_deriv_plus (hρ : IsPlusSmoothingDensity ρ) (hc : Continuous ρ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (deriv (plus ρ ε)) (ε⁻¹ * ρ (x / ε)) x := by
  rw [show deriv (plus ρ ε) = fun x => densityCDF ρ (x / ε) from
    funext fun x => (hasDerivAt_plus hρ hε x).deriv]
  change HasDerivAt (densityCDF ρ ∘ fun x => x / ε) (ε⁻¹ * ρ (x / ε)) x
  rw [mul_comm, ← one_div]
  exact (hasDerivAt_densityCDF hρ.integrable hc (x / ε)).comp x
    ((hasDerivAt_id x).div_const ε)

/-- A continuous density gives a twice continuously differentiable smoothing. -/
theorem contDiff_two_plus (hρ : IsPlusSmoothingDensity ρ) (hc : Continuous ρ)
    {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (plus ρ ε) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_plus hρ hε x).differentiableAt,
    fun h => by norm_num at h, ?_⟩
  refine contDiff_one_iff_deriv.mpr
    ⟨fun x => (hasDerivAt_deriv_plus hρ hc hε x).differentiableAt, ?_⟩
  rw [show deriv (deriv (plus ρ ε)) = fun x => ε⁻¹ * ρ (x / ε) from
    funext fun x => (hasDerivAt_deriv_plus hρ hc hε x).deriv]
  exact continuous_const.mul (hc.comp (continuous_id.div_const ε))

/-- Since the derivative belongs to the unit interval, the smoothing is
nonexpansive. -/
theorem lipschitzWith_plus (hρ : IsPlusSmoothingDensity ρ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (plus ρ ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le (contDiff_one_plus hρ hε).differentiable_one
  intro x
  rw [(hasDerivAt_plus hρ hε x).deriv]
  have hx := densityCDF_mem_Icc hρ (x / ε)
  exact_mod_cast (show ‖densityCDF ρ (x / ε)‖ ≤ 1 by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)

/-- A density positive everywhere has strictly increasing cumulative mass. -/
theorem strictMono_densityCDF (hρ : IsPlusSmoothingDensity ρ) (hpos : ∀ t, 0 < ρ t) :
    StrictMono (densityCDF ρ) := by
  intro a b hab
  have hsupp : Function.support ρ = univ := eq_univ_of_forall fun t => (hpos t).ne'
  rw [← sub_pos, densityCDF_sub_densityCDF hρ.integrable, intervalIntegral.integral_of_le hab.le]
  apply (integral_pos_iff_support_of_nonneg hρ.nonneg hρ.integrable.integrableOn).mpr
  rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- For a positive density, its cumulative mass lies strictly between zero and one. -/
theorem densityCDF_mem_Ioo (hρ : IsPlusSmoothingDensity ρ) (hpos : ∀ t, 0 < ρ t) (x : ℝ) :
    densityCDF ρ x ∈ Ioo (0 : ℝ) 1 := by
  have hm := strictMono_densityCDF hρ hpos
  exact ⟨(densityCDF_mem_Icc hρ (x - 1)).1.trans_lt (hm (sub_lt_self _ one_pos)),
    (hm (lt_add_one x)).trans_le (densityCDF_mem_Icc hρ (x + 1)).2⟩

/-- A positive density gives a strictly increasing and strictly convex
smoothed positive part. -/
theorem strictMono_and_strictConvexOn_plus (hρ : IsPlusSmoothingDensity ρ)
    (hpos : ∀ t, 0 < ρ t) {ε : ℝ} (hε : 0 < ε) :
    StrictMono (plus ρ ε) ∧ StrictConvexOn ℝ univ (plus ρ ε) := by
  have hd : deriv (plus ρ ε) = fun x => densityCDF ρ (x / ε) :=
    funext fun x => (hasDerivAt_plus hρ hε x).deriv
  constructor
  · apply strictMono_of_deriv_pos
    rw [hd]
    exact fun x => (densityCDF_mem_Ioo hρ hpos _).1
  · apply StrictMonoOn.strictConvexOn_of_deriv convex_univ
      (contDiff_one_plus hρ hε).continuous.continuousOn
    rw [hd]
    exact ((strictMono_densityCDF hρ hpos).comp
      (fun _ _ h => div_lt_div_of_pos_right h hε)).strictMonoOn _

end Smoothing
