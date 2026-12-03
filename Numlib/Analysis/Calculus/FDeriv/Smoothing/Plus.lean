/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.Function

/-!
# Smoothing the scalar positive part with a density

A nonnegative density with mass one and finite absolute first moment
gives a convex monotone integral approximation of the positive part.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Smoothing

/-- A nonnegative integrable density of mass one and finite absolute first moment. -/
structure IsPlusSmoothingDensity (ρ : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ ρ t
  integrable : Integrable ρ
  mass : (∫ t, ρ t) = 1
  firstMoment : Integrable (fun t => |t| * ρ t)

/-- Convolution of the scalar positive part with a scaled density. -/
noncomputable def plus (ρ : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ t, max (x - ε * t) 0 * ρ t

/-- The cumulative mass of the unscaled density. -/
noncomputable def densityCDF (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Iic x, ρ t

/-- The absolute first moment of the density. -/
noncomputable def absoluteMean (ρ : ℝ → ℝ) : ℝ :=
  ∫ t, |t| * ρ t

/-- The contribution of negative arguments to the absolute first moment. -/
noncomputable def negativeMean (ρ : ℝ → ℝ) : ℝ :=
  ∫ t in Iic (0 : ℝ), |t| * ρ t

/-- The signed first moment, truncated at zero from below. -/
noncomputable def positiveMean (ρ : ℝ → ℝ) : ℝ :=
  max (∫ t, t * ρ t) 0

variable {ρ : ℝ → ℝ}

/-- The signed first moment is integrable. -/
theorem IsPlusSmoothingDensity.integrable_mul_id (hρ : IsPlusSmoothingDensity ρ) :
    Integrable (fun t => t * ρ t) := by
  refine hρ.firstMoment.mono' (continuous_id.aestronglyMeasurable.mul
    hρ.integrable.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg t)]

/-- Each positive-part integrand is dominated by an integrable affine
function of the absolute integration variable times the density. -/
theorem IsPlusSmoothingDensity.integrable_plus (hρ : IsPlusSmoothingDensity ρ) (ε x : ℝ) :
    Integrable (fun t => max (x - ε * t) 0 * ρ t) := by
  have hc : Continuous (fun t : ℝ => max (x - ε * t) 0) := by fun_prop
  refine ((hρ.integrable.const_mul |x|).add (hρ.firstMoment.const_mul |ε|)).mono'
    (hc.aestronglyMeasurable.mul hρ.integrable.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  change ‖max (x - ε * t) 0 * ρ t‖ ≤ |x| * ρ t + |ε| * (|t| * ρ t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_nonneg (hρ.nonneg t)]
  rw [← mul_assoc |ε|, ← add_mul, ← abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((max_le (le_abs_self _) (abs_nonneg _)).trans (abs_sub _ _)) (hρ.nonneg t)

/-- The convolution is the integral of the affine term over the region
where that term is nonnegative. -/
theorem plus_eq_setIntegral {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    plus ρ ε x = ∫ t in Iic (x / ε), (x - ε * t) * ρ t := by
  rw [plus, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ≤ x / ε
  · have he : ε * t ≤ x := by simpa only [mul_comm] using (le_div_iff₀ hε).mp ht
    simp only [indicator_of_mem (mem_Iic.mpr ht), max_eq_left (sub_nonneg.mpr he)]
  · have he : x ≤ ε * t := by simpa only [mul_comm] using ((div_lt_iff₀ hε).mp (lt_of_not_ge ht)).le
    simp only [indicator_of_notMem (notMem_Iic.mpr (lt_of_not_ge ht)),
      max_eq_right (sub_nonpos.mpr he), zero_mul]

/-- Change of variables to the form using the rescaled density. -/
theorem plus_eq_scaledIntegral {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    plus ρ ε x = ε⁻¹ * ∫ t, max (x - t) 0 * ρ (t / ε) := by
  let g (t : ℝ) := max (x - t) 0 * ρ (t / ε)
  calc
    _ = ∫ t, g (ε * t) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [g]
      rw [mul_comm ε t, mul_div_cancel_right₀ _ hε.ne', mul_comm t ε]
    _ = _ := by
      rw [Measure.integral_comp_mul_left g ε, abs_of_pos (inv_pos.mpr hε), smul_eq_mul]

/-- Nonnegative densities yield a nonnegative smoothed positive part. -/
theorem plus_nonneg (hρ : IsPlusSmoothingDensity ρ) (ε x : ℝ) : 0 ≤ plus ρ ε x :=
  integral_nonneg fun t => mul_nonneg (le_max_right _ _) (hρ.nonneg t)

/-- The absolute first moment is nonnegative. -/
theorem absoluteMean_nonneg (hρ : IsPlusSmoothingDensity ρ) : 0 ≤ absoluteMean ρ :=
  integral_nonneg fun t => mul_nonneg (abs_nonneg t) (hρ.nonneg t)

/-- The positive part of the negative integration variable accounts for
exactly the negative half-line contribution. -/
theorem negativeMean_eq_integral :
    negativeMean ρ = ∫ t, max (-t) 0 * ρ t := by
  rw [negativeMean, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ≤ 0
  · simp only [indicator_of_mem (mem_Iic.mpr ht), abs_of_nonpos ht, max_eq_left (neg_nonneg.mpr ht)]
  · simp only [indicator_of_notMem (notMem_Iic.mpr (lt_of_not_ge ht)),
      max_eq_right (neg_nonpos.mpr (le_of_not_ge ht)), zero_mul]

/-- The exact asymmetric uniform bounds for the positive-part smoothing. -/
theorem plus_error_bounds (hρ : IsPlusSmoothingDensity ρ) {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    -(positiveMean ρ) * ε ≤ plus ρ ε x - max x 0 ∧
      plus ρ ε x - max x 0 ≤ negativeMean ρ * ε := by
  have hi := hρ.integrable_plus ε x
  have hin := hρ.integrable_mul_id
  have haff : Integrable (fun t => x * ρ t - ε * (t * ρ t)) :=
    (hρ.integrable.const_mul x).sub (hin.const_mul ε)
  have heq : (∫ t, (x - ε * t) * ρ t) = x - ε * ∫ t, t * ρ t := by
    simp only [sub_mul, mul_assoc]
    rw [integral_sub (hρ.integrable.const_mul x) (hin.const_mul ε), integral_const_mul,
      integral_const_mul, hρ.mass, mul_one]
  have hlow : x - ε * ∫ t, t * ρ t ≤ plus ρ ε x := by
    rw [← heq]
    exact integral_mono (by simpa only [sub_mul, mul_assoc] using haff) hi fun t =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ.nonneg t)
  constructor
  · by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, positiveMean]
      have hm := mul_le_mul_of_nonneg_left (le_max_left (∫ t, t * ρ t) 0) hε
      nlinarith only [hlow, hm]
    · rw [max_eq_right (le_of_not_ge hx), sub_zero]
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) hε).trans
        (plus_nonneg hρ ε x)
  · rw [plus, ← show (∫ t, max x 0 * ρ t) = max x 0 by
      rw [integral_const_mul, hρ.mass, mul_one], ← integral_sub hi (hρ.integrable.const_mul _)]
    rw [negativeMean_eq_integral, mul_comm _ ε, ← integral_const_mul]
    have hj : Integrable (fun t => max (-t) 0 * ρ t) := by
      simpa only [zero_sub, one_mul] using hρ.integrable_plus 1 0
    refine integral_mono (hi.sub (hρ.integrable.const_mul _)) (hj.const_mul _) fun t => ?_
    rw [← sub_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hρ.nonneg t)
    calc
      _ ≤ max (x - ε * t - x) (0 - 0) := max_sub_max_le_max _ _ _ _
      _ = max (ε * (-t)) (ε * 0) := by
        congr 1 <;> ring
      _ = _ := (mul_max_of_nonneg _ _ hε).symm

/-- The positive-part smoothing is nondecreasing. -/
theorem monotone_plus (hρ : IsPlusSmoothingDensity ρ) (ε : ℝ) :
    Monotone (plus ρ ε) := fun x y hxy =>
  integral_mono (hρ.integrable_plus ε x) (hρ.integrable_plus ε y) fun t =>
    mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_right hxy _) le_rfl) (hρ.nonneg t)

/-- The positive-part smoothing is convex. -/
theorem convexOn_plus (hρ : IsPlusSmoothingDensity ρ) (ε : ℝ) :
    ConvexOn ℝ univ (plus ρ ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, plus]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hρ.integrable_plus ε x).const_mul a) ((hρ.integrable_plus ε y).const_mul b)]
  refine integral_mono (hρ.integrable_plus _ _)
    (((hρ.integrable_plus ε x).const_mul a).add ((hρ.integrable_plus ε y).const_mul b)) fun t => ?_
  simp only [← mul_assoc a, ← mul_assoc b, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hρ.nonneg t)
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))
  have he : a * x + b * y - ε * t = a * (x - ε * t) + b * (y - ε * t) := by
    linear_combination (ε * t) * hab
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

end Smoothing
