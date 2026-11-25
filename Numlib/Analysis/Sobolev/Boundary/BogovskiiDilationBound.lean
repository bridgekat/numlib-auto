/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convolution.Lp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A weighted dilation bound for the Fourier estimate of the Bogovskiĭ operator

Cauchy–Schwarz on each dilation fiber and Tonelli reduce the estimate to
two integrals of the weight. The second integral uses the Jacobian of the
dilation in frequency. This is the nonnegative integral estimate underlying
Durán's Fourier argument for the singular part of the divergence lift.
-/

open MeasureTheory Function Set Module
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_inv_dilate (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (r⁻¹ • x) ∂μ) =
      ENNReal.ofReal (r ^ finrank ℝ E) * ∫⁻ x, f x ∂μ := by
  have hm : Measurable (fun x : E ↦ r⁻¹ • x) := by fun_prop
  rw [← lintegral_map hf hm,
    Measure.map_addHaar_smul μ (inv_ne_zero hr.ne'), lintegral_smul_measure,
    inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hr.le _), smul_eq_mul]

/-- A weighted dilation average satisfies a squared (L^2) bound if its
two weight integrals are uniformly bounded. The adjoint weight includes
the Jacobian of the frequency-space dilation. -/
theorem lintegral_sq_dilationAverage_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {w : ℝ → E → ℝ≥0∞} (hw : Measurable (uncurry w))
    {f : E → ℝ≥0∞} (hf : Measurable f) {A B : ℝ≥0∞}
    (hA : ∀ x, ∫⁻ r in Icc (1 : ℝ) 2, w r x ≤ A)
    (hB : ∀ x, ∫⁻ r in Icc (1 : ℝ) 2,
      ENNReal.ofReal (r ^ finrank ℝ E) * w r (r • x) ≤ B) :
    (∫⁻ x, (∫⁻ r in Icc (1 : ℝ) 2, w r x * f (r⁻¹ • x)) ^ (2 : ℕ) ∂μ)
      ≤ A * B * ∫⁻ x, f x ^ (2 : ℕ) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Icc (1 : ℝ) 2)
  let H (r : ℝ) (x : E) := w r x * f (r⁻¹ • x) ^ (2 : ℕ)
  let J (r : ℝ) (x : E) := ENNReal.ofReal (r ^ finrank ℝ E) * w r (r • x)
  have hH : Measurable (uncurry H) := by
    change Measurable (fun p : ℝ × E ↦ w p.1 p.2 * f (p.1⁻¹ • p.2) ^ (2 : ℕ))
    exact hw.mul ((hf.comp (measurable_fst.inv.smul measurable_snd)).pow_const _)
  have hH' : Measurable (uncurry (fun (x : E) (r : ℝ) ↦ H r x)) :=
    hH.comp measurable_swap
  have hJ : Measurable (uncurry J) := by
    change Measurable (fun p : ℝ × E ↦ ENNReal.ofReal (p.1 ^ finrank ℝ E) *
      w p.1 (p.1 • p.2))
    exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
      (hw.comp (measurable_fst.prodMk (measurable_fst.smul measurable_snd)))
  have hrow (x : E) :
      (∫⁻ r, w r x * f (r⁻¹ • x) ∂ν) ^ (2 : ℕ) ≤ A * ∫⁻ r, H r x ∂ν := by
    have hwx : Measurable (fun r ↦ w r x) := hw.comp (measurable_id.prodMk measurable_const)
    have hfx : Measurable (fun r : ℝ ↦ f (r⁻¹ • x)) :=
      hf.comp (measurable_id.inv.smul measurable_const)
    have h := ENNReal.rpow_lintegral_mul_le (μ := ν) (p := 2) (by norm_num)
      hwx.aemeasurable hfx.aemeasurable
    have hpow : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, hpow] at h
    simp only [ENNReal.rpow_natCast] at h
    exact h.trans (mul_le_mul_left (hA x) _)
  have hchange (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) :
      (∫⁻ x, H r x ∂μ) = ∫⁻ x, J r x * f x ^ (2 : ℕ) ∂μ := by
    have hr₀ : 0 < r := zero_lt_one.trans_le hr.1
    let k (x : E) := w r (r • x) * f x ^ (2 : ℕ)
    have hk : Measurable k := (hw.comp (measurable_const.prodMk
      (measurable_const.smul measurable_id))).mul (hf.pow_const _)
    calc
      _ = ∫⁻ x, k (r⁻¹ • x) ∂μ := by
        simp only [H, k, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
      _ = _ := by
        rw [lintegral_inv_dilate μ hr₀ hk, ← lintegral_const_mul'' _ hk.aemeasurable]
        simp only [J, k, mul_assoc]
  calc
    _ ≤ ∫⁻ x, A * (∫⁻ r, H r x ∂ν) ∂μ := lintegral_mono hrow
    _ = A * ∫⁻ x, ∫⁻ r, H r x ∂ν ∂μ := by
      rw [lintegral_const_mul'' _ hH'.aemeasurable.lintegral_prod_right]
    _ = A * ∫⁻ r, ∫⁻ x, H r x ∂μ ∂ν := by
      rw [lintegral_lintegral_swap hH'.aemeasurable]
    _ = A * ∫⁻ r, ∫⁻ x, J r x * f x ^ (2 : ℕ) ∂μ ∂ν := by
      congr 1
      exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hchange)
    _ = A * ∫⁻ x, ∫⁻ r, J r x * f x ^ (2 : ℕ) ∂ν ∂μ := by
      rw [lintegral_lintegral_swap (hJ.mul ((hf.comp measurable_snd).pow_const _)).aemeasurable]
    _ ≤ A * ∫⁻ x, B * f x ^ (2 : ℕ) ∂μ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro x
      change (∫⁻ r, J r x * f x ^ (2 : ℕ) ∂ν) ≤ B * f x ^ (2 : ℕ)
      have hJx : Measurable (fun r ↦ J r x) := hJ.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_mul_const'' _ hJx.aemeasurable]
      exact mul_le_mul_left (hB x) _
    _ = _ := by rw [lintegral_const_mul'' _ (hf.pow_const _).aemeasurable, mul_assoc]


/-- The integral of the rational decay envelope on the dilation interval.
The bound is independent of the frequency size (c). -/
theorem lintegral_dilationDecay_le_one {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ r in Icc (1 : ℝ) 2, ENNReal.ofReal (c / (1 + (r - 1) * c) ^ 2)) ≤ 1 := by
  let d (r : ℝ) := 1 + (r - 1) * c
  let v (r : ℝ) := c / d r ^ 2
  have hpos (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) : 0 < d r := by
    change 0 < 1 + (r - 1) * c
    have h := mul_nonneg (sub_nonneg.mpr hr.1) hc
    linarith
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hv : ContinuousOn v (Icc 1 2) :=
    continuousOn_const.div (hd.continuousOn.pow 2) (fun r hr ↦ pow_ne_zero 2 (hpos r hr).ne')
  have hvint : IntegrableOn v (Icc (1 : ℝ) 2) volume := hv.integrableOn_compact isCompact_Icc
  have hnv : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc 1 2)] v :=
    Filter.Eventually.of_forall fun _ ↦ div_nonneg hc (sq_nonneg _)
  change (∫⁻ r in Icc (1 : ℝ) 2, ENNReal.ofReal (v r)) ≤ 1
  rw [← ofReal_integral_eq_lintegral_ofReal hvint hnv, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hder (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) 2) :
      HasDerivAt (fun s ↦ -(d s)⁻¹) (v r) r := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
    have h := ((((hasDerivAt_id r).sub_const 1).mul_const c).const_add 1)
    have h' : HasDerivAt d c r := by simpa only [d, id_eq, one_mul] using h
    convert (h'.inv (hpos r hr).ne').neg using 1
    simp only [v, neg_div, neg_neg]
  have hvint' : IntervalIntegrable v volume 1 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)).2
      (hvint.mono_set Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hvint']
  have hbound : -(d 2)⁻¹ - -(d 1)⁻¹ ≤ (1 : ℝ) := by
    have h₁ : d 1 = 1 := by simp [d]
    rw [h₁, inv_one, sub_neg_eq_add]
    exact add_le_of_nonpos_left (neg_nonpos.2 (inv_nonneg.2 (hpos 2 (by norm_num)).le))
  exact (ENNReal.ofReal_le_ofReal hbound).trans_eq ENNReal.ofReal_one

/-- A concrete dilation weight with rational decay at the frequency scale
satisfies a uniform squared (L^2) bound. The function `size` can be the norm
or the absolute value of a frequency coordinate. -/
theorem lintegral_sq_dilationDecay_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (size : E → ℝ) (hs : Measurable size) (hn : ∀ x, 0 ≤ size x)
    (hh : ∀ r ∈ Icc (1 : ℝ) 2, ∀ x, size (r • x) = r * size x)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, (∫⁻ r in Icc (1 : ℝ) 2,
      ENNReal.ofReal (size x / (1 + (r - 1) * size x) ^ 2) * f (r⁻¹ • x)) ^ (2 : ℕ) ∂μ)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E + 1)) *
        ∫⁻ x, f x ^ (2 : ℕ) ∂μ := by
  let w (r : ℝ) (x : E) := ENNReal.ofReal (size x / (1 + (r - 1) * size x) ^ 2)
  have hw : Measurable (uncurry w) := by
    change Measurable fun p : ℝ × E ↦
      ENNReal.ofReal (size p.2 / (1 + (p.1 - 1) * size p.2) ^ 2)
    fun_prop
  let B := ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E + 1))
  have hA (x : E) : ∫⁻ r in Icc (1 : ℝ) 2, w r x ≤ 1 := lintegral_dilationDecay_le_one (hn x)
  have hB (x : E) : ∫⁻ r in Icc (1 : ℝ) 2,
      ENNReal.ofReal (r ^ finrank ℝ E) * w r (r • x) ≤ B := by
    have hwx : Measurable (fun r ↦ w r x) := hw.comp (measurable_id.prodMk measurable_const)
    calc
      _ ≤ ∫⁻ r in Icc (1 : ℝ) 2, B * w r x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        have hr₀ : 0 ≤ r := zero_le_one.trans hr.1
        have hrc : size x ≤ r * size x := by nlinarith [hn x, hr.1]
        have h₁ : 0 < 1 + (r - 1) * size x := by nlinarith [mul_nonneg (sub_nonneg.mpr hr.1) (hn x)]
        have h₂ : 1 + (r - 1) * size x ≤ 1 + (r - 1) * (r * size x) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hrc (sub_nonneg.mpr hr.1)) _
        have hwle : w r (r • x) ≤ ENNReal.ofReal 2 * w r x := by
          unfold w
          rw [hh r hr x, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ← mul_div_assoc]
          apply ENNReal.ofReal_le_ofReal
          exact div_le_div_of_nonneg_left (mul_nonneg hr₀ (hn x))
            (sq_pos_of_pos h₁) (pow_le_pow_left₀ h₁.le h₂ 2) |>.trans
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2 (hn x)) (sq_nonneg _))
        calc
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * (ENNReal.ofReal 2 * w r x) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr₀ hr.2 _)) hwle
          _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) _)]
            simp only [B, pow_succ]
      _ ≤ B := by
        rw [lintegral_const_mul'' _ hwx.aemeasurable]
        exact (mul_le_mul_right (hA x) B).trans_eq (mul_one B)
  simpa only [w, one_mul, B] using lintegral_sq_dilationAverage_le μ hw hf hA hB

end MeasureTheory
