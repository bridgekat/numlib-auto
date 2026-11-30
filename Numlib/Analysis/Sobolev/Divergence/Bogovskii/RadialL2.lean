/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Fourier.Transform.SquaredNorm
import Numlib.Analysis.Sobolev.Divergence.Bogovskii.DilationBound
import Numlib.Analysis.Sobolev.Divergence.Bogovskii.RadialFourier

/-!
# An L² estimate for the differentiated radial average
-/

open MeasureTheory Set Function
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 2))
local notation "I" => Set.Icc (1 : ℝ) 2

private def dilationWeight (r : ℝ) (ξ : V) : ℝ :=
  ‖ξ‖ / (1 + (r - 1) * ‖ξ‖) ^ 2

private theorem dilationWeight_nonneg (r : ℝ) (ξ : V) : 0 ≤ dilationWeight r ξ :=
  div_nonneg (norm_nonneg _) (sq_nonneg _)

private theorem norm_fourier_complementary_dilation_le {g : V → ℂ}
    {K : ℝ} (hK : 0 ≤ K) (hDecay : ∀ ξ : V, ‖𝓕 g ξ‖ ≤ K / (1 + ‖ξ‖) ^ 2)
    {r : ℝ} (hr : r ∈ I) (ξ : V) :
    ‖𝓕 g ((1 - r⁻¹) • ξ)‖ ≤ (4 * K) / (1 + (r - 1) * ‖ξ‖) ^ 2 := by
  have hrp : 0 < r := zero_lt_one.trans_le hr.1
  have hs : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.1)
  have h : (1 + (r - 1) * ‖ξ‖) / 2 ≤ 1 + ‖(1 - r⁻¹) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs]
    apply le_of_mul_le_mul_right ?_ hrp
    have he : (1 - r⁻¹) * r = r - 1 := by field_simp
    have hA : 0 ≤ (r - 1) * ‖ξ‖ := mul_nonneg (sub_nonneg.mpr hr.1) (norm_nonneg _)
    calc
      _ ≤ 1 + (r - 1) * ‖ξ‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hr.2
          (show 0 ≤ 1 + (r - 1) * ‖ξ‖ by linarith)]
      _ ≤ (1 + (1 - r⁻¹) * ‖ξ‖) * r := by
        calc
          _ ≤ r + (r - 1) * ‖ξ‖ := by linarith only [hr.1]
          _ = _ := by rw [← he]; ring
  have hpos : 0 < (1 + (r - 1) * ‖ξ‖) / 2 := by
    have := mul_nonneg (sub_nonneg.mpr hr.1) (norm_nonneg ξ)
    linarith
  calc
    _ ≤ K / (1 + ‖(1 - r⁻¹) • ξ‖) ^ 2 := hDecay _
    _ ≤ K / ((1 + (r - 1) * ‖ξ‖) / 2) ^ 2 :=
      div_le_div_of_nonneg_left hK (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le h 2)
    _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring

private theorem norm_differentiated_fourier_integrand_le {f g : V → ℂ}
    {K : ℝ} (hK : 0 ≤ K) (hDecay : ∀ ξ : V, ‖𝓕 g ξ‖ ≤ K / (1 + ‖ξ‖) ^ 2)
    {r : ℝ} (hr : r ∈ I) (a ξ : V) :
    ‖((2 * Real.pi * Complex.I) * (⟪ξ, a⟫ : ℝ)) *
      ((r ^ 2)⁻¹ • (𝓕 g ((1 - r⁻¹) • ξ) * 𝓕 f (r⁻¹ • ξ)))‖ ≤
      (8 * Real.pi * ‖a‖ * K) * dilationWeight r ξ * ‖𝓕 f (r⁻¹ • ξ)‖ := by
  have h₁ : (r ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hr.1)
  have h₂ : ‖(2 * Real.pi * Complex.I : ℂ) * (⟪ξ, a⟫ : ℝ)‖ ≤
      (2 * Real.pi * ‖a‖) * ‖ξ‖ := by
    have ht : ‖(2 : ℂ)‖ = 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, ht,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc
      _ ≤ 2 * Real.pi * (‖ξ‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) ξ a) (by positivity)
      _ = _ := by ring
  have heq :
      ‖((2 * Real.pi * Complex.I) * (⟪ξ, a⟫ : ℝ)) *
        ((r ^ 2)⁻¹ • (𝓕 g ((1 - r⁻¹) • ξ) * 𝓕 f (r⁻¹ • ξ)))‖ =
        ‖((2 * Real.pi * Complex.I) * (⟪ξ, a⟫ : ℝ) : ℂ)‖ *
          ((r ^ 2)⁻¹ * (‖𝓕 g ((1 - r⁻¹) • ξ)‖ * ‖𝓕 f (r⁻¹ • ξ)‖)) := by
    simp only [norm_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  rw [heq]
  calc
    _ ≤ ((2 * Real.pi * ‖a‖) * ‖ξ‖) *
          (1 * ((4 * K) / (1 + (r - 1) * ‖ξ‖) ^ 2 * ‖𝓕 f (r⁻¹ • ξ)‖)) := by
      refine mul_le_mul h₂ (mul_le_mul h₁ ?_ (by positivity) zero_le_one) (by positivity)
        (by positivity)
      exact mul_le_mul_of_nonneg_right (norm_fourier_complementary_dilation_le hK hDecay hr ξ)
        (norm_nonneg _)
    _ = _ := by unfold dilationWeight; ring

private theorem enorm_fourier_fderiv_bogovskiiRadialAverage_le
    {f g : V → ℂ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {K : ℝ} (hK : 0 ≤ K) (hDecay : ∀ ξ : V, ‖𝓕 g ξ‖ ≤ K / (1 + ‖ξ‖) ^ 2)
    (a ξ : V) :
    ‖𝓕 (fun x ↦ fderiv ℝ (bogovskiiRadialAverage f g) x a) ξ‖ₑ ≤
      ENNReal.ofReal (8 * Real.pi * ‖a‖ * K) *
        ∫⁻ r in I, ENNReal.ofReal (dilationWeight r ξ) * ‖𝓕 f (r⁻¹ • ξ)‖ₑ := by
  have hAvg := contDiff_bogovskiiRadialAverage hf hg hgc
  have hAc := hasCompactSupport_bogovskiiRadialAverage hfc hgc
  rw [Real.fourier_fderiv_apply_of_hasCompactSupport hAvg hAc,
    fourier_bogovskiiRadialAverage hf.continuous hg hfc hgc, ← integral_const_mul]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  let C := 8 * Real.pi * ‖a‖ * K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hμ : Measurable (fun r : ℝ ↦ ENNReal.ofReal (dilationWeight r ξ) *
      ‖𝓕 f (r⁻¹ • ξ)‖ₑ) := by
    have hF := Real.continuous_fourierIntegral (hf.continuous.integrable_of_hasCompactSupport hfc)
    have hw : Measurable (fun r : ℝ ↦ ENNReal.ofReal (dilationWeight r ξ)) := by
      unfold dilationWeight
      fun_prop
    exact hw.mul (hF.enorm.measurable.comp (measurable_id.inv.smul measurable_const))
  rw [← lintegral_const_mul'' _ hμ.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  change _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (dilationWeight r ξ) * ‖𝓕 f (r⁻¹ • ξ)‖ₑ)
  simp only [← ofReal_norm]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (mul_nonneg hC (dilationWeight_nonneg r ξ))]
  exact ENNReal.ofReal_le_ofReal (norm_differentiated_fourier_integrand_le hK hDecay hr a ξ)

/-- A fixed smooth compactly supported weight gives an L² bound for each
directional derivative of the scalar radial average. The uniform constant
is independent of the derivative and support of the input. -/
theorem exists_bogovskiiRadialAverage_fderiv_lintegral_le {g : V → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (a : V) :
    ∃ C ≥ 0, ∀ {f : V → ℂ}, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫⁻ x, ‖fderiv ℝ (bogovskiiRadialAverage f g) x a‖ₑ ^ (2 : ℕ)) ≤
        ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) := by
  obtain ⟨K, hK, hDecay⟩ := Real.exists_norm_fourier_le_div_one_add_norm_sq hg hgc
  let B := 8 * Real.pi * ‖a‖ * K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B ^ 2 * 2 ^ (d + 2 + 1), by positivity, fun {f} hf hfc ↦ ?_⟩
  let derivative (x : V) := fderiv ℝ (bogovskiiRadialAverage f g) x a
  have hd : Continuous derivative :=
    ((contDiff_one_iff_fderiv.1
      (contDiff_bogovskiiRadialAverage hf hg.continuous hgc)).2.clm_apply continuous_const)
  have hdc : HasCompactSupport derivative :=
    (hasCompactSupport_bogovskiiRadialAverage hfc hgc).fderiv_apply ℝ a
  have hi : Integrable f (volume : Measure V) :=
    hf.continuous.integrable_of_hasCompactSupport hfc
  have h₂ : MemLp f 2 (volume : Measure V) := hf.continuous.memLp_of_hasCompactSupport hfc
  have hF : Measurable (fun ξ ↦ ‖𝓕 f ξ‖ₑ) := (Real.continuous_fourierIntegral hi).enorm.measurable
  let Q (ξ : V) := ∫⁻ r in I, ENNReal.ofReal (dilationWeight r ξ) * ‖𝓕 f (r⁻¹ • ξ)‖ₑ
  have hQ : Measurable Q := by
    have h : Measurable fun p : V × ℝ ↦ ENNReal.ofReal (dilationWeight p.2 p.1) *
        ‖𝓕 f (p.2⁻¹ • p.1)‖ₑ := by
      have hFourier := Real.continuous_fourierIntegral hi
      have hw : Measurable (fun p : V × ℝ ↦ ENNReal.ofReal (dilationWeight p.2 p.1)) := by
        unfold dilationWeight
        fun_prop
      exact hw.mul (hFourier.enorm.measurable.comp (measurable_snd.inv.smul measurable_fst))
    exact h.lintegral_prod_right
  rw [← Real.lintegral_enorm_fourier_sq (hd.integrable_of_hasCompactSupport hdc)
    (hd.memLp_of_hasCompactSupport hdc), ← Real.lintegral_enorm_fourier_sq hi h₂]
  calc
    _ ≤ ∫⁻ ξ, (ENNReal.ofReal B * Q ξ) ^ (2 : ℕ) :=
      lintegral_mono fun ξ ↦ pow_le_pow_left'
        (enorm_fourier_fderiv_bogovskiiRadialAverage_le hf hg.continuous hfc hgc hK hDecay a ξ) _
    _ = ENNReal.ofReal (B ^ 2) * ∫⁻ ξ, Q ξ ^ (2 : ℕ) := by
      simp_rw [mul_pow, ← ENNReal.ofReal_pow hB,
        lintegral_const_mul'' _ (hQ.pow_const _).aemeasurable]
    _ ≤ ENNReal.ofReal (B ^ 2) * (ENNReal.ofReal (2 ^ (d + 2 + 1)) * ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ (2 : ℕ)) := by
      apply mul_le_mul_right
      have hhom (r : ℝ) (hr : r ∈ I) (ξ : V) : ‖r • ξ‖ = r * ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr.1)]
      simpa only [Q, dilationWeight, finrank_euclideanSpace, Fintype.card_fin] using
        lintegral_sq_dilationDecay_le (volume : Measure V) (fun ξ ↦ ‖ξ‖)
          continuous_norm.measurable norm_nonneg hhom hF
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg B)]

end EuclideanSpace
