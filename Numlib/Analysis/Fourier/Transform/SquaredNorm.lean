/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Fourier.Transform.FourierIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Fourier estimates with squared norms
-/

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap

namespace MeasureTheory

/-- The second power of the extended L² norm is the integral of the squared pointwise norm. -/
theorem eLpNorm_two_sq_eq_lintegral {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf, eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end MeasureTheory

namespace Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- Plancherel written for nonnegative integrals of squared pointwise norms. -/
theorem lintegral_enorm_fourier_sq {f : V → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ (2 : ℕ)) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) := by
  let F : Lp ℂ 2 (volume : Measure V) := 𝓕 (h₂.toLp f)
  have heq := coeFn_fourier_toLp (memLp_one_iff_integrable.mpr h₁) h₂
  have hnorm : ‖F‖ₑ = ‖h₂.toLp f‖ₑ := by
    simp only [← ofReal_norm, F, Lp.norm_fourier_eq]
  have hmeas : AEStronglyMeasurable (𝓕 f) (volume : Measure V) :=
    (continuous_fourierIntegral h₁).aestronglyMeasurable
  rw [← eLpNorm_two_sq_eq_lintegral hmeas, ← eLpNorm_two_sq_eq_lintegral h₂.aestronglyMeasurable,
    ← eLpNorm_congr_ae heq, ← Lp.enorm_def, ← Lp.enorm_toLp h₂, hnorm]

/-- Fourier transformation of a classical directional derivative of compactly supported data. -/
theorem fourier_fderiv_apply_of_hasCompactSupport {f : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (a ξ : V) :
    𝓕 (fun x ↦ fderiv ℝ f x a) ξ = (2 * π * Complex.I) * (⟪ξ, a⟫ : ℝ) * 𝓕 f ξ := by
  have hi : Integrable (fderiv ℝ f) :=
    (contDiff_one_iff_fderiv.1 hf).2.integrable_of_hasCompactSupport (hc.fderiv ℝ)
  rw [← fourier_continuousLinearMap_apply hi,
    fourier_fderiv (hf.continuous.integrable_of_hasCompactSupport hc)
      (hf.differentiable one_ne_zero) hi, VectorFourier.fourierSMulRight_apply]
  simp only [smul_eq_mul, Algebra.smul_def]
  change -(2 * π * Complex.I) * ((↑(-⟪ξ, a⟫) : ℂ) * 𝓕 f ξ) = _
  push_cast
  ring

/-- Quadratic Fourier decay of a smooth compactly supported function, with a
bound that applies at frequency zero as well. -/
theorem exists_norm_fourier_le_div_one_add_norm_sq {g : V → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∃ C ≥ 0, ∀ ξ : V, ‖𝓕 g ξ‖ ≤ C / (1 + ‖ξ‖) ^ 2 := by
  let G : 𝓢(V, ℂ) := 𝓕 (hc.toSchwartzMap hg)
  let M₀ := SchwartzMap.seminorm ℝ 0 0 G
  let M₂ := SchwartzMap.seminorm ℝ 2 0 G
  refine ⟨2 * (M₀ + M₂), by positivity, fun ξ ↦ ?_⟩
  have hG : G ξ = 𝓕 g ξ := by
    exact congrFun (SchwartzMap.fourier_coe (hc.toSchwartzMap hg)) ξ
  rw [← hG, le_div_iff₀ (by positivity)]
  have h₀ := SchwartzMap.norm_le_seminorm ℝ G ξ
  have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℝ G 2 ξ
  calc
    _ ≤ ‖G ξ‖ * (2 * (1 + ‖ξ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖ξ‖ - 1)]) (norm_nonneg _)
    _ = 2 * (‖G ξ‖ + ‖ξ‖ ^ 2 * ‖G ξ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₀ h₂) (by norm_num)

end Real
