/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Fourier.Transform.FourierIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier transforms of positive affine dilations
-/

open MeasureTheory Module
open scoped FourierTransform RealInnerProductSpace

namespace Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Dilation by a positive scalar rescales Lebesgue volume and the Fourier frequency. -/
theorem fourierIntegral_comp_pos_smul {r : ℝ} (hr : 0 < r) (f : V → E) (ξ : V) :
    𝓕 (fun x ↦ f (r • x)) ξ = ((r ^ finrank ℝ V)⁻¹ : ℝ) • 𝓕 f (r⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq,
    ← Measure.integral_comp_smul_of_nonneg (volume : Measure V)
      (fun z : V ↦ 𝐞 (-⟪z, r⁻¹ • ξ⟫) • f z) r (hR := hr.le)]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- A positive dilation about a center produces a phase as well as a change of frequency. -/
theorem fourierIntegral_comp_affine_dilation {r : ℝ} (hr : 0 < r) (f : V → E) (y ξ : V) :
    𝓕 (fun x ↦ f (y + r • (x - y))) ξ =
      ((r ^ finrank ℝ V)⁻¹ : ℝ) • (𝐞 (-⟪y, (1 - r⁻¹) • ξ⟫) • 𝓕 f (r⁻¹ • ξ)) := by
  have hfun :
      (fun x ↦ f (y + r • (x - y))) = fun x ↦ (fun z ↦ f (z + (1 - r) • y)) (r • x) := by
    funext x
    congr 1
    module
  rw [hfun, fourierIntegral_comp_pos_smul hr (fun z ↦ f (z + (1 - r) • y)),
    fourierIntegral_comp_add_right]
  have hphase : ⟪(1 - r) • y, r⁻¹ • ξ⟫ = -⟪y, (1 - r⁻¹) • ξ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    field_simp [hr.ne']
    ring
  rw [hphase]

end Real
