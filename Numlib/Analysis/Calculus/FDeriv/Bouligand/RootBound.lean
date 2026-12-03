/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.LowerBound

/-!
# Local residual bounds from Bouligand derivatives
-/

open Asymptotics Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D : E → F} {a : E}

/-- A lower residual estimate at the base point holds exactly when the
Bouligand derivative is uniformly bounded below in every direction. -/
theorem HasBouligandDerivativeAt.eventually_norm_sub_le_mul_norm_sub_iff
    (h : HasBouligandDerivativeAt f D a) :
    (∃ c > (0 : ℝ), ∀ᶠ y in 𝓝 a, ‖y - a‖ ≤ c * ‖f y - f a‖) ↔
      ∃ c > (0 : ℝ), ∀ v, ‖v‖ ≤ c * ‖D v‖ := by
  constructor
  · rintro ⟨c, hc, hb⟩
    refine ⟨c, hc, fun v ↦ ?_⟩
    have ht : Tendsto (fun t : ℝ ↦ a + t • v) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ a + t • v) 0 := by fun_prop
      simpa only [zero_smul, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := hasRightLineDerivAt_iff_tendsto.mp (h.2 v)
    refine ge_of_tendsto (hlim.norm.const_mul c) ?_
    filter_upwards [ht hb, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
      with t hbound ht'
    have ht₀ : 0 < t := ht'
    change ‖a + t • v - a‖ ≤ c * ‖f (a + t • v) - f a‖ at hbound
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀] at hbound
    rw [rightLineSlope, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht₀,
      ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ ht₀, mul_comm ‖v‖ t]
    exact hbound
  · rintro ⟨c, hc, hD⟩
    refine ⟨2 * c, by positivity, ?_⟩
    have hsmall := h.isLittleO_error.bound (show 0 < (2 * c)⁻¹ by positivity)
    filter_upwards [hsmall] with y hε
    have htriangle : ‖D (y - a)‖ ≤ ‖f y - f a‖ + ‖f y - f a - D (y - a)‖ := by
      have he : D (y - a) = (f y - f a) - (f y - f a - D (y - a)) := by abel
      nth_rw 1 [he]
      exact norm_sub_le _ _
    have hε' : (2 * c) * ‖f y - f a - D (y - a)‖ ≤ ‖y - a‖ := by
      calc
        _ ≤ (2 * c) * ((2 * c)⁻¹ * ‖y - a‖) :=
          mul_le_mul_of_nonneg_left hε (by positivity)
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * c ≠ 0), one_mul]
    have hu := (hD (y - a)).trans (mul_le_mul_of_nonneg_left htriangle hc.le)
    linarith only [hu, hε']

/-- A trivial kernel of the Bouligand derivative gives a local linear residual bound. -/
theorem HasBouligandDerivativeAt.eventually_norm_sub_le_mul_norm_sub_of_kernel
    (h : HasBouligandDerivativeAt f D a) (hD : ∀ v, D v = 0 → v = 0) :
    ∃ c > (0 : ℝ), ∀ᶠ y in 𝓝 a, ‖y - a‖ ≤ c * ‖f y - f a‖ := by
  obtain ⟨c, hc, hb⟩ := h.exists_lower_growth hD
  refine h.eventually_norm_sub_le_mul_norm_sub_iff.mpr ⟨c⁻¹, inv_pos.mpr hc, fun v ↦ ?_⟩
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact hb v
