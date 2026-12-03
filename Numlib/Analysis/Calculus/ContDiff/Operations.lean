/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Differentiability of squares at zeros

Squaring a locally Lipschitz real-valued function gives a vanishing derivative at its zeros. If the
function is continuously differentiable at its nonzeros, the derivative of the square is
continuous globally.

## Main results

* `LocallyLipschitz.contDiff_one_sq_of_ne_zero` gives the continuous differentiability of
  the square.
-/

open Asymptotics Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : E}

/-- The square of a locally Lipschitz real-valued function has zero derivative at a zero of
the function. -/
theorem LocallyLipschitz.hasFDerivAt_sq_of_eq_zero (hf : LocallyLipschitz f) (hx : f x = 0) :
    HasFDerivAt (𝕜 := ℝ) (fun y ↦ f y ^ 2) 0 x := by
  obtain ⟨K, s, hs, hl⟩ := hf x
  have hO : f =O[𝓝 x] (fun y ↦ y - x) := by
    apply IsBigO.of_bound K
    filter_upwards [hs] with y hy
    simpa only [hx, sub_zero] using hl.norm_sub_le hy (mem_of_mem_nhds hs)
  have hc : ContinuousAt f x := hf.continuous.continuousAt
  have ho : f =o[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (by simpa only [hx] using hc.tendsto)
  apply HasFDerivAt.of_isLittleO
  have hsq : (fun y ↦ f y * f y) =o[𝓝 x] (fun y ↦ ‖y - x‖) := by
    simpa only [mul_one] using hO.norm_right.mul_isLittleO ho
  simpa only [hx, pow_two, zero_mul, zero_apply, sub_zero] using
    hsq.of_norm_right

/-- Let $f$ be a locally Lipschitz real-valued function on a real normed space. If $f$ is
continuously differentiable at every point where $f$ is nonzero, then $f^2$ is continuously
differentiable everywhere. At a zero of $f$, the derivative of $f^2$ is zero.
-/
theorem LocallyLipschitz.contDiff_one_sq_of_ne_zero (hf : LocallyLipschitz f)
    (h : ∀ x, f x ≠ 0 → ContDiffAt ℝ 1 f x) : ContDiff ℝ 1 (fun x ↦ f x ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ ?_, continuous_iff_continuousAt.2 fun x ↦ ?_⟩
  · by_cases hx : f x = 0
    · exact (hf.hasFDerivAt_sq_of_eq_zero hx).differentiableAt
    · exact ((h x hx).pow 2).differentiableAt one_ne_zero
  · by_cases hx : f x = 0
    · obtain ⟨K, s, hs, hl⟩ := hf x
      have hbound : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ (fun z ↦ f z ^ 2) y‖ ≤ 2 * ‖f y‖ * (K : ℝ) := by
        filter_upwards [interior_mem_nhds.mpr hs] with y hy'
        by_cases hy : f y = 0
        · simp [hy, (hf.hasFDerivAt_sq_of_eq_zero hy).fderiv]
        · have hdy := (h y hy).differentiableAt one_ne_zero
          rw [(hdy.hasFDerivAt.pow 2).fderiv, norm_smul]
          simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, norm_mul,
            Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
          have hderiv := norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 hy') hl
          exact mul_le_mul_of_nonneg_left hderiv (mul_nonneg (by norm_num) (norm_nonneg _))
      rw [ContinuousAt, (hf.hasFDerivAt_sq_of_eq_zero hx).fderiv,
        tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hbound
      · have hlim : ContinuousAt (fun y ↦ 2 * ‖f y‖ * (K : ℝ)) x :=
          (continuousAt_const.mul hf.continuous.continuousAt.norm).mul continuousAt_const
        simpa only [hx, norm_zero, mul_zero, zero_mul] using hlim.tendsto
      · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    · exact ((h x hx).pow 2).continuousAt_fderiv one_ne_zero
