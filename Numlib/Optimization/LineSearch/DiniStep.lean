/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Numlib.Optimization.LineSearch.Dini

/-!
# Step limits from Armijo forcing bounds
-/

open Filter Set Topology

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {X : Set E} {Ξ : E → Set E} {γ : ℝ}
variable {σ : E → E → ℝ} {x d : ℕ → E} {i κ : ℕ → ℕ}

/-- A bound of the direction norm by a forcing value and its fractional
power gives vanishing displacements along the specified subsequence. -/
theorem DiniArmijoRun.tendsto_step_norm_of_forcing_bound
    (h : DiniArmijoRun f X Ξ σ γ x d i) (hγ : 0 < γ)
    (hσ : ∀ k, 0 ≤ σ (x k) (d k)) (hκ : StrictMono κ)
    (hb : BddBelow (range fun n ↦ f (x (κ n))))
    {c ζ : ℝ} (hc : 0 ≤ c) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hbound : ∀ k, ‖d (κ k)‖ ≤ c * max (σ (x (κ k)) (d (κ k)))
      (σ (x (κ k)) (d (κ k)) ^ ζ)) :
    Tendsto (fun k ↦ ‖x (κ k + 1) - x (κ k)‖) atTop (𝓝 0) := by
  let s k := σ (x (κ k)) (d (κ k))
  let τ k := dyadicStep (i (κ k))
  have hp : Tendsto (fun k ↦ τ k * s k) atTop (𝓝 0) :=
    (h.tendsto_step_mul_forcing hγ hσ hκ hb).comp hκ.tendsto_atTop
  have hlim : Tendsto (fun k ↦ c * max (τ k * s k) ((τ k * s k) ^ ζ)) atTop (𝓝 0) := by
    simpa only [max_self, mul_zero] using (hp.max (hp.rpow_const_nhds_zero hζ.1)).const_mul c
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hlim
  have hτp : 0 < τ k := dyadicStep_pos _
  have hτpow : τ k ≤ τ k ^ ζ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hτp (dyadicStep_le_one _) hζ.2.le
  have hmul : τ k * s k ^ ζ ≤ (τ k * s k) ^ ζ := by
    rw [Real.mul_rpow hτp.le (hσ (κ k))]
    exact mul_le_mul_of_nonneg_right hτpow (Real.rpow_nonneg (hσ (κ k)) _)
  rw [h.next, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτp.le]
  calc
    τ k * ‖d (κ k)‖ ≤ τ k * (c * max (s k) (s k ^ ζ)) :=
      mul_le_mul_of_nonneg_left (hbound k) hτp.le
    _ = c * max (τ k * s k) (τ k * s k ^ ζ) := by rw [← mul_max_of_nonneg _ _ hτp.le]; ring
    _ ≤ c * max (τ k * s k) ((τ k * s k) ^ ζ) := mul_le_mul_of_nonneg_left
      (max_le_max le_rfl hmul) hc

end LineSearch
