/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.SecondOrder

/-!
# Directional generalized Hessians and quadratic growth
-/

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {U : Set E} {a d : E}

/-- In a fixed unit direction, the directional generalized Hessian consists of Clarke Hessians
at the base point reachable as limits of Clarke Hessians along that direction. -/
def directionalGeneralizedHessianWithin (f : E → ℝ) (U : Set E) (a d : E) :
    Set (E →L[ℝ] (E →L[ℝ] ℝ)) :=
  {H | H ∈ clarkeJacobianWithin (fderiv ℝ f) U a ∧
    ∃ (x : ℕ → E) (Hk : ℕ → E →L[ℝ] (E →L[ℝ] ℝ)),
      (∀ᶠ k in atTop, x k ≠ a) ∧ Tendsto x atTop (𝓝 a) ∧
      Tendsto (fun k => ‖x k - a‖⁻¹ • (x k - a)) atTop (𝓝 d) ∧
      (∀ k, Hk k ∈ clarkeJacobianWithin (fderiv ℝ f) U (x k)) ∧ Tendsto Hk atTop (𝓝 H)}

/-- At an SC¹ critical point, quadratic growth bounds every directional generalized
Hessian in its approach direction from below. -/
theorem quadratic_growth_le_directionalGeneralizedHessian [FiniteDimensional ℝ E]
    (hS : IsSemismoothDifferentiableAt f a) (hgrad : fderiv ℝ f a = 0)
    {c : ℝ} (hc : 0 < c) (hgrowth : ∀ᶠ x in 𝓝 a, f a + c * ‖x - a‖ ^ 2 ≤ f x)
    {H : E →L[ℝ] (E →L[ℝ] ℝ)} (hH : H ∈ directionalGeneralizedHessianWithin f U a d) :
    c ≤ H d d := by
  obtain ⟨_, x, Hk, hx, hlim, hd, hmem, hHk⟩ := hH
  let w (k : ℕ) := ‖x k - a‖⁻¹ • (x k - a)
  have hcH : Continuous (fun p : (E →L[ℝ] (E →L[ℝ] ℝ)) × E => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have hlimH : Tendsto (fun k => Hk k (w k) (w k)) atTop (𝓝 (H d d)) :=
    (hcH.tendsto (H, d)).comp (hHk.prodMk_nhds hd)
  have he := hlim.eventually (hS.eventually_secondOrder_clarke_le (U := U) (half_pos hc))
  have hge := hlim.eventually hgrowth
  apply ge_of_tendsto hlimH
  filter_upwards [he, hge, hx] with k hk hg hne
  let v := x k - a
  have hv := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hab := hk (Hk k) (hmem k)
  change f a + c * ‖v‖ ^ 2 ≤ f (x k) at hg
  change ‖f (x k) - f a - fderiv ℝ f a v - Hk k v v / 2‖ ≤ c / 2 * ‖v‖ ^ 2 at hab
  rw [hgrad, zero_apply, sub_zero, Real.norm_eq_abs] at hab
  have hle := (le_abs_self _).trans hab
  have hquad : c * ‖v‖ ^ 2 ≤ Hk k v v := by linarith only [hg, hle]
  have hs := mul_le_mul_of_nonneg_left hquad (sq_nonneg ‖v‖⁻¹)
  have hone : ‖v‖⁻¹ ^ 2 * ‖v‖ ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hv.ne', one_pow]
  have heq : Hk k (w k) (w k) = ‖v‖⁻¹ ^ 2 * Hk k v v := by
    change Hk k (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = _
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [heq]
  calc
    c = ‖v‖⁻¹ ^ 2 * (c * ‖v‖ ^ 2) := by rw [mul_comm c, ← mul_assoc, hone, one_mul]
    _ ≤ ‖v‖⁻¹ ^ 2 * Hk k v v := hs
