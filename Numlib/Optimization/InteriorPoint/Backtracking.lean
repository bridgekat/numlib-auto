/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Numlib.Optimization.LineSearch.Dini

/-!
# Feasible Armijo tests near a smooth point

Strict differentiability controls the value increment uniformly for trial
segments whose two endpoints approach the base point. A lower bound on
descent and an upper bound on the directions then ensure acceptance.
-/

open Filter Set LineSearch
open scoped Topology

namespace InteriorPoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : Set V} {f : V → ℝ}

/-- Near an interior point where the objective is continuously differentiable,
small trial steps satisfy the feasible Armijo test if the directions are
bounded and their descent is uniformly positive. -/
theorem eventually_feasible_diniArmijo_of_contDiffAt
    {b : V} (hU : IsOpen U) (hb : b ∈ U) (hf : ContDiffAt ℝ 1 f b)
    {γ c B : ℝ} (hγ : γ < 1) (hc : 0 < c) (hB : 0 ≤ B)
    {x d : ℕ → V} {t : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 b)) (ht : Tendsto t atTop (𝓝 0))
    (htn : ∀ᶠ k in atTop, 0 ≤ t k) (hd : ∀ᶠ k in atTop, ‖d k‖ ≤ B)
    (hs : ∀ᶠ k in atTop, c ≤ -fderiv ℝ f (x k) (d k)) :
    ∀ᶠ k in atTop, x k + t k • d k ∈ U ∧ DiniArmijo f γ
      (-fderiv ℝ f (x k) (d k)) (x k) (d k) (t k) := by
  let y (k : ℕ) := x k + t k • d k
  let L := fderiv ℝ f b
  let δ := (1 - γ) * c / (4 * (B + 1))
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hγ) hc) (by positivity)
  have hδB : 2 * δ * B ≤ (1 - γ) * c := by
    have he : δ * (4 * (B + 1)) = (1 - γ) * c :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [he, hδ, mul_nonneg hδ.le hB]
  have hsmall : Tendsto (fun k ↦ t k • d k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl : Tendsto (fun k ↦ t k * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using ht.mul_const B
    refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg (t k • d k)) ?_ hl
    filter_upwards [htn, hd] with k hk hdk
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hdk hk
  have hy : Tendsto y atTop (𝓝 b) := by
    simpa only [add_zero] using hx.add hsmall
  have hD : Tendsto (fun k ↦ fderiv ℝ f (x k) - L) atTop (𝓝 0) := by
    have hl := ((hf.continuousAt_fderiv (by norm_num)).tendsto.comp hx).sub_const L
    simpa only [L, sub_self, Function.comp_def] using hl
  have hDn : Tendsto (fun k ↦ ‖fderiv ℝ f (x k) - L‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hD.norm
  have hDb := hDn.eventually (gt_mem_nhds hδ)
  have hlin := (hf.hasStrictFDerivAt_fderiv (by norm_num)).isLittleO.def hδ
  have hlin' := (hy.prodMk_nhds hx).eventually hlin
  filter_upwards [hy.eventually (hU.mem_nhds hb), htn, hd, hs, hDb, hlin']
    with k hkU hk₀ hkd hks hkD hkL
  refine ⟨hkU, ?_⟩
  have hkL' : ‖f (y k) - f (x k) - L (y k - x k)‖ ≤ δ * ‖y k - x k‖ := hkL
  rw [show y k - x k = t k • d k by change x k + t k • d k - x k = _; abel,
    map_smul, smul_eq_mul, norm_smul] at hkL'
  simp only [Real.norm_eq_abs, abs_of_nonneg hk₀] at hkL'
  have herr : f (y k) - f (x k) - t k * L (d k) ≤ δ * (t k * B) :=
    (le_abs_self _).trans (hkL'.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkd hk₀) hδ.le))
  have hj : ‖(fderiv ℝ f (x k) - L) (d k)‖ ≤ δ * B :=
    ((fderiv ℝ f (x k) - L).le_opNorm _).trans
      (mul_le_mul (by simpa only [norm_zero] using hkD.le) hkd (norm_nonneg _) hδ.le)
  have hj' : L (d k) ≤ fderiv ℝ f (x k) (d k) + δ * B := by
    have hb' := (neg_abs_le ((fderiv ℝ f (x k) - L) (d k))).trans' (neg_le_neg hj)
    rw [sub_apply] at hb'
    linarith only [hb']
  have hmul := mul_le_mul_of_nonneg_left hj' hk₀
  have hnew : 2 * δ * B ≤ (1 - γ) * (-fderiv ℝ f (x k) (d k)) :=
    hδB.trans (mul_le_mul_of_nonneg_left hks (sub_nonneg.mpr hγ.le))
  have hnew' := mul_le_mul_of_nonneg_left hnew hk₀
  change f (y k) ≤ f (x k) - γ * t k * (-fderiv ℝ f (x k) (d k))
  linarith only [herr, hmul, hnew']

end InteriorPoint
