/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Numlib.Optimization.Optimality.ActiveIdentification

/-!
# Identification functions from residual bounds

A power error bound gives an identification function after composing
the residual with a transform that approaches zero more slowly.
-/

open Filter Metric Set
open scoped Topology

namespace Optimization

variable {X M : Type*} [MetricSpace X] [MetricSpace M]

/-- A continuous transform that dominates the power in a local residual
estimate supplies an identification function. -/
theorem identification_of_power_bound {a : X} {A : Set M} {r : X × M → ℝ}
    (hA : IsClosed A) (hne : A.Nonempty) (hr : Continuous r) (hr₀ : ∀ z, 0 ≤ r z)
    (hrZ : ∀ m ∈ A, r (a, m) = 0) {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ)
    (hbound : ∀ z, primalMultiplierDistance a A z ≤ ε →
      primalMultiplierDistance a A z ≤ c * r z ^ γ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ₀ : φ 0 = 0)
    (hφpos : ∀ t ≥ 0, 0 ≤ φ t)
    (hRate : Tendsto (fun t ↦ φ t / t ^ γ) (𝓝[>] 0) atTop) :
    IsIdentificationFunction a A (φ ∘ r) := by
  refine ⟨hφ.comp hr, fun z ↦ hφpos _ (hr₀ z), fun m hm ↦ by simp [hrZ m hm, hφ₀], ?_⟩
  intro m hm
  let Z : Set (X × M) := {a} ×ˢ A
  have hdCont : Continuous (primalMultiplierDistance a A) :=
    (continuous_fst.dist continuous_const).add ((continuous_infDist_pt A).comp continuous_snd)
  have hd0 : primalMultiplierDistance a A (a, m) = 0 := by
    simp [primalMultiplierDistance, infDist_zero_of_mem hm]
  have hx : ∀ᶠ z in 𝓝[Zᶜ] (a, m), primalMultiplierDistance a A z ≤ ε := by
    have h : ∀ᶠ z in 𝓝 (a, m), primalMultiplierDistance a A z < ε :=
      hdCont.continuousAt.eventually (gt_mem_nhds (hd0 ▸ hε))
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ hz ↦ hz.le
  have hD : ∀ᶠ z in 𝓝[Zᶜ] (a, m), 0 < primalMultiplierDistance a A z := by
    filter_upwards [self_mem_nhdsWithin (a := (a, m)) (s := Zᶜ)] with z hz
    by_contra! hh
    have hd₁ : dist z.1 a = 0 := le_antisymm
      ((le_add_of_nonneg_right infDist_nonneg).trans hh) dist_nonneg
    have hd₂ : infDist z.2 A = 0 := le_antisymm
      ((le_add_of_nonneg_left dist_nonneg).trans hh) infDist_nonneg
    exact hz ⟨dist_eq_zero.mp hd₁, (hA.mem_iff_infDist_zero hne).mpr hd₂⟩
  have hrPos : ∀ᶠ z in 𝓝[Zᶜ] (a, m), 0 < r z := by
    filter_upwards [hx, hD] with z hz hdz
    by_contra! hn
    have he : r z = 0 := le_antisymm hn (hr₀ z)
    have hh := hbound z hz
    rw [he, Real.zero_rpow hγ.ne', mul_zero] at hh
    exact hdz.not_ge hh
  have hrLim : Tendsto r (𝓝[Zᶜ] (a, m)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hrPos⟩
    have h := hr.continuousAt (x := (a, m))
    rw [ContinuousAt, hrZ m hm] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hLim := (hRate.comp hrLim).atTop_div_const hc
  refine tendsto_atTop_mono' _ ?_ hLim
  filter_upwards [hx, hD, hrPos] with z hz hdz hrz
  change (φ (r z) / r z ^ γ) / c ≤ φ (r z) / primalMultiplierDistance a A z
  rw [div_div, mul_comm (r z ^ γ) c]
  exact div_le_div_of_nonneg_left (hφpos _ hrz.le) hdz (hbound z hz)

/-- The square root of a residual with a local linear error bound
identifies the reference fiber. -/
theorem identification_sqrt_of_linear_bound {a : X} {A : Set M} {r : X × M → ℝ}
    (hA : IsClosed A) (hne : A.Nonempty) (hr : Continuous r) (hr₀ : ∀ z, 0 ≤ r z)
    (hrZ : ∀ m ∈ A, r (a, m) = 0) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hb : ∀ z, primalMultiplierDistance a A z ≤ ε →
      primalMultiplierDistance a A z ≤ c * r z) :
    IsIdentificationFunction a A (fun z ↦ √(r z)) := by
  apply identification_of_power_bound hA hne hr hr₀ hrZ hc hε zero_lt_one
    (by simpa only [Real.rpow_one] using hb) Real.continuous_sqrt Real.sqrt_zero
    (fun _ _ ↦ Real.sqrt_nonneg _)
  refine (tendsto_rpow_neg_nhdsGT_zero (y := -(1 / 2 : ℝ)) (by norm_num)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have hp : 0 < t := ht
  rw [Real.rpow_neg hp.le, Real.sqrt_eq_rpow, Real.rpow_one, inv_eq_one_div]
  apply (div_eq_div_iff (Real.rpow_pos_of_pos hp _).ne' hp.ne').mpr
  rw [one_mul, ← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Real.rpow_one]

/-- A logarithmic threshold, equal to zero at zero, to the inverse
negative logarithm below the cutoff, and constant above it. -/
noncomputable def logIdentificationScale (t : ℝ) : ℝ :=
  -(Real.log (min (max 0 t) (9 / 10)))⁻¹

private theorem continuous_logIdentificationScale : Continuous logIdentificationScale := by
  have hbase : ContinuousOn (fun t : ℝ ↦ -(Real.log t)⁻¹) (Icc 0 (9 / 10)) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    by_cases hz : t = 0
    · subst t
      apply continuousAt_iff_punctured_nhds.mpr
      simpa only [Real.log_zero, inv_zero, neg_zero, Function.comp_apply] using
        (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero).neg
    · have hlt : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      have hlt' : t < 1 := ht.2.trans_lt (by norm_num)
      exact ((Real.continuousAt_log hz).inv₀ (Real.log_neg hlt hlt').ne).neg
  have hclamp : Continuous (fun t : ℝ ↦ min (max 0 t) (9 / 10)) :=
    (continuous_const.max continuous_id).min continuous_const
  exact hbase.comp_continuous hclamp (fun _ ↦
    ⟨le_min (le_max_left _ _) (by norm_num), min_le_right _ _⟩)

/-- The cutoff logarithmic transform identifies the reference fiber
under any local positive-power residual error bound. -/
theorem identification_log_of_holder_bound {a : X} {A : Set M} {r : X × M → ℝ}
    (hA : IsClosed A) (hne : A.Nonempty) (hr : Continuous r) (hr₀ : ∀ z, 0 ≤ r z)
    (hrZ : ∀ m ∈ A, r (a, m) = 0) {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ)
    (hb : ∀ z, primalMultiplierDistance a A z ≤ ε →
      primalMultiplierDistance a A z ≤ c * r z ^ γ) :
    IsIdentificationFunction a A (logIdentificationScale ∘ r) := by
  apply identification_of_power_bound hA hne hr hr₀ hrZ hc hε hγ hb
    continuous_logIdentificationScale (by norm_num [logIdentificationScale])
  · intro t _
    have ht : 0 ≤ min (max 0 t) (9 / 10) := le_min (le_max_left _ _) (by norm_num)
    have ht' : min (max 0 t) (9 / 10) ≤ 1 := (min_le_right _ _).trans (by norm_num)
    unfold logIdentificationScale
    exact neg_nonneg.mpr (inv_nonpos.mpr (Real.log_nonpos ht ht'))
  · have hlim : Tendsto (fun t : ℝ ↦ -(Real.log t * t ^ γ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [neg_zero] using (tendsto_log_mul_rpow_nhdsGT_zero hγ).neg
      · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 9 / 10)).filter_mono nhdsWithin_le_nhds]
          with t ht ht'
        exact neg_pos.mpr (mul_neg_of_neg_of_pos (Real.log_neg ht (ht'.trans (by norm_num)))
          (Real.rpow_pos_of_pos ht γ))
    refine hlim.inv_tendsto_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 9 / 10)).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    change (-(Real.log t * t ^ γ))⁻¹ = logIdentificationScale t / t ^ γ
    rw [logIdentificationScale, max_eq_right ht.le, min_eq_left ht'.le, inv_neg, mul_inv_rev,
      div_eq_mul_inv]
    ring

end Optimization
