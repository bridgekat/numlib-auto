/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Division.NativePreparation
import Numlib.Analysis.Analytic.RegularLine
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weierstrass preparation after changing plane coordinates
-/

open Filter Topology

/-- A nonzero vector in the real plane can be chosen as the vertical direction of
an invertible linear coordinate system. -/
theorem ContinuousLinearEquiv.exists_plane_chart_with_vertical {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ t : ℝ, e (0, t) = t • v := by
  let u : ℝ × ℝ := (-v.2, v.1)
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have hL (q : ℝ × ℝ) : L q = q.1 • u + q.2 • v := rfl
  have hv' : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
    intro h
    have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.2]
    have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1]
    exact hv (Prod.ext h₁ h₂)
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro q hq
    rw [hL] at hq
    have h₁ : q.1 * (-v.2) + q.2 * v.1 = 0 := congrArg Prod.fst hq
    have h₂ : q.1 * v.1 + q.2 * v.2 = 0 := congrArg Prod.snd hq
    have hq₁ : q.1 * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      linear_combination -v.2 * h₁ + v.1 * h₂
    have hq₂ : q.2 * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      linear_combination v.1 * h₁ + v.2 * h₂
    exact Prod.ext ((mul_eq_zero.mp hq₁).resolve_right hv')
      ((mul_eq_zero.mp hq₂).resolve_right hv')
  refine ⟨(LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv, fun t => ?_⟩
  change L (0, t) = t • v
  simp [hL]

/-- A nonzero real analytic plane germ vanishing at its center has a distinguished
polynomial zero set after an invertible affine change of coordinates. -/
theorem AnalyticAt.exists_prepared_plane_zero_germ {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : AnalyticAt ℝ f x) (hzero : f x = 0) (h : ¬ f =ᶠ[𝓝 x] 0) :
    ∃ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (d : ℕ) (a : ℕ → ℝ → ℝ),
      0 < d ∧ (∀ j, AnalyticAt ℝ (a j) 0) ∧ (∀ j < d, a j 0 = 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), f (x + e z) = 0 ↔
        z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j = 0 := by
  obtain ⟨v, hv, d, hd⟩ := hf.exists_line_analyticOrderAt_eq_nat h hzero
  obtain ⟨e, he⟩ := ContinuousLinearEquiv.exists_plane_chart_with_vertical hv
  let g (z : ℝ × ℝ) := f (x + e z)
  have hg : AnalyticAt ℝ g 0 :=
    hf.fun_comp_of_eq (analyticAt_const.add (e.toContinuousLinearMap.analyticAt _))
      (by simp)
  have hd' : analyticOrderAt (fun t : ℝ => g (0, t)) 0 = d := by
    simpa only [g, he] using hd
  obtain ⟨u, a, hu, hu₀, ha, ha₀, hEq⟩ := hg.exists_weierstrass_preparation_plane hd'
  have hd₀ : 0 < d := by
    by_contra! hn
    have heq := hEq.self_of_nhds
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hn
    have hx0 : e (0, 0) = 0 := map_zero e
    exact hu₀ (by simpa [g, hx0, hzero, hd0] using heq.symm)
  have hu_ne : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), u z ≠ 0 :=
    hu.continuousAt.eventually_ne hu₀
  refine ⟨e, d, a, hd₀, ha, ha₀, ?_⟩
  filter_upwards [hEq, hu_ne] with z hz hne
  change g z = 0 ↔ _
  rw [hz, mul_eq_zero, or_iff_right hne]
