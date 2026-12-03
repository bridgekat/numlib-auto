/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Smoothing.PlusUniform

/-!
# Uniform-density examples of positive-part smoothing
-/

open Smoothing

namespace FacchineiPang.Chapter11

/-- Example 11.8.11(c) in [facchinei2003finite]. The Huber–Pinar–Zenios
density is uniform on the unit interval starting at zero. -/
theorem example_11_8_11_c {ε : ℝ} (hε : 0 < ε) :
    IsPlusSmoothingDensity (unitIntervalDensity 0) ∧
      ∀ x : ℝ, plus (unitIntervalDensity 0) ε x =
        if x < 0 then 0 else if x ≤ ε then x ^ 2 / (2 * ε) else x - ε / 2 := by
  refine ⟨isPlusSmoothingDensity_unitIntervalDensity 0, fun x => ?_⟩
  rw [plus_unitIntervalDensity 0 hε]
  simp only [zero_add, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  by_cases hx : x < 0
  · have ht : x / ε < 0 := (div_lt_iff₀ hε).mpr (by simpa only [zero_mul] using hx)
    rw [ite_eq_left hx, min_eq_right (ht.le.trans zero_le_one), max_eq_left ht.le]
    ring
  · have h₀ : 0 ≤ x / ε := div_nonneg (le_of_not_gt hx) hε.le
    rw [ite_eq_right hx]
    by_cases hxε : x ≤ ε
    · have h₁ : x / ε ≤ 1 := (div_le_one hε).mpr hxε
      rw [ite_eq_left hxε, min_eq_right h₁, max_eq_right h₀]
      field_simp
      ring
    · rw [ite_eq_right hxε, min_eq_left ((one_le_div hε).mpr (le_of_not_ge hxε)),
        max_eq_right zero_le_one]
      ring

/-- Example 11.8.11(d) in [facchinei2003finite]. The Zang density is uniform
on the unit interval centered at zero. -/
theorem example_11_8_11_d {ε : ℝ} (hε : 0 < ε) :
    IsPlusSmoothingDensity (unitIntervalDensity (-(1 / 2))) ∧
      ∀ x : ℝ, plus (unitIntervalDensity (-(1 / 2))) ε x =
        if x < -ε / 2 then 0
        else if x ≤ ε / 2 then (x + ε / 2) ^ 2 / (2 * ε) else x := by
  refine ⟨isPlusSmoothingDensity_unitIntervalDensity (-(1 / 2)), fun x => ?_⟩
  rw [plus_unitIntervalDensity (-(1 / 2)) hε]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  by_cases hx : x < -ε / 2
  · have h₀ : x / ε ≤ -(1 / 2) := (div_le_iff₀ hε).mpr (by linarith only [hx])
    rw [ite_eq_left hx, min_eq_right (h₀.trans (by norm_num)), max_eq_left h₀]
    ring
  · have h₀ : -(1 / 2) ≤ x / ε := (le_div_iff₀ hε).mpr (by linarith only [le_of_not_gt hx])
    rw [ite_eq_right hx]
    by_cases hxε : x ≤ ε / 2
    · have h₁ : x / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith only [hxε])
      rw [ite_eq_left hxε, min_eq_right h₁, max_eq_right h₀]
      field_simp
      ring
    · have h₁ : 1 / 2 ≤ x / ε := (le_div_iff₀ hε).mpr (by linarith only [le_of_not_ge hxε])
      rw [ite_eq_right hxε, min_eq_left h₁, max_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
      ring

/-- The density in Example 11.8.11(c) of [facchinei2003finite] gives a
counterexample to the unconditional twice differentiable assertion printed
in Proposition 11.8.10(a). -/
theorem proposition_11_8_10_a_discontinuous_density_counterexample :
    IsPlusSmoothingDensity (unitIntervalDensity 0) ∧
      ¬ ContDiff ℝ 2 (plus (unitIntervalDensity 0) 1) :=
  ⟨isPlusSmoothingDensity_unitIntervalDensity 0, not_contDiff_two_plus_unitIntervalDensity_zero⟩

end FacchineiPang.Chapter11
