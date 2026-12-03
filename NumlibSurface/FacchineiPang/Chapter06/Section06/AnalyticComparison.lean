/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.Analytic.PowerComparison

/-!
# A one-dimensional analytic case of the compact power comparison
-/

open Set

namespace FacchineiPang.Chapter06

/-- The real analytic case on the line of **Theorem 6.6.3** of
[facchinei2003finite]. The test set only needs compactness. -/
theorem theorem_6_6_3_analytic_real {S : Set ℝ} {f g : ℝ → ℝ}
    (hS : IsCompact S) (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (hzero : ∀ x ∈ S, f x = 0 → g x = 0) :
    ∃ ρ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, ρ * |g x| ^ n ≤ |f x| :=
  exists_compact_power_comparison_of_analyticOnNhd_real hS hf hg hzero

/-- The two-sided conclusion of **Theorem 6.6.3** of [facchinei2003finite]
when the functions are real analytic on the line and their zeros agree. -/
theorem theorem_6_6_3_analytic_real_equiv {S : Set ℝ} {f g : ℝ → ℝ}
    (hS : IsCompact S) (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (hzero : ∀ x ∈ S, f x = 0 ↔ g x = 0) :
    ∃ ρ₁ > (0 : ℝ), ∃ ρ₂ > (0 : ℝ), ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      ∀ x ∈ S, ρ₁ * |g x| ^ N₁ ≤ |f x| ∧ |f x| ≤ ρ₂ * |g x| ^ (1 / (N₂ : ℝ)) := by
  obtain ⟨ρ, hρ, N, hN, hlow⟩ :=
    theorem_6_6_3_analytic_real hS hf hg fun x hx ↦ (hzero x hx).mp
  obtain ⟨σ, hσ, M, hM, hhigh⟩ :=
    theorem_6_6_3_analytic_real hS hg hf fun x hx ↦ (hzero x hx).mpr
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨ρ, hρ, σ⁻¹ ^ ((M : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.mpr hσ) _,
    N, M, hN, hM, fun x hx ↦ ⟨hlow x hx, ?_⟩⟩
  have hb : |f x| ^ M ≤ |g x| / σ :=
    (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hhigh x hx)
  rw [← Real.rpow_natCast] at hb
  have h' := (Real.le_rpow_inv_iff_of_pos (abs_nonneg (f x))
    (div_nonneg (abs_nonneg (g x)) hσ.le) hMr).mpr hb
  rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg (g x)) (inv_nonneg.mpr hσ.le), mul_comm] at h'
  simpa only [one_div] using h'

end FacchineiPang.Chapter06
