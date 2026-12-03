/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.CompactErrorBound

/-!
# Power comparisons and Hölderian bounds

The algebraic implication in Corollary 6.6.4 and the globalization step of
Corollary 6.6.5 of [facchinei2003finite] apply once a compact comparison
or a compact-set error bound is available.
-/

open Bornology ErrorBound Metric Set

namespace FacchineiPang.Chapter06

variable {E : Type*} [NormedAddCommGroup E] {S T : Set E} {r : E → ℝ}

/-- The positive integer power comparison in the proof of Corollary
6.6.4 yields a Hölderian error bound with the reciprocal exponent. -/
theorem corollary_6_6_4_of_power_comparison {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 0 < N)
    (h : ∀ x ∈ T, ρ * infDist x S ^ N ≤ r x) :
    ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T, infDist x S ≤ C * r x ^ γ := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨(ρ⁻¹) ^ ((N : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.mpr hρ) _, (N : ℝ)⁻¹,
    inv_pos.mpr hNr, fun x hx ↦ ?_⟩
  have hb : infDist x S ^ N ≤ r x / ρ :=
    (le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using h x hx)
  rw [← Real.rpow_natCast] at hb
  have h' := (Real.le_rpow_inv_iff_of_pos infDist_nonneg
    ((Real.rpow_nonneg infDist_nonneg _).trans hb) hNr).mpr hb
  rw [div_eq_mul_inv, Real.mul_rpow (by exact
    (mul_nonneg hρ.le (pow_nonneg infDist_nonneg N)).trans (h x hx))
    (inv_nonneg.mpr hρ.le), mul_comm] at h'
  exact h'

/-- The global extension in Corollary 6.6.5 needs only convexity,
boundedness of the solution set, and compact-set power bounds. -/
theorem corollary_6_6_5_of_compact_bounds [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hne : S.Nonempty) (hS : IsBounded S)
    (hr : IsResidual r S) (hcont : Continuous r) (hcv : ConvexOn ℝ univ r)
    (hlocal : ∀ U : Set E, IsCompact U → ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ),
      ∀ x ∈ U, infDist x S ≤ c * r x ^ γ) :
    ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x, infDist x S ≤ C * (r x + r x ^ γ) :=
  global_of_compact_bounds_of_convexOn hne hS hr hcont hcv hlocal

end FacchineiPang.Chapter06
