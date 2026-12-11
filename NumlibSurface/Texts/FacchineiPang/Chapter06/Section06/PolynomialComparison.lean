/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PolynomialLowerEnvelope

/-!
# Compact power comparison for polynomial sign descriptions
-/

open RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The compact power comparison of **Theorem 6.6.3** of [facchinei2003finite]
for two scalar graphs given by finite polynomial sign descriptions. -/
theorem theorem_6_6_3_of_polynomial_graphOn {X : Set E} {φ ψ : E → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (X.graphOn φ))
    (hψP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (X.graphOn ψ))
    (hzero : ∀ x ∈ X, φ x = 0 → ψ x = 0) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ X, ρ * |ψ x| ^ N ≤ |φ x| :=
  exists_compact_power_comparison_of_polynomial_graphOn hX hφ hψ hφP hψP hzero

/-- The two-sided compact power comparison of **Theorem 6.6.3** of [facchinei2003finite]
for scalar graphs given by finite polynomial sign descriptions and agreeing zero sets. -/
theorem theorem_6_6_3_equiv_of_polynomial_graphOn {X : Set E} {φ ψ : E → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (X.graphOn φ))
    (hψP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (X.graphOn ψ))
    (hzero : ∀ x ∈ X, φ x = 0 ↔ ψ x = 0) :
    ∃ ρ₁ > (0 : ℝ), ∃ ρ₂ > (0 : ℝ), ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      ∀ x ∈ X, ρ₁ * |ψ x| ^ N₁ ≤ |φ x| ∧ |φ x| ≤ ρ₂ * |ψ x| ^ (1 / (N₂ : ℝ)) := by
  obtain ⟨ρ, hρ, N, hN, hlow⟩ := theorem_6_6_3_of_polynomial_graphOn hX hφ hψ hφP hψP
    (fun x hx ↦ (hzero x hx).mp)
  obtain ⟨σ, hσ, M, hM, hhigh⟩ := theorem_6_6_3_of_polynomial_graphOn hX hψ hφ hψP hφP
    (fun x hx ↦ (hzero x hx).mpr)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨ρ, hρ, σ⁻¹ ^ ((M : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.mpr hσ) _,
    N, M, hN, hM, fun x hx ↦ ⟨hlow x hx, ?_⟩⟩
  have hb : |φ x| ^ M ≤ |ψ x| / σ :=
    (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hhigh x hx)
  rw [← Real.rpow_natCast] at hb
  have h' := (Real.le_rpow_inv_iff_of_pos (abs_nonneg (φ x))
    (div_nonneg (abs_nonneg (ψ x)) hσ.le) hMr).mpr hb
  rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg (ψ x)) (inv_nonneg.mpr hσ.le), mul_comm] at h'
  simpa only [one_div] using h'

end FacchineiPang.Chapter06
