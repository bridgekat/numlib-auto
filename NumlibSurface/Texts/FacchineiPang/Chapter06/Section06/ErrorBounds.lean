/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.CompactSubanalyticComparison
import Numlib.Analysis.Convex.Extremum.CompactErrorBound

/-!
# Power comparisons and Hölderian bounds

The algebraic implication in Corollary 6.6.4 and the globalization step of
Corollary 6.6.5 of [facchinei2003finite] apply once a compact comparison
or a compact-set error bound is available.
-/

open Bornology ErrorBound Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

/-- The compact power comparison in **Theorem 6.6.3** of
[facchinei2003finite]. Subanalyticity of the continuous scalar graphs
is required at each point of the graph. -/
theorem theorem_6_6_3 {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφs : ∀ z ∈ X.graphOn φ, IsSubanalyticAt (X.graphOn φ) z)
    (hψs : ∀ z ∈ X.graphOn ψ, IsSubanalyticAt (X.graphOn ψ) z)
    (hzero : ∀ x ∈ X, φ x = 0 → ψ x = 0) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ X, ρ * |ψ x| ^ N ≤ |φ x| := by
  have hφc : IsCompact (X.graphOn φ) :=
    hX.image_of_continuousOn (continuousOn_id.prodMk hφ)
  have hψc : IsCompact (X.graphOn ψ) :=
    hX.image_of_continuousOn (continuousOn_id.prodMk hψ)
  exact exists_compact_power_comparison_subanalytic_graphOn hX hφ hψ
    (hφc.isClosed.isSubanalytic_iff.mpr hφs) (hψc.isClosed.isSubanalytic_iff.mpr hψs) hzero

/-- The two-sided conclusion of **Theorem 6.6.3** of
[facchinei2003finite] when the scalar functions have the same zeros. -/
theorem theorem_6_6_3_equiv {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφs : ∀ z ∈ X.graphOn φ, IsSubanalyticAt (X.graphOn φ) z)
    (hψs : ∀ z ∈ X.graphOn ψ, IsSubanalyticAt (X.graphOn ψ) z)
    (hzero : ∀ x ∈ X, φ x = 0 ↔ ψ x = 0) :
    ∃ ρ₁ > (0 : ℝ), ∃ ρ₂ > (0 : ℝ), ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      ∀ x ∈ X, ρ₁ * |ψ x| ^ N₁ ≤ |φ x| ∧ |φ x| ≤ ρ₂ * |ψ x| ^ (1 / (N₂ : ℝ)) := by
  obtain ⟨ρ, hρ, N, hN, hlow⟩ := theorem_6_6_3 hX hφ hψ hφs hψs
    (fun x hx => (hzero x hx).mp)
  obtain ⟨σ, hσ, M, hM, hhigh⟩ := theorem_6_6_3 hX hψ hφ hψs hφs
    (fun x hx => (hzero x hx).mpr)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨ρ, hρ, σ⁻¹ ^ ((M : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.mpr hσ) _,
    N, M, hN, hM, fun x hx => ⟨hlow x hx, ?_⟩⟩
  have hb : |φ x| ^ M ≤ |ψ x| / σ :=
    (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hhigh x hx)
  rw [← Real.rpow_natCast] at hb
  have h' := (Real.le_rpow_inv_iff_of_pos (abs_nonneg (φ x))
    (div_nonneg (abs_nonneg (ψ x)) hσ.le) hMr).mpr hb
  rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg (ψ x)) (inv_nonneg.mpr hσ.le), mul_comm] at h'
  simpa only [one_div] using h'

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
