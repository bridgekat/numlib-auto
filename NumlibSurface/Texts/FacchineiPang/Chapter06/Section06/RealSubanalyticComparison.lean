/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.Analytic.RealSubanalyticComparison

/-!
# Compact subanalytic comparison on a real domain
-/

open RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

/-- The one-sided comparison in **Theorem 6.6.3** of [facchinei2003finite]
for continuous subanalytic functions on a compact subset of the real line. -/
theorem theorem_6_6_3_real {X : Set ℝ} {φ ψ : ℝ → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφs : ∀ z ∈ X.graphOn φ, IsSubanalyticAt (X.graphOn φ) z)
    (hψs : ∀ z ∈ X.graphOn ψ, IsSubanalyticAt (X.graphOn ψ) z)
    (hzero : ∀ x ∈ X, φ x = 0 → ψ x = 0) :
    ∃ ρ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ X, ρ * |ψ x| ^ n ≤ |φ x| := by
  have hφcl : IsClosed (X.graphOn φ) :=
    (hX.image_of_continuousOn (continuousOn_id.prodMk hφ)).isClosed
  have hψcl : IsClosed (X.graphOn ψ) :=
    (hX.image_of_continuousOn (continuousOn_id.prodMk hψ)).isClosed
  exact exists_compact_power_comparison_of_subanalytic_graphOn_real hX hφ hψ
    (hφcl.isSubanalytic_iff.mpr hφs) (hψcl.isSubanalytic_iff.mpr hψs) hzero

/-- Equal zeros give both inequalities in **Theorem 6.6.3** on a compact
subset of the real line. -/
theorem theorem_6_6_3_equiv_real {X : Set ℝ} {φ ψ : ℝ → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφs : ∀ z ∈ X.graphOn φ, IsSubanalyticAt (X.graphOn φ) z)
    (hψs : ∀ z ∈ X.graphOn ψ, IsSubanalyticAt (X.graphOn ψ) z)
    (hzero : ∀ x ∈ X, φ x = 0 ↔ ψ x = 0) :
    ∃ ρ₁ > (0 : ℝ), ∃ ρ₂ > (0 : ℝ), ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      ∀ x ∈ X, ρ₁ * |ψ x| ^ n ≤ |φ x| ∧ |φ x| ≤ ρ₂ * |ψ x| ^ (1 / (m : ℝ)) := by
  obtain ⟨ρ, hρ, n, hn, hlow⟩ := theorem_6_6_3_real hX hφ hψ hφs hψs
    (fun x hx => (hzero x hx).mp)
  obtain ⟨σ, hσ, m, hm, hhigh⟩ := theorem_6_6_3_real hX hψ hφ hψs hφs
    (fun x hx => (hzero x hx).mpr)
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨ρ, hρ, σ⁻¹ ^ ((m : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.mpr hσ) _,
    n, m, hn, hm, fun x hx => ⟨hlow x hx, ?_⟩⟩
  have hb : |φ x| ^ m ≤ |ψ x| / σ :=
    (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hhigh x hx)
  rw [← Real.rpow_natCast] at hb
  have h' := (Real.le_rpow_inv_iff_of_pos (abs_nonneg (φ x))
    (div_nonneg (abs_nonneg (ψ x)) hσ.le) hmr).mpr hb
  rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg (ψ x)) (inv_nonneg.mpr hσ.le), mul_comm] at h'
  simpa only [one_div] using h'

end FacchineiPang.Chapter06
