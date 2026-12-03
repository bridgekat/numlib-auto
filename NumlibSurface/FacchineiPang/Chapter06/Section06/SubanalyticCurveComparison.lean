/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.Analytic.SubanalyticGraphs
import NumlibSurface.FacchineiPang.Chapter06.Section06.LowerEnvelopeComparison

/-!
# Compact subanalytic comparison from planar curve selection
-/

open Bornology RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 6.6.3** of [facchinei2003finite] follows from bounded
subanalytic complementation and analytic curve selection in the plane.
The hypotheses on scalar subanalytic graphs use the source's point-of-graph
formulation. -/
theorem theorem_6_6_3_of_analyticCurveSelection {X : Set E} {φ ψ : E → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφs : ∀ z ∈ (fun x ↦ (x, φ x)) '' X, IsSubanalyticAt ((fun x ↦ (x, φ x)) '' X) z)
    (hψs : ∀ z ∈ (fun x ↦ (x, ψ x)) '' X, IsSubanalyticAt ((fun x ↦ (x, ψ x)) '' X) z)
    (hzero : ∀ x ∈ X, φ x = 0 → ψ x = 0)
    (hcomp : ∀ Q : Set (ℝ × ℝ), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ)
    (hselect : ∀ A : Set (ℝ × ℝ), IsSubanalytic A →
      (0, 0) ∈ closure A → (0, 0) ∉ A →
      ∃ ε > (0 : ℝ), ∃ σ τ : ℝ → ℝ,
        AnalyticOnNhd ℝ σ (Icc 0 ε) ∧ AnalyticOnNhd ℝ τ (Icc 0 ε) ∧ σ 0 = 0 ∧ τ 0 = 0 ∧
        ∀ t ∈ Ioc 0 ε, (σ t, τ t) ∈ A) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ X, ρ * |ψ x| ^ N ≤ |φ x| := by
  have hφc := (hX.image_of_continuousOn (continuousOn_id.prodMk hφ)).isClosed
  have hψc := (hX.image_of_continuousOn (continuousOn_id.prodMk hψ)).isClosed
  have hEnv := isSubanalytic_powerComparisonLowerEnvelope_of_complement hX hφ hψ
    (hφc.isSubanalytic_iff.mpr hφs) (hψc.isSubanalytic_iff.mpr hψs) hcomp
  have hpos : IsSubanalytic {p : ℝ × ℝ | 0 < p.1} :=
    (isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst).isSubanalytic
  apply theorem_6_6_3_of_lowerEnvelope_analyticCurve hX hφ hψ hzero
  intro hOrigin
  exact hselect _ (hEnv.inter hpos) hOrigin (fun he ↦ lt_irrefl (0 : ℝ) he.2)

/-- The two-sided conclusion of **Theorem 6.6.3** of [facchinei2003finite]
follows with the same planar analytic geometry hypotheses when the zeros agree. -/
theorem theorem_6_6_3_equiv_of_analyticCurveSelection {X : Set E} {φ ψ : E → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφs : ∀ z ∈ (fun x ↦ (x, φ x)) '' X, IsSubanalyticAt ((fun x ↦ (x, φ x)) '' X) z)
    (hψs : ∀ z ∈ (fun x ↦ (x, ψ x)) '' X, IsSubanalyticAt ((fun x ↦ (x, ψ x)) '' X) z)
    (hzero : ∀ x ∈ X, φ x = 0 ↔ ψ x = 0)
    (hcomp : ∀ Q : Set (ℝ × ℝ), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ)
    (hselect : ∀ A : Set (ℝ × ℝ), IsSubanalytic A →
      (0, 0) ∈ closure A → (0, 0) ∉ A →
      ∃ ε > (0 : ℝ), ∃ σ τ : ℝ → ℝ,
        AnalyticOnNhd ℝ σ (Icc 0 ε) ∧ AnalyticOnNhd ℝ τ (Icc 0 ε) ∧ σ 0 = 0 ∧ τ 0 = 0 ∧
        ∀ t ∈ Ioc 0 ε, (σ t, τ t) ∈ A) :
    ∃ ρ₁ > (0 : ℝ), ∃ ρ₂ > (0 : ℝ), ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      ∀ x ∈ X, ρ₁ * |ψ x| ^ N₁ ≤ |φ x| ∧ |φ x| ≤ ρ₂ * |ψ x| ^ (1 / (N₂ : ℝ)) := by
  obtain ⟨ρ, hρ, N, hN, hlow⟩ := theorem_6_6_3_of_analyticCurveSelection hX hφ hψ hφs hψs
    (fun x hx ↦ (hzero x hx).mp) hcomp hselect
  obtain ⟨σ, hσ, M, hM, hhigh⟩ := theorem_6_6_3_of_analyticCurveSelection hX hψ hφ hψs hφs
    (fun x hx ↦ (hzero x hx).mpr) hcomp hselect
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
