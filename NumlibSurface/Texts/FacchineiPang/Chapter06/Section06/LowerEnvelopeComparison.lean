/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.LowerEnvelopeComparison
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An analytic curve selection reduction of the compact subanalytic comparison
-/

open Set

namespace FacchineiPang.Chapter06

/-- **Theorem 6.6.3** of [facchinei2003finite] follows from analytic curve
selection in the positive planar fiber-minimum graph. This reduction uses
only compactness and continuity of the original data. -/
theorem theorem_6_6_3_of_lowerEnvelope_analyticCurve {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hzero : ∀ x ∈ X, φ x = 0 → ψ x = 0)
    (hcurve : (0, 0) ∈ closure {p : ℝ × ℝ | p ∈ powerComparisonLowerEnvelope X φ ψ ∧ 0 < p.1} →
      ∃ ε > (0 : ℝ), ∃ σ τ : ℝ → ℝ,
        AnalyticOnNhd ℝ σ (Icc 0 ε) ∧ AnalyticOnNhd ℝ τ (Icc 0 ε) ∧ σ 0 = 0 ∧ τ 0 = 0 ∧
        ∀ t ∈ Ioc 0 ε, (σ t, τ t) ∈ powerComparisonLowerEnvelope X φ ψ ∧ 0 < σ t) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ X, ρ * |ψ x| ^ N ≤ |φ x| :=
  exists_compact_power_comparison_of_lowerEnvelope_analyticCurve hX hφ hψ hzero hcurve

end FacchineiPang.Chapter06
