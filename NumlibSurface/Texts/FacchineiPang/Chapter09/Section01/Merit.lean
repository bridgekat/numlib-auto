/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.UniformNear
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Basic
import Numlib.Optimization.FischerBurmeister.Differential
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Complementarity merit functions

Source: [facchinei2003finite], Volume II, §9.1.
-/

open Bornology Set Complementarity Numlib.Optimization

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Proposition 9.1.1. A smooth C-function residual has a singular Jacobian
at a degenerate solution of the NCP. -/
theorem proposition_9_1_1 {ψ : ℝ × ℝ → ℝ} (hψ : IsComplementarityFunction ψ)
    (hψd : ContDiff ℝ 1 ψ) {F : E → E} (hF : ContDiff ℝ 1 F) {a : E}
    (ha : Chapter01.definition_1_1_5 F a ∧ ∃ i, a i = 0 ∧ F a i = 0) :
    ¬ IsUnit (fderiv ℝ (euclideanResidual ψ F) a) := by
  obtain ⟨i, hi, hFi⟩ := ha.2
  exact hψ.not_isUnit_fderiv_euclideanResidual hF.contDiffAt hψd hi hFi

/-- Lemma 9.1.3. Componentwise comparison of the FB and minimum residuals. -/
theorem lemma_9_1_3 (a b : ℝ) :
    2 / (2 + √(2 : ℝ)) * |min a b| ≤ |fischerBurmeister a b| ∧
      |fischerBurmeister a b| ≤ (2 + √(2 : ℝ)) * |min a b| :=
  abs_fischerBurmeister_bounds_min a b

private theorem sqrt_two_gap_pos : 0 < 3 - 2 * √(2 : ℝ) := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  nlinarith [sq_nonneg (√(2 : ℝ) - 3 / 2)]

/-- Proposition 9.1.6. The diagonal coefficients are nonpositive, bounded
and separated from the origin. Both weighted coefficients have the sign
opposite to the scalar residual. -/
theorem proposition_9_1_6 {p c : ℝ × ℝ} (hc : IsFischerBurmeisterWeights p c) :
    let r := fischerBurmeister p.1 p.2
    c.1 ≤ 0 ∧ c.2 ≤ 0 ∧ max |c.1| |c.2| ≤ 2 ∧
      0 < 3 - 2 * √(2 : ℝ) ∧ 3 - 2 * √(2 : ℝ) ≤ c.1 ^ 2 + c.2 ^ 2 ∧
      (∀ w, w = c.1 ∨ w = c.2 →
        (0 < w * r ↔ r < 0) ∧ (w * r = 0 ↔ r = 0) ∧ (w * r < 0 ↔ 0 < r)) ∧
      (3 - 2 * √(2 : ℝ)) * r ^ 2 ≤ (c.1 * r) ^ 2 + (c.2 * r) ^ 2 := by
  obtain ⟨hc₁, hc₂, hmax, hsq⟩ := hc.bounds
  refine ⟨hc₁, hc₂, hmax, sqrt_two_gap_pos, hsq, fun _ hw ↦ hc.weighted_sign hw, ?_⟩
  calc
    _ ≤ (c.1 ^ 2 + c.2 ^ 2) * fischerBurmeister p.1 p.2 ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = _ := by ring

/-- The weighted conclusions of Proposition 9.1.6 allow the first and
second diagonal entries to be chosen independently. -/
theorem proposition_9_1_6_independent {p c e : ℝ × ℝ}
    (hc : IsFischerBurmeisterWeights p c) (he : IsFischerBurmeisterWeights p e) :
    let r := fischerBurmeister p.1 p.2
    let v := c.1 * r
    let z := e.2 * r
    (0 < z → 0 < v) ∧ (0 < v → r < 0) ∧
    (z = 0 → v = 0) ∧ (v = 0 → r = 0) ∧
    (z < 0 → v < 0) ∧ (v < 0 → 0 < r) ∧
    (3 - 2 * √(2 : ℝ)) * r ^ 2 ≤ z ^ 2 + v ^ 2 := by
  have hv := hc.weighted_sign (Or.inl rfl)
  have hz := he.weighted_sign (Or.inr rfl)
  refine ⟨hv.1.mpr ∘ hz.1.mp, hv.1.mp, hv.2.1.mpr ∘ hz.2.1.mp, hv.2.1.mp,
    hv.2.2.mpr ∘ hz.2.2.mp, hv.2.2.mp, ?_⟩
  by_cases hp : p = 0
  · subst p
    simp [fischerBurmeister]
  · rw [he.2 hp, ← hc.2 hp, add_comm]
    exact (proposition_9_1_6 hc).2.2.2.2.2.2

/-- Lemma 9.1.7. A derivative bounded at the centers and uniformly
continuous near them gives uniform continuity of the field near them. -/
theorem lemma_9_1_7 {F : E → E} {xs : ℕ → E} (hF : Differentiable ℝ F)
    (hD : UniformlyContinuousNearSet (fderiv ℝ F) (range xs))
    (hB : IsBounded (fderiv ℝ F '' range xs)) :
    UniformlyContinuousNearSet F (range xs) :=
  UniformlyContinuousNearSet.of_fderiv hF hD hB

end FacchineiPang.Chapter09
