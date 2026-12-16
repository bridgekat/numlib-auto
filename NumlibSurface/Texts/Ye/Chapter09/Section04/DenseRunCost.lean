/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.ArithmeticBudget
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseCorrection

/-!
# Ye, Section 9.4.3: Arithmetic count for the dense reduced phases

The inner iteration uses a counted midpoint trace and a counted final
candidate calculation. The width-to-tolerance ratio gives a uniform
cost across outer objective gaps.
-/

open Matrix WithLp

namespace Ye

/-- **§9.4.3** of [ye1997interior]. The reduced phase counts its
bisection, final shifted solves, column scan, and model comparison. -/
noncomputable def indefiniteQpDenseReducedPhaseCost {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ) (g v y : Fin r → ℝ) (α upper η : ℝ)
    (X : Matrix (Fin r) (Fin (r + 1)) ℝ) : ℕ :=
  let k := indefiniteQpMultiplierBisectionSteps 0 (upper + η) η
  let run := indefiniteQpDenseMultiplierBisection H g α 0 (upper + η) k
  let μ := run.1.2
  run.2 + (indefiniteQpDenseCorrectionSolves H g μ).2 +
    (indefiniteQpDenseCorrectionIndex X).2 + (indefiniteQpDenseBestBoundaryTrial H g v y α).2

/-- **§9.4.3**, arithmetic bound in Theorem 9.28, of [ye1997interior].
The counted dense phases have the displayed order in dimension and
tolerance. The operation count here starts from each reduced matrix. -/
theorem indefiniteQpDenseReducedRun_operations_le {r n k : ℕ}
    (hn : 2 ≤ n) (hr : 0 < r) (hrn : r ≤ n)
    {ε R : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hR : 0 ≤ R) (hR' : R ≤ 34)
    (hk : k ≤ indefiniteQpApproximateIterationBound (Fin n) (indefiniteQpWeight (Fin n) ε) ε)
    (Δ : Fin k → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (H : Fin k → Matrix (Fin r) (Fin r) ℝ) (g v y : Fin k → Fin r → ℝ)
    (X : Fin k → Matrix (Fin r) (Fin (r + 1)) ℝ) :
    let N : ℝ := n
    let η := fun i ↦ ε * Δ i / (52 * N ^ 2 * (N + Real.sqrt N) * Real.sqrt r)
    (∑ i, (indefiniteQpDenseReducedPhaseCost (H i) (g i) (v i) (y i) (1 / 4)
      (R * Δ i) (η i) (X i) : ℝ)) ≤
      576000 * (N ^ 6 / ε * Real.log (1 / ε) + N ^ 4 * Real.log N) *
        (Real.log (1 / ε) + Real.log N) := by
  dsimp only
  let N : ℝ := n
  let η := fun i ↦ ε * Δ i / (52 * N ^ 2 * (N + Real.sqrt N) * Real.sqrt r)
  let L := Real.log (1 / ε) + Real.log N
  let P := N ^ 3 / ε * Real.log (1 / ε) + N * Real.log N
  have hN : (2 : ℝ) ≤ N := by
    change (2 : ℝ) ≤ n
    exact_mod_cast hn
  have hcard : (2 : ℝ) ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hN
  have hrcard : r ≤ Fintype.card (Fin n) := by simpa using hrn
  have hL : 0 ≤ L := by
    exact add_nonneg (Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [hε'])))
      (Real.log_nonneg (one_le_two.trans hN))
  have hl (i : Fin k) :
      (indefiniteQpMultiplierBisectionSteps 0 (R * Δ i + η i) (η i) : ℝ) + 1 ≤ 36 * L := by
    have h := indefiniteQpMultiplierBisectionSteps_le hcard hε hε' (hΔ i) hR hR' hr hrcard
    simpa only [Fintype.card_fin] using h
  have hphase (i : Fin k) :
      (indefiniteQpDenseReducedPhaseCost (H i) (g i) (v i) (y i) (1 / 4)
        (R * Δ i) (η i) (X i) : ℝ) ≤ 2880 * L * N ^ 3 := by
    let j := indefiniteQpMultiplierBisectionSteps 0 (R * Δ i + η i) (η i)
    let μ := (indefiniteQpDenseMultiplierBisection (H i) (g i) (1 / 4) 0
      (R * Δ i + η i) j).1.2
    have h : indefiniteQpDenseReducedPhaseCost (H i) (g i) (v i) (y i) (1 / 4)
        (R * Δ i) (η i) (X i) ≤ (j + 1) * (80 * n ^ 3) :=
      indefiniteQpDensePhase_operations_le hrn (by omega) (H i) (g i) (v i) (y i) (1 / 4) 0
        (R * Δ i + η i) μ j (X i)
    have hreal : (indefiniteQpDenseReducedPhaseCost (H i) (g i) (v i) (y i) (1 / 4)
        (R * Δ i) (η i) (X i) : ℝ) ≤ ((j : ℝ) + 1) * (80 * N ^ 3) := by
      change _ ≤ _ * (80 * (n : ℝ) ^ 3)
      exact_mod_cast h
    have hb := mul_le_mul_of_nonneg_right (hl i) (show 0 ≤ 80 * N ^ 3 by positivity)
    exact hreal.trans (hb.trans_eq (by ring))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hphase i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hK : (k : ℝ) ≤ 200 * P := (Nat.cast_le.mpr hk).trans
    (by simpa only [Fintype.card_fin] using indefiniteQpApproximateIterationBound_le hcard hε hε')
  calc
    _ ≤ (k : ℝ) * (2880 * L * N ^ 3) := hsum
    _ ≤ (200 * P) * (2880 * L * N ^ 3) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by dsimp only [P, L]; ring

end Ye
