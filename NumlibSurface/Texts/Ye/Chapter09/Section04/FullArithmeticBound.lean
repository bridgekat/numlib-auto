/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseRunCost
import NumlibSurface.Texts.Ye.Chapter09.Section04.DensePreparation
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseMultiplierRecovery

/-!
# Ye, Section 9.4.3: Counted arithmetic for the initialized quadratic loop

The counted dense phases start with the original matrix data. They
include the Householder null-frame preparation and equality multiplier
recovery as well as the shifted solves and correction. The initial
strictly feasible point and lower estimate are supplied as in Algorithm 9.3.
-/

open Matrix

namespace Ye

/-- **§9.4.3** of [ye1997interior]. Count the arithmetic of one full
outer iteration using the counted preparation, reduced phase, and recovery.
The scalar allowance covers the gap and shift constants, lifts of trial
coordinates, the recovered slack, and the outer stopping test. -/
noncomputable def indefiniteQpDenseIterationCost {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x w : Fin n → ℝ) (Δ ν ε : ℝ)
    (v y : Fin (n - m) → ℝ) (X : Matrix (Fin (n - m)) (Fin (n - m + 1)) ℝ) : ℕ :=
  let N : ℝ := n
  let η := ε * Δ / (52 * N ^ 2 * (N + Real.sqrt N) * Real.sqrt (n - m : ℕ))
  let R := indefiniteQpBallShiftUpperFactor (Fin n) ε (1 / 4)
  let prep := indefiniteQpDensePrepare Q A c x Δ ν
  let B : Matrix (Fin m) (Fin n) ℝ := fun i j ↦ A i j * x j
  prep.2 + indefiniteQpDenseReducedPhaseCost prep.1.2.1 prep.1.2.2 v y (1 / 4) (R * Δ) η X +
    (indefiniteQpDenseRecoverMultiplier B w).2 + (30 * n ^ 2 + 30)

/-- **Theorem 9.28** of [ye1997interior]. The counted arithmetic of
the initialized potential-reduction loop, including reduced model
formation and multiplier recovery, obeys the stated bound in the
ambient dimension and relative tolerance. The outer iteration bound
is the potential budget with the inexact constant decrement. -/
theorem theorem_9_28 {m n k : ℕ} (hn : 2 ≤ n) (hm : m < n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hk : k ≤ indefiniteQpApproximateIterationBound (Fin n) (indefiniteQpWeight (Fin n) ε) ε)
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (Δ : Fin k → ℝ) (hΔ : ∀ i, 0 < Δ i) (x w : Fin k → Fin n → ℝ)
    (v y : Fin k → Fin (n - m) → ℝ)
    (X : Fin k → Matrix (Fin (n - m)) (Fin (n - m + 1)) ℝ) :
    let N : ℝ := n
    let ν := indefiniteQpWeight (Fin n) ε
    (∑ i, (indefiniteQpDenseIterationCost Q A c (x i) (w i) (Δ i) ν ε (v i) (y i) (X i) : ℝ)) ≤
      630000 * (N ^ 6 / ε * Real.log (1 / ε) + N ^ 4 * Real.log N) *
        (Real.log (1 / ε) + Real.log N) := by
  dsimp only
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let N : ℝ := n
  let ν := indefiniteQpWeight (Fin n) ε
  let R := indefiniteQpBallShiftUpperFactor (Fin n) ε (1 / 4)
  let prep i := indefiniteQpDensePrepare Q A c (x i) (Δ i) ν
  let η := fun i ↦ ε * Δ i / (52 * N ^ 2 * (N + Real.sqrt N) * Real.sqrt (n - m : ℕ))
  let L := Real.log (1 / ε) + Real.log N
  let P := N ^ 3 / ε * Real.log (1 / ε) + N * Real.log N
  let S := N ^ 6 / ε * Real.log (1 / ε) + N ^ 4 * Real.log N
  have hN : (2 : ℝ) ≤ N := by
    change (2 : ℝ) ≤ n
    exact_mod_cast hn
  have hn₁ : 1 ≤ n := by omega
  have hn₂ : n ≤ n ^ 2 := by simpa only [mul_one, pow_two] using Nat.mul_le_mul_left n hn₁
  have hn₃ : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn₁
    _ = _ := by ring
  have hcard : (2 : ℝ) ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hN
  have hR : 0 ≤ R := by
    unfold R indefiniteQpBallShiftUpperFactor
    positivity
  have hR' : R ≤ 34 := indefiniteQpBallShiftUpperFactor_le_34 (n := Fin n) hε'
  have hb := indefiniteQpDenseReducedRun_operations_le hn (Nat.sub_pos_of_lt hm) (Nat.sub_le _ _)
    hε hε' hR hR' hk Δ hΔ (fun i ↦ (prep i).1.2.1) (fun i ↦ (prep i).1.2.2) v y X
  change (∑ i, (indefiniteQpDenseReducedPhaseCost (prep i).1.2.1 (prep i).1.2.2
      (v i) (y i) (1 / 4) (R * Δ i) (η i) (X i) : ℝ)) ≤ 576000 * S * L at hb
  have he (i : Fin k) :
      (indefiniteQpDenseIterationCost Q A c (x i) (w i) (Δ i) ν ε (v i) (y i) (X i) : ℝ) ≤
      (indefiniteQpDenseReducedPhaseCost (prep i).1.2.1 (prep i).1.2.2
        (v i) (y i) (1 / 4) (R * Δ i) (η i) (X i) : ℝ) + 126 * N ^ 3 := by
    have hp := indefiniteQpDensePrepare_operations_le hm.le hn₁ Q A c (x i) (Δ i) ν
    let B : Matrix (Fin m) (Fin n) ℝ := fun a j ↦ A a j * x i j
    have hr := indefiniteQpDenseRecoverMultiplier_operations_le hm.le hn₁ B (w i)
    have hcalc : (prep i).2 + (indefiniteQpDenseRecoverMultiplier B (w i)).2 +
        (30 * n ^ 2 + 30) ≤ 126 * n ^ 3 := by
      change (prep i).2 ≤ 48 * n ^ 3 at hp
      linarith only [hp, hr, hn₁, hn₂, hn₃]
    have hnati : indefiniteQpDenseIterationCost Q A c (x i) (w i) (Δ i) ν ε (v i) (y i) (X i) ≤
        indefiniteQpDenseReducedPhaseCost (prep i).1.2.1 (prep i).1.2.2
          (v i) (y i) (1 / 4) (R * Δ i) (η i) (X i) + 126 * n ^ 3 := by
      change (prep i).2 + indefiniteQpDenseReducedPhaseCost (prep i).1.2.1 (prep i).1.2.2
          (v i) (y i) (1 / 4) (R * Δ i) (η i) (X i) +
          (indefiniteQpDenseRecoverMultiplier B (w i)).2 + (30 * n ^ 2 + 30) ≤ _
      omega
    change _ ≤ _ + 126 * (n : ℝ) ^ 3
    exact_mod_cast hnati
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hK : (k : ℝ) ≤ 200 * P := (Nat.cast_le.mpr hk).trans
    (by simpa only [Fintype.card_fin] using indefiniteQpApproximateIterationBound_le hcard hε hε')
  have hPL : P * N ^ 3 = S := by dsimp only [P, S]; ring
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg
    ((le_div_iff₀ hε).mpr (by linarith only [hε']))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith only [h]
  have hlogN : 1 / 2 ≤ Real.log N := hlog2.trans (Real.log_le_log zero_lt_two hN)
  have hL : 1 / 2 ≤ L := by dsimp only [L]; linarith only [hlogN, hlogε]
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hwork : (k : ℝ) * (126 * N ^ 3) ≤ 50400 * S * L := by
    calc
      _ ≤ (200 * P) * (126 * N ^ 3) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 25200 * S := by rw [← hPL]; ring
      _ ≤ _ := by nlinarith only [mul_nonneg hS (sub_nonneg.mpr hL)]
  change _ ≤ 630000 * S * L
  linarith only [hsum, hb, hwork, mul_nonneg hS (show 0 ≤ L by linarith only [hL])]

end Ye
