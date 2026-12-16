/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDenseExact
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCondition
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerMargin

/-!
# Ye, Section 5.3.2: Theorem 5.10 for integer data

The integer-data part of Theorem 5.10 and Corollary 5.11 of [ye1997interior]: for integer data of
bit length $L$, $c(A, b, c) \le 2^{O(L)}$, and the algorithm terminates in $O(\sqrt nL)$ iterations.
This module bounds the condition number `Ye.homogeneousAffineCorrectionCondition` by $2^{28L + 24}$,
which gives an iteration budget computed from the data alone.

## Main results

* `Ye.exists_homogeneousAffineCorrectionCondition_le_integer`: the condition bound.
* Theorem 5.10, `Ye.theorem_5_10_integer_dense`: termination within the data-only budget.
* Corollary 5.11, `Ye.corollary_5_11_integer_dense`: an optimal pair or a Farkas certificate within
  the same budget.

## Deviations from the source

* **Theorem 5.10, integer data** (reading). The bound on the condition number is $2^{28L + 24}$ for
  the magnitude width $L$. See `Ye.theorem_5_10_integer_dense`.
-/

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The support correction right inverse has a uniform exponential bound
in the original integer magnitude width, for every guessed support. -/
theorem homogeneousSupportCorrectionNorm_le_integer (I : IntegerLinearProgram m n)
    (B : Set (n ⊕ Unit)) :
    homogeneousSupportCorrectionNorm I.toLinearProgram B ≤ 2 ^ (12 * I.bitSize + 12) := by
  classical
  let L := I.bitSize
  let Z := homogeneousSupportConstraintMatrix I.toLinearProgram
    (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) B
  let D := Fintype.card (HomogeneousSupportRow m n)
  have hD : D ≤ 3 * L + 5 := by
    have h := integerBitSize_card_add_le I
    dsimp only [D, L]
    simp only [HomogeneousSupportRow, Fintype.card_sum, Fintype.card_unit]
    omega
  have hDp : (D : ℝ) ≤ (2 : ℝ) ^ (L + 3) := by
    have hL : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast L.lt_two_pow_self.le
    have hp : 1 ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    have hD' : (D : ℝ) ≤ 3 * (L : ℝ) + 5 := by exact_mod_cast hD
    rw [pow_add]
    norm_num
    linarith only [hD', hL, hp]
  have hS : Real.sqrt D ≤ (2 : ℝ) ^ (L + 3) := by
    apply (Real.sqrt_le_sqrt hDp).trans
    have hp : 1 ≤ (2 : ℝ) ^ (L + 3) := one_le_pow₀ (by norm_num)
    rw [Real.sqrt_le_left (by positivity)]
    exact le_self_pow₀ hp (by norm_num)
  have hR : (Z.rank : ℝ) ≤ (2 : ℝ) ^ (L + 3) :=
    (show (Z.rank : ℝ) ≤ D by exact_mod_cast Z.rank_le_card_height).trans hDp
  have hZ : ‖Z.pinv‖ ≤ (Z.rank : ℝ) * 2 ^ (10 * L + 6) :=
    homogeneousSupportConstraintMatrix_pinv_norm_le_integer I B
  have h := homogeneousSupportCorrectionNorm_le_pinv I.toLinearProgram B
  change _ ≤ lpOpNorm 2 Z.pinv * Real.sqrt D at h
  rw [lpOpNorm_two] at h
  calc
    _ ≤ ‖Z.pinv‖ * Real.sqrt D := h
    _ ≤ ((2 : ℝ) ^ (L + 3) * 2 ^ (10 * L + 6)) * 2 ^ (L + 3) := by
      exact mul_le_mul ((hZ.trans (mul_le_mul_of_nonneg_right hR (by positivity)))) hS
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 1
      dsimp only [L]
      omega

/-- A strict homogeneous face and the correction inverse together yield
an explicit exponential condition bound in the integer input width. -/
theorem exists_homogeneousAffineCorrectionCondition_le_integer (I : IntegerLinearProgram m n) :
    ∃ z, IsHomogeneousTerminationSolution I.toLinearProgram z ∧
      homogeneousAffineCorrectionCondition I.toLinearProgram z ≤ 2 ^ (28 * I.bitSize + 24) := by
  obtain ⟨z, hz, hξ⟩ := exists_integer_homogeneousTerminationSize_ge I
  let L := I.bitSize
  let M := (2 : ℝ) ^ (12 * L + 12)
  let B := (2 : ℝ) ^ (8 * L + 5)
  let ξ := homogeneousTerminationSize z
  have hξ₀ : 0 < ξ := hz.size_bounds.1
  have hB : 0 < B := by positivity
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hc := homogeneousSupportCorrectionNorm_le_integer I
    {j | 0 < homogeneousTerminationPrimal z j}
  have hξsq : (B⁻¹) ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ (by positivity) hξ 2
  refine ⟨z, hz, ?_⟩
  unfold homogeneousAffineCorrectionCondition
  calc
    _ ≤ (2 * (1 + M)) / ξ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [hc]) (sq_nonneg _)
    _ ≤ (2 * (1 + M)) / (B⁻¹) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hξsq
    _ = (2 * (1 + M)) * B ^ 2 := by rw [inv_pow, div_inv_eq_mul]
    _ ≤ (4 * M) * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hM]) (sq_nonneg _)
    _ = _ := by
      change (4 : ℝ) * (2 : ℝ) ^ (12 * L + 12) * ((2 : ℝ) ^ (8 * L + 5)) ^ 2 = _
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_two ((2 : ℝ) ^ (8 * L + 5)),
        ← pow_add, ← pow_add, ← pow_add]
      congr 1
      dsimp only [L]
      omega

/-- An integer input supplies a stopping budget without knowledge of its
optimal support, strict margin, or condition. -/
noncomputable def homogeneousIntegerIterationBudget (I : IntegerLinearProgram m n) : ℕ :=
  ⌈60 * Real.sqrt ((Fintype.card n : ℝ) + 1) * ((I.bitSize : ℝ) + 1)⌉₊

private theorem homogeneousAffineCorrectionIterationBound_le_integer (I : IntegerLinearProgram m n)
    {C : ℝ} (hC : 0 < C) (hC' : C ≤ 2 ^ (28 * I.bitSize + 24)) :
    homogeneousAffineCorrectionIterationBound (Fintype.card n + 1) C ≤
      homogeneousIntegerIterationBudget I := by
  let L := I.bitSize
  let N := Fintype.card n + 1
  have hn : Fintype.card n ≤ L := by
    have h := integerBitSize_card_add_le I
    dsimp only [L]
    omega
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hNp : (N : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    have hL : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast L.lt_two_pow_self.le
    have hL' : 1 ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    have hN' : (N : ℝ) ≤ (L : ℝ) + 1 := by dsimp [N]; exact_mod_cast Nat.add_le_add_right hn 1
    rw [pow_add]
    norm_num
    linarith only [hN', hL, hL']
  have hlog₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogN : Real.log N ≤ (L : ℝ) + 1 := by
    have h := Real.log_le_log hN hNp
    simp only [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    exact h.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlog₂ (show 0 ≤ (L : ℝ) + 1 by positivity))
  have hlogC : Real.log C ≤ 28 * (L : ℝ) + 24 := by
    have h := Real.log_le_log hC hC'
    rw [Real.log_pow, Nat.cast_add, Nat.cast_mul] at h
    norm_num at h
    exact h.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlog₂ (show 0 ≤ 28 * (L : ℝ) + 24 by positivity))
  have hlog4 : Real.log (4 / 3) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hsum : Real.log (4 / 3) + 2 * Real.log N + Real.log C ≤ 30 * ((L : ℝ) + 1) :=
    by linarith only [hlog4, hlogN, hlogC]
  apply Nat.ceil_mono
  change 2 * Real.sqrt (N : ℝ) * (Real.log (4 / 3) + 2 * Real.log N + Real.log C) ≤ _
  calc
    _ ≤ 2 * Real.sqrt (N : ℝ) * (30 * ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by simp [N, L]; ring

private theorem homogeneousDenseExactRun_stops [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) {q : HomogeneousSelfDualPoint m n} {k a : ℕ}
    (h : (homogeneousDenseExactRun P k).solution = some q) (hka : k ≤ a) :
    homogeneousDenseExactRun P a = homogeneousDenseExactRun P k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hka
  clear hka
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, homogeneousDenseExactRun]
    dsimp only
    rw [ih]
    simp [h]

/-- **Theorem 5.10** of [ye1997interior], integer data for the dense simultaneous-correction
implementation. Its prescribed budget is an explicit square-root times
linear-bit-length bound, and every attempted probe is charged.

**Reading.** The source states $c(A, b, c) \le 2^L$ for integer data of bit length $L$. Here
the condition is bounded by $2^{28L + 24}$, with $L$ the magnitude width
`Ye.IntegerLinearProgram.bitSize` (`Ye.exists_homogeneousAffineCorrectionCondition_le_integer`). -/
theorem theorem_5_10_integer_dense [DecidableEq m] [DecidableEq n] [Nonempty n]
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A) :
    let k := homogeneousIntegerIterationBudget I
    ∃ q, (homogeneousDenseExactRun I.toLinearProgram k).solution = some q ∧
      IsHomogeneousTerminationSolution I.toLinearProgram q ∧
      (homogeneousDenseExactRun I.toLinearProgram k).operations ≤
        17250 * (Fintype.card n + 1) ^ 3 * (k + 1) := by
  intro K
  obtain ⟨z, hz, hC⟩ := exists_homogeneousAffineCorrectionCondition_le_integer I
  obtain ⟨k, hk, q, hq, hstrict, hcost⟩ :=
    theorem_5_10_dense_arithmetic I.toLinearProgram hA hz
  have hc : 0 < homogeneousAffineCorrectionCondition I.toLinearProgram z :=
    zero_lt_two.trans_le (homogeneousAffineCorrectionCondition_ge_two hz)
  have hkK : k ≤ K := hk.trans (homogeneousAffineCorrectionIterationBound_le_integer I hc hC)
  rw [homogeneousDenseExactRun_stops I.toLinearProgram hq hkK]
  exact ⟨q, hq, hstrict, hcost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hkK 1))⟩

/-- **Corollary 5.11** of [ye1997interior], integer data. At the data-only budget the exact
homogeneous result gives an optimal pair or a strict Farkas witness. -/
theorem corollary_5_11_integer_dense [DecidableEq m] [DecidableEq n] [Nonempty n]
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A) :
    let P := I.toLinearProgram
    let k := homogeneousIntegerIterationBudget I
    ∃ q, (homogeneousDenseExactRun P k).solution = some q ∧
      (homogeneousDenseExactRun P k).operations + 8 * (Fintype.card n + 1) ≤
        17258 * (Fintype.card n + 1) ^ 3 * (k + 1) ∧
      ((0 < q.tau ∧ q.tau⁻¹ • q.x ∈ P.primalOptimal ∧
        (q.tau⁻¹ • q.y, q.tau⁻¹ • q.s) ∈ P.dualOptimal) ∨
        (P.Aᵀ *ᵥ q.y ≤ 0 ∧ 0 < P.b ⬝ᵥ q.y) ∨
        (P.A *ᵥ q.x = 0 ∧ 0 ≤ q.x ∧ P.c ⬝ᵥ q.x < 0)) := by
  intro P K
  obtain ⟨z, hz, hC⟩ := exists_homogeneousAffineCorrectionCondition_le_integer I
  obtain ⟨k, hk, q, hq, hcost, hout⟩ := corollary_5_11_dense_arithmetic P hA hz
  have hc : 0 < homogeneousAffineCorrectionCondition P z :=
    zero_lt_two.trans_le (homogeneousAffineCorrectionCondition_ge_two hz)
  have hkK : k ≤ K := hk.trans (homogeneousAffineCorrectionIterationBound_le_integer I hc hC)
  rw [homogeneousDenseExactRun_stops P hq hkK]
  exact ⟨q, hq, hcost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hkK 1)), hout⟩

end Ye
