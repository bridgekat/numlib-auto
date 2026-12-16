/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalStep
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseI

/-!
# Ye, Section 9.3.3: Integer gap computation for the rounded GLCP guard

The complementarity gap $x^T s$ of an encoded GLCP point is computed with integer arithmetic
after clearing the coordinate denominators once. The result is the gap tested by the rounded
stopping rule for Corollary 9.25 of [ye1997interior].
-/

open Matrix

namespace Ye

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

local notation "I" => n ⊕ n ⊕ d

/-- Clear the coordinate denominators once when forming the primal gap. -/
def glcpEncodedComplementarityGap (w : I → BinaryRational) : BinaryRational :=
  ⟨∑ i, BinaryRational.clearedEntry w (.inl i) * BinaryRational.clearedEntry w (.inr (.inl i)),
    (BinaryRational.rowDenominator w) ^ 2, pow_pos (BinaryRational.rowDenominator_pos w) _⟩

/-- The encoded gap represents the complementary inner product. -/
theorem glcpEncodedComplementarityGap_value (w : I → BinaryRational) :
    (glcpEncodedComplementarityGap w).value =
      ∑ i, (w (.inl i)).value * (w (.inr (.inl i))).value := by
  have hD : 0 < (BinaryRational.rowDenominator w : ℝ) := by
    exact_mod_cast BinaryRational.rowDenominator_pos w
  simp only [glcpEncodedComplementarityGap, BinaryRational.value, Int.cast_sum, Int.cast_mul,
    Nat.cast_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [BinaryRational.cast_clearedEntry, BinaryRational.cast_clearedEntry, mul_mul_mul_comm,
    ← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero _ hD.ne')]
  rfl

/-- The gap encoding has width at most linear in the aggregate input width
and the number of pairs. -/
theorem glcpEncodedComplementarityGap_bitSize_le (w : I → BinaryRational) :
    (glcpEncodedComplementarityGap w).bitSize ≤
      4 * (∑ i, (w i).bitSize) + 2 * Fintype.card n + 3 := by
  let z := glcpEncodedComplementarityGap w
  let W := ∑ i, (w i).bitSize
  let N := Fintype.card n
  have hD : (BinaryRational.rowDenominator w : ℝ) ≤ 2 ^ W :=
    BinaryRational.rowDenominator_le_pow w
  have hentry (i : I) : |(BinaryRational.clearedEntry w i : ℝ)| ≤ 2 ^ W :=
    BinaryRational.abs_cast_clearedEntry_le w i
  have hm (i : n) :
      |(BinaryRational.clearedEntry w (.inl i) : ℝ) *
        BinaryRational.clearedEntry w (.inr (.inl i))| ≤ (2 : ℝ) ^ (2 * W) := by
    rw [abs_mul, mul_comm 2 W, pow_mul, sq]
    exact mul_le_mul (hentry _) (hentry _) (abs_nonneg _) (by positivity)
  have hN : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
  have hn : (z.numerator.natAbs : ℝ) ≤ 2 ^ (2 * W + N) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    change |((∑ i : n, BinaryRational.clearedEntry w (.inl i) *
      BinaryRational.clearedEntry w (.inr (.inl i)) : ℤ) : ℝ)| ≤ _
    simp only [Int.cast_sum, Int.cast_mul, pow_add]
    calc
      _ ≤ ∑ i : n, |(BinaryRational.clearedEntry w (.inl i) : ℝ) *
          BinaryRational.clearedEntry w (.inr (.inl i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : n, (2 : ℝ) ^ (2 * W) := Finset.sum_le_sum fun i _ ↦ hm i
      _ = (N : ℝ) * 2 ^ (2 * W) := by simp [N, nsmul_eq_mul]
      _ ≤ _ := by rw [mul_comm (2 ^ (2 * W) : ℝ)]; gcongr
  have hd : (z.denominator : ℝ) ≤ 2 ^ (2 * W + N) := by
    change (((BinaryRational.rowDenominator w) ^ 2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow, pow_add, mul_comm 2 W, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hD 2).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have hsize := BinaryRational.bitSize_le_of_magnitudes hn hd
  change z.bitSize ≤ 4 * W + 2 * N + 3
  omega

end Ye
