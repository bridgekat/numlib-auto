/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalNormalizationCost

/-!
# Ye, Section 9.3.3: Exact basic rational arithmetic using counted binary normalization

The four rational operations used in elimination and reconstruction (addition, subtraction,
multiplication and division) are executed on binary numerators and denominators and followed
by a counted normalization. Each operation returns the exact rational result together with its
binary charge, as required by the cost model of Corollary 9.25 of [ye1997interior].
-/

namespace Ye

/-- The four rational operations used in elimination and reconstruction. -/
inductive ExactRationalBinaryOperation
  | add | sub | mul | div

/-- The operation on exact rational numbers. -/
def ExactRationalBinaryOperation.eval : ExactRationalBinaryOperation → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

private def ExactRationalBinaryOperation.unreduced
    (op : ExactRationalBinaryOperation) (v w : ℚ) : ℤ × ℤ :=
  match op with
  | .add => (v.num * w.den + v.den * w.num, (v.den : ℤ) * w.den)
  | .sub => (v.num * w.den - v.den * w.num, (v.den : ℤ) * w.den)
  | .mul => (v.num * w.num, (v.den : ℤ) * w.den)
  | .div => (v.num * w.den, (v.den : ℤ) * w.num)

private theorem ExactRationalBinaryOperation.unreduced_correct
    (op : ExactRationalBinaryOperation) (v w : ℚ) :
    Rat.divInt (op.unreduced v w).1 (op.unreduced v w).2 = op.eval v w := by
  have hv : (v.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr v.den_nz
  have hw : (w.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr w.den_nz
  cases op with
  | add =>
    simp only [ExactRationalBinaryOperation.unreduced, ExactRationalBinaryOperation.eval]
    rw [mul_comm (v.den : ℤ) w.num, ← Rat.divInt_add_divInt _ _ hv hw]
    simp
  | sub =>
    simp only [ExactRationalBinaryOperation.unreduced, ExactRationalBinaryOperation.eval]
    rw [mul_comm (v.den : ℤ) w.num, ← Rat.divInt_sub_divInt _ _ hv hw]
    simp
  | mul =>
    simp only [ExactRationalBinaryOperation.unreduced, ExactRationalBinaryOperation.eval,
      ← Rat.divInt_mul_divInt, Rat.num_divInt_den]
  | div =>
    simp only [ExactRationalBinaryOperation.unreduced, ExactRationalBinaryOperation.eval,
      ← Rat.divInt_div_divInt, Rat.num_divInt_den]

private theorem ExactRationalBinaryOperation.unreduced_width
    (op : ExactRationalBinaryOperation) {v w : ℚ} {B : ℕ}
    (hv : RatBinaryWidth B v) (hw : RatBinaryWidth B w) :
    |((op.unreduced v w).1 : ℝ)| ≤ 2 ^ (2 * B + 1) ∧
      |((op.unreduced v w).2 : ℝ)| ≤ 2 ^ (2 * B + 1) := by
  have hb : (2 : ℝ) ^ (B + B) ≤ 2 ^ (2 * B + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  cases op with
  | add =>
    have h := hv.add_sub_with_intermediate hw
    exact ⟨by simpa only [ExactRationalBinaryOperation.unreduced, two_mul] using h.2.2.2.1,
      h.2.2.1.trans hb⟩
  | sub =>
    have h := hv.add_sub_with_intermediate hw
    exact ⟨by simpa only [ExactRationalBinaryOperation.unreduced, two_mul] using h.2.2.2.2.1,
      h.2.2.1.trans hb⟩
  | mul =>
    have h := hv.mul_with_intermediate hw
    exact ⟨h.1.trans hb, h.2.1.trans hb⟩
  | div =>
    by_cases h0 : w = 0
    · subst w
      have hn : |(v.num : ℝ)| ≤ 2 ^ (2 * B + 1) :=
        hv.1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      simpa [ExactRationalBinaryOperation.unreduced, abs_mul] using hn
    · have h := hv.div_with_intermediate hw h0
      exact ⟨h.1.trans hb, h.2.1.trans hb⟩

private def signedRatNormalizeWithColumns (a b : ℤ) : ℚ × ℕ :=
  match b with
  | .ofNat d => if hd : d = 0 then (0, 0) else binaryRatNormalizeWithColumns a d hd
  | .negSucc d => binaryRatNormalizeWithColumns (-a) d.succ d.succ_ne_zero

private theorem signedRatNormalizeWithColumns_correct (a b : ℤ) :
    (signedRatNormalizeWithColumns a b).1 = Rat.divInt a b := by
  cases b with
  | ofNat d =>
    simp only [signedRatNormalizeWithColumns, Rat.divInt, mkRat]
    split
    · rfl
    · exact binaryRatNormalizeWithColumns_correct _ _ _
  | negSucc d => exact binaryRatNormalizeWithColumns_correct (-a) d.succ d.succ_ne_zero

/-- A binary rational operation with its exact normalization-column count. -/
def ExactRationalBinaryOperation.withColumns (op : ExactRationalBinaryOperation)
    (v w : ℚ) : ℚ × ℕ :=
  let raw := op.unreduced v w
  signedRatNormalizeWithColumns raw.1 raw.2

/-- The counted binary operation returns the same value as exact rational arithmetic. -/
theorem ExactRationalBinaryOperation.withColumns_correct (op : ExactRationalBinaryOperation)
    (v w : ℚ) : (op.withColumns v w).1 = op.eval v w :=
  (signedRatNormalizeWithColumns_correct _ _).trans (op.unreduced_correct v w)

private theorem signedRatNormalizeWithColumns_le (a b : ℤ) (L : ℕ)
    (ha : a.natAbs < 2 ^ L) (hb : b.natAbs < 2 ^ L) :
    (signedRatNormalizeWithColumns a b).2 ≤ 2 * L ^ 2 + 2 * L := by
  cases b with
  | ofNat d =>
    simp only [signedRatNormalizeWithColumns]
    split
    · exact Nat.zero_le _
    · exact binaryRatNormalizeWithColumns_le _ _ L _ ha hb
  | negSucc d =>
    simp only [signedRatNormalizeWithColumns]
    apply binaryRatNormalizeWithColumns_le _ _ L _
    · rwa [Int.natAbs_neg]
    · exact hb

/-- The raw cross products of two width-B rationals have at most 2B+2
binary digits, giving a polynomial normalization cost for the operation. -/
theorem ExactRationalBinaryOperation.withColumns_le (op : ExactRationalBinaryOperation)
    {v w : ℚ} {B : ℕ} (hv : RatBinaryWidth B v) (hw : RatBinaryWidth B w) :
    let L := 2 * B + 2
    (op.withColumns v w).2 ≤ 2 * L ^ 2 + 2 * L := by
  intro L
  obtain ⟨hn, hd⟩ := op.unreduced_width hv hw
  have hpow : (2 : ℝ) ^ (2 * B + 1) < 2 ^ L := by
    exact pow_lt_pow_right₀ (by norm_num) (by dsimp [L]; omega)
  have habs (a : ℤ) (h : |(a : ℝ)| ≤ 2 ^ (2 * B + 1)) : a.natAbs < 2 ^ L := by
    have he := h.trans_lt hpow
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at he
    exact_mod_cast he
  exact signedRatNormalizeWithColumns_le _ _ L (habs _ hn) (habs _ hd)

end Ye
