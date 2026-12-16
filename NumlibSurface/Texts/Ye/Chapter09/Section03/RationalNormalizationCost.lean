/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalEliminationArithmetic

/-!
# Ye, Section 9.3.3: Exact normalization and its binary division count

The Euclidean algorithm computes the greatest common divisor that normalizes a binary fraction,
and binary long division divides by it. The module counts the remainder operations and the
division columns and bounds both by the operand width, as required by the cost model of
Corollary 9.25 of [ye1997interior].
-/

namespace Ye

/-- Euclidean reduction together with the number of remainder operations. -/
def euclidWithDivisionCount (a b : ℕ) : ℕ × ℕ :=
  if hb : b = 0 then (a, 0)
  else
    let result := euclidWithDivisionCount b (a % b)
    (result.1, result.2 + 1)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

/-- The counted Euclidean procedure gives the exact normalization divisor. -/
theorem euclidWithDivisionCount_correct (a b : ℕ) :
    (euclidWithDivisionCount a b).1 = a.gcd b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rw [euclidWithDivisionCount]
    split
    · rename_i hb
      simp [hb]
    · rename_i hb
      change (euclidWithDivisionCount b (a % b)).1 = _
      rw [ih (a % b) (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)) b, Nat.gcd_comm b (a % b),
        ← Nat.gcd_rec b a, Nat.gcd_comm b a]

private theorem twice_remainder_lt_of_lt {r b : ℕ} (hr : 0 < r) (hrb : r < b) :
    2 * (b % r) < b := by
  by_cases h : 2 * r ≤ b
  · have hm := Nat.mod_lt b hr
    omega
  · rw [Nat.mod_eq_sub_mod hrb.le, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Every pair of nontrivial Euclidean divisions halves the current bound,
so the number of divisions is at most twice the denominator bit exponent. -/
theorem euclidWithDivisionCount_le (a b B : ℕ) (hb : b < 2 ^ B) :
    (euclidWithDivisionCount a b).2 ≤ 2 * B := by
  induction B generalizing a b with
  | zero =>
    have hb₀ : b = 0 := by simpa using hb
    rw [euclidWithDivisionCount]
    simp [hb₀]
  | succ B ih =>
    by_cases hb₀ : b = 0
    · rw [euclidWithDivisionCount]
      simp [hb₀]
    · have hrlt := Nat.mod_lt a (Nat.pos_of_ne_zero hb₀)
      by_cases hr₀ : a % b = 0
      · rw [euclidWithDivisionCount, dite_eq_right hb₀, hr₀, euclidWithDivisionCount]
        simp
        omega
      · have hm : b % (a % b) < 2 ^ B := by
          rw [pow_succ] at hb
          have hr := twice_remainder_lt_of_lt (Nat.pos_of_ne_zero hr₀) hrlt
          omega
        rw [euclidWithDivisionCount, dite_eq_right hb₀, euclidWithDivisionCount, dite_eq_right hr₀]
        have h := ih (a % b) (b % (a % b)) hm
        change (euclidWithDivisionCount (a % b) (b % (a % b))).2 + 1 + 1 ≤ 2 * (B + 1)
        omega

/-- Quotient, remainder, and number of processed binary digits. -/
structure BinaryDivisionResult where
  quotient : ℕ
  remainder : ℕ
  columns : ℕ

/-- Unsigned long division. The recursive call processes the high digits,
then one comparison and conditional subtraction handles the final digit. -/
def binaryLongDivision (a b : ℕ) : BinaryDivisionResult :=
  if ha : a = 0 then ⟨0, 0, 0⟩
  else
    let old := binaryLongDivision (a / 2) b
    let r := 2 * old.remainder + a % 2
    if b ≤ r then ⟨2 * old.quotient + 1, r - b, old.columns + 1⟩
    else ⟨2 * old.quotient, r, old.columns + 1⟩
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)

private theorem div_mod_of_reconstruction {a b q r : ℕ} (h : a = b * q + r) (hr : r < b) :
    q = a / b ∧ r = a % b := by
  have hq : a / b = q := Nat.div_eq_of_lt_le
    (by rw [h, mul_comm q b]; exact Nat.le_add_right _ _)
    (by rw [h, Nat.add_mul, one_mul, mul_comm q b]; omega)
  refine ⟨hq.symm, ?_⟩
  have he := Nat.div_add_mod a b
  rw [hq] at he
  omega

/-- The counted binary division computes the same quotient and remainder
as integer division. -/
theorem binaryLongDivision_correct (a b : ℕ) (hb : 0 < b) :
    (binaryLongDivision a b).quotient = a / b ∧
      (binaryLongDivision a b).remainder = a % b := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [binaryLongDivision]
    split
    · rename_i ha
      simp [ha]
    · rename_i ha
      let t := binaryLongDivision (a / 2) b
      let r := 2 * t.remainder + a % 2
      obtain ⟨hq, ht⟩ := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide))
      have ht' : t.remainder < b := ht.symm ▸ Nat.mod_lt _ hb
      have hr : r < 2 * b := by
        have hm := Nat.mod_lt a (by decide : 0 < (2 : ℕ))
        dsimp only [r]
        omega
      have hrec : a = b * (2 * t.quotient) + r := by
        have hex : b * t.quotient + t.remainder = a / 2 := by
          change b * (binaryLongDivision (a / 2) b).quotient +
            (binaryLongDivision (a / 2) b).remainder = a / 2
          rw [hq, ht, Nat.div_add_mod]
        calc
          a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
          _ = _ := by rw [← hex]; dsimp only [r]; ring
      let z : BinaryDivisionResult :=
        if b ≤ r then ⟨2 * t.quotient + 1, r - b, t.columns + 1⟩
        else ⟨2 * t.quotient, r, t.columns + 1⟩
      change z.quotient = a / b ∧ z.remainder = a % b
      unfold z
      split
      · rename_i hcmp
        have h : a = b * (2 * t.quotient + 1) + (r - b) := by
          rw [hrec, Nat.mul_add, Nat.mul_one]
          omega
        have hrb : r - b < b := by omega
        exact div_mod_of_reconstruction h hrb
      · rename_i hcmp
        exact div_mod_of_reconstruction hrec (Nat.lt_of_not_ge hcmp)

/-- Long division processes at most one column per bit of the dividend. -/
theorem binaryLongDivision_columns_le (a b B : ℕ) (ha : a < 2 ^ B) :
    (binaryLongDivision a b).columns ≤ B := by
  induction B generalizing a with
  | zero =>
    have hz : a = 0 := by simpa using ha
    rw [binaryLongDivision]
    simp [hz]
  | succ B ih =>
    by_cases hz : a = 0
    · rw [binaryLongDivision]
      simp [hz]
    · have hdiv : a / 2 < 2 ^ B := (Nat.div_lt_iff_lt_mul (by decide)).2
        (by simpa only [pow_succ] using ha)
      rw [binaryLongDivision, dite_eq_right hz]
      dsimp only
      split <;> exact Nat.succ_le_succ (ih _ hdiv)

/-- Euclidean normalization divisor with its binary long-division column count. -/
def binaryEuclidWithColumns (a b : ℕ) : ℕ × ℕ :=
  if _hb : b = 0 then (a, 0)
  else
    let step := binaryLongDivision a b
    let out := binaryEuclidWithColumns b step.remainder
    (out.1, step.columns + out.2)
termination_by b
decreasing_by
  rw [(binaryLongDivision_correct a b (Nat.pos_of_ne_zero _hb)).2]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hb)

/-- The binary implementation computes the same Euclidean divisor. -/
theorem binaryEuclidWithColumns_correct (a b : ℕ) :
    (binaryEuclidWithColumns a b).1 = a.gcd b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rw [binaryEuclidWithColumns]
    split
    · rename_i hb
      simp [hb]
    · rename_i hn
      dsimp only
      rw [(binaryLongDivision_correct a b (Nat.pos_of_ne_zero hn)).2,
        ih (a % b) (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) b,
        Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm b a]

/-- Number of binary long-division columns used to find the gcd. -/
def binaryEuclidColumnCount (a b : ℕ) : ℕ := (binaryEuclidWithColumns a b).2

/-- Each remainder operation processes at most the original operand width. -/
theorem binaryEuclidColumnCount_le_product (a b B : ℕ) (ha : a < 2 ^ B) (hb : b < 2 ^ B) :
    binaryEuclidColumnCount a b ≤ B * (euclidWithDivisionCount a b).2 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    unfold binaryEuclidColumnCount
    by_cases hb₀ : b = 0
    · subst b
      rw [binaryEuclidWithColumns, euclidWithDivisionCount]
      simp
    · rw [binaryEuclidWithColumns, euclidWithDivisionCount, dite_eq_right hb₀, dite_eq_right hb₀]
      dsimp only
      rw [(binaryLongDivision_correct a b (Nat.pos_of_ne_zero hb₀)).2, Nat.mul_add, Nat.mul_one]
      have hr := Nat.mod_lt a (Nat.pos_of_ne_zero hb₀)
      exact (Nat.add_le_add (binaryLongDivision_columns_le a b B ha)
        (ih (a % b) hr b hb (hr.trans hb))).trans_eq (Nat.add_comm _ _)

/-- Finding the normalization divisor requires quadratically many binary
division columns in the operand width. -/
theorem binaryEuclidColumnCount_le (a b B : ℕ) (ha : a < 2 ^ B) (hb : b < 2 ^ B) :
    binaryEuclidColumnCount a b ≤ 2 * B ^ 2 := by
  refine (binaryEuclidColumnCount_le_product a b B ha hb).trans ?_
  exact (Nat.mul_le_mul_left _ (euclidWithDivisionCount_le a b B hb)).trans_eq (by ring)

/-- Binary division columns for reducing the signed numerator and positive
denominator, including their common Euclidean divisor. -/
def ratNormalizationColumnCount (a : ℤ) (b : ℕ) : ℕ :=
  let out := binaryEuclidWithColumns a.natAbs b
  out.2 + (binaryLongDivision a.natAbs out.1).columns + (binaryLongDivision b out.1).columns

/-- Normalizing an exact rational with B-bit magnitudes takes at most
quadratically many binary division columns. -/
theorem ratNormalizationColumnCount_le (a : ℤ) (b B : ℕ)
    (ha : a.natAbs < 2 ^ B) (hb : b < 2 ^ B) :
    ratNormalizationColumnCount a b ≤ 2 * B ^ 2 + 2 * B := by
  unfold ratNormalizationColumnCount
  dsimp only
  have hu := binaryEuclidColumnCount_le a.natAbs b B ha hb
  unfold binaryEuclidColumnCount at hu
  have h₁ := binaryLongDivision_columns_le a.natAbs (binaryEuclidWithColumns a.natAbs b).1 B ha
  have h₂ := binaryLongDivision_columns_le b (binaryEuclidWithColumns a.natAbs b).1 B hb
  omega

private theorem signedExactBinaryQuotient (a : ℤ) (g : ℕ) (hg : 0 < g)
    (hdiv : g ∣ a.natAbs) :
    (if a < 0 then -(a.natAbs / g : ℕ) else (a.natAbs / g : ℕ) : ℤ) = a / (g : ℤ) := by
  have hg₀ : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hdvd : (g : ℤ) ∣ a := by
    rw [← Int.dvd_natAbs, Int.ofNat_dvd]
    exact hdiv
  apply mul_right_cancel₀ hg₀
  rw [Int.ediv_mul_cancel hdvd]
  split
  · rename_i h
    rw [neg_mul, ← Int.natCast_mul, Nat.div_mul_cancel hdiv, Int.natCast_natAbs, abs_of_neg h,
      neg_neg]
  · rename_i h
    rw [← Int.natCast_mul, Nat.div_mul_cancel hdiv, Int.natCast_natAbs,
      abs_of_nonneg (le_of_not_gt h)]

/-- Normalize a signed rational using binary long division for all its
Euclidean remainders and final exact quotients. -/
def binaryRatNormalizeWithColumns (a : ℤ) (b : ℕ) (hb : b ≠ 0) : ℚ × ℕ :=
  let e := binaryEuclidWithColumns a.natAbs b
  let r := binaryLongDivision a.natAbs e.1
  let s := binaryLongDivision b e.1
  let num : ℤ := if a < 0 then -((r.quotient : ℕ) : ℤ) else (r.quotient : ℤ)
  have hG : e.1 = a.natAbs.gcd b := binaryEuclidWithColumns_correct _ _
  have hg : 0 < e.1 := hG ▸ Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hb)
  have hn : num = a / (e.1 : ℤ) := by
    dsimp only [num, r]
    rw [(binaryLongDivision_correct a.natAbs e.1 hg).1]
    exact signedExactBinaryQuotient a e.1 hg (hG ▸ Nat.gcd_dvd_left _ _)
  have hd : s.quotient = b / e.1 := (binaryLongDivision_correct b e.1 hg).1
  (⟨num, s.quotient, by rw [hd]; exact Rat.normalize.den_nz hb hG,
    by rw [hn, hd]; exact Rat.normalize.reduced hb hG⟩, e.2 + r.columns + s.columns)

/-- The binary normalization agrees with Lean's exact rational constructor. -/
theorem binaryRatNormalizeWithColumns_correct (a : ℤ) (b : ℕ) (hb : b ≠ 0) :
    (binaryRatNormalizeWithColumns a b hb).1 = Rat.normalize a b hb := by
  let g := a.natAbs.gcd b
  have he := binaryEuclidWithColumns_correct a.natAbs b
  change (binaryEuclidWithColumns a.natAbs b).1 = g at he
  have hG : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hb)
  unfold binaryRatNormalizeWithColumns
  apply Rat.ext
  · dsimp only
    rw [he, (binaryLongDivision_correct _ _ hG).1,
      signedExactBinaryQuotient a g hG (Nat.gcd_dvd_left _ _)]
    unfold Rat.normalize Rat.maybeNormalize
    split
    · rename_i hg
      change g = 1 at hg
      simp [hg]
    · rfl
  · dsimp only
    rw [he, (binaryLongDivision_correct _ _ hG).1]
    unfold Rat.normalize Rat.maybeNormalize
    split
    · rename_i hg
      change g = 1 at hg
      simp [hg]
    · rfl

/-- The complete binary normalization has the same quadratic column bound. -/
theorem binaryRatNormalizeWithColumns_le (a : ℤ) (b B : ℕ) (hb : b ≠ 0)
    (haW : a.natAbs < 2 ^ B) (hbW : b < 2 ^ B) :
    (binaryRatNormalizeWithColumns a b hb).2 ≤ 2 * B ^ 2 + 2 * B :=
  ratNormalizationColumnCount_le a b B haW hbW

end Ye
