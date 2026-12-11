import NumlibSurface.Ye.Chapter09.Section03.RationalBinaryPrimitive
import NumlibSurface.Ye.Chapter09.Section03.ListedRationalSolve

/-! # Binary arithmetic charges for exact rational computation

An addition, subtraction or comparison scans the operand digits once.
Schoolbook multiplication uses one shifted add per digit of one operand.
A long-division column compares the running remainder with the divisor and
can subtract it once. The charge reserves space for the carry and sign.
-/

open Matrix

namespace Ye

/-- A uniform bit charge for a basic rational operation with operands of
magnitude exponent `B`, including its binary normalization. -/
def rationalBinaryOperationBudget (B : ℕ) : ℕ :=
  let W := 2 * B + 2
  let w := W + 2
  12 * w ^ 2 + 8 * w * (2 * W ^ 2 + 2 * W + 1)

/-- Charge the cross products and carry additions, and charge each
processed normalization column by its maximum digit width. -/
def ExactRationalBinaryOperation.bitCharge (op : ExactRationalBinaryOperation)
    (v w : ℚ) (B : ℕ) : ℕ :=
  let W := 2 * B + 2
  let s := W + 2
  12 * s ^ 2 + 8 * s * ((op.withColumns v w).2 + 1)

/-- The actual counted normalization fits the scalar bit budget. -/
theorem ExactRationalBinaryOperation.bitCharge_le (op : ExactRationalBinaryOperation)
    {v w : ℚ} {B : ℕ} (hv : RatBinaryWidth B v) (hw : RatBinaryWidth B w) :
    op.bitCharge v w B ≤ rationalBinaryOperationBudget B := by
  have h := op.withColumns_le hv hw
  dsimp only [ExactRationalBinaryOperation.bitCharge, rationalBinaryOperationBudget] at *
  gcongr

/-- The comparison budget covers both products and a digit scan. -/
theorem rationalBinaryComparisonBudget_le (B : ℕ) :
    12 * (2 * B + 4) ^ 2 ≤ rationalBinaryOperationBudget B := by
  unfold rationalBinaryOperationBudget
  exact Nat.le_add_right _ _

universe u

/-- Aggregate the scalar binary work of the actual counted elimination.
The word width is the uniform bound for its pivot and back-substitution operands. -/
def listedRationalEliminationBitCharge {m n : Type u}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℚ) (b : m → ℚ) (rows : List m) (cols : List n) (L : ℕ) : ℕ :=
  let W := rationalEliminationOperationWidth (Fintype.card m) (Fintype.card n) L
  (listedRationalCompatibleSolve A b rows cols).2 * rationalBinaryOperationBudget W

/-- The actual listed elimination has bounded operands, and its binary
arithmetic charge is polynomial in the dimensions and original width. -/
theorem listedRationalEliminationBitCharge_le {m n : Type u}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℚ) (b : m → ℚ) (rows : List m) (cols : List n)
    (hr : ∀ i : m, i ∈ rows) (hc : ∀ j : n, j ∈ cols)
    (L : ℕ) (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    {D : ℕ} (hrD : rows.length ≤ D) (hcD : cols.length ≤ D)
    (hnD : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    let W := rationalEliminationOperationWidth (Fintype.card m) (Fintype.card n) L
    ListedRationalEliminationWithin W (Fintype.card n) A b rows cols ∧
      listedRationalEliminationBitCharge A b rows cols L ≤
        24 * D ^ 3 * rationalBinaryOperationBudget W := by
  intro W
  exact ⟨listedRationalCompatibleSolve_eliminationWidth A b rows cols hr hc L hA hb,
    Nat.mul_le_mul_right _ (listedRationalCompatibleSolve_operations_le A b rows cols
      hrD hcD hnD hD)⟩

end Ye
