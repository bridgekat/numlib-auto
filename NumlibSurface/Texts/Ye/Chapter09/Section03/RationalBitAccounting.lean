/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalBinaryPrimitive
import NumlibSurface.Texts.Ye.Chapter09.Section03.ListedRationalSolve

/-!
# Ye, Section 9.3.3: Binary arithmetic charges for exact rational computation

An addition, subtraction or comparison scans the operand digits once. Schoolbook multiplication
uses one shifted addition per digit of one operand. A long-division column compares the running
remainder with the divisor and can subtract it once. These charges, with space reserved for the
carry and the sign, form the binary cost model of Corollary 9.25 of [ye1997interior].
-/

open Matrix

namespace Ye

/-- A uniform bit charge for a basic rational operation with operands of
magnitude exponent `B`, including its binary normalization. -/
def rationalBinaryOperationBudget (B : ℕ) : ℕ :=
  let W := 2 * B + 2
  let w := W + 2
  12 * w ^ 2 + 8 * w * (2 * W ^ 2 + 2 * W + 1)

/-- Increasing the common operand-width bound only increases the binary
arithmetic budget. -/
theorem rationalBinaryOperationBudget_mono : Monotone rationalBinaryOperationBudget := by
  intro B C h
  dsimp only [rationalBinaryOperationBudget]
  gcongr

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

/-- Bit charge for a sequence of exact rational operations with a common
operand-width bound. -/
def rationalBinaryTraceCharge (xs : List (ExactRationalBinaryOperation × ℚ × ℚ)) (B : ℕ) : ℕ :=
  (xs.map fun (op, v, w) ↦ op.bitCharge v w B).sum

/-- Each trace instruction uses exact rational normalization. An upper
bound on the number of instructions and a uniform normalized operand
width yield a single polynomial bound on the charge. -/
theorem rationalBinaryTraceCharge_le (xs : List (ExactRationalBinaryOperation × ℚ × ℚ)) (B : ℕ)
    (h : ∀ x ∈ xs, RatBinaryWidth B x.2.1 ∧ RatBinaryWidth B x.2.2) :
    rationalBinaryTraceCharge xs B ≤ xs.length * rationalBinaryOperationBudget B := by
  induction xs with
  | nil => simp [rationalBinaryTraceCharge]
  | cons x xs ih =>
    obtain ⟨hv, hw⟩ := h x List.mem_cons_self
    have hx := x.1.bitCharge_le hv hw
    have hs := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    simpa only [rationalBinaryTraceCharge, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hx hs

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
