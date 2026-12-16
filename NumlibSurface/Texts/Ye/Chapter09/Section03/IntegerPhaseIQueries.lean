/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04.IntegerRadius

/-!
# Ye, Section 9.3.3: Clearing denominators in the Phase I LP queries

A common positive denominator for all three input arrays yields integer
data with the same primal constraints and optimal set. The scale also
specifies the normalization of Farkas witnesses.
-/

open Matrix Set

namespace Ye

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Entry (m n : Type*) := (m × n) ⊕ m ⊕ n

private def entry (D : EncodedLinearProgram m n) : Entry m n → BinaryRational
  | .inl (i, j) => D.A i j
  | .inr (.inl i) => D.b i
  | .inr (.inr j) => D.c j

private theorem sum_entry_bitSize (D : EncodedLinearProgram m n) :
    (∑ e : Entry m n, (D.entry e).bitSize) = D.bitSize := by
  simp [entry, bitSize, Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

/-- The common positive denominator of the coefficient matrix, right-hand side
and objective. -/
def commonDenominator (D : EncodedLinearProgram m n) : ℕ :=
  BinaryRational.rowDenominator D.entry

/-- The denominator used to scale the integer program is positive. -/
theorem commonDenominator_pos (D : EncodedLinearProgram m n) :
    0 < D.commonDenominator :=
  BinaryRational.rowDenominator_pos D.entry

/-- The common denominator has magnitude at most two to the input width. -/
theorem commonDenominator_le_pow (D : EncodedLinearProgram m n) :
    (D.commonDenominator : ℝ) ≤ 2 ^ D.bitSize := by
  simpa only [commonDenominator, sum_entry_bitSize] using
    BinaryRational.rowDenominator_le_pow D.entry

/-- Clear the same denominator in all three arrays of the encoded program. -/
def toIntegerLinearProgram [DecidableEq m] [DecidableEq n] (D : EncodedLinearProgram m n) :
    IntegerLinearProgram m n :=
  ⟨fun i j ↦ BinaryRational.clearedEntry D.entry (.inl (i, j)),
    fun i ↦ BinaryRational.clearedEntry D.entry (.inr (.inl i)),
    fun j ↦ BinaryRational.clearedEntry D.entry (.inr (.inr j))⟩

variable [DecidableEq m] [DecidableEq n]

/-- The integer coefficient matrix represents a positive scalar multiple
of the original coefficient matrix. -/
theorem toIntegerLinearProgram_A (D : EncodedLinearProgram m n) :
    D.toIntegerLinearProgram.toLinearProgram.A =
      (D.commonDenominator : ℝ) • D.toLinearProgram.A := by
  ext i j
  exact BinaryRational.cast_clearedEntry D.entry (.inl (i, j))

/-- The integer right-hand side uses the same scale as the matrix. -/
theorem toIntegerLinearProgram_b (D : EncodedLinearProgram m n) :
    D.toIntegerLinearProgram.toLinearProgram.b =
      (D.commonDenominator : ℝ) • D.toLinearProgram.b := by
  ext i
  exact BinaryRational.cast_clearedEntry D.entry (.inr (.inl i))

/-- The integer objective uses the same positive scale. -/
theorem toIntegerLinearProgram_c (D : EncodedLinearProgram m n) :
    D.toIntegerLinearProgram.toLinearProgram.c =
      (D.commonDenominator : ℝ) • D.toLinearProgram.c := by
  ext j
  exact BinaryRational.cast_clearedEntry D.entry (.inr (.inr j))

/-- The cleared matrix coefficients have magnitude bounded by the original encoded LP width. -/
theorem toIntegerLinearProgram_A_abs_le (D : EncodedLinearProgram m n) (i : m) (j : n) :
    |(D.toIntegerLinearProgram.A i j : ℝ)| ≤ 2 ^ D.bitSize := by
  simpa only [toIntegerLinearProgram, sum_entry_bitSize] using
    BinaryRational.abs_cast_clearedEntry_le D.entry (.inl (i, j))

/-- The cleared right-hand-side coefficients have magnitude bounded by
the original encoded LP width. -/
theorem toIntegerLinearProgram_b_abs_le (D : EncodedLinearProgram m n) (i : m) :
    |(D.toIntegerLinearProgram.b i : ℝ)| ≤ 2 ^ D.bitSize := by
  simpa only [toIntegerLinearProgram, sum_entry_bitSize] using
    BinaryRational.abs_cast_clearedEntry_le D.entry (.inr (.inl i))

/-- Integerizing the input has polynomial dense binary magnitude width. -/
theorem toIntegerLinearProgram_bitSize_le (D : EncodedLinearProgram m n) :
    D.toIntegerLinearProgram.bitSize ≤
      (Fintype.card m * Fintype.card n + Fintype.card m + Fintype.card n) * (D.bitSize + 1) := by
  have h (e : Entry m n) : (BinaryRational.clearedEntry D.entry e).natAbs.log2 + 1 ≤
      D.bitSize + 1 := by
    have he := BinaryRational.abs_cast_clearedEntry_le D.entry e
    rw [sum_entry_bitSize, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at he
    rw [Nat.log2_eq_log_two]
    exact Nat.add_le_add_right ((Nat.log_mono_right (by exact_mod_cast he :
      (BinaryRational.clearedEntry D.entry e).natAbs ≤ 2 ^ D.bitSize)).trans
        (by rw [Nat.log_pow Nat.one_lt_two])) 1
  have hA : (∑ j, ∑ i, ((D.toIntegerLinearProgram.A i j).natAbs.log2 + 1)) ≤
      ∑ _j : n, ∑ _i : m, (D.bitSize + 1) :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ h (.inl (i, j))
  have hb : (∑ i, ((D.toIntegerLinearProgram.b i).natAbs.log2 + 1)) ≤
      ∑ _i : m, (D.bitSize + 1) :=
    Finset.sum_le_sum fun i _ ↦ h (.inr (.inl i))
  have hc : (∑ j, ((D.toIntegerLinearProgram.c j).natAbs.log2 + 1)) ≤
      ∑ _j : n, (D.bitSize + 1) :=
    Finset.sum_le_sum fun j _ ↦ h (.inr (.inr j))
  change (∑ j, ∑ i, ((D.toIntegerLinearProgram.A i j).natAbs.log2 + 1)) +
    (∑ i, ((D.toIntegerLinearProgram.b i).natAbs.log2 + 1)) +
    (∑ j, ((D.toIntegerLinearProgram.c j).natAbs.log2 + 1)) ≤ _
  have he := Nat.add_le_add (Nat.add_le_add hA hb) hc
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, ← Nat.mul_assoc,
    Nat.mul_comm (Fintype.card n) (Fintype.card m), ← Nat.add_mul] using he

/-- Clearing denominators leaves the primal feasible set unchanged. -/
theorem toIntegerLinearProgram_primalFeasible (D : EncodedLinearProgram m n) :
    D.toIntegerLinearProgram.toLinearProgram.primalFeasible = D.toLinearProgram.primalFeasible := by
  have hκ : 0 < (D.commonDenominator : ℝ) := by exact_mod_cast D.commonDenominator_pos
  ext x
  rw [LinearProgram.mem_primalFeasible, LinearProgram.mem_primalFeasible,
    D.toIntegerLinearProgram_A, D.toIntegerLinearProgram_b, smul_mulVec]
  exact and_congr_left fun _ ↦ ⟨fun h ↦
    funext fun i ↦ mul_left_cancel₀ hκ.ne' (congrFun h i), congrArg _⟩

/-- The represented objective is multiplied by the common denominator. -/
theorem toIntegerLinearProgram_primalObjective (D : EncodedLinearProgram m n) (x : n → ℝ) :
    D.toIntegerLinearProgram.toLinearProgram.primalObjective x =
      (D.commonDenominator : ℝ) * D.toLinearProgram.primalObjective x := by
  unfold LinearProgram.primalObjective
  rw [D.toIntegerLinearProgram_c, smul_dotProduct, smul_eq_mul]

/-- Clearing denominators preserves every primal optimal point. -/
theorem toIntegerLinearProgram_primalOptimal (D : EncodedLinearProgram m n) :
    D.toIntegerLinearProgram.toLinearProgram.primalOptimal = D.toLinearProgram.primalOptimal := by
  have hκ : 0 < (D.commonDenominator : ℝ) := by exact_mod_cast D.commonDenominator_pos
  ext x
  simp only [LinearProgram.primalOptimal, isMinOn_iff, mem_ofPred_eq,
    D.toIntegerLinearProgram_primalFeasible, D.toIntegerLinearProgram_primalObjective,
    mul_le_mul_iff_right₀ hκ]

/-- Clearing denominators preserves full row rank. -/
theorem toIntegerLinearProgram_surjective_iff (D : EncodedLinearProgram m n) :
    Function.Surjective D.toIntegerLinearProgram.toLinearProgram.A.mulVecLin ↔
      Function.Surjective D.toLinearProgram.A.mulVecLin := by
  let κ : ℝ := D.commonDenominator
  have hκ : κ ≠ 0 := by
    change (D.commonDenominator : ℝ) ≠ 0
    exact_mod_cast D.commonDenominator_pos.ne'
  have hmul (v : n → ℝ) : D.toIntegerLinearProgram.toLinearProgram.A *ᵥ v =
      κ • (D.toLinearProgram.A *ᵥ v) := by rw [D.toIntegerLinearProgram_A, smul_mulVec]
  constructor
  · intro h y
    obtain ⟨v, hv⟩ := h (κ • y)
    change D.toIntegerLinearProgram.toLinearProgram.A *ᵥ v = κ • y at hv
    rw [hmul] at hv
    exact ⟨v, funext fun i ↦ mul_left_cancel₀ hκ (congrFun hv i)⟩
  · intro h y
    obtain ⟨v, hv⟩ := h (κ⁻¹ • y)
    change D.toLinearProgram.A *ᵥ v = κ⁻¹ • y at hv
    exact ⟨v, by change D.toIntegerLinearProgram.toLinearProgram.A *ᵥ v = y
                 rw [hmul, hv, smul_smul, mul_inv_cancel₀ hκ, one_smul]⟩

/-- Normalized primal infeasibility witnesses for the integer formulation
recover to normalized witnesses for the original rational constraints by
scaling the multiplier by the common denominator. -/
theorem toIntegerLinearProgram_primalFarkas_iff (D : EncodedLinearProgram m n) (y : m → ℝ) :
    (D.toIntegerLinearProgram.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧
      D.toIntegerLinearProgram.toLinearProgram.b ⬝ᵥ y = 1) ↔
    (D.toLinearProgram.Aᵀ *ᵥ ((D.commonDenominator : ℝ) • y) ≤ 0 ∧
      D.toLinearProgram.b ⬝ᵥ ((D.commonDenominator : ℝ) • y) = 1) := by
  rw [D.toIntegerLinearProgram_A, D.toIntegerLinearProgram_b, transpose_smul, smul_mulVec,
    mulVec_smul, smul_dotProduct, dotProduct_smul]

/-- Normalized dual infeasibility directions for the integer formulation
recover to normalized directions for the rational objective by the same
positive scale. -/
theorem toIntegerLinearProgram_dualFarkas_iff (D : EncodedLinearProgram m n) (x : n → ℝ) :
    (D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x = 0 ∧ 0 ≤ x ∧
      D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ x = -1) ↔
    (D.toLinearProgram.A *ᵥ ((D.commonDenominator : ℝ) • x) = 0 ∧
      0 ≤ ((D.commonDenominator : ℝ) • x) ∧
      D.toLinearProgram.c ⬝ᵥ ((D.commonDenominator : ℝ) • x) = -1) := by
  have hκ : 0 < (D.commonDenominator : ℝ) := by exact_mod_cast D.commonDenominator_pos
  rw [D.toIntegerLinearProgram_A, D.toIntegerLinearProgram_c, smul_mulVec, mulVec_smul,
    smul_dotProduct, dotProduct_smul]
  simp only [Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left hκ]

end EncodedLinearProgram

end Ye
