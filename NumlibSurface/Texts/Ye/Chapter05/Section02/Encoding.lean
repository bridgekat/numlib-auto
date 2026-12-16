/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Log
import Numlib.LinearAlgebra.Matrix.Decomposition.QR

/-!
# Ye, Section 5.2.2: Binary encodings and Cramer estimates

The integer-data bounds of Theorem 5.4 and Exercise 5.4 of [ye1997interior] rest on the size of
determinants of rational data. This module defines binary encodings of rational numbers and of
square systems, and proves Cramer's rule with a common integer denominator, from which a nonzero
solution coordinate has magnitude at least the reciprocal of a Hadamard bound.

## Main definitions

* `Ye.BinaryRational`: a rational number with a signed binary numerator and a positive binary
  denominator.
* `Ye.EncodedSquareSystem`: a square encoded system.

## Main results

* `Ye.EncodedSquareSystem.exists_cramerRepresentation`: Cramer's rule with a bounded common
  denominator.
* `Ye.EncodedSquareSystem.abs_coord_ge_of_ne_zero`: a nonzero solution coordinate is at least the
  reciprocal Hadamard bound.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

/-- An encoded rational number consists of a signed binary numerator and a
positive binary denominator. An unreduced fraction is allowed. -/
structure BinaryRational where
  numerator : ℤ
  denominator : ℕ
  denominator_pos : 0 < denominator

namespace BinaryRational

/-- The real value represented by the encoded fraction. -/
noncomputable def value (a : BinaryRational) : ℝ := a.numerator / (a.denominator : ℝ)

/-- The length of the two binary magnitudes, with at least one bit each, and a
sign bit for the numerator. -/
def bitSize (a : BinaryRational) : ℕ :=
  (a.numerator.natAbs.log2 + 1) + (a.denominator.log2 + 1) + 1

/-- The two integer magnitudes are bounded by the binary exponent of the entry. -/
theorem magnitude_le_pow (a : BinaryRational) :
    (a.numerator.natAbs : ℝ) ≤ 2 ^ a.bitSize ∧
      (a.denominator : ℝ) ≤ 2 ^ a.bitSize := by
  have h (k : ℕ) : (k : ℝ) ≤ 2 ^ (k.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two k).le
  exact ⟨(h _).trans (pow_le_pow_right₀ (by norm_num) (by unfold bitSize; omega)),
    (h _).trans (pow_le_pow_right₀ (by norm_num) (by unfold bitSize; omega))⟩

/-- Bounds on the encoded magnitudes also bound the represented real number. -/
theorem abs_value_le_pow (a : BinaryRational) : |a.value| ≤ (2 : ℝ) ^ a.bitSize := by
  have hd : (1 : ℝ) ≤ (a.denominator : ℝ) := by exact_mod_cast a.denominator_pos
  unfold value
  rw [abs_div, abs_of_nonneg (le_trans zero_le_one hd), ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast]
  exact (div_le_self (by positivity) hd).trans a.magnitude_le_pow.1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiply all denominators in one row of an encoded system. -/
def rowDenominator (a : ι → BinaryRational) : ℕ :=
  ∏ j, (a j).denominator

/-- The numerator obtained by clearing denominators in one entry of an encoded row. -/
def clearedEntry (a : ι → BinaryRational) (j : ι) : ℤ :=
  ∏ k, if k = j then (a k).numerator else ((a k).denominator : ℤ)

omit [DecidableEq ι] in
/-- Clearing denominators gives a positive scaling of the encoded row. -/
theorem rowDenominator_pos (a : ι → BinaryRational) : 0 < rowDenominator a :=
  Finset.prod_pos fun j _ ↦ (a j).denominator_pos

omit [DecidableEq ι] in
/-- The row denominator is bounded in terms of the row's total binary width. -/
theorem rowDenominator_le_pow (a : ι → BinaryRational) :
    (rowDenominator a : ℝ) ≤ 2 ^ (∑ k, (a k).bitSize) := by
  rw [rowDenominator, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun k _ ↦ (a k).magnitude_le_pow.2)

/-- Casting the cleared integer entry gives the corresponding scaled real entry. -/
theorem cast_clearedEntry (a : ι → BinaryRational) (j : ι) :
    (clearedEntry a j : ℝ) = (rowDenominator a : ℝ) * (a j).value := by
  have hd : (0 : ℝ) < (a j).denominator := by exact_mod_cast (a j).denominator_pos
  unfold clearedEntry rowDenominator value
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ if k = j then (a k).numerator else ((a k).denominator : ℤ))
    (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ
    (fun k ↦ (a k).denominator) (Finset.mem_univ j)]
  simp only [Int.cast_mul, Int.cast_prod, Nat.cast_mul, Nat.cast_prod, ite_true]
  have he : ∏ k ∈ Finset.univ.erase j,
        (Int.cast (if k = j then (a k).numerator else ((a k).denominator : ℤ)) : ℝ) =
      ∏ k ∈ Finset.univ.erase j, ((a k).denominator : ℝ) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hk).1, Int.cast_natCast]
  rw [he]
  field_simp [hd.ne']

/-- The sum of the binary widths of one row bounds each cleared integer entry. -/
theorem abs_cast_clearedEntry_le (a : ι → BinaryRational) (j : ι) :
    |(clearedEntry a j : ℝ)| ≤ 2 ^ (∑ k, (a k).bitSize) := by
  unfold clearedEntry
  rw [Int.cast_prod, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
  by_cases h : k = j
  · rw [ite_eq_left h, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact (a k).magnitude_le_pow.1
  · rw [ite_eq_right h, Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact (a k).magnitude_le_pow.2

end BinaryRational

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- A square encoded system, with the right-hand side indexed by none. -/
abbrev EncodedSquareSystem (k : Type*) := k → Option k → BinaryRational

namespace EncodedSquareSystem

/-- The real coefficient matrix of the encoded system. -/
noncomputable def coefficients (a : EncodedSquareSystem k) : Matrix k k ℝ :=
  fun i j ↦ (a i (some j)).value

/-- The real right-hand side of the encoded system. -/
noncomputable def rhs (a : EncodedSquareSystem k) : k → ℝ := fun i ↦ (a i none).value

/-- The total encoded entry size plus the dimension allowance used in the
Hadamard bound. -/
def determinantExponent (a : EncodedSquareSystem k) : ℕ :=
  Fintype.card k ^ 2 + ∑ i, ∑ j, (a i j).bitSize

private theorem abs_det_le_of_rows {M : Matrix k k ℝ} (L : k → ℕ)
    (hM : ∀ i j, |M i j| ≤ (2 : ℝ) ^ L i) :
    |M.det| ≤ 2 ^ (Fintype.card k ^ 2 + ∑ i, L i) := by
  classical
  let : LinearOrder k := LinearOrder.lift' (Fintype.equivFin k) (Fintype.equivFin k).injective
  rw [← det_transpose M, ← Real.norm_eq_abs]
  apply (norm_det_le_prod_sqrt_sum_norm_sq Mᵀ).trans
  have hcard : (Fintype.card k : ℝ) ≤ 2 ^ Fintype.card k := by
    exact_mod_cast (Fintype.card k).lt_two_pow_self.le
  have hOne : (1 : ℝ) ≤ 2 ^ Fintype.card k := one_le_pow₀ (by norm_num)
  have hr : Real.sqrt (Fintype.card k : ℝ) ≤ 2 ^ Fintype.card k := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, hcard.trans ?_⟩
    exact le_self_pow₀ hOne (by norm_num)
  have ht (i : k) : Real.sqrt (∑ j, ‖Mᵀ j i‖ ^ 2) ≤ (2 : ℝ) ^ (Fintype.card k + L i) := by
    calc
      _ ≤ Real.sqrt ((Fintype.card k : ℝ) * ((2 : ℝ) ^ L i) ^ 2) := by
        apply Real.sqrt_le_sqrt
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.norm_eq_abs,
          transpose_apply] using
          (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
            pow_le_pow_left₀ (abs_nonneg (M i j)) (hM i j) 2)
      _ = Real.sqrt (Fintype.card k : ℝ) * 2 ^ L i := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ ≤ _ := by rw [pow_add]; gcongr
  calc
    _ ≤ ∏ i, (2 : ℝ) ^ (Fintype.card k + L i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ ht i)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Nat.nsmul_eq_mul, pow_two]

/-- Cramer's rule for a nonsingular encoded square system. Its solution
coordinates can each be written as a numerator and a common nonzero integer
denominator bounded by the stated binary exponent. -/
theorem exists_cramerRepresentation (a : EncodedSquareSystem k)
    {v : k → ℝ} (hdet : a.coefficients.det ≠ 0) (hv : a.coefficients *ᵥ v = a.rhs) :
    ∃ D : ℤ, D ≠ 0 ∧ |(D : ℝ)| ≤ 2 ^ a.determinantExponent ∧
      ∀ j, ∃ N : ℤ, |(N : ℝ)| ≤ 2 ^ a.determinantExponent ∧
        v j = (N : ℝ) / D := by
  let M : Matrix k k ℤ := fun i j ↦ BinaryRational.clearedEntry (a i) (some j)
  let b : k → ℤ := fun i ↦ BinaryRational.clearedEntry (a i) none
  let r : k → ℝ := fun i ↦ BinaryRational.rowDenominator (a i)
  let MR := M.map (Int.castRingHom ℝ)
  let br : k → ℝ := fun i ↦ b i
  have hr (i : k) : 0 < r i := by
    change (0 : ℝ) < (BinaryRational.rowDenominator (a i) : ℝ)
    exact_mod_cast BinaryRational.rowDenominator_pos (a i)
  have hMR : MR = diagonal r * a.coefficients := by
    ext i j
    rw [diagonal_mul]
    exact BinaryRational.cast_clearedEntry (a i) (some j)
  have hbr : br = diagonal r *ᵥ a.rhs := by
    funext i
    rw [mulVec_diagonal]
    exact BinaryRational.cast_clearedEntry (a i) none
  have hsolve : MR *ᵥ v = br := by rw [hMR, ← mulVec_mulVec, hv, hbr]
  have hMRdet : MR.det ≠ 0 := by
    rw [hMR, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_pos (fun i _ ↦ hr i)).ne' hdet
  have hD : (M.det : ℝ) = MR.det := (Int.castRingHom ℝ).map_det M
  have hDnz : M.det ≠ 0 := by
    intro he
    exact hMRdet (by rw [← hD, he, Int.cast_zero])
  have hn : ∀ j, |MR.det| ≤ 2 ^ a.determinantExponent ∧
      |(MR.updateCol j br).det| ≤ 2 ^ a.determinantExponent := by
    intro j
    constructor
    · apply abs_det_le_of_rows (fun i ↦ ∑ l, (a i l).bitSize)
      exact fun i l ↦ BinaryRational.abs_cast_clearedEntry_le (a i) (some l)
    · apply abs_det_le_of_rows (fun i ↦ ∑ l, (a i l).bitSize)
      intro i l
      by_cases hl : l = j
      · subst l
        rw [updateCol_self]
        exact BinaryRational.abs_cast_clearedEntry_le (a i) none
      · rw [updateCol_ne hl]
        exact BinaryRational.abs_cast_clearedEntry_le (a i) (some l)
  refine ⟨M.det, hDnz, ?_, fun j ↦ ?_⟩
  · rw [hD]
    exact abs_det_le_of_rows (fun i ↦ ∑ l, (a i l).bitSize)
      (fun i l ↦ BinaryRational.abs_cast_clearedEntry_le (a i) (some l))
  have hE : ((M.updateCol j b).det : ℝ) = (MR.updateCol j br).det := by
    rw [show ((M.updateCol j b).det : ℝ) = ((M.updateCol j b).map (Int.castRingHom ℝ)).det from
      (Int.castRingHom ℝ).map_det _]
    congr 1
    exact map_updateCol (Int.castRingHom ℝ)
  refine ⟨(M.updateCol j b).det, hE ▸ (hn j).2, ?_⟩
  have hinv := MR.det_smul_inv_mulVec_eq_cramer br (isUnit_iff_ne_zero.mpr hMRdet)
  rw [← hsolve, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMRdet),
    one_mulVec, hsolve] at hinv
  have hj : MR.det * v j = (MR.updateCol j br).det := by
    simpa only [Pi.smul_apply, smul_eq_mul, cramer_apply] using congrFun hinv j
  rw [hD, hE, eq_div_iff hMRdet, mul_comm]
  exact hj

/-- Any nonzero solution coordinate has magnitude at least the reciprocal
Hadamard bound, because the corresponding integer Cramer numerator is nonzero. -/
theorem abs_coord_ge_of_ne_zero (a : EncodedSquareSystem k)
    {v : k → ℝ} (hdet : a.coefficients.det ≠ 0) (hv : a.coefficients *ᵥ v = a.rhs)
    {j : k} (hj : v j ≠ 0) :
    ((2 : ℝ) ^ a.determinantExponent)⁻¹ ≤ |v j| := by
  obtain ⟨D, hD, hDsize, hrep⟩ := a.exists_cramerRepresentation hdet hv
  obtain ⟨N, hNsize, he⟩ := hrep j
  have hN : N ≠ 0 := by
    intro h
    exact hj (by rw [he, h, Int.cast_zero, zero_div])
  have hDpos : 0 < |(D : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  have hNabs : (1 : ℝ) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  rw [he, abs_div]
  calc
    _ ≤ |(D : ℝ)|⁻¹ := inv_anti₀ hDpos hDsize
    _ ≤ _ := by rw [← one_div]; exact div_le_div_of_nonneg_right hNabs hDpos.le

end EncodedSquareSystem

end Ye
