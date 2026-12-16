/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.OneWideIntegerRow
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapRadius

/-!
# Ye, Section 5.3.2: Determinant bounds for the capped integer program

For integer data, every minor of the capped split form of (HSDP) lies between two powers of two
whose exponents are linear in the input width, with the one rational cap row charged once. This
bounds the projection condition number of the capped program for every guessed support, as needed
for Theorem 5.10 of [ye1997interior].

## Main results

* `Ye.homogeneousCappedStandard_binary_minor_bounds`: the bounds on the nonzero minors.
* `Ye.homogeneousCappedStandard_projectionCondition_le_binary`: the bound on the projection
  condition number.
-/

open Matrix Set
open scoped Matrix BigOperators

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "R" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "V" => (m ⊕ Unit) ⊕ ((m ⊕ Unit) ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit)))

private noncomputable def integerHomogeneousCapSkew (I : IntegerLinearProgram m n) : Matrix R R ℤ :=
  fun i j ↦ homogeneousIntegerSupportConstraintMatrix I ∅ (.inl i) (.inl j)

private theorem integerHomogeneousCapSkew_cast (I : IntegerLinearProgram m n) :
    (integerHomogeneousCapSkew I).map (Int.castRingHom ℝ) =
      homogeneousSelfDualSkewMatrix I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) := by
  ext i j
  have h := congrFun (congrFun
    (homogeneousIntegerSupportConstraintMatrix_map_eq I ∅) (.inl i)) (.inl j)
  rw [homogeneousSupportConstraintMatrix_apply] at h
  exact h

/-- Retain all integral coefficients of the capped standard-form matrix
and set the one cap row to zero. -/
noncomputable def homogeneousIntegerCapBaseMatrix (I : IntegerLinearProgram m n) :
    Matrix (R ⊕ Unit) (V ⊕ Unit) ℤ := by
  classical
  let H := integerHomogeneousCapSkew I
  exact fun
    | .inl i, .inl (.inl j) => H i (.inl j)
    | .inl i, .inl (.inr (.inl j)) => -H i (.inl j)
    | .inl i, .inl (.inr (.inr (.inl j))) => H i (.inr j)
    | .inl (.inr i), .inl (.inr (.inr (.inr j))) => if i = j then -1 else 0
    | _, _ => 0

open scoped Classical in
/-- Only the cap row is replaced in the integer-base matrix. -/
theorem homogeneousIntegerCapBaseMatrix_updateRow (I : IntegerLinearProgram m n) (r : ℝ) :
    ((homogeneousIntegerCapBaseMatrix I).map (Int.castRingHom ℝ)).updateRow (.inr ())
      (Sum.elim (lpCentralCapWeights (homogeneousSplitStandard I.toLinearProgram)
        (homogeneousSplitStart (m := m) (n := n) r) (homogeneousCentralCapMean n))
        (fun _ : Unit ↦ 1)) = (homogeneousCappedStandard I.toLinearProgram r).A := by
  classical
  ext i j
  have h (i j : R) : (integerHomogeneousCapSkew I i j : ℝ) =
      homogeneousSelfDualSkewMatrix I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) i j :=
    congrFun (congrFun (integerHomogeneousCapSkew_cast I) i) j
  rcases i with (i | ⟨⟩)
  · have he : Sum.inl i ≠ Sum.inr () := Sum.inl_ne_inr
    rw [updateRow_ne he, Matrix.map_apply]
    rcases i with (i | i) <;> rcases j with ((j | j | j | j) | ⟨⟩) <;>
      simp [homogeneousIntegerCapBaseMatrix, homogeneousCappedStandard, lpOneRowCap,
        homogeneousSplitStandard, apply_ite, h]
  · rw [updateRow_self]
    cases j <;> rfl

/-- The original rows of the capped matrix have linear total sparse
width. The two free blocks duplicate at most all skew coefficients. -/
theorem homogeneousIntegerCapBaseMatrix_sparseWidth_le (I : IntegerLinearProgram m n) :
    (∑ i, ∑ j, sparseIntegerWidth (homogeneousIntegerCapBaseMatrix I i j)) ≤
      2 * (10 * I.bitSize + 5) + (Fintype.card n + 1) := by
  classical
  let Z := homogeneousIntegerSupportConstraintMatrix I ∅
  let H := integerHomogeneousCapSkew I
  let A := homogeneousIntegerCapBaseMatrix I
  have hH : (∑ i, ∑ j, sparseIntegerWidth (H i j)) ≤ 10 * I.bitSize + 5 := by
    refine le_trans ?_ (homogeneousIntegerSupportConstraintMatrix_sparseWidth_le I ∅)
    calc
      _ ≤ ∑ i : R, ∑ j : HomogeneousSupportColumn m n, sparseIntegerWidth (Z (.inl i) j) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Fintype.sum_sum_type (fun j : HomogeneousSupportColumn m n ↦
          sparseIntegerWidth (Z (.inl i) j))]
        exact Nat.le_add_right _ _
      _ ≤ _ := by
        rw [Fintype.sum_sum_type (fun i : HomogeneousSupportRow m n ↦
          ∑ j : HomogeneousSupportColumn m n, sparseIntegerWidth (Z i j))]
        exact Nat.le_add_right _ _
  have hA :
      (∑ i : R ⊕ Unit, ∑ j : V ⊕ Unit, sparseIntegerWidth (A i j)) ≤
        2 * (∑ i : R, ∑ j : R, sparseIntegerWidth (H i j)) + (Fintype.card n + 1) := by
    have hr (i : R) :
        (∑ j : V ⊕ Unit, sparseIntegerWidth (A (.inl i) j)) ≤
          2 * (∑ j : R, sparseIntegerWidth (H i j)) + if i.isRight then 1 else 0 := by
      cases i with
      | inl i =>
        simp only [H, A, homogeneousIntegerCapBaseMatrix, Fintype.sum_sum_type, Fintype.sum_unique,
          sparseIntegerWidth_neg, sparseIntegerWidth_zero, Finset.sum_const_zero, add_zero,
          Sum.isRight_inl, Bool.false_eq_true, ite_false]
        omega
      | inr i =>
        simp only [H, A, homogeneousIntegerCapBaseMatrix, Fintype.sum_sum_type, Fintype.sum_unique,
          sparseIntegerWidth_neg, sparseIntegerWidth_zero, sparseIntegerWidth_one,
          apply_ite, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero,
          Sum.isRight_inr]
        omega
    rw [Fintype.sum_sum_type (fun i : R ⊕ Unit ↦ ∑ j : V ⊕ Unit, sparseIntegerWidth (A i j))]
    have hzero : (∑ i : Unit, ∑ j : V ⊕ Unit, sparseIntegerWidth (A (.inr i) j)) = 0 := by
      simp [A, homogeneousIntegerCapBaseMatrix]
    rw [hzero, add_zero]
    refine (Finset.sum_le_sum fun i _ ↦ hr i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_sum_type]
    simp [Fintype.card_sum]
  exact hA.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hH) _)

/-- Every weight of the homogeneous cap has magnitude at most two for radius at least one. -/
theorem homogeneousCappedStandard_weight_abs_le_two
    (I : IntegerLinearProgram m n) {r : ℝ} (hr : 1 ≤ r) (j : V) :
    |lpCentralCapWeights (homogeneousSplitStandard I.toLinearProgram)
        (homogeneousSplitStart (m := m) (n := n) r) (homogeneousCentralCapMean n) j| ≤ 2 := by
  have hR : 0 < r := zero_lt_one.trans_le hr
  have hN : 0 < (Fintype.card n : ℝ) + 1 := by positivity
  have hdiv : ((Fintype.card n : ℝ) + 1) / (4 * ((Fintype.card n : ℝ) + 1)) = 1 / 4 := by
    field_simp [hN.ne']
  have hi : |r⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (inv_le_one_of_one_le₀ hr).trans (by norm_num)
  rcases j with ((i | ⟨⟩) | (i | ⟨⟩) | j)
  · simpa [lpCentralCapWeights, homogeneousSplitStandard, homogeneousSplitStart] using hi
  · norm_num [lpCentralCapWeights, homogeneousSplitStandard, homogeneousSplitStart,
      homogeneousCentralCapMean, homogeneousSelfDualOffsets_unitStart, hdiv]
  · simpa [lpCentralCapWeights, homogeneousSplitStandard, homogeneousSplitStart] using hi
  · change |(1 : ℝ)⁻¹ - -(homogeneousSelfDualOffsets I.toLinearProgram 1 0 1).gap /
      homogeneousCentralCapMean n| ≤ 2
    rw [inv_one, homogeneousSelfDualOffsets_unitStart, homogeneousCentralCapMean, neg_div, hdiv]
    norm_num
  · cases j <;> norm_num [lpCentralCapWeights, homogeneousSplitStandard, homogeneousSplitStart]

/-- Every minor of the actual capped matrix has an exponential bound
with exponent linear in the original integer data width. Charging the
single cap row by its one-norm avoids multiplying the width of the
common multiplier radius by the number of split coordinates. -/
theorem homogeneousCappedStandard_abs_det_minor_le_binary
    {k : Type*} [Fintype k] [DecidableEq k] (I : IntegerLinearProgram m n) {radius : ℝ}
    (hR : 1 ≤ radius) (r : k ↪ (R ⊕ Unit)) (c : k ↪ (V ⊕ Unit)) :
    |((homogeneousCappedStandard I.toLinearProgram radius).A.submatrix r c).det| ≤
      (2 : ℝ) ^ (22 * I.bitSize + 15) := by
  classical
  let L := I.bitSize
  let vv := Sum.elim (lpCentralCapWeights (homogeneousSplitStandard I.toLinearProgram)
    (homogeneousSplitStart (m := m) (n := n) radius) (homogeneousCentralCapMean n))
    (fun _ : Unit ↦ 1)
  have hd : Fintype.card m + Fintype.card n ≤ L := integerLinearProgram_card_sum_le_bitSize I
  have hcard : Fintype.card (V ⊕ Unit) ≤ 2 * L + 5 := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hD : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast L.lt_two_pow_self.le
  have hD₁ : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  have hv (i : V ⊕ Unit) : |vv i| ≤ 2 := by
    rcases i with (i | ⟨⟩)
    · exact homogeneousCappedStandard_weight_abs_le_two I hR i
    · norm_num [vv]
  have hsum : (∑ j, |vv j|) ≤ (2 : ℝ) ^ (L + 4) := by
    calc
      _ ≤ ∑ _j : V ⊕ Unit, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hv j
      _ = 2 * (Fintype.card (V ⊕ Unit) : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        have hh : (Fintype.card (V ⊕ Unit) : ℝ) ≤ 2 * (L : ℝ) + 5 := by exact_mod_cast hcard
        rw [pow_add]
        norm_num only [show (2 : ℝ) ^ 4 = 16 by norm_num]
        linarith only [hh, hD, hD₁]
  rw [← homogeneousIntegerCapBaseMatrix_updateRow]
  refine (abs_det_replacedRow_minor_le_pow (homogeneousIntegerCapBaseMatrix I) (.inr ()) vv
    hsum r c).trans ?_
  apply pow_le_pow_right₀ (by norm_num)
  have hw := homogeneousIntegerCapBaseMatrix_sparseWidth_le I
  omega

private def homogeneousIntegerCapClearedRow (r : ℕ) : V ⊕ Unit → ℤ
  | .inl (.inl (.inl _)) => 4
  | .inl (.inl (.inr _)) => r
  | .inl (.inr (.inl (.inl _))) => 4
  | .inl (.inr (.inl (.inr _))) => 5 * (r : ℤ)
  | _ => 4 * (r : ℤ)

open scoped Classical in
/-- Clearing the denominator of the cap row requires only the multiplier
radius times four, with no product over its entries. -/
theorem homogeneousCappedStandard_clear_row (I : IntegerLinearProgram m n)
    {r : ℕ} (hr : 0 < r) :
    let A := (homogeneousCappedStandard I.toLinearProgram r).A
    let J := (homogeneousIntegerCapBaseMatrix I).updateRow (.inr ())
      (homogeneousIntegerCapClearedRow r)
    J.map (Int.castRingHom ℝ) = A.updateRow (.inr ())
      ((4 * (r : ℝ)) • A (.inr ())) := by
  classical
  intro A
  dsimp only
  let z := homogeneousIntegerCapClearedRow (m := m) (n := n) r
  let w := lpCentralCapWeights (homogeneousSplitStandard I.toLinearProgram)
    (homogeneousSplitStart (m := m) (n := n) r) (homogeneousCentralCapMean n)
  let v := Sum.elim w (fun _ : Unit ↦ (1 : ℝ))
  have hN : 0 < (Fintype.card n : ℝ) + 1 := by positivity
  have hdiv : ((Fintype.card n : ℝ) + 1) / (4 * ((Fintype.card n : ℝ) + 1)) = 1 / 4 := by
    field_simp [hN.ne']
  have hz (j : V ⊕ Unit) : (z j : ℝ) = (4 * (r : ℝ)) * v j := by
    rcases j with (((j | ⟨⟩) | (j | ⟨⟩) | j) | ⟨⟩)
    · change (4 : ℝ) = 4 * (r : ℝ) * ((r : ℝ)⁻¹ - 0 / _)
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [zero_div, sub_zero, mul_assoc, mul_inv_cancel₀ hr', mul_one]
    · change (r : ℝ) = 4 * (r : ℝ) *
        ((2 : ℝ)⁻¹ - (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1).gap /
          homogeneousCentralCapMean n)
      rw [homogeneousSelfDualOffsets_unitStart, homogeneousCentralCapMean, hdiv]
      ring
    · change (4 : ℝ) = 4 * (r : ℝ) * ((r : ℝ)⁻¹ - 0 / _)
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [zero_div, sub_zero, mul_assoc, mul_inv_cancel₀ hr', mul_one]
    · change ((5 * (r : ℤ) : ℤ) : ℝ) = 4 * (r : ℝ) *
        ((1 : ℝ)⁻¹ - -(homogeneousSelfDualOffsets I.toLinearProgram 1 0 1).gap /
          homogeneousCentralCapMean n)
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, inv_one,
        homogeneousSelfDualOffsets_unitStart, homogeneousCentralCapMean, neg_div, hdiv]
      ring
    · cases j <;>
        norm_num [z, v, w, lpCentralCapWeights, homogeneousSplitStart,
          homogeneousSplitStandard, homogeneousIntegerCapClearedRow]
    · norm_num [z, v, homogeneousIntegerCapClearedRow]
  have hA :
      A = ((homogeneousIntegerCapBaseMatrix I).map (Int.castRingHom ℝ)).updateRow (.inr ()) v :=
    (homogeneousIntegerCapBaseMatrix_updateRow I r).symm
  rw [hA]
  ext i j
  change ((((homogeneousIntegerCapBaseMatrix I).updateRow (.inr ()) z) i j : ℤ) : ℝ) = _
  rcases i with (i | ⟨⟩)
  · have hi : Sum.inl i ≠ Sum.inr () := Sum.inl_ne_inr
    rw [updateRow_ne hi, updateRow_ne hi, updateRow_ne hi]
    rfl
  · rw [updateRow_self, updateRow_self]
    change (z j : ℝ) = (4 * (r : ℝ)) * (A.updateRow (.inr ()) v) (.inr ()) j
    rw [updateRow_self]
    exact hz j

private theorem abs_cast_integer_det_one_le {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℤ) (hA : (A.map (Int.castRingHom ℝ)).det ≠ 0) :
    1 ≤ |(A.map (Int.castRingHom ℝ)).det| := by
  have he : (A.det : ℝ) = (A.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det A
  rw [← he] at hA ⊢
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (by exact_mod_cast hA))

/-- Every nonzero minor of the capped coefficient matrix has magnitude
at least the reciprocal of the one cap denominator. -/
theorem homogeneousCappedStandard_abs_det_minor_ge_inv
    {k : Type*} [Fintype k] [DecidableEq k] (I : IntegerLinearProgram m n) {radius : ℕ}
    (hR : 0 < radius) (r : k ↪ (R ⊕ Unit)) (c : k ↪ (V ⊕ Unit))
    (hdet : ((homogeneousCappedStandard I.toLinearProgram radius).A.submatrix r c).det ≠ 0) :
    (4 * (radius : ℝ))⁻¹ ≤
      |((homogeneousCappedStandard I.toLinearProgram radius).A.submatrix r c).det| := by
  classical
  let A := (homogeneousCappedStandard I.toLinearProgram radius).A
  let q := 4 * (radius : ℝ)
  let v := A (.inr ())
  let J := (homogeneousIntegerCapBaseMatrix I).updateRow (.inr ())
    (homogeneousIntegerCapClearedRow radius)
  let C := A.submatrix r c
  let K := ((J.submatrix r c).map (Int.castRingHom ℝ))
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq₁ : 1 ≤ q := by
    have h : (1 : ℝ) ≤ radius := by exact_mod_cast hR
    dsimp only [q]
    linarith only [h]
  have hJ : J.map (Int.castRingHom ℝ) = A.updateRow (.inr ()) (q • v) :=
    homogeneousCappedStandard_clear_row I hR
  have hK : K = (A.updateRow (.inr ()) (q • v)).submatrix r c := by
    rw [← hJ]
    rfl
  by_cases he : ∃ i : k, r i = Sum.inr ()
  · obtain ⟨i, hi⟩ := he
    have hC : K = C.updateRow i (q • C i) := by
      ext a j
      rw [hK]
      change (A.updateRow (.inr ()) (q • v)) (r a) (c j) = (C.updateRow i (q • C i)) a j
      by_cases h : a = i
      · subst a
        rw [hi, updateRow_self, updateRow_self]
        change q * A (.inr ()) (c j) = q * A (r i) (c j)
        rw [hi]
      · have h' : r a ≠ Sum.inr () := fun h' ↦ h (r.injective (h'.trans hi.symm))
        rw [updateRow_ne h', updateRow_ne h]
        rfl
    have hdet' : K.det = q * C.det := by
      rw [hC, det_updateRow_smul, updateRow_eq_self]
    have hK' : K.det ≠ 0 := hdet' ▸ mul_ne_zero hq.ne' hdet
    have hb := abs_cast_integer_det_one_le (J.submatrix r c) hK'
    change (1 : ℝ) ≤ |K.det| at hb
    rw [hdet', abs_mul, abs_of_pos hq] at hb
    exact (inv_le_iff_one_le_mul₀ hq).mpr (by simpa only [mul_comm] using hb)
  · have hC : K = C := by
      ext i j
      rw [hK]
      change (A.updateRow (.inr ()) (q • v)) (r i) (c j) = A (r i) (c j)
      rw [updateRow_ne (fun hi ↦ he ⟨i, hi⟩)]
    have hne : K.det ≠ 0 := by rwa [hC]
    have hb := abs_cast_integer_det_one_le (J.submatrix r c) hne
    change 1 ≤ |K.det| at hb
    rw [hC] at hb
    exact (inv_le_one_of_one_le₀ hq₁).trans hb


/-- With the explicit dyadic radius, each nonzero minor lies between two
powers of two with exponents linear in the original integer data width. -/
theorem homogeneousCappedStandard_binary_minor_bounds
    {k : Type*} [Fintype k] [DecidableEq k] (I : IntegerLinearProgram m n)
    (r : k ↪ (R ⊕ Unit)) (c : k ↪ (V ⊕ Unit)) :
    let R₀ := (2 : ℕ) ^ (6 * I.bitSize + 3)
    let d := ((homogeneousCappedStandard I.toLinearProgram R₀).A.submatrix r c).det
    d ≠ 0 → ((2 : ℝ) ^ (6 * I.bitSize + 5))⁻¹ ≤ |d| ∧
      |d| ≤ (2 : ℝ) ^ (22 * I.bitSize + 15) := by
  intro R₀ d hd
  have hp : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR : (1 : ℝ) ≤ R₀ := by exact_mod_cast hp
  have he : 4 * (R₀ : ℝ) = 2 ^ (6 * I.bitSize + 5) := by
    dsimp only [R₀]
    rw [Nat.cast_pow, Nat.cast_ofNat, show 6 * I.bitSize + 5 = (6 * I.bitSize + 3) + 2 by omega,
      pow_add]
    norm_num
    ring
  have hlow := homogeneousCappedStandard_abs_det_minor_ge_inv I hp r c hd
  rw [he] at hlow
  exact ⟨hlow, homogeneousCappedStandard_abs_det_minor_le_binary I hR r c⟩


/-- Inverse entries of any invertible capped minor have a binary bound
linear in the original input length. -/
theorem homogeneousCappedStandard_inverse_minor_entry_le_binary
    {k : ℕ} (I : IntegerLinearProgram m n)
    (r : Fin k ↪ (R ⊕ Unit)) (c : Fin k ↪ (V ⊕ Unit)) :
    let R₀ := (2 : ℕ) ^ (6 * I.bitSize + 3)
    let A := (homogeneousCappedStandard I.toLinearProgram R₀).A.submatrix r c
    A.det ≠ 0 → ∀ i j, |A⁻¹ i j| ≤ (2 : ℝ) ^ (28 * I.bitSize + 20) := by
  classical
  intro R₀ A hA i j
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hp : 0 < R₀ := by dsimp only [R₀]; positivity
    have hR : (1 : ℝ) ≤ R₀ := by exact_mod_cast hp
    have hlow := (homogeneousCappedStandard_binary_minor_bounds I r c hA).1
    let r' := (Fin.succAboveEmb j).trans r
    let c' := (Fin.succAboveEmb i).trans c
    have hc : A.submatrix j.succAbove i.succAbove =
        (homogeneousCappedStandard I.toLinearProgram R₀).A.submatrix r' c' := rfl
    have hcof : |A.adjugate i j| ≤ (2 : ℝ) ^ (22 * I.bitSize + 15) := by
      rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, hc]
      exact homogeneousCappedStandard_abs_det_minor_le_binary I hR r' c'
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', abs_mul, abs_inv]
    have hden : |A.det|⁻¹ ≤ (2 : ℝ) ^ (6 * I.bitSize + 5) := by
      have h := inv_anti₀ (by positivity :
        0 < ((2 : ℝ) ^ (6 * I.bitSize + 5))⁻¹) hlow
      simpa only [inv_inv] using h
    refine (mul_le_mul hden hcof (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega

open scoped Classical Matrix.Norms.L2Operator in
/-- The Moore–Penrose norm of any capped column block is exponentially
bounded in the original integer width, with no rank premise on the block. -/
theorem homogeneousCappedStandard_columnBlock_pinv_le_binary
    (I : IntegerLinearProgram m n) (B : Finset (V ⊕ Unit)) :
    let R₀ := (2 : ℕ) ^ (6 * I.bitSize + 3)
    let A := lpColumnBlock (homogeneousCappedStandard I.toLinearProgram R₀).A B
    ‖A.pinv‖ ≤ (2 : ℝ) ^ (29 * I.bitSize + 22) := by
  classical
  intro R₀ A
  obtain ⟨r, c, hd⟩ := A.exists_det_submatrix_ne_zero
  let M := A.submatrix r c
  let f : Fin A.rank ↪ (R ⊕ Unit) := ⟨r, A.injective_of_det_submatrix_ne_zero_left hd⟩
  let e : Fin A.rank ↪ (V ⊕ Unit) :=
    (⟨c, A.injective_of_det_submatrix_ne_zero_right hd⟩ : Fin A.rank ↪ B).trans
      ⟨Subtype.val, Subtype.val_injective⟩
  have hM : M = (homogeneousCappedStandard I.toLinearProgram R₀).A.submatrix f e := rfl
  have hentry (i j : Fin A.rank) : ‖M⁻¹ i j‖ ≤ (2 : ℝ) ^ (28 * I.bitSize + 20) := by
    rw [Real.norm_eq_abs, hM]
    exact homogeneousCappedStandard_inverse_minor_entry_le_binary I f e (hM ▸ hd) i j
  have hnorm := l2_opNorm_le_sqrt_card_mul_of_forall_norm_le M⁻¹ (by positivity) hentry
  rw [lpOpNorm_two, Fintype.card_fin, ← pow_two,
    Real.sqrt_sq (by positivity : 0 ≤ (A.rank : ℝ))] at hnorm
  have hdim := integerLinearProgram_card_sum_le_bitSize I
  have hR : Fintype.card (R ⊕ Unit) ≤ I.bitSize + 3 := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hL : (I.bitSize : ℝ) ≤ 2 ^ I.bitSize := by exact_mod_cast I.bitSize.lt_two_pow_self.le
  have h₁ : (1 : ℝ) ≤ 2 ^ I.bitSize := one_le_pow₀ (by norm_num)
  have hrk : (A.rank : ℝ) ≤ (2 : ℝ) ^ (I.bitSize + 2) := by
    have hh := (rank_le_card_height A).trans hR
    have hh' : (A.rank : ℝ) ≤ (I.bitSize : ℝ) + 3 := by exact_mod_cast hh
    rw [pow_add]
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith only [hL, h₁, hh']
  refine ((A.norm_pinv_le_norm_inv_maximalMinor hd).trans hnorm).trans ?_
  calc
    _ ≤ (2 : ℝ) ^ (I.bitSize + 2) * (2 : ℝ) ^ (28 * I.bitSize + 20) :=
      mul_le_mul_of_nonneg_right hrk (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

open scoped Classical in
/-- The cap LP's projection condition has a linear binary exponent,
uniformly over all guessed supports, including rank-deficient blocks. -/
theorem homogeneousCappedStandard_projectionCondition_le_binary
    (I : IntegerLinearProgram m n) (B : Finset (V ⊕ Unit)) :
    let R₀ := (2 : ℕ) ^ (6 * I.bitSize + 3)
    projectionConditionBound (homogeneousCappedStandard I.toLinearProgram R₀).A B ≤
      (2 : ℝ) ^ (52 * I.bitSize + 40) := by
  classical
  intro R₀
  let A := (homogeneousCappedStandard I.toLinearProgram R₀).A
  let C := lpColumnBlock A Bᶜ
  have hcomp (i : R ⊕ Unit) (j : ↥(Bᶜ)) : ‖C i j‖ ≤ (2 : ℝ) ^ (22 * I.bitSize + 15) := by
    rw [Real.norm_eq_abs]
    let r : Fin 1 ↪ (R ⊕ Unit) := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let c : Fin 1 ↪ (V ⊕ Unit) := ⟨fun _ ↦ j.1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hR : (1 : ℝ) ≤ R₀ := by
      dsimp only [R₀]
      exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
    have h := homogeneousCappedStandard_abs_det_minor_le_binary I hR r c
    rwa [Matrix.det_fin_one] at h
  have hC := l2_opNorm_le_sqrt_card_mul_of_forall_norm_le C (by positivity) hcomp
  have hwidth := integerLinearProgram_card_sum_le_bitSize I
  have hr : Fintype.card (R ⊕ Unit) ≤ 2 * I.bitSize + 5 := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hc : Fintype.card (↥(Bᶜ)) ≤ 2 * I.bitSize + 5 := by
    have hQ : Fintype.card (V ⊕ Unit) ≤ 2 * I.bitSize + 5 := by
      simp only [Fintype.card_sum, Fintype.card_unit]
      omega
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hQ
  have hV : (2 * (I.bitSize : ℝ) + 5) ≤ (2 : ℝ) ^ (I.bitSize + 3) := by
    have hL : (I.bitSize : ℝ) ≤ 2 ^ I.bitSize := by exact_mod_cast I.bitSize.lt_two_pow_self.le
    have h₁ : (1 : ℝ) ≤ 2 ^ I.bitSize := one_le_pow₀ (by norm_num)
    rw [pow_add]
    norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
    linarith only [hL, h₁]
  have hprod : (Fintype.card (R ⊕ Unit) : ℝ) * Fintype.card (↥(Bᶜ)) ≤
      ((2 : ℝ) ^ (I.bitSize + 3)) ^ 2 := by
    have h₁ : (Fintype.card (R ⊕ Unit) : ℝ) ≤ 2 * (I.bitSize : ℝ) + 5 := by exact_mod_cast hr
    have h₂ : (Fintype.card (↥(Bᶜ)) : ℝ) ≤ 2 * (I.bitSize : ℝ) + 5 := by exact_mod_cast hc
    rw [pow_two]
    exact mul_le_mul (h₁.trans hV) (h₂.trans hV) (by positivity) (by positivity)
  have hCnorm : lpOpNorm 2 C ≤ (2 : ℝ) ^ (23 * I.bitSize + 18) := by
    have hh := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq (by positivity)] at hh
    refine (hC.trans (mul_le_mul_of_nonneg_right hh (by positivity))).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega
  have hBnorm := homogeneousCappedStandard_columnBlock_pinv_le_binary I B
  unfold projectionConditionBound
  apply max_le (one_le_pow₀ (by norm_num))
  open scoped Classical Matrix.Norms.L2Operator in
  have hle :
      ‖(lpColumnBlock A B).pinv * C‖ ≤ (2 : ℝ) ^ (52 * I.bitSize + 40) := by
    have hmul := lpOpNorm_mul_le (p := 2) (lpColumnBlock A B).pinv C
    simp only [lpOpNorm_two] at hmul
    refine hmul.trans ?_
    rw [lpOpNorm_two C] at hCnorm
    refine (mul_le_mul hBnorm hCnorm (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega
  exact hle

end Ye
