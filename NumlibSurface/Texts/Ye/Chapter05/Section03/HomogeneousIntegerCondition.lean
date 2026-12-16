/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.SparseInverseBound
import NumlibSurface.Texts.Ye.Chapter05.Section04.IntegerRadius
import NumlibSurface.Texts.Ye.Chapter06.Section03.AffineSupportCorrection

/-!
# Ye, Section 5.3.2: Integer coefficients of the homogeneous face correction

For integer data, the linear system of the face correction in the homogeneous termination test of
Section 5.3.2 of [ye1997interior] has integer coefficients whose total width is linear in the input
width, uniformly over the guessed supports. This bounds the norm of its Moore–Penrose inverse.

## Main results

* `Ye.homogeneousSupportConstraintMatrix_pinv_norm_le_integer`: the norm of the correction inverse
  is at most its rank times a power of two linear in the input width.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

private theorem natAbs_lt_pow_sparseIntegerWidth (z : ℤ) :
    z.natAbs < 2 ^ sparseIntegerWidth z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sparseIntegerWidth, ite_eq_right hz, Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self Nat.one_lt_two _

/-- Binary magnitude width is subadditive, with vanishing width at zero. -/
theorem sparseIntegerWidth_add (u v : ℤ) :
    sparseIntegerWidth (u + v) ≤ sparseIntegerWidth u + sparseIntegerWidth v := by
  by_cases h : u + v = 0
  · simp [h]
  rw [sparseIntegerWidth, ite_eq_right h, Nat.log2_eq_log_two]
  apply Nat.succ_le_of_lt
  apply Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr h)
  have htri := Int.natAbs_add_le u v
  have hu := Nat.succ_le_of_lt (natAbs_lt_pow_sparseIntegerWidth u)
  have hv := Nat.succ_le_of_lt (natAbs_lt_pow_sparseIntegerWidth v)
  have hprod := Nat.mul_le_mul hu hv
  rw [pow_add]
  nlinarith only [htri, hprod, Nat.zero_le (u.natAbs * v.natAbs)]

/-- The sum of the widths bounds the width of an integer sum. -/
theorem sparseIntegerWidth_sum {ι : Type*} (s : Finset ι) (u : ι → ℤ) :
    sparseIntegerWidth (∑ j ∈ s, u j) ≤ ∑ j ∈ s, sparseIntegerWidth (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (sparseIntegerWidth_add _ _).trans (Nat.add_le_add_left ih _)

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "HP" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "HC" => HomogeneousSupportColumn m n
local notation "HR" => HomogeneousSupportRow m n

private def integerOffsetB (I : IntegerLinearProgram m n) (i : m) : ℤ :=
  I.b i - ∑ j, I.A i j

private def integerOffsetC (I : IntegerLinearProgram m n) (j : n) : ℤ := I.c j - 1

private def integerOffsetZ (I : IntegerLinearProgram m n) : ℤ := (∑ j, I.c j) + 1

private def integerSkew (I : IntegerLinearProgram m n) : Matrix HP HP ℤ
  | .inl (.inl _), .inl (.inl _) => 0
  | .inl (.inl i), .inl (.inr _) => integerOffsetB I i
  | .inl (.inr _), .inl (.inl i) => -integerOffsetB I i
  | .inl (.inr _), .inl (.inr _) => 0
  | .inl (.inl i), .inr (.inl j) => I.A i j
  | .inl (.inl i), .inr (.inr _) => -I.b i
  | .inl (.inr _), .inr (.inl j) => integerOffsetC I j
  | .inl (.inr _), .inr (.inr _) => -integerOffsetZ I
  | .inr (.inl j), .inl (.inl i) => -I.A i j
  | .inr (.inl j), .inl (.inr _) => -integerOffsetC I j
  | .inr (.inr _), .inl (.inl i) => I.b i
  | .inr (.inr _), .inl (.inr _) => integerOffsetZ I
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl j), .inr (.inr _) => I.c j
  | .inr (.inr _), .inr (.inl j) => -I.c j
  | .inr (.inr _), .inr (.inr _) => 0

private theorem integerSkew_cast (I : IntegerLinearProgram m n) :
    (integerSkew I).map (Int.castRingHom ℝ) =
      homogeneousSelfDualSkewMatrix I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) := by
  classical
  rw [homogeneousSelfDualOffsets_unitStart]
  ext i j
  rcases i with ((i | ⟨⟩) | (i | ⟨⟩)) <;> rcases j with ((j | ⟨⟩) | (j | ⟨⟩)) <;>
    simp [integerSkew, homogeneousSelfDualSkewMatrix, integerOffsetB, integerOffsetC,
      integerOffsetZ, IntegerLinearProgram.toLinearProgram, Matrix.mulVec, dotProduct]

/-- Compute the integer support system from an explicit Boolean mask. -/
def homogeneousIntegerSupportConstraintMatrixOfMask [DecidableEq n]
    (I : IntegerLinearProgram m n) (B : n ⊕ Unit → Bool) : Matrix HR HC ℤ
  | .inl i, .inl j => integerSkew I i j
  | .inl (.inr i), .inr j => if i = j then -1 else 0
  | .inl (.inl _), .inr _ => 0
  | .inr (.inl _), .inl (.inl (.inr _)) => 1
  | .inr (.inl _), _ => 0
  | .inr (.inr (.inl i)), .inl (.inr j) => if B i = false ∧ i = j then 1 else 0
  | .inr (.inr (.inr i)), .inr j => if B i = true ∧ i = j then 1 else 0
  | .inr (.inr _), _ => 0

/-- Integer coefficient matrix of the simultaneous homogeneous face
correction at the all-ones start. -/
noncomputable def homogeneousIntegerSupportConstraintMatrix
    (I : IntegerLinearProgram m n) (B : Set (n ⊕ Unit)) : Matrix HR HC ℤ := by
  classical
  exact homogeneousIntegerSupportConstraintMatrixOfMask I (fun i ↦ decide (i ∈ B))

omit [Fintype m] in
/-- The computable mask and the set-based characterization define the same system. -/
theorem homogeneousIntegerSupportConstraintMatrixOfMask_eq [DecidableEq n]
    (I : IntegerLinearProgram m n) (B : n ⊕ Unit → Bool) :
    homogeneousIntegerSupportConstraintMatrixOfMask I B =
      homogeneousIntegerSupportConstraintMatrix I {i | B i = true} := by
  classical
  ext i j
  rcases i with ((i | i) | (_ | i | i)) <;> rcases j with (((j | j) | j) | j) <;>
    simp [homogeneousIntegerSupportConstraintMatrix,
      homogeneousIntegerSupportConstraintMatrixOfMask]

private theorem sparseIntegerWidth_le_dense (z : ℤ) :
    sparseIntegerWidth z ≤ z.natAbs.log2 + 1 := by
  by_cases h : z = 0 <;> simp [sparseIntegerWidth, h]

private theorem sparseSkew_width_le (I : IntegerLinearProgram m n) :
    (∑ i, ∑ j, sparseIntegerWidth (integerSkew I i j)) ≤
      6 * I.bitSize + 2 * Fintype.card n + 2 := by
  classical
  let A := ∑ j, ∑ i, sparseIntegerWidth (I.A i j)
  let b := ∑ i, sparseIntegerWidth (I.b i)
  let c := ∑ j, sparseIntegerWidth (I.c j)
  let B := ∑ i, sparseIntegerWidth (integerOffsetB I i)
  let C := ∑ j, sparseIntegerWidth (integerOffsetC I j)
  let Z := sparseIntegerWidth (integerOffsetZ I)
  have hB : B ≤ b + A := by
    have h : B ≤ ∑ i, (sparseIntegerWidth (I.b i) + ∑ j, sparseIntegerWidth (I.A i j)) :=
      Finset.sum_le_sum fun i _ ↦ calc
        _ ≤ sparseIntegerWidth (I.b i) + sparseIntegerWidth (∑ j, I.A i j) := by
          rw [integerOffsetB, sub_eq_add_neg]
          exact (sparseIntegerWidth_add _ _).trans_eq (by rw [sparseIntegerWidth_neg])
        _ ≤ _ := Nat.add_le_add_left (sparseIntegerWidth_sum Finset.univ _) _
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := (Finset.univ : Finset m))
      (t := (Finset.univ : Finset n))] at h
    exact h
  have hC : C ≤ c + Fintype.card n := by
    have h : C ≤ ∑ j, (sparseIntegerWidth (I.c j) + 1) :=
      Finset.sum_le_sum fun j _ ↦ calc
        _ ≤ sparseIntegerWidth (I.c j) + sparseIntegerWidth (-1) := by
          rw [integerOffsetC, sub_eq_add_neg]
          exact sparseIntegerWidth_add _ _
        _ = _ := by simp
    simpa [Finset.sum_add_distrib, c] using h
  have hZ : Z ≤ c + 1 := by
    exact (sparseIntegerWidth_add _ _).trans
      (Nat.add_le_add (sparseIntegerWidth_sum Finset.univ _) (by simp))
  have hBf : A + b + c ≤ I.bitSize := by
    change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
      (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
    exact add_le_add (add_le_add (Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun i _ ↦ sparseIntegerWidth_le_dense (I.A i j))
      (Finset.sum_le_sum fun i _ ↦ sparseIntegerWidth_le_dense (I.b i)))
      (Finset.sum_le_sum fun j _ ↦ sparseIntegerWidth_le_dense (I.c j))
  have he :
      (∑ i, ∑ j, sparseIntegerWidth (integerSkew I i j)) = 2 * (A + b + c + B + C + Z) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, integerSkew, sparseIntegerWidth_zero,
      sparseIntegerWidth_neg, Finset.sum_const_zero, zero_add, add_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_unit, Nat.nsmul_eq_mul, one_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n))]
    dsimp only [A, b, c, B, C, Z]
    omega
  omega

/-- The actual support correction matrix has linear sparse magnitude
width in the original integer input. The bound is uniform over supports. -/
theorem homogeneousIntegerSupportConstraintMatrix_sparseWidth_le
    (I : IntegerLinearProgram m n) (B : Set (n ⊕ Unit)) :
    (∑ i, ∑ j, sparseIntegerWidth (homogeneousIntegerSupportConstraintMatrix I B i j)) ≤
      10 * I.bitSize + 5 := by
  classical
  let S := homogeneousIntegerSupportConstraintMatrix I B
  have htop (i : HP) :
      (∑ j : HC, sparseIntegerWidth (S (.inl i) j)) =
        (∑ j : HP, sparseIntegerWidth (integerSkew I i j)) + (if i.isRight then 1 else 0) := by
    cases i with
    | inl i =>
      simp [S, homogeneousIntegerSupportConstraintMatrix,
        homogeneousIntegerSupportConstraintMatrixOfMask, Fintype.sum_sum_type]
    | inr i =>
      simp [S, homogeneousIntegerSupportConstraintMatrix,
        homogeneousIntegerSupportConstraintMatrixOfMask, Fintype.sum_sum_type, apply_ite]
  have hθ (t : Unit) : (∑ j : HC, sparseIntegerWidth (S (.inr (.inl t)) j)) = 1 := by
    simp [S, homogeneousIntegerSupportConstraintMatrix,
        homogeneousIntegerSupportConstraintMatrixOfMask, Fintype.sum_sum_type]
  have hleft (i : n ⊕ Unit) :
      (∑ j : HC, sparseIntegerWidth (S (.inr (.inr (.inl i))) j)) = if i ∈ B then 0 else 1 := by
    by_cases h : i ∈ B <;>
      simp [S, homogeneousIntegerSupportConstraintMatrix,
        homogeneousIntegerSupportConstraintMatrixOfMask, Fintype.sum_sum_type, h, apply_ite]
  have hright (i : n ⊕ Unit) :
      (∑ j : HC, sparseIntegerWidth (S (.inr (.inr (.inr i))) j)) = if i ∈ B then 1 else 0 := by
    by_cases h : i ∈ B <;>
      simp [S, homogeneousIntegerSupportConstraintMatrix,
        homogeneousIntegerSupportConstraintMatrixOfMask, Fintype.sum_sum_type, h, apply_ite]
  have hs (i : n ⊕ Unit) : (if i ∈ B then 0 else 1 : ℕ) + (if i ∈ B then 1 else 0) = 1 := by
    by_cases h : i ∈ B <;> simp [h]
  have hcard : Fintype.card n ≤ I.bitSize := by
    change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
      (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
    have hc : Fintype.card n ≤ ∑ j, ((I.c j).natAbs.log2 + 1) := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        Nat.le_add_left 1 (I.c j).natAbs.log2)
    omega
  let W (i : HR) := ∑ j : HC, sparseIntegerWidth (S i j)
  have hsupp :
      (∑ i : n ⊕ Unit, if i ∈ B then 0 else 1) +
        (∑ i : n ⊕ Unit, if i ∈ B then 1 else 0) = Fintype.card n + 1 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ ↦ hs i)]
    simp [Fintype.card_sum]
  have hunit :
      (∑ i : HP, if i.isRight then (1 : ℕ) else 0) = Fintype.card n + 1 := by
    rw [Fintype.sum_sum_type]
    simp [Fintype.card_sum]
  have hwidth :
      (∑ i : HR, W i) =
        (∑ i : HP, ∑ j : HP, sparseIntegerWidth (integerSkew I i j)) +
          2 * (Fintype.card n + 1) + 1 := by
    rw [Fintype.sum_sum_type W,
      Fintype.sum_sum_type (fun i : Unit ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit)) ↦ W (.inr i)),
      Fintype.sum_sum_type (fun i : (n ⊕ Unit) ⊕ (n ⊕ Unit) ↦ W (.inr (.inr i)))]
    simp only [W, htop, hθ, hleft, hright, Fintype.sum_unique, Finset.sum_add_distrib]
    rw [hunit, hsupp]
    omega
  have hm := sparseSkew_width_le I
  change (∑ i : HR, ∑ j : HC, sparseIntegerWidth (S i j)) ≤ _
  rw [hwidth]
  omega


/-- Every integer coefficient of the recovered face has bounded magnitude. -/
theorem homogeneousIntegerSupportConstraintMatrix_magnitude_le
    (I : IntegerLinearProgram m n) (B : Set (n ⊕ Unit)) (i : HR) (j : HC) :
    |(homogeneousIntegerSupportConstraintMatrix I B i j : ℝ)| ≤ 2 ^ (10 * I.bitSize + 5) := by
  classical
  let A := homogeneousIntegerSupportConstraintMatrix I B
  have hcol : sparseIntegerWidth (A i j) ≤ ∑ l, sparseIntegerWidth (A i l) :=
    Finset.single_le_sum (f := fun l ↦ sparseIntegerWidth (A i l))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hrow : (∑ l, sparseIntegerWidth (A i l)) ≤ ∑ k, ∑ l, sparseIntegerWidth (A k l) :=
    Finset.single_le_sum (f := fun k ↦ ∑ l, sparseIntegerWidth (A k l))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hW := hcol.trans (hrow.trans (homogeneousIntegerSupportConstraintMatrix_sparseWidth_le I B))
  have hz : ((A i j).natAbs : ℝ) ≤ 2 ^ sparseIntegerWidth (A i j) := by
    exact_mod_cast (natAbs_lt_pow_sparseIntegerWidth (A i j)).le
  change |(A i j : ℝ)| ≤ _
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact hz.trans (pow_le_pow_right₀ (by norm_num) hW)

/-- Casting the integer matrix recovers the exact coefficient matrix
used in the simultaneous support correction. -/
theorem homogeneousIntegerSupportConstraintMatrix_map_eq
    (I : IntegerLinearProgram m n) (B : Set (n ⊕ Unit)) :
    (homogeneousIntegerSupportConstraintMatrix I B).map (Int.castRingHom ℝ) =
      homogeneousSupportConstraintMatrix I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) B := by
  classical
  ext i j
  rw [homogeneousSupportConstraintMatrix_apply]
  have h (r c : HP) :
      (integerSkew I r c : ℝ) =
        homogeneousSelfDualSkewMatrix I.toLinearProgram
          (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) r c :=
    congrFun (congrFun (integerSkew_cast I) r) c
  rcases i with ((i | i) | (_ | i | i)) <;> rcases j with (((j | j) | j) | j) <;>
    simp [homogeneousIntegerSupportConstraintMatrix,
      homogeneousIntegerSupportConstraintMatrixOfMask,
      homogeneousSupportMatrixEntry, apply_ite, h]

open scoped Classical Matrix.Norms.L2Operator in
/-- The Euclidean correction norm for the actual integer support system
is at most its rank times an explicit power of the original input bit length. -/
theorem homogeneousSupportConstraintMatrix_pinv_norm_le_integer
    (I : IntegerLinearProgram m n) (B : Set (n ⊕ Unit)) :
    let M := homogeneousSupportConstraintMatrix I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) B
    ‖M.pinv‖ ≤ (M.rank : ℝ) * 2 ^ (10 * I.bitSize + 6) := by
  classical
  dsimp only
  rw [← homogeneousIntegerSupportConstraintMatrix_map_eq]
  refine (pinv_integer_norm_le_sparseWidth (homogeneousIntegerSupportConstraintMatrix I B)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_right (homogeneousIntegerSupportConstraintMatrix_sparseWidth_le I B) 1))
    (Nat.cast_nonneg _)

end Ye
