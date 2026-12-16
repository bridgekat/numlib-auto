/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalSchurWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalGramWidth

/-!
# Ye, Section 9.3.3: Arithmetic widths within Gaussian elimination

The explicit integer pairs used before normalization have polynomial
width as well. A bordered coordinate equation bounds the unique solution
available to the back-substitution steps.
-/

open Matrix
open scoped Matrix

namespace Ye

/-- The width bound is monotone in the exponent. -/
theorem RatBinaryWidth.mono {q : ℚ} {B C : ℕ} (h : RatBinaryWidth B q) (hBC : B ≤ C) :
    RatBinaryWidth C q := by
  have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hBC
  exact ⟨h.1.trans hp, h.2.trans hp⟩

/-- The magnitude bounds give the stated width of the canonical binary encoding. -/
theorem RatBinaryWidth.bitSize {q : ℚ} {B : ℕ} (h : RatBinaryWidth B q) :
    (⟨q.num, q.den, q.den_pos⟩ : BinaryRational).bitSize ≤ 2 * B + 3 := by
  apply BinaryRational.bitSize_le_of_magnitudes (a := ⟨q.num, q.den, q.den_pos⟩) (L := B) _ h.2
  change (q.num.natAbs : ℝ) ≤ 2 ^ B
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  exact h.1

private theorem abs_num_int_den {q : ℚ} {B : ℕ} (h : RatBinaryWidth B q) :
    |(((q.den : ℤ) : ℝ))| ≤ 2 ^ B := by
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact h.2

private theorem int_mul_width {a b : ℤ} {B C : ℕ} (ha : |(a : ℝ)| ≤ 2 ^ B)
    (hb : |(b : ℝ)| ≤ 2 ^ C) : |((a * b : ℤ) : ℝ)| ≤ 2 ^ (B + C) := by
  rw [Int.cast_mul, abs_mul, pow_add]
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

private theorem int_add_sub_width {a b : ℤ} {B : ℕ} (ha : |(a : ℝ)| ≤ 2 ^ B)
    (hb : |(b : ℝ)| ≤ 2 ^ B) :
    |((a + b : ℤ) : ℝ)| ≤ 2 ^ (B + 1) ∧ |((a - b : ℤ) : ℝ)| ≤ 2 ^ (B + 1) := by
  rw [Int.cast_add, Int.cast_sub, pow_succ]
  exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩

/-- The unreduced pair for multiplication and its reduced rational value
have exponent bounded by the sum of the operand exponents. -/
theorem RatBinaryWidth.mul_with_intermediate {v w : ℚ} {B C : ℕ}
    (hv : RatBinaryWidth B v) (hw : RatBinaryWidth C w) :
    |((v.num * w.num : ℤ) : ℝ)| ≤ 2 ^ (B + C) ∧
    |((((v.den : ℤ) * (w.den : ℤ)) : ℤ) : ℝ)| ≤ 2 ^ (B + C) ∧
    RatBinaryWidth (B + C) (v * w) := by
  have hn := int_mul_width hv.1 hw.1
  have hd := int_mul_width (abs_num_int_den hv) (abs_num_int_den hw)
  refine ⟨hn, hd, ?_⟩
  rw [← Rat.num_divInt_den v, ← Rat.num_divInt_den w, Rat.divInt_mul_divInt]
  exact ratBinaryWidth_of_divInt (by exact_mod_cast Nat.mul_ne_zero v.den_nz w.den_nz) hn hd

/-- Division by a nonzero operand has the same width bound as multiplication.
The bound includes the unreduced numerator and denominator. -/
theorem RatBinaryWidth.div_with_intermediate {v w : ℚ} {B C : ℕ}
    (hv : RatBinaryWidth B v) (hw : RatBinaryWidth C w) (hw₀ : w ≠ 0) :
    |((v.num * (w.den : ℤ) : ℤ) : ℝ)| ≤ 2 ^ (B + C) ∧
    |((((v.den : ℤ) * w.num) : ℤ) : ℝ)| ≤ 2 ^ (B + C) ∧
    RatBinaryWidth (B + C) (v / w) := by
  have hn := int_mul_width hv.1 (abs_num_int_den hw)
  have hd := int_mul_width (abs_num_int_den hv) hw.1
  refine ⟨hn, hd, ?_⟩
  rw [← Rat.num_divInt_den v, ← Rat.num_divInt_den w, Rat.divInt_div_divInt]
  exact ratBinaryWidth_of_divInt
    (mul_ne_zero (Int.natCast_ne_zero.mpr v.den_nz) (Rat.num_ne_zero.2 hw₀)) hn hd

/-- Addition and subtraction require at most one extra magnitude bit after
cross multiplication. The two cross products, their sum and difference,
and the common denominator are all bounded before normalization. -/
theorem RatBinaryWidth.add_sub_with_intermediate {v w : ℚ} {B C : ℕ}
    (hv : RatBinaryWidth B v) (hw : RatBinaryWidth C w) :
    let P := v.num * (w.den : ℤ)
    let Q := (v.den : ℤ) * w.num
    let D := (v.den : ℤ) * (w.den : ℤ)
    |(P : ℝ)| ≤ 2 ^ (B + C) ∧ |(Q : ℝ)| ≤ 2 ^ (B + C) ∧ |(D : ℝ)| ≤ 2 ^ (B + C) ∧
      |((P + Q : ℤ) : ℝ)| ≤ 2 ^ (B + C + 1) ∧ |((P - Q : ℤ) : ℝ)| ≤ 2 ^ (B + C + 1) ∧
      RatBinaryWidth (B + C + 1) (v + w) ∧ RatBinaryWidth (B + C + 1) (v - w) := by
  let P := v.num * (w.den : ℤ)
  let Q := (v.den : ℤ) * w.num
  let D := (v.den : ℤ) * (w.den : ℤ)
  have hP : |(P : ℝ)| ≤ 2 ^ (B + C) := int_mul_width hv.1 (abs_num_int_den hw)
  have hQ : |(Q : ℝ)| ≤ 2 ^ (B + C) := int_mul_width (abs_num_int_den hv) hw.1
  have hD : |(D : ℝ)| ≤ 2 ^ (B + C) := int_mul_width (abs_num_int_den hv) (abs_num_int_den hw)
  obtain ⟨hadd, hsub⟩ := int_add_sub_width hP hQ
  have hd₀ : D ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr v.den_nz) (Int.natCast_ne_zero.mpr w.den_nz)
  have hdW := hD.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (B + C)))
  refine ⟨hP, hQ, hD, hadd, hsub, ?_, ?_⟩
  · rw [← Rat.num_divInt_den v, ← Rat.num_divInt_den w,
      Rat.divInt_add_divInt _ _ (Int.natCast_ne_zero.mpr v.den_nz)
        (Int.natCast_ne_zero.mpr w.den_nz), mul_comm w.num]
    exact ratBinaryWidth_of_divInt hd₀ hadd hdW
  · rw [← Rat.num_divInt_den v, ← Rat.num_divInt_den w,
      Rat.divInt_sub_divInt _ _ (Int.natCast_ne_zero.mpr v.den_nz)
        (Int.natCast_ne_zero.mpr w.den_nz), mul_comm w.num]
    exact ratBinaryWidth_of_divInt hd₀ hsub hdW

/-- A rational sum has a width bound linear in the number of terms and
the maximum term exponent. The statement also applies to every partial sum. -/
theorem ratBinaryWidth_sum {ι : Type*} (s : Finset ι) (v : ι → ℚ) (B : ℕ)
    (hv : ∀ i ∈ s, RatBinaryWidth B (v i)) :
    RatBinaryWidth ((B + 1) * s.card) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [RatBinaryWidth]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_add]
    have hiW := hv i (Finset.mem_insert_self i s)
    have hS := ih (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))
    have hm := (hiW.add_sub_with_intermediate hS).2.2.2.2.2.1
    convert hm using 1
    omega

/-- Exponents for the product, accumulated sum, subtraction and division
in a back-substitution equation. -/
theorem ratBinaryWidth_backSubstitution {ι : Type*} [Fintype ι]
    (A x : ι → ℚ) {a b : ℚ} {E S : ℕ} (hA : ∀ i, RatBinaryWidth E (A i))
    (hx : ∀ i, RatBinaryWidth S (x i)) (ha : RatBinaryWidth E a) (hb : RatBinaryWidth E b)
    (ha₀ : a ≠ 0) :
    let U := (E + S + 1) * Fintype.card ι
    (∀ i, RatBinaryWidth (E + S) (A i * x i)) ∧
      (∀ s : Finset ι, RatBinaryWidth U (∑ i ∈ s, A i * x i)) ∧
      RatBinaryWidth (E + U + 1) (b - ∑ i, A i * x i) ∧
      RatBinaryWidth (E + U + 1 + E) ((b - ∑ i, A i * x i) / a) := by
  let U := (E + S + 1) * Fintype.card ι
  have hprod (i : ι) := ((hA i).mul_with_intermediate (hx i)).2.2
  have hsum (s : Finset ι) : RatBinaryWidth U (∑ i ∈ s, A i * x i) :=
    (ratBinaryWidth_sum s _ _ (fun i _ ↦ hprod i)).mono (by
      dsimp only [U]
      gcongr
      exact Finset.card_le_univ s)
  have hsub := (hb.add_sub_with_intermediate (hsum Finset.univ)).2.2.2.2.2.2
  exact ⟨hprod, hsum, hsub, (hsub.div_with_intermediate ha ha₀).2.2⟩

/-- All intermediate normalized quantities in a single pivot update have
exponent at most four times the stage exponent plus one. -/
theorem ratBinaryWidth_pivotUpdate {x y z a : ℚ} {E : ℕ}
    (hx : RatBinaryWidth E x) (hy : RatBinaryWidth E y) (hz : RatBinaryWidth E z)
    (ha : RatBinaryWidth E a) (ha₀ : a ≠ 0) :
    RatBinaryWidth (2 * E) (y / a) ∧ RatBinaryWidth (3 * E) (y / a * z) ∧
      RatBinaryWidth (4 * E + 1) (x - y / a * z) := by
  have hy' := (hy.div_with_intermediate ha ha₀).2.2
  have hprod := (hy'.mul_with_intermediate hz).2.2
  have hs := (hx.add_sub_with_intermediate hprod).2.2.2.2.2.2
  exact ⟨hy'.mono (by omega), hprod.mono (by omega), hs.mono (by omega)⟩


/-- The coordinates of the unique solution of a nonsingular integer system
have polynomial reduced width. The result also applies after scaling the
whole system by a common nonzero rational. -/
theorem integerSquareSolve_ratWidth {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℤ) (b : m → ℤ) {x : m → ℚ} {B : ℕ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ B) (hb : ∀ i, |(b i : ℝ)| ≤ 2 ^ B)
    (hdet : A.det ≠ 0)
    (hx : A.map (Int.castRingHom ℚ) *ᵥ x = fun i ↦ (b i : ℚ)) (j : m) :
    RatBinaryWidth ((Fintype.card m + 1) ^ 2 * (B + 1)) (x j) := by
  let Q := A.map (Int.castRingHom ℚ)
  let C : Matrix m Unit ℤ := Matrix.of fun i _ ↦ b i
  let R : Matrix Unit m ℤ := Matrix.of fun _ i ↦ if i = j then -1 else 0
  let M := fromBlocks A C R 0
  let F := M.map (Int.castRingHom ℚ)
  let B' := C.map (Int.castRingHom ℚ)
  let R' := R.map (Int.castRingHom ℚ)
  have hM (i j : m ⊕ Unit) : |(M i j : ℝ)| ≤ 2 ^ B := by
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · exact hA i j
    · exact hb i
    · change |((if j = _ then -1 else 0 : ℤ) : ℝ)| ≤ _
      split
      · simpa using (show (1 : ℝ) ≤ 2 ^ B from one_le_pow₀ (by norm_num))
      · simp
    · simp [M]
  have hQdet : IsUnit Q.det := by
    have he : Q.det = (A.det : ℚ) := ((Int.castRingHom ℚ).map_det A).symm
    rw [he]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast hdet)
  have hinv : Q⁻¹ *ᵥ (fun i ↦ (b i : ℚ)) = x := by
    rw [← hx]
    change Q⁻¹ *ᵥ (Q *ᵥ x) = x
    rw [mulVec_mulVec, nonsing_inv_mul Q hQdet, one_mulVec]
  have hR : (R' * (Q⁻¹ * B')) () () = -x j := by
    rw [Matrix.mul_apply]
    have hh (i : m) : (Q⁻¹ * B') i () = x i := congrFun hinv i
    simp only [hh, R', R, map_apply, of_apply, apply_ite, map_neg, map_one, map_zero,
      ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have he : eliminationSchur F (Sum.inl : m → m ⊕ Unit) Sum.inl
      (Sum.inr ()) (Sum.inr ()) = x j := by
    unfold eliminationSchur
    change (0 : ℚ) - ((R' * Q⁻¹) * B') () () = x j
    rw [Matrix.mul_assoc, hR, zero_sub, neg_neg]
  have hMdet : (M.submatrix (Sum.inl : m → m ⊕ Unit) Sum.inl).det ≠ 0 := hdet
  have hw := eliminationSchur_ratWidth M (Sum.inl : m → m ⊕ Unit) Sum.inl
    (D := 1) (C := 0) (by norm_num) (by norm_num) hM hMdet (Sum.inr ()) (Sum.inr ())
  simp only [Nat.cast_one, inv_one, one_smul, Nat.add_zero] at hw
  rwa [he] at hw


universe u

/-- For independent integer rows, the Gram equations are nonsingular and
both their rational Schur stages and the final solution have size bounds
polynomial in the input exponents and dimensions. -/
theorem integerGramElimination_ratWidths {m m' n' : Type u} {ι : Type*}
    [Fintype m] [Fintype ι]
    (F : Matrix m ι ℤ) (g : ι → ℤ) {U V : ℕ}
    (hF : ∀ i j, |(F i j : ℝ)| ≤ 2 ^ U) (hg : ∀ j, |(g j : ℝ)| ≤ 2 ^ V)
    (hind : LinearIndependent ℝ (F.map (Int.castRingHom ℝ)).row)
    {r : m' → m} {c : n' → m} {R : Matrix m' n' ℚ} {s : m' → ℚ} {k : ℕ}
    (trace : EliminationPivotTrace ((F * Fᵀ).map (Int.castRingHom ℚ))
      (fun i ↦ ((F *ᵥ g) i : ℚ)) r c R s k) {x : m → ℚ}
    (hx : (F * Fᵀ).map (Int.castRingHom ℚ) *ᵥ x = fun i ↦ ((F *ᵥ g) i : ℚ)) :
    let E := (Fintype.card m + 1) ^ 2 * (Fintype.card ι + 2 * U + V + 1)
    (∀ i j, RatBinaryWidth E (R i j)) ∧ (∀ i, RatBinaryWidth E (s i)) ∧
      ∀ i, RatBinaryWidth E (x i) := by
  classical
  let A := F * Fᵀ
  let b := F *ᵥ g
  let B := Fintype.card ι + 2 * U + V
  have hA (i j : m) : |(A i j : ℝ)| ≤ 2 ^ B := by
    change |((F i ⬝ᵥ F j : ℤ) : ℝ)| ≤ _
    exact (abs_cast_int_dot_le (hF i) (hF j)).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp [B]; omega))
  have hb (i : m) : |(b i : ℝ)| ≤ 2 ^ B := by
    change |((F i ⬝ᵥ g : ℤ) : ℝ)| ≤ _
    exact (abs_cast_int_dot_le (hF i) hg).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp [B]; omega))
  have hpd : (A.map (Int.castRingHom ℝ)).PosDef := by
    have hh := posDef_self_mul_conjTranspose_of_linearIndependent hind
    change (F.map (Int.castRingHom ℝ) * (F.map (Int.castRingHom ℝ))ᴴ).PosDef at hh
    rw [conjTranspose_eq_transpose_of_trivial] at hh
    change ((F * Fᵀ).map (Int.castRingHom ℝ)).PosDef
    rw [Matrix.map_mul]
    exact hh
  have hdet : A.det ≠ 0 := by
    have hd := ((isUnit_iff_isUnit_det _).1 hpd.isUnit).ne_zero
    change ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0 at hd
    rw [← (Int.castRingHom ℝ).map_det] at hd
    change (A.det : ℝ) ≠ 0 at hd
    exact_mod_cast hd
  have ht : EliminationPivotTrace ((1 : ℚ)⁻¹ • A.map (Int.castRingHom ℚ))
      ((1 : ℚ)⁻¹ • (fun i ↦ (b i : ℚ))) r c R s k := by
    simpa only [inv_one, one_smul] using trace
  have hwidth := ht.ratWidth A b (D := 1) (C := 0) (by norm_num) (by norm_num) hA hb
  have hK := trace.steps_le_rows
  have hbound : (k + 1) ^ 2 * (B + 1) + 0 ≤ (Fintype.card m + 1) ^ 2 * (B + 1) := by
    simpa only [Nat.add_zero] using Nat.mul_le_mul_right (B + 1)
      (Nat.pow_le_pow_left (Nat.add_le_add_right hK 1) 2)
  exact ⟨fun i j ↦ (hwidth.1 i j).mono hbound, fun i ↦ (hwidth.2 i).mono hbound,
    integerSquareSolve_ratWidth A b hA hb hdet hx⟩

/-- An integer cast has the same magnitude exponent in reduced rational form. -/
theorem ratBinaryWidth_intCast (a : ℤ) {L : ℕ} (h : |(a : ℝ)| ≤ 2 ^ L) :
    RatBinaryWidth L (a : ℚ) := by
  exact ⟨by simpa using h, by norm_num [one_le_pow₀]⟩

/-- Bounds for every entry of a rational matrix-vector product. -/
theorem ratBinaryWidth_matrix_mulVec {m n : Type*} [Fintype n]
    (A : Matrix m n ℚ) (x : n → ℚ) {L Q : ℕ}
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hx : ∀ j, RatBinaryWidth Q (x j)) (i : m) :
    RatBinaryWidth ((L + Q + 1) * Fintype.card n) ((A *ᵥ x) i) := by
  rw [mulVec_apply_eq_sum]
  simpa only [Finset.card_univ] using ratBinaryWidth_sum Finset.univ (fun j ↦ A i j * x j)
    (L + Q) (fun j _ ↦ ((hA i j).mul_with_intermediate (hx j)).2.2)

/-- Bounds for every entry of a rational matrix product. -/
theorem ratBinaryWidth_matrix_mul {m n k : Type*} [Fintype n]
    (A : Matrix m n ℚ) (B : Matrix n k ℚ) {L Q : ℕ}
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hB : ∀ i j, RatBinaryWidth Q (B i j)) (i : m) (j : k) :
    RatBinaryWidth ((L + Q + 1) * Fintype.card n) ((A * B) i j) := by
  exact ratBinaryWidth_matrix_mulVec A (fun t ↦ B t j) hA (fun t ↦ hB t j) i

end Ye
