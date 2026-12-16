/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.SparseIntegerMargin
import NumlibSurface.Texts.Ye.Chapter05.Section02.Encoding
import Numlib.LinearAlgebra.Matrix.LU.RectangularPivot
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Rat.Lemmas

/-!
# Ye, Section 9.3.3: Width of rational Schur complements

Closing the scalar Schur complement formula with a bordered determinant
bounds the reduced numerator and denominator after several pivots by
minors of the original integer array.
-/

open Matrix
open scoped Matrix

namespace Ye

section Schur

variable {K m n p k : Type*} [Field K] [Fintype p] [DecidableEq p]

/-- The residual on any rows and columns after eliminating a nonsingular
square submatrix specified by its ordered row and column indices. -/
noncomputable def eliminationSchur (A : Matrix m n K) (r : p → m) (c : p → n) : Matrix m n K :=
  A - A.submatrix id c * (A.submatrix r c)⁻¹ * A.submatrix r id

/-- Appending equally many rows and columns to a pivot block factors the
bordered determinant through the Schur residual on those rows and columns. -/
theorem eliminationSchur_det_append [Fintype k] [DecidableEq k]
    (A : Matrix m n K) (r : p → m) (c : p → n) (u : k → m) (v : k → n)
    (h : (A.submatrix r c).det ≠ 0) :
    (A.submatrix (Sum.elim r u) (Sum.elim c v)).det =
      (A.submatrix r c).det * ((eliminationSchur A r c).submatrix u v).det := by
  let B := A.submatrix r c
  let E := A.submatrix r v
  let F := A.submatrix u c
  let D := A.submatrix u v
  have hA : A.submatrix (Sum.elim r u) (Sum.elim c v) = fromBlocks B E F D := by
    ext i j
    cases i <;> cases j <;> rfl
  have hS : (eliminationSchur A r c).submatrix u v = D - F * B⁻¹ * E := by
    ext i j
    rfl
  let : Invertible B := ((Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr h)).nonempty_invertible.some
  rw [hA, det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hS]

/-- A scalar Schur entry is the ratio of its bordered minor to the pivot minor. -/
theorem eliminationSchur_eq_bordered_det (A : Matrix m n K) (r : p → m) (c : p → n)
    (i : m) (j : n) (h : (A.submatrix r c).det ≠ 0) :
    eliminationSchur A r c i j =
      (A.submatrix (Sum.elim r (fun _ : Unit ↦ i)) (Sum.elim c (fun _ : Unit ↦ j))).det /
        (A.submatrix r c).det := by
  rw [eliminationSchur_det_append A r c _ _ h, Matrix.det_unique (n := Unit),
    submatrix_apply, mul_comm]
  exact (mul_div_cancel_right₀ _ h).symm

private theorem det_sumUnit (A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) :
    A.det = A (Sum.inl ()) (Sum.inl ()) * A (Sum.inr ()) (Sum.inr ()) -
      A (Sum.inl ()) (Sum.inr ()) * A (Sum.inr ()) (Sum.inl ()) := by
  let e := (finSumFinEquiv (m := 1) (n := 1)).symm.trans
    ((Equiv.ofUnique (Fin 1) Unit).sumCongr (Equiv.ofUnique (Fin 1) Unit))
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  rfl

/-- A further nonzero pivot extends the eliminated block. Every new
entry agrees with a single Schur complement of the original matrix. -/
theorem eliminationSchur_append_pivot (A : Matrix m n K) (r : p → m) (c : p → n)
    (h : (A.submatrix r c).det ≠ 0) (a : m) (b : n) (hp : eliminationSchur A r c a b ≠ 0) :
    let r' := Sum.elim r (fun _ : Unit ↦ a)
    let c' := Sum.elim c (fun _ : Unit ↦ b)
    (A.submatrix r' c').det ≠ 0 ∧
      ∀ i j, eliminationSchur A r' c' i j = eliminationSchur A r c i j -
        (eliminationSchur A r c i b / eliminationSchur A r c a b) *
          eliminationSchur A r c a j := by
  let r' := Sum.elim r (fun _ : Unit ↦ a)
  let c' := Sum.elim c (fun _ : Unit ↦ b)
  let S := eliminationSchur A r c
  have hdet : (A.submatrix r' c').det = (A.submatrix r c).det * S a b := by
    rw [eliminationSchur_det_append A r c _ _ h, det_unique (n := Unit)]
    rfl
  have hne : (A.submatrix r' c').det ≠ 0 := hdet ▸ mul_ne_zero h hp
  refine ⟨hne, fun i j ↦ ?_⟩
  let rs := Sum.elim (fun _ : Unit ↦ a) (fun _ : Unit ↦ i)
  let cs := Sum.elim (fun _ : Unit ↦ b) (fun _ : Unit ↦ j)
  let large := A.submatrix (Sum.elim r rs) (Sum.elim c cs)
  have hlarge : large.det = (A.submatrix r c).det * (S a b * S i j - S a j * S i b) := by
    change (A.submatrix (Sum.elim r rs) (Sum.elim c cs)).det = _
    rw [eliminationSchur_det_append A r c rs cs h, det_sumUnit]
    rfl
  let e := Equiv.sumAssoc p Unit Unit
  have he : large.submatrix e e =
      A.submatrix (Sum.elim r' (fun _ : Unit ↦ i)) (Sum.elim c' (fun _ : Unit ↦ j)) := by
    ext x y
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl
  have ht : large.det = (A.submatrix r' c').det * eliminationSchur A r' c' i j := by
    rw [← det_submatrix_equiv_self e, he, eliminationSchur_det_append A r' c' _ _ hne,
      det_unique (n := Unit)]
    rfl
  rw [hdet, mul_assoc, hlarge] at ht
  have hc := mul_left_cancel₀ h ht
  change eliminationSchur A r' c' i j = S i j - S i b / S a b * S a j
  apply mul_left_cancel₀ hp
  rw [← hc, mul_sub, mul_comm (S a b) (S i b / S a b * S a j), mul_assoc,
    mul_comm (S a j) (S a b), ← mul_assoc, div_mul_cancel₀ _ hp, mul_comm (S i b) (S a j)]

end Schur

/-- Width bounds on the reduced numerator and denominator of a rational. -/
def RatBinaryWidth (E : ℕ) (q : ℚ) : Prop :=
  |(q.num : ℝ)| ≤ 2 ^ E ∧ (q.den : ℝ) ≤ 2 ^ E

/-- Reducing an integer ratio retains the original magnitude bounds. -/
theorem ratBinaryWidth_of_divInt {E : ℕ} {a b : ℤ}
    (hb : b ≠ 0) (haW : |(a : ℝ)| ≤ 2 ^ E) (hbW : |(b : ℝ)| ≤ 2 ^ E) :
    RatBinaryWidth E (Rat.divInt a b) := by
  constructor
  · by_cases ha : a = 0
    · subst a
      simp
    · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      apply le_trans _ haW
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ hb) ha
  · apply le_trans _ hbW
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast (show (Rat.divInt a b).den ≤ b.natAbs from by
      simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) hb)

private theorem sparseIntegerWidth_le_of_entry {B : ℕ} {x : ℤ} (hx : |(x : ℝ)| ≤ 2 ^ B) :
    sparseIntegerWidth x ≤ B + 1 := by
  have hsize : (x.natAbs : ℝ) ≤ (2 : ℝ) ^ B := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hx
    exact hx
  have hlog : x.natAbs.log2 ≤ B := by
    rw [Nat.log2_eq_log_two, ← Nat.log_pow Nat.one_lt_two B]
    exact Nat.log_mono_right (by exact_mod_cast hsize)
  unfold sparseIntegerWidth
  split <;> omega

private theorem abs_cast_int_det_le_of_entry {p : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix p p ℤ) {B : ℕ} (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ B) :
    |(A.det : ℝ)| ≤ 2 ^ (Fintype.card p ^ 2 * (B + 1)) := by
  have h := abs_det_le_pow_sum_sparseIntegerWidth A (Function.Embedding.refl p)
    (Function.Embedding.refl p)
  change |((Int.castRingHom ℝ).mapMatrix A).det| ≤ _ at h
  rw [← (Int.castRingHom ℝ).map_det] at h
  apply h.trans
  apply pow_le_pow_right₀ (by norm_num)
  calc
    _ ≤ ∑ _i : p, ∑ _j : p, (B + 1) := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ sparseIntegerWidth_le_of_entry (hA i j)
    _ = _ := by simp [pow_two, mul_assoc]

/-- All entries of a Schur stage have polynomial width after clearing one
common denominator in the original matrix. The width depends on the size
of the pivot block, including the case of no pivots. -/
theorem eliminationSchur_ratWidth {m n p : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix m n ℤ) (r : p → m) (c : p → n) {D : ℕ} {B C : ℕ}
    (hD : 0 < D) (hDW : (D : ℝ) ≤ 2 ^ C) (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ B)
    (h : (A.submatrix r c).det ≠ 0) (i : m) (j : n) :
    RatBinaryWidth ((Fintype.card p + 1) ^ 2 * (B + 1) + C)
      (eliminationSchur ((D : ℚ)⁻¹ • A.map (Int.castRingHom ℚ)) r c i j) := by
  let U := A.submatrix r c
  let V := A.submatrix (Sum.elim r (fun _ : Unit ↦ i)) (Sum.elim c (fun _ : Unit ↦ j))
  let d := (D : ℚ)
  let F := d⁻¹ • A.map (Int.castRingHom ℚ)
  have hd : d ≠ 0 := by
    change (D : ℚ) ≠ 0
    exact_mod_cast hD.ne'
  have hU : (F.submatrix r c).det = (d⁻¹) ^ Fintype.card p * (U.det : ℚ) := by
    change ((d⁻¹ • U.map (Int.castRingHom ℚ))).det = _
    rw [det_smul]
    congr 1
    exact ((Int.castRingHom ℚ).map_det U).symm
  have hV : (F.submatrix (Sum.elim r (fun _ : Unit ↦ i)) (Sum.elim c (fun _ : Unit ↦ j))).det =
      (d⁻¹) ^ (Fintype.card p + 1) * (V.det : ℚ) := by
    change ((d⁻¹ • V.map (Int.castRingHom ℚ))).det = _
    rw [det_smul, Fintype.card_sum, Fintype.card_unit]
    congr 1
    exact ((Int.castRingHom ℚ).map_det V).symm
  have hU₀ : (U.det : ℚ) ≠ 0 := by exact_mod_cast h
  have hden : ((D : ℤ) * U.det) ≠ 0 := mul_ne_zero (by exact_mod_cast hD.ne') h
  have hU₁ : (F.submatrix r c).det ≠ 0 := by
    rw [hU]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd)) hU₀
  have he : eliminationSchur F r c i j = Rat.divInt V.det ((D : ℤ) * U.det) := by
    rw [eliminationSchur_eq_bordered_det F r c i j hU₁, hU, hV,
      Rat.divInt_eq_div, Int.cast_mul, Int.cast_natCast, pow_succ]
    change _ = (V.det : ℚ) / (d * (U.det : ℚ))
    field_simp [hd, hU₀]
  change RatBinaryWidth _ (eliminationSchur F r c i j)
  rw [he]
  apply ratBinaryWidth_of_divInt hden
  · refine (abs_cast_int_det_le_of_entry V (fun x y ↦ hA _ _)).trans ?_
    rw [Fintype.card_sum, Fintype.card_unit]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  · rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul hDW (abs_cast_int_det_le_of_entry U (fun x y ↦ hA _ _))
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, add_comm C]
    exact pow_le_pow_right₀ (by norm_num) (by gcongr; omega)


universe u

/-- The coefficient matrix together with its right-hand side as the `none` column. -/
def eliminationAugmented {K m n : Type*} (A : Matrix m n K) (b : m → K) :
    Matrix m (Option n) K := Matrix.of fun i j ↦ j.elim (b i) (A i)

/-- A trace of nonzero Gaussian pivots, keeping track of the original row
and column indices through the same rectangular updates as the dense solve. -/
inductive EliminationPivotTrace {K : Type*} [Field K] {m n : Type u}
    (A : Matrix m n K) (b : m → K) :
    ∀ {m' n' : Type u}, (m' → m) → (n' → n) → Matrix m' n' K → (m' → K) → ℕ → Prop
  | initial : EliminationPivotTrace A b id id A b 0
  | pivot {m' n' : Type u} {r : m' → m} {c : n' → n} {R : Matrix m' n' K}
      {s : m' → K} {k : ℕ} (trace : EliminationPivotTrace A b r c R s k)
      (a : m') (d : n') (h : R a d ≠ 0) :
      EliminationPivotTrace A b (r ∘ Subtype.val) (c ∘ Subtype.val)
        (R.pivotComplement a d) (R.pivotRhs s a d) (k + 1)

/-- Every stage of a rectangular pivot trace is a single Schur complement of
its original augmented input, and its pivot block has order equal to the
number of completed pivots. -/
theorem EliminationPivotTrace.exists_schur {K : Type*} [Field K]
    {m n m' n' : Type u} {A : Matrix m n K} {b : m → K}
    {r : m' → m} {c : n' → n} {R : Matrix m' n' K} {s : m' → K} {k : ℕ}
    (trace : EliminationPivotTrace A b r c R s k) :
    let M := eliminationAugmented A b
    ∃ (p : Type u) (_ : Fintype p) (_ : DecidableEq p) (f : p → m) (g : p → Option n),
      Fintype.card p = k ∧ (M.submatrix f g).det ≠ 0 ∧
      (∀ i j, R i j = eliminationSchur M f g (r i) (some (c j))) ∧
      ∀ i, s i = eliminationSchur M f g (r i) none := by
  let M := eliminationAugmented A b
  induction trace with
  | initial =>
    let f : PEmpty.{u + 1} → m := PEmpty.elim
    let g : PEmpty.{u + 1} → Option n := PEmpty.elim
    have hS : eliminationSchur M f g = M := by
      unfold eliminationSchur
      rw [show (M.submatrix id g * (M.submatrix f g)⁻¹ * M.submatrix f id) = 0 by
        ext i j
        change ((M.submatrix id g * (M.submatrix f g)⁻¹ * M.submatrix f id) i j) = (0 : K)
        rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty], sub_zero]
    refine ⟨PEmpty.{u + 1}, inferInstance, inferInstance, f, g, Fintype.card_pempty, ?_, ?_, ?_⟩
    · rw [det_isEmpty]
      exact one_ne_zero
    · intro i j
      rw [hS]
      rfl
    · intro i
      rw [hS]
      rfl
  | @pivot m' n' r c R s k trace a d hp ih =>
    obtain ⟨p, hpT, hpD, f, g, hcard, hdet, hR, hs⟩ := ih
    let f' := Sum.elim f (fun _ : Unit ↦ r a)
    let g' := Sum.elim g (fun _ : Unit ↦ some (c d))
    obtain ⟨hdet', hstep⟩ := eliminationSchur_append_pivot M f g hdet (r a) (some (c d))
      (hR a d ▸ hp)
    refine ⟨p ⊕ Unit, inferInstance, inferInstance, f', g', ?_, hdet', ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_unit, hcard]
    · intro i j
      change R i j - R i d / R a d * R a j = eliminationSchur M f' g' (r i) (some (c j))
      rw [hstep, ← hR i j, ← hR i d, ← hR a d, ← hR a j]
    · intro i
      change s i - R i d / R a d * s a = eliminationSchur M f' g' (r i) none
      rw [hstep, ← hs i, ← hR i d, ← hR a d, ← hs a]

/-- A legal pivot trace cannot have more pivots than original rows. -/
theorem EliminationPivotTrace.steps_le_rows {K : Type*} [Field K]
    {m n m' n' : Type u} [Fintype m] {A : Matrix m n K} {b : m → K}
    {r : m' → m} {c : n' → n} {R : Matrix m' n' K} {s : m' → K} {k : ℕ}
    (trace : EliminationPivotTrace A b r c R s k) : k ≤ Fintype.card m := by
  obtain ⟨p, hpT, hpD, f, g, hcard, hdet, _⟩ := trace.exists_schur
  rw [← hcard]
  apply Fintype.card_le_of_injective f
  intro i j hij
  by_contra! h
  exact hdet (det_zero_of_row_eq h (funext fun k ↦ by
    change eliminationAugmented A b (f i) (g k) = eliminationAugmented A b (f j) (g k)
    rw [hij]))

/-- Polynomial reduced widths for the coefficient and right-hand-side
entries produced at any stage of dense Gaussian elimination on an integer
system scaled by one common denominator. -/
theorem EliminationPivotTrace.ratWidth {m n m' n' : Type u}
    (A : Matrix m n ℤ) (b : m → ℤ) {D B C : ℕ}
    (hD : 0 < D) (hDW : (D : ℝ) ≤ 2 ^ C)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ B) (hb : ∀ i, |(b i : ℝ)| ≤ 2 ^ B)
    {r : m' → m} {c : n' → n} {R : Matrix m' n' ℚ} {s : m' → ℚ} {k : ℕ}
    (trace : EliminationPivotTrace ((D : ℚ)⁻¹ • A.map (Int.castRingHom ℚ))
      ((D : ℚ)⁻¹ • (fun i ↦ (b i : ℚ))) r c R s k) :
    (∀ i j, RatBinaryWidth ((k + 1) ^ 2 * (B + 1) + C) (R i j)) ∧
      ∀ i, RatBinaryWidth ((k + 1) ^ 2 * (B + 1) + C) (s i) := by
  let M := eliminationAugmented A b
  let F := (D : ℚ)⁻¹ • M.map (Int.castRingHom ℚ)
  have hF : eliminationAugmented ((D : ℚ)⁻¹ • A.map (Int.castRingHom ℚ))
      ((D : ℚ)⁻¹ • (fun i ↦ (b i : ℚ))) = F := by
    ext i j
    cases j <;> rfl
  obtain ⟨p, hpT, hpD, f, g, hcard, hdet, hR, hs⟩ := trace.exists_schur
  have hdet' : (F.submatrix f g).det ≠ 0 := by rwa [hF] at hdet
  have hdet'' : (M.submatrix f g).det ≠ 0 := by
    intro hzero
    apply hdet'
    let U := M.submatrix f g
    change ((D : ℚ)⁻¹ • U.map (Int.castRingHom ℚ)).det = 0
    rw [det_smul]
    have hm : (U.map (Int.castRingHom ℚ)).det = (U.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det U).symm
    rw [hm, show U.det = 0 from hzero, Int.cast_zero, mul_zero]
  have hbnd (i : m) (j : Option n) : |(M i j : ℝ)| ≤ 2 ^ B := by
    cases j with
    | none => exact hb i
    | some j => exact hA i j
  have hh (i : m) (j : Option n) := eliminationSchur_ratWidth M f g hD hDW hbnd hdet'' i j
  simp only [hF] at hR hs
  simp only [hcard] at hh
  exact ⟨fun i j ↦ hR i j ▸ hh (r i) (some (c j)), fun i ↦ hs i ▸ hh (r i) none⟩

end Ye
