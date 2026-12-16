/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Logic.Equiv.Fin.Basic
import NumlibSurface.Texts.Ye.Chapter01.Section05

/-!
# Ye, Section 1.5.1: Rectangular Gaussian elimination

At each stage the first nonzero entry of the remaining matrix is moved to the
first row and column. The remaining system is its Schur complement. The result
records the column permutation so the echelon system uses the original variables.
This is §1.5.1 of [ye1997interior].

## Deviations from the source

* **§1.5.1** (reading). The reduction records the row and column permutations behind the
  assumption that each pivot is in position $(1,1)$. See `Ye.gaussianElimination`.
-/

namespace Ye

open Matrix

/-- **§1.5.1** of [ye1997interior]. An echelon system and the order of its variables. -/
structure GaussianReduction (m n : ℕ) where
  /-- The transformed coefficient matrix. -/
  coefficients : Matrix (Fin m) (Fin n) ℝ
  /-- The transformed right-hand side. -/
  rhs : Fin m → ℝ
  /-- The original column at each position of the transformed system. -/
  columnOrder : Equiv.Perm (Fin n)
  /-- The original row at each position of the reordered input. -/
  rowOrder : Equiv.Perm (Fin m)
  /-- The unit lower triangular factor in the reordered system. -/
  lower : Matrix (Fin m) (Fin m) ℝ
  /-- The number of nonzero pivots used. -/
  pivots : ℕ
  /-- The upper bound on arithmetic and zero tests charged in the forward reduction. -/
  operationBound : ℕ

private def gaussianEntries (m n : ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange n).map fun j ↦ (i, j)

private noncomputable def findGaussianPivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Option (Fin m × Fin n) := by
  classical
  exact (gaussianEntries m n).find? (fun ij ↦ decide (A ij.1 ij.2 ≠ 0))

private theorem findGaussianPivot_none {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : findGaussianPivot A = none) : A = 0 := by
  classical
  ext i j
  have hm : (i, j) ∈ gaussianEntries m n := by
    simp [gaussianEntries, List.mem_flatMap, List.mem_map]
  have hn := List.find?_eq_none.mp h (i, j) hm
  simpa using hn

private theorem findGaussianPivot_some {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m} {q : Fin n} (h : findGaussianPivot A = some (p, q)) : A p q ≠ 0 := by
  classical
  exact of_decide_eq_true (List.find?_some
    (p := fun ij : Fin m × Fin n ↦ decide (A ij.1 ij.2 ≠ 0)) h)

private def gaussianFrontPerm {n : ℕ} (q : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)

@[simp] private theorem gaussianFrontPerm_zero {n : ℕ} (q : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) : gaussianFrontPerm q σ 0 = q := by
  simp [gaussianFrontPerm, finSuccEquiv_zero]

@[simp] private theorem gaussianFrontPerm_succ {n : ℕ} (q : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : gaussianFrontPerm q σ i.succ = q.succAbove (σ i) := by
  simp [gaussianFrontPerm, finSuccEquiv_succ]

private noncomputable def gaussianFinPivot {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) (b : Fin (m + 1) → ℝ)
    (p : Fin (m + 1)) (q : Fin (n + 1)) : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) :=
  let R := gaussianPivot A b p q
  (R.1.submatrix (finSuccAboveEquiv p) (finSuccAboveEquiv q), R.2 ∘ finSuccAboveEquiv p)

private theorem gaussianFinPivot_equivalent {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) (b : Fin (m + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) (p : Fin (m + 1)) (q : Fin (n + 1)) (hp : A p q ≠ 0) :
    A *ᵥ x = b ↔ (A *ᵥ x) p = b p ∧
      (gaussianFinPivot A b p q).1 *ᵥ (x ∘ q.succAbove) = (gaussianFinPivot A b p q).2 := by
  rw [gaussianPivot_equivalent A b x p q hp]
  apply and_congr_right
  intro _
  have hv : (x ∘ q.succAbove) ∘ (finSuccAboveEquiv q).symm =
      fun j : {j : Fin (n + 1) // j ≠ q} ↦ x j := by
    funext j
    change x ((finSuccAboveEquiv q) ((finSuccAboveEquiv q).symm j)).val = x j.val
    rw [Equiv.apply_symm_apply]
  simp only [gaussianFinPivot, submatrix_mulVec_equiv, hv]
  refine ⟨fun h ↦ congrArg (fun v ↦ v ∘ finSuccAboveEquiv p) h, fun h ↦ ?_⟩
  funext i
  have hi := congrFun h ((finSuccAboveEquiv p).symm i)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi

private noncomputable def gaussianPivotBlock {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (m + 1) → ℝ) (p : Fin (m + 1)) (q : Fin (n + 1))
    (R : GaussianReduction m n) : GaussianReduction (m + 1) (n + 1) where
  coefficients := Matrix.of (Fin.cons (A p ∘ gaussianFrontPerm q R.columnOrder)
    (fun i ↦ Fin.cons 0 (R.coefficients i)))
  rhs := Fin.cons (b p) R.rhs
  columnOrder := gaussianFrontPerm q R.columnOrder
  rowOrder := gaussianFrontPerm p R.rowOrder
  lower := Matrix.of (Fin.cons (Fin.cons 1 (fun _ ↦ 0))
    (fun i ↦ Fin.cons (A (p.succAbove (R.rowOrder i)) q / A p q) (R.lower i)))
  pivots := R.pivots + 1
  operationBound := R.operationBound + (m + 1) * (n + 1) + m * (2 * n + 3)

private def gaussianIdentityReduction {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (cost : ℕ) : GaussianReduction m n :=
  ⟨A, b, Equiv.refl _, Equiv.refl _, 1, 0, cost⟩

/-- **§1.5.1** of [ye1997interior]. Repeatedly pivot at a nonzero entry and reduce the
remaining system. The pivot order places the nonzero pivot columns first.

**Reading.** The source assumes without loss of generality that the pivot is in position
$(1,1)$. The reduction records the row and column permutations that move each pivot there. -/
noncomputable def gaussianElimination : {m n : ℕ} →
    Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → GaussianReduction m n
  | 0, _, A, b => gaussianIdentityReduction A b 0
  | _ + 1, 0, A, b => gaussianIdentityReduction A b 0
  | m + 1, n + 1, A, b =>
    match findGaussianPivot A with
    | none => gaussianIdentityReduction A b ((m + 1) * (n + 1))
    | some (p, q) =>
      let C := gaussianFinPivot A b p q
      gaussianPivotBlock A b p q (gaussianElimination C.1 C.2)
termination_by _ n _ _ => n

private theorem gaussianPivotBlock_solve {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) (b : Fin (m + 1) → ℝ)
    (p : Fin (m + 1)) (q : Fin (n + 1)) (R : GaussianReduction m n) (x : Fin (n + 1) → ℝ) :
    let B := gaussianPivotBlock A b p q R
    B.coefficients *ᵥ (x ∘ B.columnOrder) = B.rhs ↔
      (A *ᵥ x) p = b p ∧ R.coefficients *ᵥ ((x ∘ q.succAbove) ∘ R.columnOrder) = R.rhs := by
  let B := gaussianPivotBlock A b p q R
  change B.coefficients *ᵥ (x ∘ B.columnOrder) = B.rhs ↔ _
  have htop : (B.coefficients *ᵥ (x ∘ B.columnOrder)) 0 = (A *ᵥ x) p := by
    change (A p ∘ B.columnOrder) ⬝ᵥ (x ∘ B.columnOrder) = A p ⬝ᵥ x
    unfold dotProduct
    exact Equiv.sum_comp B.columnOrder (fun j ↦ A p j * x j)
  have hbottom (i : Fin m) : (B.coefficients *ᵥ (x ∘ B.columnOrder)) i.succ =
      (R.coefficients *ᵥ ((x ∘ q.succAbove) ∘ R.columnOrder)) i := by
    simp [B, gaussianPivotBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  constructor
  · intro h
    exact ⟨htop.symm.trans (congrFun h 0),
      funext fun i ↦ (hbottom i).symm.trans (congrFun h i.succ)⟩
  · rintro ⟨h₁, h₂⟩
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact htop.trans h₁
    · exact (hbottom i).trans (congrFun h₂ i)

/-- **§1.5.1** of [ye1997interior]. Permuting the unknowns by the recorded column order gives
exactly the same solutions before and after Gaussian elimination. -/
theorem gaussianElimination_equivalent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    let R := gaussianElimination A b
    A *ᵥ x = b ↔ R.coefficients *ᵥ (x ∘ R.columnOrder) = R.rhs := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [gaussianElimination, gaussianIdentityReduction]
  | succ n ih =>
    cases m with
    | zero => simp [gaussianElimination, gaussianIdentityReduction]
    | succ m =>
      rw [gaussianElimination]
      split
      · rfl
      · rename_i p q hpq
        have hp := findGaussianPivot_some hpq
        have hblock := gaussianPivotBlock_solve A b p q
          (gaussianElimination (gaussianFinPivot A b p q).1 (gaussianFinPivot A b p q).2) x
        dsimp only at hblock
        dsimp only
        rw [hblock, gaussianFinPivot_equivalent A b x p q hp]
        exact and_congr_right (fun _ ↦ ih _ _ _)

/-- **§1.5.1** of [ye1997interior]. The pivot block is upper triangular with nonzero diagonal,
and every row below the pivot block is zero. -/
theorem gaussianElimination_echelon {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    let R := gaussianElimination A b
    R.pivots ≤ min m n ∧
      (∀ i j, R.pivots ≤ i.val ∨ j.val < i.val → R.coefficients i j = 0) ∧
      ∀ i j, i.val = j.val → i.val < R.pivots → R.coefficients i j ≠ 0 := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [gaussianElimination, gaussianIdentityReduction]
  | succ n ih =>
    cases m with
    | zero => simp [gaussianElimination, gaussianIdentityReduction]
    | succ m =>
      rw [gaussianElimination]
      split
      · rename_i h
        simp [findGaussianPivot_none h, gaussianIdentityReduction]
      · rename_i p q hpq
        obtain ⟨hr, hzero, hdiag⟩ := ih (gaussianFinPivot A b p q).1 (gaussianFinPivot A b p q).2
        dsimp only [gaussianPivotBlock]
        refine ⟨le_min (Nat.succ_le_succ (hr.trans (min_le_left _ _)))
          (Nat.succ_le_succ (hr.trans (min_le_right _ _))), ?_, ?_⟩
        · intro i j hij
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
          · simp at hij
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · simp
            · simpa using hzero i j (by simpa using hij)
        · intro i j hij hin
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
          · have hj : j = 0 := Fin.ext hij.symm
            subst j
            simpa using findGaussianPivot_some hpq
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · simp at hij
            · simpa using hdiag i j (by simpa using hij) (by simpa using hin)

/-- **§1.5.1** of [ye1997interior]. The forward reduction uses at most $4nm^2$ arithmetic
operations and zero tests. A stage charges one zero test for each remaining entry, one quotient
per eliminated row, and a product and subtraction for each trailing entry and right-hand side. -/
theorem gaussianElimination_operationBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : (gaussianElimination A b).operationBound ≤ 4 * n * m ^ 2 := by
  induction n generalizing m with
  | zero => cases m <;> simp [gaussianElimination, gaussianIdentityReduction]
  | succ n ih =>
    cases m with
    | zero => simp [gaussianElimination, gaussianIdentityReduction]
    | succ m =>
      rw [gaussianElimination]
      split
      · change (m + 1) * (n + 1) ≤ 4 * (n + 1) * (m + 1) ^ 2
        calc
          (m + 1) * (n + 1) ≤ (n + 1) * (m + 1) ^ 2 := by
            rw [mul_comm (m + 1), pow_two]
            apply Nat.mul_le_mul_left
            simpa only [one_mul] using Nat.mul_le_mul_right (m + 1) (show 1 ≤ m + 1 by omega)
          _ ≤ 4 * (n + 1) * (m + 1) ^ 2 := by
            rw [mul_assoc]
            exact Nat.le_mul_of_pos_left _ (by decide)
      · rename_i p q _
        have hrec := ih (gaussianFinPivot A b p q).1 (gaussianFinPivot A b p q).2
        dsimp only [gaussianPivotBlock]
        have hsize : 4 * n * m ^ 2 ≤ 4 * (n + 1) * (m + 1) * m := by
          rw [pow_two, ← mul_assoc]
          gcongr <;> omega
        have hstage : (m + 1) * (n + 1) + m * (2 * n + 3) ≤ 4 * (n + 1) * (m + 1) := by
          nlinarith
        calc
          _ ≤ 4 * (n + 1) * (m + 1) * m + 4 * (n + 1) * (m + 1) :=
            by rw [add_assoc]; exact Nat.add_le_add (hrec.trans hsize) hstage
          _ = 4 * (n + 1) * (m + 1) ^ 2 := by ring

private theorem gaussianPivotBlock_factor {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) (b : Fin (m + 1) → ℝ)
    (p : Fin (m + 1)) (q : Fin (n + 1)) (R : GaussianReduction m n)
    (hp : A p q ≠ 0)
    (hrec : (gaussianFinPivot A b p q).1.submatrix R.rowOrder R.columnOrder =
      R.lower * R.coefficients) :
    let B := gaussianPivotBlock A b p q R
    A.submatrix B.rowOrder B.columnOrder = B.lower * B.coefficients := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · simp [gaussianPivotBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp [gaussianPivotBlock, Matrix.mul_apply, Fin.sum_univ_succ, hp]
    · have h := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) hrec
      change A (p.succAbove (R.rowOrder i)) (q.succAbove (R.columnOrder j)) -
        (A (p.succAbove (R.rowOrder i)) q / A p q) * A p (q.succAbove (R.columnOrder j)) =
          ∑ k, R.lower i k * R.coefficients k j at h
      simp only [gaussianPivotBlock, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix_apply,
        gaussianFrontPerm_succ, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      rw [← h]
      ring

private theorem gaussianPivotBlock_lower {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) (b : Fin (m + 1) → ℝ)
    (p : Fin (m + 1)) (q : Fin (n + 1)) (R : GaussianReduction m n)
    (hR : R.lower.IsUnitLowerTriangular) :
    (gaussianPivotBlock A b p q R).lower.IsUnitLowerTriangular := by
  constructor
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact (lt_irrefl _ hij).elim
      · simp [gaussianPivotBlock]
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact (Fin.not_lt_zero _ hij).elim
      · simpa [gaussianPivotBlock] using hR.isLowerTriangular (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp [gaussianPivotBlock]
    · simpa [gaussianPivotBlock] using hR.diag_eq_one i

private theorem isUnitLowerTriangular_one (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℝ).IsUnitLowerTriangular := by
  refine ⟨fun _ _ hij ↦ Matrix.one_apply_ne hij.ne.symm, Matrix.one_apply_eq⟩

/-- **§1.5.1** of [ye1997interior]. After reordering the rows and columns by the
pivot choices, the coefficient matrix factors into the unit lower triangular
elimination factor and the echelon matrix. -/
theorem gaussianElimination_lu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    let R := gaussianElimination A b
    R.lower.IsUnitLowerTriangular ∧
      A.submatrix R.rowOrder R.columnOrder = R.lower * R.coefficients := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [gaussianElimination, gaussianIdentityReduction, isUnitLowerTriangular_one]
  | succ n ih =>
    cases m with
    | zero =>
      simp [gaussianElimination, gaussianIdentityReduction, isUnitLowerTriangular_one]
    | succ m =>
      rw [gaussianElimination]
      split
      · simp [gaussianIdentityReduction, isUnitLowerTriangular_one]
      · rename_i p q hpq
        let C := gaussianFinPivot A b p q
        obtain ⟨hlow, hFac⟩ := ih C.1 C.2
        exact ⟨gaussianPivotBlock_lower A b p q _ hlow,
          gaussianPivotBlock_factor A b p q _ (findGaussianPivot_some hpq) hFac⟩

/-- **§1.5.1** of [ye1997interior]. The square leading block of the echelon
matrix is invertible, including the empty block when there are no pivots. -/
theorem gaussianElimination_pivotBlock_isUnit {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    let R := gaussianElimination A b
    ∀ (hm : R.pivots ≤ m) (hn : R.pivots ≤ n),
      IsUnit (R.coefficients.submatrix (Fin.castLE hm) (Fin.castLE hn)) := by
  dsimp only
  intro hm hn
  let R := gaussianElimination A b
  let U := R.coefficients.submatrix (Fin.castLE hm) (Fin.castLE hn)
  obtain ⟨_, hzero, hdiag⟩ := gaussianElimination_echelon A b
  have htri : U.IsUpperTriangular := fun i j h ↦
    hzero (Fin.castLE hm i) (Fin.castLE hn j) (Or.inr h)
  apply (isUnit_iff_isUnit_det U).mpr
  rw [Matrix.det_of_isUpperTriangular htri]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  exact hdiag (Fin.castLE hm j) (Fin.castLE hn j) rfl j.isLt

/-- **§1.5.1** of [ye1997interior]. Further row reduction changes the nonsingular
upper triangular pivot block into an identity block. The rows below it stay zero. -/
theorem gaussianElimination_diagonalForm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    let R := gaussianElimination A b
    ∀ (hm : R.pivots ≤ m) (hn : R.pivots ≤ n),
      let rows := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
      let cols := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
      ∃ E : Matrix (Fin m) (Fin m) ℝ, ∃ C : Matrix (Fin R.pivots) (Fin (n - R.pivots)) ℝ,
        IsUnit E ∧ (E * R.coefficients).submatrix rows cols = Matrix.fromBlocks 1 C 0 0 := by
  dsimp only
  intro hm hn
  let R := gaussianElimination A b
  let r := R.pivots
  let rows : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let cols : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  let U := R.coefficients.submatrix (Fin.castLE hm) (Fin.castLE hn)
  let B := R.coefficients.submatrix rows cols
  let C := B.submatrix Sum.inl Sum.inr
  obtain ⟨_, hzero, _⟩ := gaussianElimination_echelon A b
  have hblock : B = Matrix.fromBlocks U C 0 0 := by
    ext i j
    rcases i with i | i
    · cases j <;> rfl
    · have hi : R.pivots ≤ (rows (Sum.inr i)).val := by
        change r ≤ r + i.val
        omega
      rcases j with j | j
      · exact hzero _ _ (Or.inl hi)
      · exact hzero _ _ (Or.inl hi)
  have hU := gaussianElimination_pivotBlock_isUnit A b hm hn
  have hUdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  let W := Matrix.fromBlocks U⁻¹ 0 0 (1 : Matrix (Fin (m - r)) (Fin (m - r)) ℝ)
  have hW : IsUnit W := by
    refine isUnit_iff_exists_inv.mpr ⟨Matrix.fromBlocks U 0 0 1, ?_⟩
    simp [W, Matrix.fromBlocks_multiply, U.nonsing_inv_mul hUdet, Matrix.fromBlocks_one]
  let E := W.submatrix rows.symm rows.symm
  have hE : IsUnit E := by
    apply (isUnit_iff_isUnit_det E).mpr
    change IsUnit (W.submatrix rows.symm rows.symm).det
    rw [Matrix.det_submatrix_equiv_self]
    exact (isUnit_iff_isUnit_det W).mp hW
  refine ⟨E, U⁻¹ * C, hE, ?_⟩
  have hreindex : E.submatrix rows rows = W := by
    ext i j
    simp [E]
  rw [← Matrix.submatrix_mul_equiv _ _ rows rows cols, hreindex]
  change W * B = _
  rw [hblock]
  simp [W, Matrix.fromBlocks_multiply, U.nonsing_inv_mul hUdet]

/-- **§1.5.1** of [ye1997interior]. For each backward stage, charge at most one division
per column and right-hand-side entry of the pivot row, and one multiplication and subtraction
per entry of each row strictly above the pivot. -/
def gaussianBackwardOperationBound (n pivots : ℕ) : ℕ :=
  ∑ i : Fin pivots, ((n + 1) + 2 * i.val * (n + 1))

private theorem gaussianBackwardOperationBound_le {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n) :
    gaussianBackwardOperationBound n r ≤ 4 * n * m ^ 2 := by
  cases n with
  | zero =>
    have hzero : r = 0 := Nat.eq_zero_of_le_zero hn
    simp [hzero, gaussianBackwardOperationBound]
  | succ n =>
    have hstep (i : Fin r) : (n + 1 + 1) + 2 * i.val * (n + 1 + 1) ≤
        2 * m * (n + 1 + 1) := by
      have hi : i.val < m := i.isLt.trans_le hm
      calc
        _ = (1 + 2 * i.val) * (n + 1 + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hsum : gaussianBackwardOperationBound (n + 1) r ≤ r * (2 * m * (n + 1 + 1)) := by
      calc
        _ ≤ ∑ _ : Fin r, 2 * m * (n + 1 + 1) := Finset.sum_le_sum fun i _ ↦ hstep i
        _ = _ := by simp
    calc
      _ ≤ r * (2 * m * (n + 1 + 1)) := hsum
      _ ≤ m * (2 * m * (n + 1 + 1)) := Nat.mul_le_mul_right _ hm
      _ ≤ m * (2 * m * (2 * (n + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring

/-- **§1.5.1** of [ye1997interior]. Forward elimination and the optional backward
clearing of the leading pivot block together require at most $8nm^2$ scalar arithmetic
operations and zero tests, with the right-hand side counted as one additional column. -/
theorem gaussianElimination_full_operationBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    let R := gaussianElimination A b
    R.operationBound + gaussianBackwardOperationBound n R.pivots ≤ 8 * n * m ^ 2 := by
  dsimp only
  have hr := (gaussianElimination_echelon A b).1
  have hf := gaussianElimination_operationBound A b
  have hb := gaussianBackwardOperationBound_le (hr.trans (min_le_left _ _))
    (hr.trans (min_le_right _ _))
  calc
    _ ≤ (4 * n * m ^ 2) + (4 * n * m ^ 2) := Nat.add_le_add hf hb
    _ = _ := by ring

end Ye
