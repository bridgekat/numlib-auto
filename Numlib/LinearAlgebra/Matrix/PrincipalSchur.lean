/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Block.SchurComplement
import Numlib.LinearAlgebra.Matrix.PrincipalMinors

/-!
# Principal Schur complements for rowwise complementarity models
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Schur complement on a remaining principal block, after eliminating
the specified principal block. -/
noncomputable def principalSchur (M : Matrix ι ι ℝ) (g r : Finset ι) : Matrix r r ℝ :=
  (M.submatrix Subtype.val Subtype.val : Matrix r r ℝ) -
    (M.submatrix Subtype.val Subtype.val : Matrix r g ℝ) *
    (M.submatrix Subtype.val Subtype.val : Matrix g g ℝ)⁻¹ *
    (M.submatrix Subtype.val Subtype.val : Matrix g r ℝ)

/-- The complementarity block conditions require nonsingularity of each
principal block extending the positive-primal block by zero pairs, and P₀
of its Schur complement in the complement of the positive-field block. -/
def HasComplementarityBlockRegularity (M : Matrix ι ι ℝ) (a b g : Finset ι) : Prop :=
  (∀ s : Finset ι, g ⊆ s → s ⊆ g ∪ b →
    IsUnit (M.submatrix Subtype.val Subtype.val : Matrix s s ℝ)) ∧
  (M.principalSchur g (Finset.univ \ (a ∪ g))).HasNonnegPrincipalMinors

/-- Expanding a diagonal sum by the rows taken from the matrix gives
principal minors with the corresponding diagonal coefficients. -/
theorem det_diagonal_add_diagonal_mul (M : Matrix ι ι ℝ) (a b : ι → ℝ) :
    (diagonal a + diagonal b * M).det =
      ∑ s : Finset ι, (∏ i, if i ∈ s then b i else a i) *
        (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  classical
  let D := detRowAlternating (n := ι) (R := ℝ)
  let B (i : ι) := b i • M.row i
  let A (i : ι) := a i • (1 : Matrix ι ι ℝ).row i
  have hAB : Matrix.of (B + A) = diagonal a + diagonal b * M := by
    ext i j
    change b i * M i j + a i * (1 : Matrix ι ι ℝ) i j =
      diagonal a i j + (diagonal b * M) i j
    rw [diagonal_mul, diagonal_apply, Matrix.one_apply]
    split <;> simp [add_comm]
  change (diagonal a + diagonal b * M).det = _
  rw [← hAB]
  change D (B + A) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  let c (i : ι) := if i ∈ s then b i else a i
  have he : Matrix.of (s.piecewise B A) =
      diagonal c * Matrix.of (s.piecewise M.row (1 : Matrix ι ι ℝ).row) := by
    ext i j
    rw [diagonal_mul]
    by_cases hi : i ∈ s <;> simp [B, A, c, Finset.piecewise, hi, smul_eq_mul]
  change (Matrix.of (s.piecewise B A)).det = _
  rw [he, det_mul, det_diagonal, det_piecewise_one_eq_submatrix_det]

omit [Fintype ι] in
/-- A principal determinant factors into the determinant of a nonsingular
subblock and that of its complementary Schur block. -/
theorem det_principal_eq_det_mul_det_principalSchur
    (M : Matrix ι ι ℝ) (g s : Finset ι) (hg : g ⊆ s)
    (hu : IsUnit (M.submatrix Subtype.val Subtype.val : Matrix g g ℝ)) :
    (M.submatrix (Subtype.val : s → ι) Subtype.val).det =
      (M.submatrix (Subtype.val : g → ι) Subtype.val).det *
        (M.principalSchur g (s \ g)).det := by
  let r := s \ g
  let inclG (i : g) : s := ⟨i, hg i.property⟩
  let inclR (i : r) : s := ⟨i, (Finset.mem_sdiff.mp i.property).1⟩
  let e : g ⊕ r ≃ s := Equiv.ofBijective (Sum.elim inclG inclR) ⟨by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : s ↦ (p : ι)) h))
    · exact ((Finset.mem_sdiff.mp j.property).2
        ((congrArg Subtype.val h : (i : ι) = j) ▸ i.property)).elim
    · exact ((Finset.mem_sdiff.mp i.property).2
        ((congrArg Subtype.val h : (i : ι) = j).symm ▸ j.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun p : s ↦ (p : ι)) h)), by
    intro i
    by_cases hi : (i : ι) ∈ g
    · exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
    · exact ⟨Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩, rfl⟩⟩
  let A : Matrix g g ℝ := M.submatrix Subtype.val Subtype.val
  let B : Matrix g r ℝ := M.submatrix Subtype.val Subtype.val
  let C : Matrix r g ℝ := M.submatrix Subtype.val Subtype.val
  let D : Matrix r r ℝ := M.submatrix Subtype.val Subtype.val
  have hblock : (M.submatrix (Subtype.val : s → ι) Subtype.val).submatrix e e =
      Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  let : Invertible A := hu.nonempty_invertible.some
  calc
    _ = (Matrix.fromBlocks A B C D).det := by
      rw [← hblock, Matrix.det_submatrix_equiv_self]
    _ = _ := by
      rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
      rfl

omit [Fintype ι] in
private theorem det_submatrix_nonneg_of_injective {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℝ} (hM : M.HasNonnegPrincipalMinors) (f : κ → ι)
    (hf : Function.Injective f) : 0 ≤ (M.submatrix f f).det := by
  classical
  let s := Finset.univ.image f
  let e : κ ≃ s := Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun i j h ↦ hf (congrArg Subtype.val h), fun i ↦ by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  change 0 ≤ ((M.submatrix (Subtype.val : s → ι) Subtype.val).submatrix e e).det
  rw [Matrix.det_submatrix_equiv_self]
  exact hM s

private theorem HasComplementarityBlockRegularity.det_mul_det_nonneg
    {M : Matrix ι ι ℝ} {α β g s : Finset ι} (hM : M.HasComplementarityBlockRegularity α β g)
    (hg : g ⊆ s) (hs : Disjoint s α) :
    0 ≤ (M.submatrix (Subtype.val : g → ι) Subtype.val).det *
      (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  let R := Finset.univ \ (α ∪ g)
  have hsub : s \ g ⊆ R := by
    intro i hi
    obtain ⟨his, hig⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_union.mpr
      ⟨Finset.disjoint_left.mp hs his, hig⟩⟩
  let f (i : (s \ g : Finset ι)) : R := ⟨i, hsub i.property⟩
  have hSchur : (M.principalSchur g R).submatrix f f = M.principalSchur g (s \ g) := by
    ext i j
    rfl
  have hP := det_submatrix_nonneg_of_injective hM.2 f
    (fun _ _ h ↦ Subtype.ext (congrArg (fun p : R ↦ (p : ι)) h))
  rw [hSchur] at hP
  rw [det_principal_eq_det_mul_det_principalSchur M g s hg
    (hM.1 g (Finset.Subset.refl _) Finset.subset_union_left), ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) hP

/-- A sign-consistent family of principal minors gives a nonsingular
diagonally selected matrix. At least one surviving minor is required
to be nonsingular. -/
theorem isUnit_diagonal_add_diagonal_mul_of_principalSigns
    (M : Matrix ι ι ℝ) (a b : ι → ℝ) (g : Finset ι)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsign : ∀ s : Finset ι,
      (∀ i ∈ s, 0 < b i) → (∀ i ∉ s, 0 < a i) →
      0 ≤ (M.submatrix (Subtype.val : g → ι) Subtype.val).det *
        (M.submatrix (Subtype.val : s → ι) Subtype.val).det)
    (hstrict : ∃ s : Finset ι, (∀ i ∈ s, 0 < b i) ∧ (∀ i ∉ s, 0 < a i) ∧
      0 < (M.submatrix (Subtype.val : g → ι) Subtype.val).det *
        (M.submatrix (Subtype.val : s → ι) Subtype.val).det) :
    IsUnit (diagonal a + diagonal b * M) := by
  classical
  let c (s : Finset ι) (i : ι) := if i ∈ s then b i else a i
  let d (s : Finset ι) := (M.submatrix (Subtype.val : s → ι) Subtype.val).det
  have hc (s : Finset ι) (i : ι) : 0 ≤ c s i := by
    unfold c
    split
    · exact hb i
    · exact ha i
  have hpos (s : Finset ι) (h : ∀ i, 0 < c s i) :
      (∀ i ∈ s, 0 < b i) ∧ (∀ i ∉ s, 0 < a i) :=
    ⟨fun i hi ↦ by simpa [c, hi] using h i, fun i hi ↦ by simpa [c, hi] using h i⟩
  have hnonneg (s : Finset ι) : 0 ≤ (∏ i, c s i) * (d g * d s) := by
    by_cases h : ∀ i, 0 < c s i
    · exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ hc s i) (hsign s (hpos s h).1 (hpos s h).2)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (hc s i)), zero_mul]
  obtain ⟨s₀, hb₀, ha₀, h₀⟩ := hstrict
  have hprod : 0 < (∏ i, c s₀ i) := Finset.prod_pos fun i _ ↦ by
    by_cases hi : i ∈ s₀
    · simpa [c, hi] using hb₀ i hi
    · simpa [c, hi] using ha₀ i hi
  have hsum : 0 < ∑ s : Finset ι, (∏ i, c s i) * (d g * d s) :=
    Finset.sum_pos' (fun s _ ↦ hnonneg s) ⟨s₀, Finset.mem_univ s₀, mul_pos hprod h₀⟩
  have hdet : d g * (diagonal a + diagonal b * M).det =
      ∑ s : Finset ι, (∏ i, c s i) * (d g * d s) := by
    rw [det_diagonal_add_diagonal_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change d g * ((∏ i, c s i) * d s) = _
    ring
  rw [← hdet] at hsum
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hsum.ne'))

/-- Complementarity block regularity implies nonsingularity for two
nonnegative row factors with the zero pattern of a scalar NCP residual. -/
theorem HasComplementarityBlockRegularity.isUnit_diagonal_add_diagonal_mul
    {M : Matrix ι ι ℝ} {α β g : Finset ι} (hM : M.HasComplementarityBlockRegularity α β g)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hα : ∀ i ∈ α, b i = 0) (hg : ∀ i ∈ g, a i = 0)
    (hzeros : ∀ i, a i = 0 → i ∈ g ∪ β) (hrow : ∀ i, 0 < a i ∨ 0 < b i) :
    IsUnit (diagonal a + diagonal b * M) := by
  classical
  have hsign (s : Finset ι) (hbs : ∀ i ∈ s, 0 < b i) (has : ∀ i ∉ s, 0 < a i) :
      0 ≤ (M.submatrix (Subtype.val : g → ι) Subtype.val).det *
        (M.submatrix (Subtype.val : s → ι) Subtype.val).det :=
    hM.det_mul_det_nonneg
      (fun i hi ↦ by
        by_contra hin
        exact (has i hin).ne' (hg i hi))
      (Finset.disjoint_left.mpr fun i hi hia ↦ (hbs i hi).ne' (hα i hia))
  apply isUnit_diagonal_add_diagonal_mul_of_principalSigns M a b g ha hb hsign
  let s₀ := Finset.univ.filter (fun i ↦ a i = 0)
  have hg₀ : g ⊆ s₀ := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hg i hi⟩
  have hs₀ : s₀ ⊆ g ∪ β := fun i hi ↦ hzeros i (Finset.mem_filter.mp hi).2
  have hb₀ : ∀ i ∈ s₀, 0 < b i := fun i hi ↦ (hrow i).resolve_left
    (fun h ↦ h.ne' (Finset.mem_filter.mp hi).2)
  have ha₀ : ∀ i ∉ s₀, 0 < a i := fun i hi ↦ lt_of_le_of_ne (ha i)
    (fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.symm⟩))
  have hunitG := (Matrix.isUnit_iff_isUnit_det _).mp
    (hM.1 g (Finset.Subset.refl _) Finset.subset_union_left)
  have hunitS := (Matrix.isUnit_iff_isUnit_det _).mp (hM.1 s₀ hg₀ hs₀)
  exact ⟨s₀, hb₀, ha₀, lt_of_le_of_ne (hsign s₀ hb₀ ha₀)
    (mul_ne_zero hunitG.ne_zero hunitS.ne_zero).symm⟩

end Matrix
