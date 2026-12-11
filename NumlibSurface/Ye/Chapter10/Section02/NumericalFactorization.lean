import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Ye, §10.2.3. Dense blocks in sparse Cholesky factorization

The numerical phase uses the diagonal pivots and columns of an $LDL^T$ factorization.
A trailing submatrix can use dense storage. A supernode shares the sparsity pattern
below its diagonal block, so its columns contribute together to later rows.

## Deviations from the source

* Equation (10.13) uses the first pivot for the first column and weights each
  squared entry by its corresponding diagonal pivot.
* For the block solve, the off-diagonal factor also depends on the first diagonal
  pivot block. This follows from `Ye.choleskyBlock_multiply`.
-/

open Matrix

namespace Ye

variable {n : ℕ} {R : Type*}

/-- A dense window is the trailing submatrix at index $s$. All entries in
the window have array positions, including zero entries. -/
def choleskyDenseWindow (L : Matrix (Fin n) (Fin n) R) (s : Fin n) :
    Matrix {i : Fin n // s ≤ i} {j : Fin n // s ≤ j} R :=
  L.submatrix Subtype.val Subtype.val

/-- The dense window stores the original entries at the trailing indices. -/
@[simp] theorem choleskyDenseWindow_apply (L : Matrix (Fin n) (Fin n) R) (s : Fin n)
    (i j : {i : Fin n // s ≤ i}) : choleskyDenseWindow L s i j = L i.val j.val := rfl

/-- The row positions stored strictly below the end of a diagonal block
in a single column. The pattern may include padded zero entries. -/
def choleskyTailPattern (pattern : Fin n → Fin n → Prop) (last column : Fin n) : Set (Fin n) :=
  {i | last < i ∧ pattern i column}

/-- A supernode is a nonempty contiguous column block with one common
stored row pattern below its diagonal block. -/
def IsCholeskySupernode (pattern : Fin n → Fin n → Prop) (first last : Fin n) : Prop :=
  first ≤ last ∧ ∀ j, first ≤ j → j ≤ last →
    choleskyTailPattern pattern last j = choleskyTailPattern pattern last last

/-- A type 1 supernode stores a full lower-triangular diagonal block.
A type 2 supernode stores only its diagonal inside the block. -/
def IsCholeskySupernodeType (diagonalOnly : Bool) (pattern : Fin n → Fin n → Prop)
    (first last : Fin n) : Prop :=
  IsCholeskySupernode pattern first last ∧
    ∀ i j, first ≤ i → i ≤ last → first ≤ j → j ≤ last →
      (pattern i j ↔ if diagonalOnly then i = j else j ≤ i)

/-- The row pattern recorded for the last column serves every column in
the supernode below the diagonal block. -/
theorem IsCholeskySupernode.tail_iff {pattern : Fin n → Fin n → Prop} {first last i j : Fin n}
    (h : IsCholeskySupernode pattern first last) (hj₁ : first ≤ j) (hj₂ : j ≤ last)
    (hi : last < i) : pattern i j ↔ pattern i last := by
  have he := Set.ext_iff.mp (h.2 j hj₁ hj₂) i
  change (last < i ∧ pattern i j) ↔ (last < i ∧ pattern i last) at he
  simpa only [hi, true_and] using he

variable [Semiring R] in
/-- Rows outside the stored pattern of the last column receive zero from
the entire supernode, provided the pattern covers all nonzero entries. -/
theorem choleskySupernode_tail_update_eq_zero (L : Matrix (Fin n) (Fin n) R)
    (pattern : Fin n → Fin n → Prop) (hpattern : ∀ i j, L i j ≠ 0 → pattern i j)
    {first last i : Fin n} (hs : IsCholeskySupernode pattern first last)
    (hi : last < i) (hzero : ¬ pattern i last) (w : Fin n → R) :
    ∑ j ∈ Finset.Icc first last, L i j * w j = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  have h : L i j = 0 := by
    by_contra hn
    exact hzero ((hs.tail_iff hj₁ hj₂ hi).1 (hpattern i j hn))
  simp only [h, zero_mul]

/-- **Equation (10.13)** of [ye1997interior]. The $j$th column of a unit
lower-triangular $LDL^T$ factorization satisfies the pivot equation below.
The diagonal pivots weight all preceding column contributions. -/
theorem choleskyColumn_pivot (M L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hM : M = L * Matrix.diagonal d * Lᵀ) (hL : ∀ i j, i < j → L i j = 0)
    (hdiag : ∀ j, L j j = 1) (i j : Fin n) :
    M i j = L i j * d j + ∑ k ∈ Finset.Iio j, L i k * d k * L j k := by
  rw [hM, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  let f := fun k ↦ L i k * d k * L j k
  let s := (Finset.univ : Finset (Fin n)).filter (fun k ↦ k ≤ j)
  have hj : j ∈ s := by simp [s]
  have he : s.erase j = Finset.Iio j := by
    ext k
    simp [s, lt_iff_le_and_ne, and_comm]
  change ∑ k, f k = L i j * d j + ∑ k ∈ Finset.Iio j, f k
  rw [← he]
  calc
    _ = ∑ k ∈ s, f k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) ?_
      intro k _ hk
      have hjk : j < k := lt_of_not_ge (by simpa [s] using hk)
      simp only [f, hL j k hjk, mul_zero]
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ hj, add_comm]
      simp only [f, hdiag, mul_one]

/-- A nonzero diagonal pivot gives the current factor entry by dividing the
residual column entry by that pivot. -/
theorem choleskyColumn_eq_div (M L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hM : M = L * Matrix.diagonal d * Lᵀ) (hL : ∀ i j, i < j → L i j = 0)
    (hdiag : ∀ j, L j j = 1) (i j : Fin n) (hd : d j ≠ 0) :
    L i j = (M i j - ∑ k ∈ Finset.Iio j, L i k * d k * L j k) / d j := by
  apply (eq_div_iff hd).2
  rw [choleskyColumn_pivot M L d hM hL hdiag i j, add_sub_cancel_right]

/-- The diagonal recurrence subtracts the pivot-weighted squares of the
previous entries in the row. -/
theorem choleskyDiagonal_pivot (M L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hM : M = L * Matrix.diagonal d * Lᵀ) (hL : ∀ i j, i < j → L i j = 0)
    (hdiag : ∀ j, L j j = 1) (j : Fin n) :
    d j = M j j - ∑ k ∈ Finset.Iio j, d k * (L j k) ^ 2 := by
  have he : ∑ k ∈ Finset.Iio j, L j k * d k * L j k =
      ∑ k ∈ Finset.Iio j, d k * (L j k) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [choleskyColumn_pivot M L d hM hL hdiag j j, hdiag, one_mul, he, add_sub_cancel_right]

variable [Semiring R] in
/-- Multiplying the block $LDL^T$ factors gives the off-diagonal factor
equation $M_{21}=L_{21}D_1L_{11}^T$ and the trailing Schur update. -/
theorem choleskyBlock_multiply {a b : Type*} [Fintype a] [Fintype b]
    (L₁ : Matrix a a R) (L₂ : Matrix b b R) (C : Matrix b a R)
    (D₁ : Matrix a a R) (D₂ : Matrix b b R) :
    (fromBlocks L₁ 0 C L₂) * (fromBlocks D₁ 0 0 D₂) * (fromBlocks L₁ 0 C L₂)ᵀ =
      fromBlocks (L₁ * D₁ * L₁ᵀ) (L₁ * D₁ * Cᵀ) (C * D₁ * L₁ᵀ)
        (C * D₁ * Cᵀ + L₂ * D₂ * L₂ᵀ) := by
  simp [fromBlocks_transpose, fromBlocks_multiply]

end Ye
