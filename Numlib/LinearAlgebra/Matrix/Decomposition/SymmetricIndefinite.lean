/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.LinearAlgebra.Matrix.LDL`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.GroupTheory.Perm.Fin
import Numlib.Data.Fin.Sum
import Numlib.LinearAlgebra.Matrix.LU
import Numlib.LinearAlgebra.Matrix.Decomposition.RealSchur

/-!
# Factorizations of symmetric indefinite matrices

This file states and proves the existence of two factorizations of a symmetric matrix $A$ of order
$n$ that need not be positive definite, following [golub2013matrix] §4.4 and [higham2002accuracy]
Chapter 11. Let $P$ be a permutation matrix. The **block $L D L^T$ factorization** is
$P A P^T = L D L^T$, where $L$ is unit lower triangular and $D$ is block diagonal with $1 \times 1$
and $2 \times 2$ pivot blocks. The **Aasen factorization** is $P A P^T = L T L^T$, where $L$ is unit
lower triangular with first column $e_1$ and $T$ is symmetric tridiagonal.

Every symmetric matrix over a field has a block $L D L^T$ factorization, by bordering one
nonsingular pivot block of order one or two at a time. With the Bunch–Parlett pivot rule and a
parameter $0 < \alpha < 1$, the multipliers satisfy $|\ell_{ij}| \le \max\{1/\alpha, 1/(1 -
\alpha)\}$. Every symmetric matrix over a linearly ordered field has an Aasen factorization with
$|\ell_{ij}| \le 1$, by the Parlett–Reid process. Each factorization gives a solve chain for
$A x = b$.

## Main definitions

* `Matrix.IsPivotBlockDiagonal`: $D$ is symmetric and block diagonal with $1 \times 1$ and
  $2 \times 2$ diagonal blocks. On `Fin n` this means that $D$ is symmetric tridiagonal and no two
  consecutive subdiagonal entries are nonzero.
* `Matrix.IsBlockLDL`: $A = L D L^T$, with $L$ unit lower triangular and equal to the identity on
  each $2 \times 2$ diagonal block, and $D$ pivot block diagonal.
* `Matrix.IsAasen`: $A = L T L^T$, with $L$ unit lower triangular with first column $e_1$, and $T$
  symmetric tridiagonal.

## Main results

* `Matrix.isPivotBlockDiagonal_iff`: a matrix is pivot block diagonal if and only if it is symmetric
  and upper quasi-triangular, the shape of the real Schur form.
* `Matrix.exists_principal_pivot_ne_zero`: a nonzero symmetric matrix has a nonsingular principal
  submatrix of order one or two.
* `Matrix.exists_perm_isBlockLDL`: every symmetric matrix over a field has a block $L D L^T$
  factorization $P A P^T = L D L^T$, as in (4.4.2) of [golub2013matrix].
* `Matrix.exists_perm_isBlockLDL_abs_le`: with the Bunch–Parlett pivot rule, the multipliers are
  bounded by $\max\{1/\alpha, 1/(1 - \alpha)\}$, not by $1$ as [golub2013matrix] prints.
* `Matrix.exists_perm_isAasen`: every symmetric matrix over a linearly ordered field has an Aasen
  factorization $P A P^T = L T L^T$ with $|\ell_{ij}| \le 1$, as in (4.4.1) of [golub2013matrix].
* `Matrix.IsBlockLDL.solve`, `Matrix.IsAasen.solve`: the solve chains $L z = P b$, $D w = z$ (or
  $T w = z$), $L^T y = w$, $x = P^T y$ give $A x = b$.
* `Matrix.IsAasen.isUpperHessenberg_mul_transpose`, `Matrix.IsAasen.eq_mul_mul_transpose`: $A = L H$
  with $H = T L^T$ upper Hessenberg, as in (4.4.5) of [golub2013matrix].

## Proof outline

The block $L D L^T$ factorization exists by strong induction on the order. A nonzero symmetric
matrix has a nonsingular principal pivot $E$ of order one or two. A symmetric permutation moves it
to the front, so that the matrix is $\begin{bmatrix} E & C^T \\ C & B \end{bmatrix}$. The Schur
complement $B - C E^{-1} C^T$ is symmetric and has a factorization by the induction hypothesis, and
bordering gives a factorization of the whole matrix. The multiplier bounds are carried through the
same induction as a property of the entries of $L$.

## Implementation notes

* These are specifications, not algorithms, in the style of `Matrix.IsLU` and `Matrix.IsLDM` in
  `Numlib.LinearAlgebra.Matrix.LU`.
* The permutation is a `σ : Equiv.Perm (Fin n)` that acts as `A.submatrix σ σ`. This is $P A P^T$
  for the permutation matrix $P$ = `σ.permMatrix`.
* The factor $D$ of a block $L D L^T$ factorization is described on `Fin n` by conditions on its
  entries, not by a block structure indexed by a sigma type, so that $L D L^T$ is an ordinary matrix
  product.
* The numerical properties of these factorizations, such as the element growth of the Bunch–Parlett
  method and the Stewart–Todd bound, are in
  `Numlib.LinearAlgebra.Matrix.Decomposition.SymmetricIndefinite.PivotGrowth`. The equilibrium (saddle
  point) matrix of [golub2013matrix] §4.4.5 is `Matrix.saddleMatrix` in
  `Numlib.LinearAlgebra.Matrix.Block.SchurComplement`.
-/

namespace Matrix

variable {n : ℕ} {K : Type*}

/-- A square matrix $D$ on `Fin n` is **pivot block diagonal** if it is block diagonal with
$1 \times 1$ and $2 \times 2$ diagonal blocks. In entries: $D$ is symmetric and tridiagonal, and
for $i + 2 < n$,
$$d_{i+1,i} \neq 0 \implies d_{i+2,i+1} = 0.$$
So each nonzero subdiagonal entry $d_{i+1,i}$ belongs to a $2 \times 2$ block on the indices
$i, i + 1$. This is the shape of $D$ in (4.4.2) of [golub2013matrix], where "$D$ is a direct sum
of 1-by-1 and 2-by-2 pivot blocks". -/
structure IsPivotBlockDiagonal [Zero K] (D : Matrix (Fin n) (Fin n) K) : Prop where
  /-- The matrix $D$ is symmetric. -/
  isSymm : D.IsSymm
  /-- The matrix $D$ is tridiagonal. -/
  isTridiagonal : D.IsTridiagonal
  /-- Two $2 \times 2$ blocks do not overlap: if $i + 2 < n$ and $d_{i+1,i} \neq 0$, then
  $d_{i+2,i+1} = 0$. -/
  apply_eq_zero : ∀ (i : ℕ) (h : i + 2 < n), D ⟨i + 1, by omega⟩ ⟨i, by omega⟩ ≠ 0 →
    D ⟨i + 2, h⟩ ⟨i + 1, by omega⟩ = 0

/-- A square matrix $D$ on `Fin n` is pivot block diagonal if and only if $D$ is symmetric and upper
quasi-triangular, which is the shape of the real Schur form.

The condition that two blocks do not overlap is the condition "no two consecutive nonzero
subdiagonal entries" of `Matrix.isQuasiUpperTriangular_iff_fin`. -/
theorem isPivotBlockDiagonal_iff [Zero K] {D : Matrix (Fin n) (Fin n) K} :
    D.IsPivotBlockDiagonal ↔ D.IsSymm ∧ D.IsQuasiUpperTriangular := by
  rw [isQuasiUpperTriangular_iff_fin]
  constructor
  · rintro ⟨hs, ht, hb⟩
    refine ⟨hs, ht.isUpperHessenberg, fun i hi => ?_⟩
    by_cases h : D ⟨i + 1, by omega⟩ ⟨i, by omega⟩ = 0
    · exact Or.inl h
    · exact Or.inr (hb i hi h)
  · rintro ⟨hs, hH, hb⟩
    refine ⟨hs, isTridiagonal_iff_fin.2 fun i j hij => ?_, fun i hi h => (hb i hi).resolve_left h⟩
    rcases hij with hij | hij
    · exact isUpperHessenberg_iff_fin.1 hH i j hij
    · rw [← hs.apply]
      exact isUpperHessenberg_iff_fin.1 hH j i hij

/-- A pivot block diagonal matrix is upper quasi-triangular. -/
theorem IsPivotBlockDiagonal.isQuasiUpperTriangular [Zero K] {D : Matrix (Fin n) (Fin n) K}
    (h : D.IsPivotBlockDiagonal) : D.IsQuasiUpperTriangular :=
  (isPivotBlockDiagonal_iff.1 h).2

/-- **The solve chain of a symmetric factorization.** Let $A$, $L$ and $M$ be square matrices of
order $n$ over a commutative semiring, let $P$ be the permutation matrix of a permutation
$\sigma$, and assume $L M L^T = P A P^T$. If $L z = P b$, $M w = z$ and $L^T y = w$, then
$x = P^T y$ solves $A x = b$.

The middle factor $M$ is arbitrary. The vector $P b$ is `b ∘ σ`, and $P^T y$ is `y ∘ σ.symm`. -/
theorem mulVec_comp_symm_eq_of_mul_mul_transpose_eq [CommSemiring K]
    {A L M : Matrix (Fin n) (Fin n) K} {σ : Equiv.Perm (Fin n)}
    (h : L * M * Lᵀ = A.submatrix σ σ) {b z w y : Fin n → K} (hz : L *ᵥ z = b ∘ σ)
    (hw : M *ᵥ w = z) (hy : Lᵀ *ᵥ y = w) : A *ᵥ (y ∘ σ.symm) = b := by
  have h1 : A.submatrix σ σ *ᵥ y = b ∘ σ := by
    rw [← h, ← mulVec_mulVec, ← mulVec_mulVec, hy, hw, hz]
  rw [submatrix_mulVec_equiv] at h1
  funext i
  simpa using congrFun h1 (σ.symm i)

/-- The **block $L D L^T$ factorization** $A = L D L^T$ of a square matrix $A$ on `Fin n`. Here $L$
is unit lower triangular, $D$ is pivot block diagonal (block diagonal with $1 \times 1$ and
$2 \times 2$ pivot blocks), and $L$ is the identity on each $2 \times 2$ diagonal block:
$\ell_{i+1,i} = 0$ whenever $d_{i+1,i} \neq 0$. This is the factorization (4.4.2) of
[golub2013matrix]. -/
structure IsBlockLDL [Semiring K] (A L D : Matrix (Fin n) (Fin n) K) : Prop where
  /-- The factor $L$ is unit lower triangular. -/
  isUnitLowerTriangular : L.IsUnitLowerTriangular
  /-- The factor $D$ is block diagonal with $1 \times 1$ and $2 \times 2$ blocks. -/
  isPivotBlockDiagonal : D.IsPivotBlockDiagonal
  /-- The factor $L$ is the identity on each $2 \times 2$ diagonal block: if $j + 1 = i$ and
  $d_{ij} \neq 0$, then $\ell_{ij} = 0$. -/
  block : ∀ i j : Fin n, (j : ℕ) + 1 = i → D i j ≠ 0 → L i j = 0
  /-- The factors multiply to $A$: $L D L^T = A$. -/
  mul_eq : L * D * Lᵀ = A

/-- Over a commutative semiring, a matrix with a block $L D L^T$ factorization is symmetric. -/
theorem IsBlockLDL.isSymm [CommSemiring K] {A L D : Matrix (Fin n) (Fin n) K}
    (h : IsBlockLDL A L D) : A.IsSymm := by
  rw [IsSymm, ← h.mul_eq, transpose_mul, transpose_mul, transpose_transpose,
    h.isPivotBlockDiagonal.isSymm.eq, Matrix.mul_assoc]

/-- **The solve chain of the block $L D L^T$ factorization.** Let $A$ be a square matrix of order
$n$ over a commutative semiring, let $P$ be the permutation matrix of a permutation $\sigma$,
and let $P A P^T = L D L^T$ be a block $L D L^T$ factorization. If $L z = P b$, $D w = z$ and
$L^T y = w$, then $x = P^T y$ solves $A x = b$. This is the solution procedure after (4.4.2) in
[golub2013matrix].

The vector $P b$ is `b ∘ σ`, and $P^T y$ is `y ∘ σ.symm`. The proof specializes
`Matrix.mulVec_comp_symm_eq_of_mul_mul_transpose_eq`. -/
theorem IsBlockLDL.solve [CommSemiring K] {A L D : Matrix (Fin n) (Fin n) K}
    {σ : Equiv.Perm (Fin n)} (h : IsBlockLDL (A.submatrix σ σ) L D) {b z w y : Fin n → K}
    (hz : L *ᵥ z = b ∘ σ) (hw : D *ᵥ w = z) (hy : Lᵀ *ᵥ y = w) :
    A *ᵥ (y ∘ σ.symm) = b :=
  mulVec_comp_symm_eq_of_mul_mul_transpose_eq h.mul_eq hz hw hy

/-- The **Aasen factorization** $A = L T L^T$ of a square matrix $A$ on `Fin n`. Here $L$ is unit
lower triangular with first column $e_1$, and $T$ is symmetric tridiagonal. This is the
factorization (4.4.1) of [golub2013matrix], §4.4.2, where the condition on $L$ is written
$L(:, 1) = e_1$. -/
structure IsAasen [Semiring K] (A L T : Matrix (Fin n) (Fin n) K) : Prop where
  /-- The factor $L$ is unit lower triangular. -/
  isUnitLowerTriangular : L.IsUnitLowerTriangular
  /-- The first column of $L$ is $e_1$: $\ell_{i1} = 0$ for every row $i$ other than the first. -/
  col_zero : ∀ (i : Fin n) (h : 0 < n), i ≠ ⟨0, h⟩ → L i ⟨0, h⟩ = 0
  /-- The factor $T$ is symmetric. -/
  isSymm : T.IsSymm
  /-- The factor $T$ is tridiagonal. -/
  isTridiagonal : T.IsTridiagonal
  /-- The factors multiply to $A$: $L T L^T = A$. -/
  mul_eq : L * T * Lᵀ = A

/-- Let $A = L T L^T$ be an Aasen factorization over a commutative ring. Then $H = T L^T$ is upper
Hessenberg. This is (4.4.5) of [golub2013matrix].

With `Matrix.IsAasen.eq_mul_mul_transpose`, which gives $A = L H$, the columns of $A$ are the
combinations
$$A(:, j) = \sum_{k \le j + 1} L(:, k)\, h_{kj},$$
from which Aasen's method computes $L$ column by column. -/
theorem IsAasen.isUpperHessenberg_mul_transpose [CommRing K] {A L T : Matrix (Fin n) (Fin n) K}
    (h : IsAasen A L T) : (T * Lᵀ).IsUpperHessenberg :=
  h.isTridiagonal.isUpperHessenberg.mul_isUpperTriangular
    h.isUnitLowerTriangular.isLowerTriangular.transpose_isUpperTriangular

/-- An Aasen factorization $A = L T L^T$ is the factorization $A = L H$ with $H = T L^T$. This is
(4.4.5) of [golub2013matrix]. -/
theorem IsAasen.eq_mul_mul_transpose [Semiring K] {A L T : Matrix (Fin n) (Fin n) K}
    (h : IsAasen A L T) : A = L * (T * Lᵀ) := by
  rw [← h.mul_eq, Matrix.mul_assoc]

/-- **The solve chain of the Aasen factorization.** Let $A$ be a square matrix of order $n$ over a
commutative semiring, let $P$ be the permutation matrix of a permutation $\sigma$, and let
$P A P^T = L T L^T$ be an Aasen factorization. If $L z = P b$, $T w = z$ and $L^T y = w$, then
$x = P^T y$ solves $A x = b$. This is the solution procedure after (4.4.2) in [golub2013matrix].

The vector $P b$ is `b ∘ σ`, and $P^T y$ is `y ∘ σ.symm`. The proof specializes
`Matrix.mulVec_comp_symm_eq_of_mul_mul_transpose_eq`. -/
theorem IsAasen.solve [CommSemiring K] {A L T : Matrix (Fin n) (Fin n) K}
    {σ : Equiv.Perm (Fin n)} (h : IsAasen (A.submatrix σ σ) L T) {b z w y : Fin n → K}
    (hz : L *ᵥ z = b ∘ σ) (hw : T *ᵥ w = z) (hy : Lᵀ *ᵥ y = w) :
    A *ᵥ (y ∘ σ.symm) = b :=
  mulVec_comp_symm_eq_of_mul_mul_transpose_eq h.mul_eq hz hw hy

/-- **A nonzero symmetric matrix has a nonsingular principal pivot of order one or two.** Let $A$ be
a nonzero symmetric square matrix over a field. Then $A$ has a nonzero diagonal entry $a_{ii}$,
or there are indices $i \neq j$ with
$$a_{ii} a_{jj} - a_{ij} a_{ji} \neq 0.$$
This is the step of [golub2013matrix] §4.4.4 that says: "if $A$ is nonzero it is always possible
to choose $s$ and $P_1$ so that $E$ is nonsingular".

The index type of $A$ is arbitrary. If every diagonal entry is zero, a nonzero entry $a_{ij}$
with $i \neq j$ gives the minor $-a_{ij}^2 \neq 0$. -/
theorem exists_principal_pivot_ne_zero {m : Type*} [Field K] {A : Matrix m m K} (hA : A.IsSymm)
    (hA0 : A ≠ 0) :
    (∃ i, A i i ≠ 0) ∨ ∃ i j, i ≠ j ∧ A i i * A j j - A i j * A j i ≠ 0 := by
  by_cases hd : ∃ i, A i i ≠ 0
  · exact Or.inl hd
  push Not at hd
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hA0 (Matrix.ext hcon)
  refine Or.inr ⟨i, j, fun h => hij (by rw [h]; exact hd j), ?_⟩
  rw [hd i, hd j, zero_mul, zero_sub, hA.apply i j, neg_ne_zero]
  exact mul_ne_zero hij hij

/-! ### Existence of the block `L D Lᵀ` factorization -/

section Bordering

variable [Field K] {s m : ℕ}

/-- The **Schur complement** $N_{22} - N_{21} N_{11}^{-1} N_{12}$ of the leading block $N_{11}$ of a
matrix $N$ with two block rows and two block columns. -/
noncomputable def pivotSchur (N : Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin m) K) :
    Matrix (Fin m) (Fin m) K :=
  N.toBlocks₂₂ - N.toBlocks₂₁ * N.toBlocks₁₁⁻¹ * N.toBlocks₁₂

/-- The lower factor bordered by one pivot block: $\begin{bmatrix} I & 0 \\ C E^{-1} & L'
\end{bmatrix}$, where $E = N_{11}$ and $C = N_{21}$, with the indices `Fin s ⊕ Fin m` read as
`Fin (s + m)`. -/
noncomputable def pivotLower (N : Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin m) K)
    (L' : Matrix (Fin m) (Fin m) K) : Matrix (Fin (s + m)) (Fin (s + m)) K :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (N.toBlocks₂₁ * N.toBlocks₁₁⁻¹) L')

/-- The block diagonal factor bordered by one pivot block:
$\begin{bmatrix} E & 0 \\ 0 & D' \end{bmatrix}$, where $E = N_{11}$, with the indices
`Fin s ⊕ Fin m` read as `Fin (s + m)`. -/
noncomputable def pivotDiag (N : Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin m) K)
    (D' : Matrix (Fin m) (Fin m) K) : Matrix (Fin (s + m)) (Fin (s + m)) K :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks N.toBlocks₁₁ 0 0 D')

/-- **The bordering step of the block $L D L^T$ factorization.** Let $N = \begin{bmatrix} E & C^T \\
C & B \end{bmatrix}$ be symmetric, with a nonsingular pivot block $E$ of order $s \le 2$. If the
Schur complement $B - C E^{-1} C^T$ has the block $L D L^T$ factorization $L' D' L'^T$, then
$$N = \begin{bmatrix} I & 0 \\ C E^{-1} & L' \end{bmatrix} \begin{bmatrix} E & 0 \\ 0 & D'
  \end{bmatrix} \begin{bmatrix} I & 0 \\ C E^{-1} & L' \end{bmatrix}^T$$
is a block $L D L^T$ factorization of $N$. This is §4.4.4 of [golub2013matrix].

The factorization is stated on `Fin (s + m)` through `finSumFinEquiv`. The two factors are
`Matrix.pivotLower N L'` and `Matrix.pivotDiag N D'`. -/
theorem isBlockLDL_pivot (hs : s ≤ 2) {N : Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin m) K}
    (hN : N.IsSymm) (hE : IsUnit N.toBlocks₁₁.det) {L' D' : Matrix (Fin m) (Fin m) K}
    (h : IsBlockLDL (pivotSchur N) L' D') :
    IsBlockLDL (reindex finSumFinEquiv finSumFinEquiv N) (pivotLower N L') (pivotDiag N D') := by
  have hE' : N.toBlocks₁₁.IsSymm := IsSymm.ext fun i j => hN.apply (Sum.inl i) (Sum.inl j)
  have hC : N.toBlocks₁₂ = N.toBlocks₂₁ᵀ := by
    ext i j
    exact hN.apply (Sum.inr j) (Sum.inl i)
  have hD' := h.isPivotBlockDiagonal
  have hL' := h.isUnitLowerTriangular
  -- entries of the two factors
  have hLe : ∀ i j, pivotLower N L' i j =
      fromBlocks 1 0 (N.toBlocks₂₁ * N.toBlocks₁₁⁻¹) L' (finSumFinEquiv.symm i)
        (finSumFinEquiv.symm j) := fun _ _ => rfl
  have hDe : ∀ i j, pivotDiag N D' i j =
      fromBlocks N.toBlocks₁₁ 0 0 D' (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) :=
    fun _ _ => rfl
  refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, ⟨?_, ?_, fun i hi hne => ?_⟩, fun i j hij hne => ?_, ?_⟩
  · -- lower triangular
    have hij' : (i : ℕ) < j := OrderDual.toDual_lt_toDual.1 hij
    rw [hLe]
    rcases finSumFinEquiv_symm_cases i with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
      rcases finSumFinEquiv_symm_cases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ <;> rw [ei, ej]
    · rw [fromBlocks_apply₁₁, one_apply_ne]
      exact fun he => by simp only [Fin.mk.injEq] at he; omega
    · rw [fromBlocks_apply₁₂, Matrix.zero_apply]
    · omega
    · rw [fromBlocks_apply₂₂]
      exact hL'.isLowerTriangular (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 (by simp; omega)))
  · -- unit diagonal
    rw [hLe]
    rcases finSumFinEquiv_symm_cases i with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;> rw [ei]
    · rw [fromBlocks_apply₁₁, one_apply_eq]
    · rw [fromBlocks_apply₂₂, hL'.diag_eq_one]
  · -- `D` is symmetric
    refine IsSymm.ext fun i j => ?_
    rw [hDe, hDe]
    rcases finSumFinEquiv_symm_cases i with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
      rcases finSumFinEquiv_symm_cases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ <;> rw [ei, ej]
    · rw [fromBlocks_apply₁₁, fromBlocks_apply₁₁, hE'.apply]
    · rw [fromBlocks_apply₂₁, fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.zero_apply]
    · rw [fromBlocks_apply₂₁, fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.zero_apply]
    · rw [fromBlocks_apply₂₂, fromBlocks_apply₂₂, hD'.isSymm.apply]
  · -- `D` is tridiagonal
    rw [isTridiagonal_iff_fin]
    intro i j hij
    rw [hDe]
    rcases finSumFinEquiv_symm_cases i with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
      rcases finSumFinEquiv_symm_cases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ <;> rw [ei, ej]
    · omega
    · rw [fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [fromBlocks_apply₂₂]
      exact isTridiagonal_iff_fin.1 hD'.isTridiagonal _ _ (by simp only; omega)
  · -- the `2 × 2` blocks do not overlap
    rw [hDe] at hne ⊢
    rcases finSumFinEquiv_symm_cases (⟨i + 1, by omega⟩ : Fin (s + m)) with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · rcases finSumFinEquiv_symm_cases (⟨i + 2, hi⟩ : Fin (s + m)) with ⟨h2, e2⟩ | ⟨h2, e2⟩
      · simp only at h2
        omega
      · rw [e1, e2, fromBlocks_apply₂₁, Matrix.zero_apply]
    · rcases finSumFinEquiv_symm_cases (⟨i, by omega⟩ : Fin (s + m)) with ⟨h0, e0⟩ | ⟨h0, e0⟩
      · rw [e1, e0, fromBlocks_apply₂₁, Matrix.zero_apply] at hne
        exact absurd rfl hne
      · rcases finSumFinEquiv_symm_cases (⟨i + 2, hi⟩ : Fin (s + m)) with ⟨h2, e2⟩ | ⟨h2, e2⟩
        · simp only at h2 h1
          omega
        rw [e1, e0, fromBlocks_apply₂₂] at hne
        rw [e2, e1, fromBlocks_apply₂₂]
        simp only at h0 h1 h2 hne ⊢
        have key := hD'.apply_eq_zero (i - s) (by omega)
        have ea : (⟨i + 1 - s, by omega⟩ : Fin m) = ⟨i - s + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have eb : (⟨i + 2 - s, by omega⟩ : Fin m) = ⟨i - s + 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [ea] at hne ⊢
        rw [eb]
        exact key hne
  · -- `L` is the identity on the `2 × 2` blocks
    rw [hDe] at hne
    rw [hLe]
    rcases finSumFinEquiv_symm_cases i with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
      rcases finSumFinEquiv_symm_cases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ <;> rw [ei, ej] at hne ⊢
    · rw [fromBlocks_apply₁₁, one_apply_ne]
      exact fun he => by simp only [Fin.mk.injEq] at he; omega
    · omega
    · rw [fromBlocks_apply₂₁, Matrix.zero_apply] at hne
      exact absurd rfl hne
    · rw [fromBlocks_apply₂₂] at hne ⊢
      exact h.block _ _ (by simp only; omega) hne
  · -- the product
    have hinvT : (N.toBlocks₁₁⁻¹)ᵀ = N.toBlocks₁₁⁻¹ := by
      rw [transpose_nonsing_inv, hE'.eq]
    have hprod : fromBlocks 1 0 (N.toBlocks₂₁ * N.toBlocks₁₁⁻¹) L' *
        fromBlocks N.toBlocks₁₁ 0 0 D' *
        (fromBlocks 1 0 (N.toBlocks₂₁ * N.toBlocks₁₁⁻¹) L')ᵀ = N := by
      rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      conv_rhs => rw [← fromBlocks_toBlocks N]
      have h1 : N.toBlocks₁₁ * N.toBlocks₁₁⁻¹ = 1 := mul_nonsing_inv _ hE
      have h2 : N.toBlocks₁₁⁻¹ * N.toBlocks₁₁ = 1 := nonsing_inv_mul _ hE
      have hS := h.mul_eq
      rw [pivotSchur] at hS
      have hS' : L' * (D' * L'ᵀ) =
          N.toBlocks₂₂ - N.toBlocks₂₁ * (N.toBlocks₁₁⁻¹ * N.toBlocks₁₂) := by
        simpa only [Matrix.mul_assoc] using hS
      congr 1 <;> simp only [transpose_one, transpose_zero, transpose_mul, hinvT, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
      · rw [← Matrix.mul_assoc N.toBlocks₁₁, h1, Matrix.one_mul, hC]
      · rw [h2, Matrix.mul_one]
      · rw [hS', ← hC, ← Matrix.mul_assoc N.toBlocks₁₁ N.toBlocks₁₁⁻¹, h1, Matrix.one_mul]
        abel
    rw [pivotLower, pivotDiag, reindex_apply, reindex_apply, transpose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, hprod, reindex_apply]

end Bordering

section Existence

variable [Field K]

/-- The Schur complement `Matrix.pivotSchur N` of the leading block of a symmetric matrix $N$ is
symmetric. -/
theorem IsSymm.pivotSchur {s m : ℕ} {N : Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin m) K}
    (hN : N.IsSymm) : (pivotSchur N).IsSymm := by
  have hE' : N.toBlocks₁₁.IsSymm := IsSymm.ext fun i j => hN.apply (Sum.inl i) (Sum.inl j)
  have hB : N.toBlocks₂₂.IsSymm := IsSymm.ext fun i j => hN.apply (Sum.inr i) (Sum.inr j)
  have hC : N.toBlocks₁₂ = N.toBlocks₂₁ᵀ := by
    ext i j
    exact hN.apply (Sum.inr j) (Sum.inl i)
  change (N.toBlocks₂₂ - N.toBlocks₂₁ * N.toBlocks₁₁⁻¹ * N.toBlocks₁₂)ᵀ =
    N.toBlocks₂₂ - N.toBlocks₂₁ * N.toBlocks₁₁⁻¹ * N.toBlocks₁₂
  rw [transpose_sub, transpose_mul, transpose_mul, hB.eq, hC,
    transpose_transpose, transpose_nonsing_inv, hE'.eq, Matrix.mul_assoc]

/-- **One bordering step of the existence proof**, with a property $P$ of the entries of the lower
factor. Let $P$ be a property of scalars with $P(0)$ and $P(1)$, let $s \le 2$, and let $A$ be a
symmetric matrix of order $s + m$. Assume that, after a symmetric permutation $\tau$, the
leading $s \times s$ block $E$ of $A$ is nonsingular and every entry of the multiplier matrix
$C E^{-1}$ has the property $P$. Assume also that every symmetric matrix of order $m$ has, after
a symmetric permutation, a block $L D L^T$ factorization whose factor $L$ has the property $P$
in every entry. Then $A$ has, after a symmetric permutation, a block $L D L^T$ factorization
whose factor $L$ has the property $P$ in every entry. -/
theorem exists_isBlockLDL_step (P : K → Prop) (hP0 : P 0) (hP1 : P 1) {s m : ℕ} (hs : s ≤ 2)
    {A : Matrix (Fin (s + m)) (Fin (s + m)) K} (hA : A.IsSymm) (τ : Equiv.Perm (Fin (s + m)))
    (hE : IsUnit ((A.submatrix τ τ).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det)
    (hC : ∀ i j, P ((((A.submatrix τ τ).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ *
      ((A.submatrix τ τ).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁⁻¹) i j))
    (ih : ∀ B : Matrix (Fin m) (Fin m) K, B.IsSymm →
      ∃ (σ : Equiv.Perm (Fin m)) (L D : Matrix (Fin m) (Fin m) K),
        IsBlockLDL (B.submatrix σ σ) L D ∧ ∀ i j, P (L i j)) :
    ∃ (σ : Equiv.Perm (Fin (s + m))) (L D : Matrix (Fin (s + m)) (Fin (s + m)) K),
      IsBlockLDL (A.submatrix σ σ) L D ∧ ∀ i j, P (L i j) := by
  set M := (A.submatrix τ τ).submatrix finSumFinEquiv finSumFinEquiv with hM
  have hMs : M.IsSymm := IsSymm.ext fun i j => hA.apply _ _
  obtain ⟨σ', L', D', h', hL'⟩ := ih (pivotSchur M) hMs.pivotSchur
  set M' := M.submatrix (Sum.map id σ') (Sum.map id σ') with hM'
  have hM's : M'.IsSymm := IsSymm.ext fun i j => hMs.apply _ _
  have hschur : pivotSchur M' = (pivotSchur M).submatrix σ' σ' := by
    ext i j
    rfl
  have hE' : IsUnit M'.toBlocks₁₁.det := hE
  have key := isBlockLDL_pivot hs hM's hE' (hschur ▸ h')
  set ρ : Equiv.Perm (Fin (s + m)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ').trans finSumFinEquiv) with hρ
  refine ⟨τ * ρ, pivotLower M' L', pivotDiag M' D', ?_, fun i j => ?_⟩
  · have hA' : A.submatrix (τ * ρ) (τ * ρ) = reindex finSumFinEquiv finSumFinEquiv M' := by
      ext i j
      simp [hM', hM, hρ, reindex_apply, Equiv.sumCongr_apply]
    rw [hA']
    exact key
  · change P (fromBlocks 1 0 (M'.toBlocks₂₁ * M'.toBlocks₁₁⁻¹) L'
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
    · rw [fromBlocks_apply₁₁, Matrix.one_apply]
      split_ifs
      · exact hP1
      · exact hP0
    · rw [fromBlocks_apply₁₂]
      exact hP0
    · rw [fromBlocks_apply₂₁]
      exact hC (σ' a) b
    · rw [fromBlocks_apply₂₂]
      exact hL' a b

/-- The zero matrix has the block $L D L^T$ factorization $0 = I \cdot 0 \cdot I^T$. -/
theorem isBlockLDL_zero {n : ℕ} : IsBlockLDL (0 : Matrix (Fin n) (Fin n) K) 1 0 where
  isUnitLowerTriangular := isUnitLowerTriangular_one
  isPivotBlockDiagonal :=
    ⟨isSymm_zero, fun _ _ _ => rfl, fun _ _ h => absurd rfl h⟩
  block := fun _ _ _ h => absurd rfl h
  mul_eq := by simp

/-- **Existence of the block $L D L^T$ factorization under a pivot rule.** Let $P$ be a property of
scalars with $P(0)$ and $P(1)$. Assume that every nonzero symmetric matrix $A$ on `Fin n`, for
every $n$, has one of the following pivots:

* an index $r$ with $a_{rr} \neq 0$ such that $P(a_{ir} / a_{rr})$ holds for all $i \neq r$;
* indices $r \neq t$ with $\delta = a_{rr} a_{tt} - a_{rt} a_{tr} \neq 0$ such that, for all
  $i \notin \{r, t\}$, both multipliers $(a_{ir} a_{tt} - a_{it} a_{tr}) / \delta$ and
  $(a_{it} a_{rr} - a_{ir} a_{rt}) / \delta$ have the property $P$.

Then for every symmetric matrix $A$ on `Fin n` there is a permutation $\sigma$ such that the
matrix $(a_{\sigma(i)\sigma(j)})$ has a block $L D L^T$ factorization whose factor $L$ has the
property $P$ in every entry. This is the construction of [golub2013matrix] §4.4.4.

The proof is a strong induction on the order that borders one pivot block at a time with
`Matrix.exists_isBlockLDL_step`. -/
theorem exists_perm_isBlockLDL_of_pivot (P : K → Prop) (hP0 : P 0) (hP1 : P 1)
    (hpiv : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) K), A.IsSymm → A ≠ 0 →
      (∃ r : Fin n, A r r ≠ 0 ∧ ∀ i, i ≠ r → P (A i r / A r r)) ∨
      ∃ r t : Fin n, r ≠ t ∧ A r r * A t t - A r t * A t r ≠ 0 ∧ ∀ i, i ≠ r → i ≠ t →
        P ((A i r * A t t - A i t * A t r) / (A r r * A t t - A r t * A t r)) ∧
        P ((A i t * A r r - A i r * A r t) / (A r r * A t t - A r t * A t r))) :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) K), A.IsSymm →
      ∃ (σ : Equiv.Perm (Fin n)) (L D : Matrix (Fin n) (Fin n) K),
        IsBlockLDL (A.submatrix σ σ) L D ∧ ∀ i j, P (L i j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA
  by_cases hA0 : A = 0
  · refine ⟨1, 1, 0, ?_, fun i j => ?_⟩
    · rw [hA0]
      exact isBlockLDL_zero
    · rw [Matrix.one_apply]
      split_ifs
      · exact hP1
      · exact hP0
  rcases hpiv A hA hA0 with ⟨r, hr, hrP⟩ | ⟨r, t, hrt, hdet, htP⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by have := r.2; omega⟩
    set τ : Equiv.Perm (Fin (1 + m)) := Equiv.swap ⟨0, by omega⟩ r with hτ
    have hτ0 : τ ⟨0, by omega⟩ = r := Equiv.swap_apply_left _ _
    have hE00 : ((A.submatrix τ τ).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ 0 0 =
        A r r := by
      simp only [toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left]
      rw [show (Fin.castAdd m (0 : Fin 1)) = ⟨0, by omega⟩ from rfl, hτ0]
    refine exists_isBlockLDL_step P hP0 hP1 (by norm_num) hA τ ?_ (fun i j => ?_)
      (fun B hB => ih m (by omega) B hB)
    · rw [det_unique, show (default : Fin 1) = 0 from rfl, hE00]
      exact isUnit_iff_ne_zero.2 hr
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      rw [Matrix.mul_apply, Fin.sum_univ_one, inv_def, adjugate_fin_one, det_unique,
        show (default : Fin 1) = 0 from rfl, hE00]
      simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv']
      have hx : τ (Fin.natAdd 1 i) ≠ r := by
        rw [← hτ0]
        exact τ.injective.ne (fun h => by simp [Fin.ext_iff] at h)
      have := hrP _ hx
      have hτc : τ (Fin.castAdd m (0 : Fin 1)) = r := hτ0
      simpa [toBlocks₂₁, div_eq_mul_inv, finSumFinEquiv_apply_right, hτc] using this
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by
      have := r.2; have := t.2
      by_contra hcon
      have : n ≤ 1 := by omega
      exact hrt (Fin.ext (by omega))⟩
    set z : Fin (2 + m) := ⟨0, by omega⟩ with hz
    set o : Fin (2 + m) := ⟨1, by omega⟩ with ho
    set u := Equiv.swap z r t with hu
    have hu0 : u ≠ z := fun h => hrt (by
      have := congrArg (Equiv.swap z r) h
      rwa [hu, Equiv.swap_apply_self, Equiv.swap_apply_left, eq_comm] at this)
    have hzo : z ≠ o := by simp [hz, ho, Fin.ext_iff]
    set τ : Equiv.Perm (Fin (2 + m)) := Equiv.swap z r * Equiv.swap o u with hτ
    have hτz : τ z = r := by
      rw [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzo hu0.symm,
        Equiv.swap_apply_left]
    have hτo : τ o = t := by
      rw [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hu, Equiv.swap_apply_self]
    set N := (A.submatrix τ τ).submatrix finSumFinEquiv finSumFinEquiv with hN
    have hN00 : N.toBlocks₁₁ 0 0 = A r r := by
      simp only [hN, toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left]
      rw [show (Fin.castAdd m (0 : Fin 2)) = z from rfl, hτz]
    have hN01 : N.toBlocks₁₁ 0 1 = A r t := by
      simp only [hN, toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left]
      rw [show (Fin.castAdd m (0 : Fin 2)) = z from rfl, show (Fin.castAdd m (1 : Fin 2)) = o from
        rfl, hτz, hτo]
    have hN10 : N.toBlocks₁₁ 1 0 = A t r := by
      simp only [hN, toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left]
      rw [show (Fin.castAdd m (0 : Fin 2)) = z from rfl, show (Fin.castAdd m (1 : Fin 2)) = o from
        rfl, hτz, hτo]
    have hN11 : N.toBlocks₁₁ 1 1 = A t t := by
      simp only [hN, toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left]
      rw [show (Fin.castAdd m (1 : Fin 2)) = o from rfl, hτo]
    have hdetN : N.toBlocks₁₁.det = A r r * A t t - A r t * A t r := by
      rw [det_fin_two, hN00, hN01, hN10, hN11]
    refine exists_isBlockLDL_step P hP0 hP1 le_rfl hA τ ?_ (fun i j => ?_)
      (fun B hB => ih m (by omega) B hB)
    · rw [hdetN]
      exact isUnit_iff_ne_zero.2 hdet
    · have hx1 : τ (Fin.natAdd 2 i) ≠ r := by
        rw [← hτz]
        exact τ.injective.ne (fun h => by simp [hz, Fin.ext_iff] at h)
      have hx2 : τ (Fin.natAdd 2 i) ≠ t := by
        rw [← hτo]
        exact τ.injective.ne (fun h => by simp [ho, Fin.ext_iff] at h; omega)
      have hC0 : N.toBlocks₂₁ i 0 = A (τ (Fin.natAdd 2 i)) r := by
        simp only [hN, toBlocks₂₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]
        rw [show (Fin.castAdd m (0 : Fin 2)) = z from rfl, hτz]
      have hC1 : N.toBlocks₂₁ i 1 = A (τ (Fin.natAdd 2 i)) t := by
        simp only [hN, toBlocks₂₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]
        rw [show (Fin.castAdd m (1 : Fin 2)) = o from rfl, hτo]
      obtain ⟨hP0', hP1'⟩ := htP _ hx1 hx2
      change P ((N.toBlocks₂₁ * N.toBlocks₁₁⁻¹) i j)
      rw [Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, hdetN, hC0, hC1]
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.smul_apply, of_apply, cons_val', cons_val_zero,
          cons_val_one, empty_val', cons_val_fin_one, smul_eq_mul, Ring.inverse_eq_inv', hN11, hN10]
        convert hP0' using 1
        field_simp
        ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.smul_apply, of_apply, cons_val', cons_val_zero,
          cons_val_one, empty_val', cons_val_fin_one, smul_eq_mul, Ring.inverse_eq_inv', hN01,
          hN00]
        convert hP1' using 1
        field_simp
        ring

/-- **Existence of the block $L D L^T$ factorization.** Let $A$ be a symmetric matrix of order $n$
over a field. Then there is a permutation matrix $P$ with
$$P A P^T = L D L^T,$$
where $L$ is unit lower triangular and $D$ is block diagonal with $1 \times 1$ and $2 \times 2$
pivot blocks, as in `Matrix.IsBlockLDL`. This is the factorization (4.4.2) of [golub2013matrix].

In general the multipliers are not bounded by $1$, so the bound $|\ell_{ij}| \le 1$ that
[golub2013matrix] prints with (4.4.2) is false. For the bound under the Bunch–Parlett pivot
rule, see `Matrix.exists_perm_isBlockLDL_abs_le`.

The permutation $P A P^T$ is `A.submatrix σ σ`. The proof is a strong induction on the order. A
nonzero symmetric matrix has a nonsingular principal pivot of order one or two by
`Matrix.exists_principal_pivot_ne_zero`. This pivot is moved to the front, and the factorization
of the Schur complement is bordered back. -/
theorem exists_perm_isBlockLDL {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) :
    ∃ (σ : Equiv.Perm (Fin n)) (L D : Matrix (Fin n) (Fin n) K),
      IsBlockLDL (A.submatrix σ σ) L D := by
  obtain ⟨σ, L, D, h, -⟩ := exists_perm_isBlockLDL_of_pivot (fun _ : K => True) trivial trivial
    (fun A hA hA0 => by
      rcases exists_principal_pivot_ne_zero hA hA0 with ⟨r, hr⟩ | ⟨r, t, hrt, hdet⟩
      · exact Or.inl ⟨r, hr, fun _ _ => trivial⟩
      · exact Or.inr ⟨r, t, hrt, hdet, fun _ _ _ => ⟨trivial, trivial⟩⟩) A hA
  exact ⟨σ, L, D, h⟩

end Existence

section BunchParlett

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The multiplier bound of the Bunch–Parlett pivot rule.** Let $A$ be a symmetric matrix of order
$n$ over a linearly ordered field, and let $0 < \alpha < 1$. Then there is a permutation matrix
$P$ with a block $L D L^T$ factorization $P A P^T = L D L^T$ such that
$$|\ell_{ij}| \le \max\left\{\frac{1}{\alpha}, \frac{1}{1 - \alpha}\right\} \quad \text{for all
  } i, j.$$
This is the bound for the pivot rule of (4.4.2) and §4.4.4 of [golub2013matrix] and §11.1.1 of
[higham2002accuracy].

[golub2013matrix] prints the bound $|\ell_{ij}| \le 1$, which is false for this pivot rule. For
$\alpha = (1 + \sqrt{17})/8$ and $A = \begin{bmatrix} 1 & 3/2 \\ 3/2 & 0 \end{bmatrix}$, the
rule takes a $1 \times 1$ pivot with the multiplier $3/2$.

Let $\mu_0 = \max_{i,j} |a_{ij}|$ and $\mu_1 = \max_i |a_{ii}|$. If $\mu_1 \ge \alpha \mu_0$,
the pivot is a diagonal entry of modulus $\mu_1$, and the multipliers are at most
$\mu_0 / \mu_1 \le 1/\alpha$. Otherwise the pivot is the $2 \times 2$ block around an entry of
modulus $\mu_0$. Its determinant has modulus at least $(1 - \alpha^2) \mu_0^2$, and the
numerators of the multipliers are at most $(1 + \alpha) \mu_0^2$. -/
theorem exists_perm_isBlockLDL_abs_le {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {α : K} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (L D : Matrix (Fin n) (Fin n) K),
      IsBlockLDL (A.submatrix σ σ) L D ∧ ∀ i j, |L i j| ≤ max α⁻¹ (1 - α)⁻¹ := by
  set c := max α⁻¹ (1 - α)⁻¹ with hc
  have hα1' : 0 < 1 - α := sub_pos.2 hα1
  have hc1 : α⁻¹ ≤ c := le_max_left _ _
  have hc2 : (1 - α)⁻¹ ≤ c := le_max_right _ _
  have hαinv : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).2 hα1.le
  refine exists_perm_isBlockLDL_of_pivot (fun x => |x| ≤ c) (by simp; linarith)
    (by simp; linarith) (fun {m} B hB hB0 => ?_) A hA
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hB0 (Matrix.ext hcon)
  obtain ⟨⟨p, q⟩, -, hpq⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m × Fin m))
    (fun x => |B x.1 x.2|) ⟨(i₀, j₀), Finset.mem_univ _⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (fun i => |B i i|)
    ⟨i₀, Finset.mem_univ _⟩
  have hμ : ∀ i j, |B i j| ≤ |B p q| := fun i j => hpq (i, j) (Finset.mem_univ _)
  have hμd : ∀ i, |B i i| ≤ |B r r| := fun i => hr i (Finset.mem_univ _)
  have hμ₀ : 0 < |B p q| := lt_of_lt_of_le (abs_pos.2 hij₀) (hμ i₀ j₀)
  by_cases h : α * |B p q| ≤ |B r r|
  · have hμ₁ : 0 < |B r r| := lt_of_lt_of_le (mul_pos hα0 hμ₀) h
    refine Or.inl ⟨r, abs_pos.1 hμ₁, fun i _ => ?_⟩
    rw [abs_div, div_le_iff₀ hμ₁]
    calc |B i r| ≤ |B p q| := hμ i r
      _ ≤ α⁻¹ * |B r r| := (le_inv_mul_iff₀ hα0).2 h
      _ ≤ c * |B r r| := mul_le_mul_of_nonneg_right hc1 hμ₁.le
  · push Not at h
    have hpq' : p ≠ q := by
      rintro rfl
      have := hμd p
      nlinarith
    have hsym : B q p = B p q := hB.apply p q
    have hsq : B p q * B q p = |B p q| ^ 2 := by rw [hsym, sq_abs, sq]
    have hdd : |B p p * B q q| ≤ |B r r| ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hμd p) (hμd q) (abs_nonneg _) (abs_nonneg _)
    have hμ₁sq : |B r r| ^ 2 < α ^ 2 * |B p q| ^ 2 := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    set det := B p p * B q q - B p q * B q p with hdet
    have hdetlow : (1 - α) * (1 + α) * |B p q| ^ 2 < |det| := by
      have h1 : |B p q| ^ 2 - |B p p * B q q| ≤ |det| := by
        rw [hdet, hsq, abs_sub_comm]
        have := abs_sub_abs_le_abs_sub (|B p q| ^ 2) (B p p * B q q)
        rwa [abs_of_nonneg (sq_nonneg _)] at this
      nlinarith
    have hdetpos : 0 < |det| := lt_of_le_of_lt (by positivity) hdetlow
    have hbound : ∀ a b x y : K, |a| ≤ |B p q| → |b| ≤ |B p q| → |x| ≤ |B r r| →
        |y| ≤ |B p q| → |(a * x - b * y) / det| ≤ c := by
      intro a b x y ha hb hx hy
      rw [abs_div, div_le_iff₀ hdetpos]
      have hnum : |a * x - b * y| ≤ (1 + α) * |B p q| ^ 2 := by
        calc |a * x - b * y| ≤ |a| * |x| + |b| * |y| := by
              rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ |B p q| * (α * |B p q|) + |B p q| * |B p q| := by
              gcongr
              · exact hx.trans h.le
          _ = (1 + α) * |B p q| ^ 2 := by ring
      calc |a * x - b * y| ≤ (1 + α) * |B p q| ^ 2 := hnum
        _ ≤ (1 - α)⁻¹ * |det| := by
            rw [le_inv_mul_iff₀ hα1']
            nlinarith
        _ ≤ c * |det| := mul_le_mul_of_nonneg_right hc2 hdetpos.le
    refine Or.inr ⟨p, q, hpq', abs_pos.1 hdetpos, fun i _ _ => ⟨?_, ?_⟩⟩
    · exact hbound _ _ _ _ (hμ i p) (hμ i q) (hμd q) (hμ q p)
    · exact hbound _ _ _ _ (hμ i q) (hμ i p) (hμd p) (hμ p q)

end BunchParlett

/-! ### Existence of the Aasen factorization -/

section Aasen

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If $l_0 = 0$, then the Gauss transform $I - l e_0^T$ of Aasen's method has the inverse
$I + l e_0^T$. -/
private theorem one_add_mul_one_sub {m : ℕ} {l : Fin (m + 1) → K} (hl : l 0 = 0) :
    (1 + vecMulVec l (Pi.single (0 : Fin (m + 1)) (1 : K))) *
      (1 - vecMulVec l (Pi.single (0 : Fin (m + 1)) (1 : K))) = 1 := by
  have hsq : vecMulVec l (Pi.single (0 : Fin (m + 1)) (1 : K)) *
      vecMulVec l (Pi.single (0 : Fin (m + 1)) (1 : K)) = 0 := by
    rw [vecMulVec_mul_vecMulVec, single_dotProduct, one_mul, hl, zero_smul]
    ext i j
    simp [vecMulVec_apply]
  rw [add_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hsq, sub_zero, sub_add_cancel]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If $l_0 = 0$, then $I + l e_0^T$ is unit lower triangular. -/
private theorem isUnitLowerTriangular_one_add {m : ℕ} {l : Fin (m + 1) → K} (hl : l 0 = 0) :
    (1 + vecMulVec l (Pi.single (0 : Fin (m + 1)) (1 : K))).IsUnitLowerTriangular := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
    have hj : j ≠ 0 := fun h => by rw [h] at hij'; exact absurd hij' (Fin.not_lt_zero _)
    simp [vecMulVec_apply, hj, hij'.ne]
  · by_cases hi : i = 0
    · subst hi
      simp [vecMulVec_apply, hl]
    · simp [vecMulVec_apply, hi]

/-- Every symmetric matrix over a linearly ordered field has an Aasen factorization
$P A P^T = L T L^T$ with $|\ell_{ij}| \le 1$ and a permutation that fixes the first index. This
stronger form of `Matrix.exists_perm_isAasen` is the induction hypothesis of its proof. -/
private theorem exists_perm_isAasen_aux :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K}, A.IsSymm →
      ∃ (σ : Equiv.Perm (Fin n)) (L T : Matrix (Fin n) (Fin n) K),
        IsAasen (A.submatrix σ σ) L T ∧ (∀ i j, |L i j| ≤ 1) ∧
          ∀ h : 0 < n, σ ⟨0, h⟩ = ⟨0, h⟩
  | 0, A, hA => ⟨1, 1, A, ⟨isUnitLowerTriangular_one, fun _ h => absurd h (lt_irrefl 0), hA,
      fun i => i.elim0, Subsingleton.elim _ _⟩, fun i => i.elim0, fun h => absurd h (lt_irrefl 0)⟩
  | 1, A, hA => by
    refine ⟨1, 1, A, ⟨isUnitLowerTriangular_one, fun i h hi => absurd (Subsingleton.elim _ _) hi,
      hA, isTridiagonal_iff_fin.2 fun i j hij => ?_, by simp⟩, fun i j => ?_, fun _ => rfl⟩
    · omega
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  | m + 2, A, hA => by
    -- the first row and column, and the trailing block
    set c : Fin (m + 1) → K := fun i => A i.succ 0 with hc
    set B : Matrix (Fin (m + 1)) (Fin (m + 1)) K := fun i j => A i.succ j.succ with hBd
    obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ (fun i => |c i|)
      Finset.univ_nonempty
    set π : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 q with hπ
    set c₀ := c q with hc₀
    set l : Fin (m + 1) → K := fun i => if i = 0 then 0 else c (π i) / c₀ with hl
    have hl0 : l 0 = 0 := by simp [hl]
    have hlabs : ∀ i, |l i| ≤ 1 := fun i => by
      simp only [hl]
      split_ifs
      · simp
      · rw [abs_div]
        rcases eq_or_ne c₀ 0 with h0 | h0
        · simp [h0]
        · rw [div_le_one (abs_pos.2 h0)]
          exact hq _ (Finset.mem_univ _)
    set M := 1 - vecMulVec l (Pi.single (0 : Fin (m + 1)) (1 : K)) with hM
    set A' := M * B.submatrix π π * Mᵀ with hA'
    have hBs : B.IsSymm := IsSymm.ext fun i j => hA.apply _ _
    have hA's : A'.IsSymm := by
      rw [IsSymm, hA', transpose_mul, transpose_mul, transpose_transpose, transpose_submatrix,
        hBs.eq, Matrix.mul_assoc]
    obtain ⟨σ', L', T', h', hL', hσ'0⟩ := exists_perm_isAasen_aux hA's
    have hσ0 : σ' 0 = 0 := hσ'0 (Nat.succ_pos m)
    set l' : Fin (m + 1) → K := fun i => l (σ' i) with hl'
    have hl'0 : l' 0 = 0 := by simp [hl', hσ0, hl0]
    set Minv := 1 + vecMulVec l' (Pi.single (0 : Fin (m + 1)) (1 : K)) with hMinv
    set N := Minv * L' with hN
    set ρ : Equiv.Perm (Fin (m + 1)) := π * σ' with hρ
    -- the Gauss transform commutes with `σ'`
    have hMσ : M.submatrix σ' σ' = 1 - vecMulVec l' (Pi.single (0 : Fin (m + 1)) (1 : K)) := by
      ext i j
      have hj : σ' j = 0 ↔ j = 0 := σ'.injective.eq_iff' hσ0
      simp [hM, hl', vecMulVec_apply, Pi.single_apply, Matrix.one_apply, σ'.injective.eq_iff, hj]
    have hkey : N * T' * Nᵀ = B.submatrix ρ ρ := by
      have h1 : A'.submatrix σ' σ' =
          (1 - vecMulVec l' (Pi.single (0 : Fin (m + 1)) (1 : K))) * B.submatrix ρ ρ *
          (1 - vecMulVec l' (Pi.single (0 : Fin (m + 1)) (1 : K)))ᵀ := by
        rw [hA', ← hMσ, ← submatrix_mul_equiv _ _ _ σ' _, ← submatrix_mul_equiv _ _ _ σ' _,
          transpose_submatrix, submatrix_submatrix]
        rfl
      have h2 := one_add_mul_one_sub hl'0
      calc N * T' * Nᵀ = Minv * (L' * T' * L'ᵀ) * Minvᵀ := by
            rw [hN, transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = (Minv * (1 - vecMulVec l' (Pi.single (0 : Fin (m + 1)) (1 : K)))) * B.submatrix ρ ρ *
            (Minv * (1 - vecMulVec l' (Pi.single (0 : Fin (m + 1)) (1 : K))))ᵀ := by
            rw [h'.mul_eq, h1, transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = B.submatrix ρ ρ := by rw [h2, transpose_one, Matrix.one_mul, Matrix.mul_one]
    -- the first column of `L'` and the entries of `N`
    have hL'col : ∀ k, L' k 0 = if k = 0 then 1 else 0 := fun k => by
      split_ifs with hk
      · rw [hk]
        exact h'.isUnitLowerTriangular.diag_eq_one 0
      · exact h'.col_zero k (Nat.succ_pos m) hk
    have hMinv : ∀ i k, Minv i k = (if i = k then 1 else 0) + if k = 0 then l' i else 0 := by
      intro i k
      simp [hMinv, vecMulVec_apply, Pi.single_apply, Matrix.one_apply]
    have hN0 : ∀ i, N i 0 = if i = 0 then 1 else l' i := fun i => by
      rw [hN, Matrix.mul_apply, Finset.sum_eq_single 0
        (fun k _ hk => by rw [hL'col, ite_eq_right hk, mul_zero]) (by simp), hL'col,
        ite_eq_left rfl, mul_one, hMinv]
      by_cases hi : i = 0
      · simp [hi, hl'0]
      · simp [hi]
    have hNj : ∀ i j, j ≠ 0 → N i j = L' i j := fun i j hj => by
      have hL'0 : L' 0 j = 0 := h'.isUnitLowerTriangular.isLowerTriangular
        (OrderDual.toDual_lt_toDual.2 (Fin.pos_iff_ne_zero.2 hj))
      rw [hN, Matrix.mul_apply]
      simp only [hMinv, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_eq', hL'0, mul_zero, add_zero]
    have hcρ : ∀ i, c (ρ i) = c₀ * N i 0 := fun i => by
      rw [hN0]
      by_cases hi : i = 0
      · simp [hi, hρ, hσ0, hπ, hc₀]
      · have hσi : σ' i ≠ 0 := fun h => hi (by rw [← hσ0] at h; exact σ'.injective h)
        simp only [hi, ite_false, hl', hl, hσi]
        rcases eq_or_ne c₀ 0 with h0 | h0
        · have := hq (π (σ' i)) (Finset.mem_univ _)
          rw [h0, abs_zero, abs_nonpos_iff] at this
          rw [h0, zero_mul]
          exact this
        · rw [mul_div_left_comm, div_self h0, mul_one]
          rfl
    -- the factors
    set σ : Equiv.Perm (Fin (m + 2)) := Equiv.Perm.decomposeFin.symm (0, ρ) with hσd
    have hσ0' : σ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero _ _
    have hσs : ∀ x, σ x.succ = (ρ x).succ := fun x => by
      rw [hσd, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    set L : Matrix (Fin (m + 2)) (Fin (m + 2)) K := of fun i j =>
      Fin.cases (motive := fun _ => K) (Fin.cases (motive := fun _ => K) 1 (fun _ => 0) j)
        (fun i' => Fin.cases (motive := fun _ => K) 0 (fun j' => N i' j') j) i with hLd
    set T : Matrix (Fin (m + 2)) (Fin (m + 2)) K := of fun i j =>
      Fin.cases (motive := fun _ => K)
        (Fin.cases (motive := fun _ => K) (A 0 0) (fun j' => if j' = 0 then c₀ else 0) j)
        (fun i' => Fin.cases (motive := fun _ => K) (if i' = 0 then c₀ else 0)
          (fun j' => T' i' j') j) i with hTd
    have hNu : N.IsUnitLowerTriangular :=
      (isUnitLowerTriangular_one_add hl'0).mul h'.isUnitLowerTriangular
    refine ⟨σ, L, T, ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i h hi => ?_, ?_, ?_, ?_⟩,
      fun i j => ?_, fun _ => hσ0'⟩
    · -- `L` is lower triangular
      have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij' (lt_irrefl _)
        | succ j' => simp [hLd]
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij' (not_lt.2 (Fin.zero_le _))
        | succ j' =>
          simp only [hLd, of_apply, Fin.cases_succ]
          exact hNu.isLowerTriangular (OrderDual.toDual_lt_toDual.2 (Fin.succ_lt_succ_iff.1 hij'))
    · induction i using Fin.cases with
      | zero => simp [hLd]
      | succ i' => simp [hLd, hNu.diag_eq_one]
    · -- the first column of `L` is `e₁`
      have e0 : (⟨0, h⟩ : Fin (m + 2)) = 0 := rfl
      rw [e0] at hi ⊢
      induction i using Fin.cases with
      | zero => exact absurd rfl hi
      | succ i' => simp [hLd]
    · -- `T` is symmetric
      refine IsSymm.ext fun i j => ?_
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j' => simp [hTd]
      | succ i' =>
        induction j using Fin.cases with
        | zero => simp [hTd]
        | succ j' => simp [hTd, h'.isSymm.apply]
    · -- `T` is tridiagonal
      refine isTridiagonal_iff_fin.2 fun i j hij => ?_
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          have hj' : j' ≠ 0 := fun h => by subst h; simp at hij
          simp [hTd, hj']
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          have hi' : i' ≠ 0 := fun h => by subst h; simp at hij
          simp [hTd, hi']
        | succ j' =>
          simp only [hTd, of_apply, Fin.cases_succ]
          exact isTridiagonal_iff_fin.1 h'.isTridiagonal _ _ (by simpa using hij)
    · -- the product
      ext i j
      rw [submatrix_apply]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          rw [hσ0']
          simp [Matrix.mul_apply, Fin.sum_univ_succ, hLd, hTd, Function.swap]
        | succ j' =>
          rw [hσ0', hσs, hA.apply (ρ j').succ 0]
          change _ = c (ρ j')
          rw [hcρ]
          simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, hLd, hTd, of_apply,
            Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ite_true,
            ite_false, zero_mul, mul_zero, one_mul, Finset.sum_const_zero, add_zero,
            zero_add]
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          rw [hσ0', hσs]
          change _ = c (ρ i')
          rw [hcρ]
          simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, hLd, hTd, of_apply,
            Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ite_true,
            ite_false, zero_mul, mul_zero, mul_one, Finset.sum_const_zero, add_zero,
            zero_add]
          ring
        | succ j' =>
          rw [hσs, hσs]
          change _ = B (ρ i') (ρ j')
          rw [show B (ρ i') (ρ j') = (N * T' * Nᵀ) i' j' from
            (congrFun (congrFun hkey i') j').symm]
          simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, hLd, hTd, of_apply,
            Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ite_true,
            ite_false, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
            zero_add]
    · -- the bound on the multipliers
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp [hLd]
        | succ j' => simp [hLd]
      | succ i' =>
        induction j using Fin.cases with
        | zero => simp [hLd]
        | succ j' =>
          simp only [hLd, of_apply, Fin.cases_succ]
          by_cases hj' : j' = 0
          · rw [hj', hN0]
            split_ifs
            · simp
            · exact hlabs _
          · rw [hNj _ _ hj']
            exact hL' i' j'

/-- **Existence of the Aasen factorization with the pivoting bound.** Let $A$ be a symmetric matrix
of order $n$ over a linearly ordered field. Then there is a permutation matrix $P$ with
$$P A P^T = L T L^T, \qquad |\ell_{ij}| \le 1 \text{ for all } i, j,$$
where $L$ is unit lower triangular with first column $e_1$ and $T$ is symmetric tridiagonal, as
in `Matrix.IsAasen`. This is the factorization (4.4.1) of [golub2013matrix].

The proof is the Parlett–Reid process of [golub2013matrix] §4.4.1. A permutation that fixes the
first index moves the largest entry of the first column below the diagonal up to the
subdiagonal. A Gauss transform $I - \ell e_2^T$ with $|\ell_i| \le 1$ then annihilates the rest
of the column, and the trailing block is factored recursively. -/
theorem exists_perm_isAasen {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) :
    ∃ (σ : Equiv.Perm (Fin n)) (L T : Matrix (Fin n) (Fin n) K),
      IsAasen (A.submatrix σ σ) L T ∧ ∀ i j, |L i j| ≤ 1 := by
  obtain ⟨σ, L, T, h, hL, -⟩ := exists_perm_isAasen_aux hA
  exact ⟨σ, L, T, h, hL⟩

end Aasen

end Matrix
