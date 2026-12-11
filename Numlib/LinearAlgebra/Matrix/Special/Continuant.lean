/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.LU

/-!
# Determinants of tridiagonal matrices

Let $R$ be a commutative ring and let $a, b, c : \mathbb{N} \to R$. Write $T_n(a, b, c)$ for the
tridiagonal matrix `Matrix.tridiagonalOfNat a b c n` of order $n$, with $a_i$ at $(i, i)$, $b_i$ at
$(i, i - 1)$ and $c_i$ at $(i, i + 1)$, indexed from $0$. Its determinant, the **continuant**
$D_n = \det T_n(a, b, c)$, satisfies the three-term recurrence
$$D_0 = 1, \qquad D_1 = a_0, \qquad D_{N+2} = a_{N+1} D_{N+1} - b_{N+1} c_N D_N,$$
obtained by expanding the determinant along the last row. Expanding along the first row gives the
same recurrence for the trailing principal minors: with $a'_i = a_{i+1}$ and $a''_i = a_{i+2}$,
and likewise for $b$ and $c$,
$$\det T_{N+2}(a, b, c) = a_0 \det T_{N+1}(a', b', c') - c_0 b_1 \det T_N(a'', b'', c'').$$
The trailing principal submatrices of a tridiagonal matrix are the tridiagonal matrices of the
shifted sequences. See [golub2013matrix], §4.3.6 and §8.4.1.

## Main results

* `Matrix.tridiagonalOfNat_submatrix_castSucc`: the leading principal submatrix of order $N$ of
  $T_{N+1}(a, b, c)$ is $T_N(a, b, c)$.
* `Matrix.tridiagonalOfNat_submatrix_natAdd`: the trailing principal submatrix of order $n$ of
  $T_{m+n}(a, b, c)$ is $T_n$ of the sequences shifted by $m$.
* `Matrix.det_tridiagonalOfNat_add_two`: the continuant recurrence, by expansion along the last
  row.
* `Matrix.det_tridiagonalOfNat_add_two_shift`: the recurrence of the trailing minors, by expansion
  along the first row.

## Implementation notes

* The symmetric tridiagonal matrix `Matrix.symTridiag ρ γ` is `tridiagonalOfNat ρ γ (γ ∘ succ)`
  by definition, so its determinants are covered by the statements here.
-/

namespace Matrix

variable {R : Type*}

section Submatrix

variable [Zero R] (a b c : ℕ → R)

/-- The leading principal submatrix of order $N$ of the tridiagonal matrix $T_{N+1}(a, b, c)$ is
$T_N(a, b, c)$:
$$T_{N+1}(a, b, c)[0..N-1, 0..N-1] = T_N(a, b, c).$$

Here $T_n(a, b, c)$ is `Matrix.tridiagonalOfNat a b c n`, and the leading submatrix is
`Matrix.submatrix` along `Fin.castSucc`. -/
theorem tridiagonalOfNat_submatrix_castSucc (N : ℕ) :
    (tridiagonalOfNat a b c (N + 1)).submatrix Fin.castSucc Fin.castSucc =
      tridiagonalOfNat a b c N := by
  ext i j
  simp [tridiagonalOfNat]

/-- The trailing principal submatrix of order $n$ of the tridiagonal matrix $T_{m+n}(a, b, c)$ is
the tridiagonal matrix of the sequences shifted by $m$:
$$T_{m+n}(a, b, c)[m..m+n-1, m..m+n-1] = T_n(a_{\cdot + m}, b_{\cdot + m}, c_{\cdot + m}).$$

Here $T_n(a, b, c)$ is `Matrix.tridiagonalOfNat a b c n`, and the trailing submatrix is
`Matrix.submatrix` along `Fin.natAdd m`. -/
theorem tridiagonalOfNat_submatrix_natAdd (m n : ℕ) :
    (tridiagonalOfNat a b c (m + n)).submatrix (Fin.natAdd m) (Fin.natAdd m) =
      tridiagonalOfNat (fun i => a (i + m)) (fun i => b (i + m)) (fun i => c (i + m)) n := by
  ext i j
  simp only [tridiagonalOfNat, submatrix_apply, of_apply, Fin.val_natAdd]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- The trailing principal submatrix of order $N$ of $T_{N+1}(a, b, c)$, along `Fin.succ`, is
$T_N(a_{\cdot + 1}, b_{\cdot + 1}, c_{\cdot + 1})$. -/
theorem tridiagonalOfNat_submatrix_succ (N : ℕ) :
    (tridiagonalOfNat a b c (N + 1)).submatrix Fin.succ Fin.succ =
      tridiagonalOfNat (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i => c (i + 1)) N := by
  ext i j
  simp only [tridiagonalOfNat, submatrix_apply, of_apply, Fin.val_succ]
  split_ifs <;> first | omega | rfl

end Submatrix

section Det

variable [CommRing R] (a b c : ℕ → R)

/-- The tridiagonal matrix of order $0$ has determinant $1$. -/
@[simp]
theorem det_tridiagonalOfNat_zero : (tridiagonalOfNat a b c 0).det = 1 :=
  det_isEmpty

/-- The tridiagonal matrix of order $1$ has determinant $a_0$. -/
@[simp]
theorem det_tridiagonalOfNat_one : (tridiagonalOfNat a b c 1).det = a 0 := by
  simp [tridiagonalOfNat]

omit [CommRing R] in
private theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  simp only [Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def]

omit [CommRing R] in
private theorem tridiagonalOfNat_apply [Zero R] {n : ℕ} (i j : Fin n) :
    tridiagonalOfNat a b c n i j =
      if (i : ℕ) = j then a i else if (j : ℕ) + 1 = i then b i else if (i : ℕ) + 1 = j then c i
      else 0 :=
  rfl

/-- The **continuant recurrence**, by expansion along the last row. Let $R$ be a commutative ring
and $a, b, c : \mathbb{N} \to R$, and write $T_n$ for the tridiagonal matrix
`Matrix.tridiagonalOfNat a b c n`. For every $N$,
$$\det T_{N+2} = a_{N+1} \det T_{N+1} - b_{N+1} c_N \det T_N.$$

With $\det T_0 = 1$ and $\det T_1 = a_0$ (`Matrix.det_tridiagonalOfNat_zero`,
`Matrix.det_tridiagonalOfNat_one`) this determines every $\det T_n$. -/
theorem det_tridiagonalOfNat_add_two (N : ℕ) :
    (tridiagonalOfNat a b c (N + 2)).det =
      a (N + 1) * (tridiagonalOfNat a b c (N + 1)).det -
        b (N + 1) * c N * (tridiagonalOfNat a b c N).det := by
  set T := tridiagonalOfNat a b c (N + 2)
  -- the submatrix that deletes the last row and the column `N`
  set B := T.submatrix Fin.castSucc (Fin.castSucc (Fin.last N)).succAbove with hBdef
  have hB : B.det = c N * (tridiagonalOfNat a b c N).det := by
    rw [det_succ_column B (Fin.last N), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
    · have h : B.submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
          tridiagonalOfNat a b c N := by
        ext i j
        simp only [B, T, submatrix_apply, Fin.succAbove_last, tridiagonalOfNat_apply,
          val_succAbove, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> first | omega | rfl
      have hc : B (Fin.last N) (Fin.last N) = c N := by
        simp only [B, T, submatrix_apply, tridiagonalOfNat_apply, val_succAbove,
          Fin.val_castSucc, Fin.val_last]
        split_ifs <;> first | omega | rfl
      rw [h, hc, ← two_mul, pow_mul]
      simp
    · intro i _
      simp only [B, T, submatrix_apply, tridiagonalOfNat_apply, val_succAbove,
        Fin.val_castSucc, Fin.val_last]
      split_ifs <;> first | omega | simp
  rw [det_succ_row T (Fin.last (N + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero, zero_add, Fin.succAbove_last, tridiagonalOfNat_submatrix_castSucc, ← hBdef,
    hB]
  · have hb : T (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)) = b (N + 1) := by
      simp only [T, tridiagonalOfNat_apply, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> first | omega | rfl
    have ha : T (Fin.last (N + 1)) (Fin.last (N + 1)) = a (N + 1) := by
      simp [T, tridiagonalOfNat_apply]
    have h1 : (-1 : R) ^ ((Fin.last (N + 1) : ℕ) + (Fin.castSucc (Fin.last N) : ℕ)) = -1 := by
      simp [show N + 1 + N = 2 * N + 1 by ring, pow_succ, pow_mul]
    have h2 : (-1 : R) ^ ((Fin.last (N + 1) : ℕ) + (Fin.last (N + 1) : ℕ)) = 1 := by
      simp [← two_mul, pow_mul]
    rw [hb, ha, h1, h2]
    ring
  · intro j _
    simp only [T, tridiagonalOfNat_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> first | omega | simp

/-- The **continuant recurrence along the first row**. Let $R$ be a commutative ring and
$a, b, c : \mathbb{N} \to R$, and write $T_n(a, b, c)$ for the tridiagonal matrix
`Matrix.tridiagonalOfNat a b c n`. For every $N$,
$$\det T_{N+2}(a, b, c) = a_0 \det T_{N+1}(a', b', c') - c_0 b_1 \det T_N(a'', b'', c''),$$
where $a'_i = a_{i+1}$ and $a''_i = a_{i+2}$, and likewise for $b$ and $c$.

The matrices $T_{N+1}(a', b', c')$ and $T_N(a'', b'', c'')$ are the trailing principal submatrices
of $T_{N+2}(a, b, c)$ (`Matrix.tridiagonalOfNat_submatrix_natAdd`), so this is the recurrence of the
trailing minors, (3.6) of [liu2022minres]. -/
theorem det_tridiagonalOfNat_add_two_shift (N : ℕ) :
    (tridiagonalOfNat a b c (N + 2)).det =
      a 0 * (tridiagonalOfNat (fun i => a (i + 1)) (fun i => b (i + 1))
          (fun i => c (i + 1)) (N + 1)).det -
        c 0 * b 1 * (tridiagonalOfNat (fun i => a (i + 2)) (fun i => b (i + 2))
          (fun i => c (i + 2)) N).det := by
  set T := tridiagonalOfNat a b c (N + 2)
  -- the submatrix that deletes the first row and the column `1`
  set B := T.submatrix Fin.succ (Fin.succ (0 : Fin (N + 1))).succAbove with hBdef
  have hB : B.det = b 1 * (tridiagonalOfNat (fun i => a (i + 2)) (fun i => b (i + 2))
      (fun i => c (i + 2)) N).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · have h : B.submatrix (0 : Fin (N + 1)).succAbove Fin.succ =
          tridiagonalOfNat (fun i => a (i + 2)) (fun i => b (i + 2)) (fun i => c (i + 2)) N := by
        have hcol : (Fin.succ (0 : Fin (N + 1))).succAbove ∘ Fin.succ = Fin.succ ∘ Fin.succ := by
          ext j
          simp
        rw [hBdef, submatrix_submatrix, Fin.succAbove_zero, hcol, ← submatrix_submatrix,
          tridiagonalOfNat_submatrix_succ, tridiagonalOfNat_submatrix_succ]
      have hb : B 0 0 = b 1 := by
        simp only [B, T, submatrix_apply, tridiagonalOfNat_apply, val_succAbove, Fin.val_succ,
          Fin.val_zero]
        split_ifs <;> first | omega | rfl
      rw [h, hb]
      simp
    · intro i _
      simp only [B, T, submatrix_apply, tridiagonalOfNat_apply, val_succAbove, Fin.val_succ,
        Fin.val_zero]
      split_ifs <;> first | omega | simp
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero,
    Fin.succAbove_zero, tridiagonalOfNat_submatrix_succ, ← hBdef, hB]
  · have hc : T 0 (Fin.succ 0) = c 0 := by
      simp only [T, tridiagonalOfNat_apply, Fin.val_succ, Fin.val_zero]
      split_ifs <;> first | omega | rfl | simp_all
    have ha : T 0 0 = a 0 := by
      simp [T, tridiagonalOfNat_apply]
    rw [hc, ha]
    simp
    ring
  · intro j _
    simp only [T, tridiagonalOfNat_apply, Fin.val_succ, Fin.val_zero]
    split_ifs <;> first | omega | contradiction | simp

end Det

end Matrix
