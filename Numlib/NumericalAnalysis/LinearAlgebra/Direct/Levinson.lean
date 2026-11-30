/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.LinearAlgebra.Matrix.Special.Toeplitz

/-!
# The Levinson–Durbin–Trench theory of Toeplitz systems

This module formalizes the theory of symmetric positive definite Toeplitz systems in
[golub2013matrix], §4.7, after Levinson (1947), Durbin (1960), Trench (1964) and Cybenko (1980). Let
$K$ be a field and let $r_0 = 1, r_1, r_2, \dots \in K$. The symmetric Toeplitz matrix of order $k$
is $T_k = (r_{|i-j|})_{0 \le i, j < k}$. The Yule–Walker system $T_k y = -(r_1, \dots, r_k)^T$ is
solved order by order by **Durbin's recurrence** (4.7.1): from the solution $y^{(k)}$ of order $k$,
put
$$\beta_k = 1 + r^T y^{(k)}, \qquad \alpha_k = -\frac{r_{k+1} + r^T \mathcal{E}_k y^{(k)}}{\beta_k},
  \qquad y^{(k+1)} = \begin{bmatrix} y^{(k)} + \alpha_k \mathcal{E}_k y^{(k)} \\ \alpha_k
  \end{bmatrix},$$
where $r = (r_1, \dots, r_k)^T$ and $\mathcal{E}_k$ is the exchange matrix that reverses the order
of the entries.

The module proves that the recurrence solves the Yule–Walker systems, that
$\beta_{k+1} = (1 - \alpha_k^2) \beta_k$ and $\det T_{k+1} = \beta_k \det T_k$, and that $T_n$ is
positive definite if and only if every $\beta_k$ is positive, in which case $|\alpha_k| < 1$. With
the unit upper triangular matrix $U$ of the reversed solutions,
$U^T T_n U = \operatorname{diag}(\beta)$ and $T_n^{-1} = U \operatorname{diag}(\beta)^{-1} U^T$. It
also proves Levinson's recurrence for a general right-hand side, Trench's description of $T_n^{-1}$,
the sums of the solutions (4.7.7), and the lower and upper bounds (4.7.6) on $\|T_n^{-1}\|_1$. The
upper bound is Cybenko's, which the book quotes without proof; its proof goes through the Szegő
recursion $p_{k+1}^* = z p_k^* + \alpha_k p_k$ of the columns of $U$.

## Main definitions

* `Durbin.sol`, `Durbin.beta`, `Durbin.alpha`: Durbin's recurrence and its numbers $\beta_k$ and
  $\alpha_k$.
* `Durbin.revSol`, `Durbin.unitUpper`: the reversed solutions $(\mathcal{E}_k y^{(k)}, 1)$ and the
  unit upper triangular matrix $U$ whose columns they are.
* `Durbin.fwdSol`: the coefficients of the Szegő polynomial $p_k$.
* `Levinson.sol`, `Levinson.mu`: Levinson's recurrence (4.7.2)–(4.7.3) for a general right-hand
  side.
* `Trench.gamma`, `Trench.lastCol`: the last column $(v, \gamma)$ of $T_{m+1}^{-1}$.

## Main results

* `Durbin.symmToeplitz_mulVec_sol`: Durbin's recurrence solves the Yule–Walker systems.
* `Durbin.beta_succ`, `Durbin.det_symmToeplitz_succ`: $\beta_{k+1} = (1 - \alpha_k^2) \beta_k$ and
  $\det T_{k+1} = \beta_k \det T_k$.
* `Durbin.beta_pos`, `Durbin.abs_alpha_lt_one`, `Durbin.posDef_symmToeplitz_iff`: for a positive
  definite $T_n$ the $\beta_k$ are positive and $|\alpha_k| < 1$; conversely $T_n$ is positive
  definite when every $\beta_k$ is positive.
* `Durbin.transpose_mul_mul_eq_diagonal`, `Durbin.inv_symmToeplitz_eq_mul`:
  $U^T T U = \operatorname{diag}(\beta)$ and $T^{-1} = U \operatorname{diag}(\beta)^{-1} U^T$.
* `Durbin.sum_sol_add_one`, `Durbin.sum_abs_sol_eq`: the sums of the solutions, (4.7.7).
* `Durbin.revSol_succ`: the Szegő recursion $p_{k+1}^* = z p_k^* + \alpha_k p_k$.
* `Durbin.sum_abs_revSol_le`: the bound on the row sums of $U$.
* `Durbin.max_inv_prod_le_lpOpNorm_one_inv`, `Durbin.lpOpNorm_one_inv_le`: the lower and upper
  bounds (4.7.6) on $\|T_n^{-1}\|_1$.
* `Levinson.symmToeplitz_mulVec_sol`: Levinson's recurrence solves $T_k x = b$.
* `Levinson.bordered_solve_toeplitz`: the bordering of an unsymmetric Toeplitz matrix, §4.7.8.
* `Trench.inv_symmToeplitz_last`, `Trench.inv_symmToeplitz_eq`,
  `Trench.inv_symmToeplitz_apply_succ`: Trench's description of $T_n^{-1}$, (4.7.4)–(4.7.5).

## Proof outline

All the recurrences rest on one computation, the bordering step of a Toeplitz matrix
(`Levinson.toeplitz_bordered_sum`): if $T_k^T y = -r$, then
$$T_{k+1} \begin{bmatrix} x + \mu \mathcal{E} y \\ \mu \end{bmatrix} = \begin{bmatrix} T_k x \\ p^T
  \mathcal{E} x + \mu (1 + p^T y) \end{bmatrix}.$$
It uses the persymmetry $T_k \mathcal{E} = \mathcal{E} T_k^T$ and no invertibility. The symmetric
case (`Levinson.bordered_sum`) and the transposed case are instances.

## Notation

* $T_k$: `Matrix.symmToeplitz k r`, with the entries $r_{|i-j|}$, and in the unsymmetric case
  `Matrix.toeplitz ρ`, with the entries $\rho_{j-i}$.
* $\mathcal{E}_k$: the exchange matrix `Matrix.exchange k`, with $(\mathcal{E}_k y)_i = y_{k-1-i}$.
* $(v, c)$: the vector $v$ with the entry $c$ appended, `Fin.snoc v c`.

## Implementation notes

* The growing solution vectors are functions on $\mathbb{N}$ that vanish from index $k$ on:
  `Durbin.sol r k` is $y^{(k)}$. Everything is indexed from $0$, so the book's
  $y^{(k)} = (y_1, \dots, y_k)$ is `(Durbin.sol r k 0, …, Durbin.sol r k (k - 1))`. The statements
  read the solutions on `Fin k` through `fun i : Fin k => Durbin.sol r k i`; the proofs work with
  the sums over $\mathbb{N}$ of `Matrix.symmToeplitz_mulVec_apply`.
* The recurrence starts at $k = 0$ with the empty solution, so that the $\beta_k$ and $\alpha_k$ of
  the book's (4.7.1) are `Durbin.beta r k` and `Durbin.alpha r k`, with $\beta_0 = 1$ and
  $\alpha_0 = -r_1$. Cybenko's reflection coefficients $\alpha_j = y^{(j)}_j$ of (4.7.6)–(4.7.7) are
  `Durbin.alpha r (j - 1)`.
* Each recurrence computes its new number by one formula evaluated at the current vector
  (`Durbin.betaOf`, `Durbin.alphaOf`, `Levinson.muOf`). The numbers `Durbin.beta`, `Durbin.alpha`
  and `Levinson.mu` are these formulas at the solutions.
* The book's lower bounds in (4.7.6) carry a factor $1 / (n - 1)$; the statement here omits it,
  which makes it stronger.
* The file is in the order of the dependencies: the bordering step, Durbin's recurrence over a field
  (with $U^T T U = \operatorname{diag}(\beta)$ and the Szegő recursion), Levinson's recurrence,
  Trench's inverse, the sums of the solutions over an ordered field, and the positive definite real
  case with the bounds of (4.7.6).
* The secular function of [golub2013matrix], §4.7.7, is `Matrix.borderedSecularFunction` of
  `Numlib.NumericalAnalysis.LinearAlgebra.Eigen.DivideConquer`.
-/

open Matrix Finset

section Sums

variable {K : Type*} [CommRing K] {k : ℕ}

/-- Reversing the order of summation: $\sum_{j < k} f_j \, g_{k-1-j} = \sum_{j < k} f_{k-1-j} \,
g_j$. -/
private theorem sum_range_mul_reflect (f g : ℕ → K) :
    ∑ j ∈ range k, f j * g (k - 1 - j) = ∑ j ∈ range k, f (k - 1 - j) * g j := by
  rw [← sum_range_reflect (fun j => f (k - 1 - j) * g j) k]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show k - 1 - (k - 1 - j) = j by omega]

/-- The extension by zero of a vector on $\{0, \dots, k - 1\}$ to a function on $\mathbb{N}$. -/
private def ofFin (y : Fin k → K) (j : ℕ) : K := if h : j < k then y ⟨j, h⟩ else 0

private theorem ofFin_coe (y : Fin k → K) : (fun j : Fin k => ofFin y j) = y := by
  funext j
  simp [ofFin]

private theorem sum_fin_eq_sum_ofFin (f : ℕ → K) (y : Fin k → K) :
    ∑ i : Fin k, f i * y i = ∑ i ∈ range k, f i * ofFin y i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f i * ofFin y i) k]
  simp [ofFin]

end Sums

/-! ### The bordering step -/

namespace Levinson

variable {K : Type*} [Field K] {k : ℕ}

/-- **The bordering step of a Toeplitz matrix** ([golub2013matrix], §4.7.3 and §4.7.8), for vectors
indexed by $\mathbb{N}$. Let $\rho : \mathbb{Z} \to K$ with $\rho_0 = 1$, and let
$T_k = (\rho_{j-i})_{0 \le i, j < k}$. Let $x, y, b : \mathbb{N} \to K$ satisfy
$$\sum_{j < k} \rho_{l-j} y_j = -\rho_{l+1} \quad (l < k), \qquad \sum_{j < k} \rho_{j-i} x_j =
  b_i \quad (i < k),$$
that is, $T_k^T y = -(\rho_1, \dots, \rho_k)^T$ and $T_k x = (b_0, \dots, b_{k-1})^T$. Let
$\mu \in K$ satisfy
$$\mu \Bigl(1 + \sum_{j < k} \rho_{-(j+1)} y_j\Bigr) = b_k - \sum_{j < k} \rho_{j-k} x_j.$$
Then the vector $z$ with $z_j = x_j + \mu y_{k-1-j}$ for $j < k$ and $z_k = \mu$ satisfies
$T_{k+1} z = (b_0, \dots, b_k)^T$.

With $p_j = \rho_{-(j+1)}$, the condition on $\mu$ is
$\mu (1 + p^T y) = b_k - p^T \mathcal{E} x$, and $z = (x + \mu \mathcal{E} y, \mu)$. The
persymmetry of $T_k$ replaces any invertibility. -/
theorem toeplitz_bordered_sum {ρ : ℤ → K} (hρ : ρ 0 = 1) {y x b : ℕ → K}
    (hy : ∀ l < k, ∑ j ∈ range k, ρ ((l : ℤ) - j) * y j = -ρ (l + 1))
    (hx : ∀ i < k, ∑ j ∈ range k, ρ ((j : ℤ) - i) * x j = b i) (μ : K)
    (hμ : μ * (1 + ∑ j ∈ range k, ρ (-((j : ℤ) + 1)) * y j) =
      b k - ∑ j ∈ range k, ρ ((j : ℤ) - k) * x j) :
    ∀ i < k + 1, ∑ j ∈ range (k + 1), ρ ((j : ℤ) - i) *
      (if j < k then x j + μ * y (k - 1 - j) else if j = k then μ else 0) = b i := by
  intro i hi
  rw [sum_range_succ, ite_eq_right (lt_irrefl k), ite_eq_left rfl]
  have hsplit : ∑ j ∈ range k, ρ ((j : ℤ) - i) *
      (if j < k then x j + μ * y (k - 1 - j) else if j = k then μ else 0) =
      ∑ j ∈ range k, ρ ((j : ℤ) - i) * x j +
        μ * ∑ j ∈ range k, ρ (((k - 1 - j : ℕ) : ℤ) - i) * y j := by
    rw [← sum_range_mul_reflect (fun j => ρ ((j : ℤ) - i)) y, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_range.mp hj)]
    ring
  rw [hsplit]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · -- a row of the leading block: `T_k ℰ y = ℰ T_kᵀ y = −ℰ r`
    have hrefl : ∑ j ∈ range k, ρ (((k - 1 - j : ℕ) : ℤ) - i) * y j = -ρ ((k : ℤ) - i) := by
      rw [show (k : ℤ) - i = ((k - 1 - i : ℕ) : ℤ) + 1 by omega, ← hy (k - 1 - i) (by omega)]
      refine sum_congr rfl fun j hj => ?_
      rw [show ((k - 1 - j : ℕ) : ℤ) - i = ((k - 1 - i : ℕ) : ℤ) - j by
        have := mem_range.mp hj; omega]
    rw [hrefl, hx i hi]
    ring
  · -- the last row
    have h2 : ∑ j ∈ range i, ρ (((i - 1 - j : ℕ) : ℤ) - i) * y j =
        ∑ j ∈ range i, ρ (-((j : ℤ) + 1)) * y j :=
      sum_congr rfl fun j hj => by
        rw [show ((i - 1 - j : ℕ) : ℤ) - i = -((j : ℤ) + 1) by have := mem_range.mp hj; omega]
    rw [h2, sub_self, hρ]
    linear_combination hμ

/-- **The symmetric bordering step** ([golub2013matrix], §4.7.3), for vectors indexed by
$\mathbb{N}$. Let $r : \mathbb{N} \to K$ with $r_0 = 1$, and let
$T_k = (r_{|i-j|})_{0 \le i, j < k}$. Let $x, y, b : \mathbb{N} \to K$ satisfy
$T_k y = -(r_1, \dots, r_k)^T$ and $T_k x = (b_0, \dots, b_{k-1})^T$, and let $\mu \in K$
satisfy
$$\mu \beta = b_k - \sum_{j < k} r_{k-j} x_j, \qquad \beta = 1 + \sum_{j < k} r_{j+1} y_j.$$
Then the vector $z$ with $z_j = x_j + \mu y_{k-1-j}$ for $j < k$ and $z_k = \mu$, that is,
$z = (x + \mu \mathcal{E} y, \mu)$, satisfies $T_{k+1} z = (b_0, \dots, b_k)^T$. -/
theorem bordered_sum {r : ℕ → K} (hr : r 0 = 1) {y x b : ℕ → K}
    (hy : ∀ i < k, ∑ j ∈ range k, r ((i : ℤ) - j).natAbs * y j = -r (i + 1))
    (hx : ∀ i < k, ∑ j ∈ range k, r ((i : ℤ) - j).natAbs * x j = b i) (μ : K)
    (hμ : μ * (1 + ∑ j ∈ range k, r (j + 1) * y j) = b k - ∑ j ∈ range k, r (k - j) * x j) :
    ∀ i < k + 1, ∑ j ∈ range (k + 1), r ((i : ℤ) - j).natAbs *
      (if j < k then x j + μ * y (k - 1 - j) else if j = k then μ else 0) = b i := by
  have hcomm : ∀ a b : ℤ, (a - b).natAbs = (b - a).natAbs := fun a b => by
    rw [← Int.natAbs_neg, neg_sub]
  have e1 : ∑ j ∈ range k, r (-((j : ℤ) + 1)).natAbs * y j = ∑ j ∈ range k, r (j + 1) * y j :=
    sum_congr rfl fun j _ => by congr 2
  have e2 : ∑ j ∈ range k, r ((j : ℤ) - k).natAbs * x j = ∑ j ∈ range k, r (k - j) * x j :=
    sum_congr rfl fun j hj => by have := mem_range.mp hj; congr 2; omega
  have h := toeplitz_bordered_sum (ρ := fun d => r d.natAbs) (k := k) (x := x) (b := b)
    (by simpa using hr) hy
    (fun i hi => by rw [← hx i hi]; exact sum_congr rfl fun j _ => by rw [hcomm]) μ
    (by rw [e1, e2]; exact hμ)
  intro i hi
  rw [← h i hi]
  exact sum_congr rfl fun j _ => by rw [hcomm]

/-- The vector $(x + \mu \mathcal{E}_k y, \mu)$ of the bordering step, read as a function of the
indices in $\mathbb{N}$. -/
private theorem snoc_eq {y x : Fin k → K} (μ : K) :
    Fin.snoc (α := fun _ => K) (x + μ • (exchange k *ᵥ y)) μ = fun j : Fin (k + 1) =>
      (if (j : ℕ) < k then ofFin x j + μ * ofFin y (k - 1 - j) else if (j : ℕ) = k then μ
        else 0) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j =>
    have h1 : k - 1 - (j : ℕ) < k := by omega
    have hr : Fin.rev j = ⟨k - 1 - (j : ℕ), h1⟩ := Fin.ext (by
      rw [Fin.val_rev]
      exact (by omega : k - ((j : ℕ) + 1) = k - 1 - (j : ℕ)))
    simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, exchange_mulVec_apply,
      smul_eq_mul, Fin.val_castSucc, j.isLt, ite_true, ofFin, dite_true, h1, hr]

omit [Field K] in
private theorem snoc_apply_eq (b : Fin k → K) (b' : K) (i : Fin (k + 1)) :
    Fin.snoc (α := fun _ => K) b b' i = if h : (i : ℕ) < k then b ⟨i, h⟩ else b' := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [Fin.snoc_castSucc, i.isLt]

/-- **The bordering step of a Toeplitz matrix** ([golub2013matrix], §4.7.8). Let
$\rho : \mathbb{Z} \to K$ with $\rho_0 = 1$, and let $T_k$ be the Toeplitz matrix with the
entries $\rho_{j-i}$. Let $x, y, b \in K^k$ and $b' \in K$ with
$T_k^T y = -(\rho_1, \dots, \rho_k)^T$ and $T_k x = b$, and let $\mu \in K$ satisfy
$$\mu (1 + p^T y) = b' - p^T \mathcal{E}_k x, \qquad p_i = \rho_{-(i+1)}.$$
Then
$$T_{k+1} \begin{bmatrix} x + \mu \mathcal{E}_k y \\ \mu \end{bmatrix} = \begin{bmatrix} b \\ b'
  \end{bmatrix}.$$
-/
theorem toeplitz_bordered_solve {ρ : ℤ → K} (hρ : ρ 0 = 1) {y x b : Fin k → K} (b' : K)
    (hy : (toeplitz ρ : Matrix (Fin k) (Fin k) K)ᵀ *ᵥ y = fun l : Fin k => -ρ (((l : ℕ) : ℤ) + 1))
    (hx : (toeplitz ρ : Matrix (Fin k) (Fin k) K) *ᵥ x = b) (μ : K)
    (hμ : μ * (1 + ∑ i : Fin k, ρ (-(((i : ℕ) : ℤ) + 1)) * y i) =
      b' - ∑ i : Fin k, ρ (((i : ℕ) : ℤ) - k) * x i) :
    (toeplitz ρ : Matrix (Fin (k + 1)) (Fin (k + 1)) K) *ᵥ
      Fin.snoc (α := fun _ => K) (x + μ • (exchange k *ᵥ y)) μ =
        Fin.snoc (α := fun _ => K) b b' := by
  have hy' : ∀ l < k, ∑ j ∈ range k, ρ ((l : ℤ) - j) * ofFin y j = -ρ (l + 1) := by
    intro l hl
    have := congrFun hy ⟨l, hl⟩
    rw [transpose_toeplitz, ← ofFin_coe y, toeplitz_mulVec_apply] at this
    simp only [neg_sub] at this
    exact_mod_cast this
  have hx' : ∀ i < k, ∑ j ∈ range k, ρ ((j : ℤ) - i) * ofFin x j =
      (fun i => if h : i < k then b ⟨i, h⟩ else b') i := by
    intro i hi
    have := congrFun hx ⟨i, hi⟩
    rw [← ofFin_coe x, toeplitz_mulVec_apply] at this
    simpa [hi] using this
  have h := toeplitz_bordered_sum hρ hy' hx' μ (by
    rw [← sum_fin_eq_sum_ofFin (fun i => ρ (-((i : ℤ) + 1))),
      ← sum_fin_eq_sum_ofFin (fun i => ρ ((i : ℤ) - k)), hμ]
    simp)
  funext i
  rw [snoc_eq, toeplitz_mulVec_apply (v := fun j : ℕ =>
    if j < k then ofFin x j + μ * ofFin y (k - 1 - j) else if j = k then μ else 0), h i i.isLt,
    snoc_apply_eq]

/-- **Levinson's bordering step** ([golub2013matrix] (4.7.2)–(4.7.3)). Let $r : \mathbb{N} \to K$
with $r_0 = 1$, and let $T_k = (r_{|i-j|})$. Let $x, y, b \in K^k$ and $b' \in K$ with
$T_k y = -(r_1, \dots, r_k)^T$ and $T_k x = b$, and let $\mu \in K$ satisfy
$$\mu (1 + r^T y) = b' - r^T \mathcal{E}_k x, \qquad r = (r_1, \dots, r_k)^T.$$
Then
$$T_{k+1} \begin{bmatrix} x + \mu \mathcal{E}_k y \\ \mu \end{bmatrix} = \begin{bmatrix} b \\ b'
  \end{bmatrix}.$$
No invertibility of $T_k$ is used. -/
theorem bordered_solve {r : ℕ → K} (hr : r 0 = 1) {y x b : Fin k → K} (b' : K)
    (hy : symmToeplitz k r *ᵥ y = fun i : Fin k => -r ((i : ℕ) + 1))
    (hx : symmToeplitz k r *ᵥ x = b) (μ : K)
    (hμ : μ * (1 + ∑ i : Fin k, r ((i : ℕ) + 1) * y i) = b' - ∑ i : Fin k, r (k - i) * x i) :
    symmToeplitz (k + 1) r *ᵥ Fin.snoc (α := fun _ => K) (x + μ • (exchange k *ᵥ y)) μ =
      Fin.snoc (α := fun _ => K) b b' := by
  have e1 : ∑ i : Fin k, r (-(((i : ℕ) : ℤ) + 1)).natAbs * y i =
      ∑ i : Fin k, r ((i : ℕ) + 1) * y i :=
    sum_congr rfl fun i _ => by congr 2
  have e2 : ∑ i : Fin k, r (((i : ℕ) : ℤ) - k).natAbs * x i = ∑ i : Fin k, r (k - i) * x i :=
    sum_congr rfl fun i _ => by have := i.isLt; congr 2; omega
  rw [symmToeplitz_eq_toeplitz] at hx ⊢
  refine toeplitz_bordered_solve (by simpa using hr) b' ?_ hx μ ?_
  · rw [← symmToeplitz_eq_toeplitz k r, (isSymm_symmToeplitz k r).eq, hy]
    funext l
    congr 2
  · rw [e1, e2]
    exact hμ

end Levinson

/-! ### Durbin's recurrence -/

namespace Durbin

variable {K : Type*} [Field K]

/-- The denominator of Durbin's recurrence at a vector $y$ of order $k$: $\beta(y) = 1 + \sum_{i <
k} r_{i+1} y_i = 1 + r^T y$. Its value at $y^{(k)}$ is `Durbin.beta r k`. -/
def betaOf (r : ℕ → K) (k : ℕ) (y : ℕ → K) : K :=
  1 + ∑ i ∈ range k, r (i + 1) * y i

/-- The reflection coefficient of Durbin's recurrence at a vector $y$ of order $k$:
$$\alpha(y) = -\frac{r_{k+1} + \sum_{i < k} r_{k-i} y_i}{1 + \sum_{i < k} r_{i+1} y_i} =
  -\frac{r_{k+1} + r^T \mathcal{E}_k y}{1 + r^T y},$$
with the value $0$ when the denominator is $0$. Its value at $y^{(k)}$ is `Durbin.alpha r k`. -/
def alphaOf (r : ℕ → K) (k : ℕ) (y : ℕ → K) : K :=
  -(r (k + 1) + ∑ i ∈ range k, r (k - i) * y i) / betaOf r k y

/-- **Durbin's recurrence** ([golub2013matrix] (4.7.1)), for vectors indexed by $\mathbb{N}$. The
solution $y^{(k)}$ of the Yule–Walker system of order $k$ is defined by $y^{(0)} = 0$ and
$$y^{(k+1)}_i = \begin{cases} y^{(k)}_i + \alpha_k \, y^{(k)}_{k-1-i}, & i < k, \\ \alpha_k, &
  i = k, \\ 0, & i > k, \end{cases}$$
that is, $y^{(k+1)} = (y^{(k)} + \alpha_k \mathcal{E}_k y^{(k)}, \alpha_k)$, where the
reflection coefficient $\alpha_k$ is `Durbin.alpha r k` and its denominator $\beta_k$ is
`Durbin.beta r k`.

The vector $y^{(k)}$ is zero from index $k$ on. The recurrence is correct when no $\beta_j$
vanishes, by `Durbin.symmToeplitz_mulVec_sol`. -/
def sol (r : ℕ → K) : ℕ → ℕ → K
  | 0 => fun _ => 0
  | k + 1 =>
    let y := sol r k
    fun i => if i < k then y i + alphaOf r k y * y (k - 1 - i) else if i = k then alphaOf r k y
      else 0

/-- The denominators of Durbin's recurrence, $\beta_k = 1 + \sum_{i < k} r_{i+1} y^{(k)}_i = 1 + r^T
y^{(k)}$. -/
def beta (r : ℕ → K) (k : ℕ) : K := betaOf r k (sol r k)

/-- The reflection coefficients of Durbin's recurrence,
$$\alpha_k = -\frac{r_{k+1} + \sum_{i < k} r_{k-i} y^{(k)}_i}{\beta_k} = -\frac{r_{k+1} + r^T
  \mathcal{E}_k y^{(k)}}{\beta_k},$$
with the value $0$ when $\beta_k = 0$. -/
def alpha (r : ℕ → K) (k : ℕ) : K := alphaOf r k (sol r k)

/-- Durbin's recurrence up to order $k$ reads only $r_1, \dots, r_k$: if $r_j = r'_j$ for
$1 \le j \le k$, then the two recurrences give the same $y^{(k)}$. -/
theorem sol_congr {r r' : ℕ → K} :
    ∀ k, (∀ j, 1 ≤ j → j ≤ k → r j = r' j) → sol r k = sol r' k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := sol_congr k fun j hj hjk => h j hj (by omega)
    have hb : betaOf r k (sol r k) = betaOf r' k (sol r' k) := by
      simp only [betaOf, ih]
      exact congrArg _ (Finset.sum_congr rfl fun i hi => by
        rw [h (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)])
    have ha : alphaOf r k (sol r k) = alphaOf r' k (sol r' k) := by
      unfold alphaOf
      rw [hb, h (k + 1) (by omega) le_rfl, ih]
      congr 2
      exact congrArg _ (Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.1 hi
        rw [h (k - i) (by omega) (by omega)])
    rw [ih] at ha
    funext i
    simp only [sol, ih, ha]

/-- Durbin's $\beta_k$ reads only $r_1, \dots, r_k$: if $r_j = r'_j$ for $1 \le j \le k$, then the
two recurrences give the same $\beta_k$. -/
theorem beta_congr {r r' : ℕ → K} {k : ℕ} (h : ∀ j, 1 ≤ j → j ≤ k → r j = r' j) :
    beta r k = beta r' k := by
  unfold beta betaOf
  rw [sol_congr k h]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by
    rw [h (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)])

variable (r : ℕ → K)

/-- The empty solution: $y^{(0)} = 0$. -/
@[simp]
theorem sol_zero (i : ℕ) : sol r 0 i = 0 := rfl

/-- One step of Durbin's recurrence: $y^{(k+1)}_i = y^{(k)}_i + \alpha_k y^{(k)}_{k-1-i}$ for
$i < k$, $y^{(k+1)}_k = \alpha_k$, and $y^{(k+1)}_i = 0$ for $i > k$. That is, $y^{(k+1)} =
(y^{(k)} + \alpha_k \mathcal{E}_k y^{(k)}, \alpha_k)$. -/
theorem sol_succ (k i : ℕ) :
    sol r (k + 1) i =
      if i < k then sol r k i + alpha r k * sol r k (k - 1 - i) else if i = k then alpha r k
      else 0 := rfl

/-- The first denominator is $\beta_0 = 1$. -/
@[simp]
theorem beta_zero : beta r 0 = 1 := by simp [beta, betaOf]

/-- The solution $y^{(k)}$ vanishes from index $k$ on: $y^{(k)}_i = 0$ for $i \ge k$. -/
theorem sol_of_le {k i : ℕ} (h : k ≤ i) : sol r k i = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [sol_succ, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The last entry of $y^{(k+1)}$ is $y^{(k+1)}_k = \alpha_k$. -/
theorem sol_succ_self (k : ℕ) : sol r (k + 1) k = alpha r k := by
  rw [sol_succ, ite_eq_right (lt_irrefl k), ite_eq_left rfl]

/-- If $\beta_k \neq 0$, the reflection coefficient satisfies its defining relation $\alpha_k
\beta_k = -(r_{k+1} + \sum_{i < k} r_{k-i} y^{(k)}_i)$. -/
theorem alpha_mul_beta {k : ℕ} (h : beta r k ≠ 0) :
    alpha r k * beta r k = -(r (k + 1) + ∑ i ∈ range k, r (k - i) * sol r k i) :=
  div_mul_cancel₀ _ h

variable {r}

/-- The Yule–Walker equations of every order, for vectors indexed by $\mathbb{N}$. Let $r_0 = 1$,
and let $\beta_j \neq 0$ for every $j < k$. Then for every $i < k$,
$$\sum_{j < k} r_{|i-j|} \, y^{(k)}_j = -r_{i+1}.$$
-/
theorem sum_symmToeplitz_sol (hr : r 0 = 1) {k : ℕ} (hβ : ∀ j < k, beta r j ≠ 0) :
    ∀ i < k, ∑ j ∈ range k, r ((i : ℤ) - j).natAbs * sol r k j = -r (i + 1) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have ih' := ih fun j hj => hβ j (by omega)
    have hαβ := alpha_mul_beta r (hβ k (by omega))
    rw [beta, betaOf] at hαβ
    have h := Levinson.bordered_sum (b := fun i => -r (i + 1)) hr ih' ih' (alpha r k)
      (by linear_combination hαβ)
    intro i hi
    rw [← h i hi]
    rfl

/-- **Correctness of Durbin's recurrence** ([golub2013matrix] (4.7.1)). Let $K$ be a field, let
$r : \mathbb{N} \to K$ with $r_0 = 1$, and let $\beta_j \neq 0$ for every $j < k$. Then the
vector $y^{(k)}$ of `Durbin.sol` solves the Yule–Walker system
$$T_k y^{(k)} = -(r_1, \dots, r_k)^T.$$
-/
theorem symmToeplitz_mulVec_sol (hr : r 0 = 1) {k : ℕ} (hβ : ∀ j < k, beta r j ≠ 0) :
    symmToeplitz k r *ᵥ (fun i : Fin k => sol r k i) = fun i : Fin k => -r ((i : ℕ) + 1) := by
  funext i
  rw [symmToeplitz_mulVec_apply]
  exact sum_symmToeplitz_sol hr hβ i i.isLt

/-- **The recurrence $\beta_{k+1} = (1 - \alpha_k^2) \beta_k$** ([golub2013matrix], §4.7.3). Let
$\beta_k \neq 0$. Then
$$\beta_{k+1} = (1 - \alpha_k^2) \, \beta_k.$$
The proof is algebra from the recurrence; it does not need $r_0 = 1$. -/
theorem beta_succ {k : ℕ} (h : beta r k ≠ 0) :
    beta r (k + 1) = (1 - alpha r k ^ 2) * beta r k := by
  have hαβ := alpha_mul_beta r h
  have hs : ∑ i ∈ range (k + 1), r (i + 1) * sol r (k + 1) i =
      ∑ i ∈ range k, r (i + 1) * sol r k i +
        alpha r k * (∑ i ∈ range k, r (k - i) * sol r k i + r (k + 1)) := by
    rw [sum_range_succ, sol_succ_self]
    have : ∑ i ∈ range k, r (i + 1) * sol r (k + 1) i =
        ∑ i ∈ range k, r (i + 1) * sol r k i +
          alpha r k * ∑ i ∈ range k, r (i + 1) * sol r k (k - 1 - i) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [sol_succ, ite_eq_left (mem_range.mp hi)]
      ring
    rw [this, sum_range_mul_reflect (fun i => r (i + 1)) (sol r k)]
    have h2 : ∑ i ∈ range k, r (k - 1 - i + 1) * sol r k i =
        ∑ i ∈ range k, r (k - i) * sol r k i :=
      sum_congr rfl fun i hi => by
        rw [show k - 1 - i + 1 = k - i by have := mem_range.mp hi; omega]
    rw [h2]
    ring
  rw [beta, betaOf, hs, beta, betaOf]
  rw [beta, betaOf] at hαβ
  linear_combination (alpha r k) * hαβ

/-- If $\beta_j \neq 0$ for every $j < k$, then $\beta_k = \prod_{j < k} (1 - \alpha_j^2)$. -/
theorem beta_eq_prod {k : ℕ} (hβ : ∀ j < k, beta r j ≠ 0) :
    beta r k = ∏ j ∈ range k, (1 - alpha r j ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [beta_succ (hβ k (by omega)), ih fun j hj => hβ j (by omega), prod_range_succ, mul_comm]

/-- The vector $(\mathcal{E}_k y^{(k)}, 1)$ of the book, indexed by $\mathbb{N}$: its entry $j$ is
$y^{(k)}_{k-1-j}$ for $j < k$, $1$ for $j = k$, and $0$ for $j > k$.

It is the column $k$ of the unit upper triangular factor $U$ of
$U^T T U = \operatorname{diag}(\beta)$ (`Durbin.unitUpper`). Multiplied by $1 / \beta_k$, it is
the last column of $T_{k+1}^{-1}$. It is also the coefficient vector of the reversed Szegő
polynomial $p_k^*$. -/
def revSol (r : ℕ → K) (k : ℕ) (j : ℕ) : K :=
  if j < k then sol r k (k - 1 - j) else if j = k then 1 else 0

/-- The vector $(\mathcal{E}_k y^{(k)}, 1)$ vanishes beyond index $k$. -/
theorem revSol_of_lt {k j : ℕ} (h : k < j) : revSol r k j = 0 := by
  rw [revSol, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The entry $k$ of $(\mathcal{E}_k y^{(k)}, 1)$ is $1$. -/
@[simp]
theorem revSol_self (k : ℕ) : revSol r k k = 1 := by
  rw [revSol, ite_eq_right (lt_irrefl k), ite_eq_left rfl]

/-- For $k < m$ and every $f : \mathbb{N} \to K$, a sum against $(\mathcal{E}_k y^{(k)}, 1)$ sees
only the indices up to $k$: $\sum_{j < m} f_j \, v_j = \sum_{j \le k} f_j \, v_j$ for this
vector $v$. -/
theorem sum_mul_revSol {k m : ℕ} (h : k < m) (f : ℕ → K) :
    ∑ j ∈ range m, f j * revSol r k j = ∑ j ∈ range (k + 1), f j * revSol r k j := by
  refine (sum_subset (range_subset_range.mpr (by omega)) fun j hj hj' => ?_).symm
  rw [revSol_of_lt (by simp only [mem_range] at hj'; omega), mul_zero]

/-- **The equation $T_{k+1} (\mathcal{E}_k y^{(k)}, 1) = \beta_k e_k$** ([golub2013matrix],
§4.7.3–4.7.4). Let $r_0 = 1$, and let $\beta_j \neq 0$ for every $j < k$. Then for
$v = (\mathcal{E}_k y^{(k)}, 1)$ and every $i \le k$,
$$\sum_{j \le k} r_{|i-j|} \, v_j = \begin{cases} \beta_k, & i = k, \\ 0, & i < k. \end{cases}$$
-/
theorem sum_symmToeplitz_revSol (hr : r 0 = 1) {k : ℕ} (hβ : ∀ j < k, beta r j ≠ 0) :
    ∀ i ≤ k, ∑ j ∈ range (k + 1), r ((i : ℤ) - j).natAbs * revSol r k j =
      if i = k then beta r k else 0 := by
  intro i hi
  have hy := sum_symmToeplitz_sol hr hβ
  rw [sum_range_succ]
  have hs : ∑ j ∈ range k, r ((i : ℤ) - j).natAbs * revSol r k j =
      ∑ j ∈ range k, r ((i : ℤ) - ((k - 1 - j : ℕ) : ℤ)).natAbs * sol r k j := by
    rw [← sum_range_mul_reflect (fun j => r ((i : ℤ) - j).natAbs) (sol r k)]
    exact sum_congr rfl fun j hj => by rw [revSol, ite_eq_left (mem_range.mp hj)]
  rw [hs, revSol_self, mul_one]
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · rw [ite_eq_right hi.ne]
    have : ∑ j ∈ range k, r ((i : ℤ) - ((k - 1 - j : ℕ) : ℤ)).natAbs * sol r k j =
        -r (k - i) := by
      rw [← show k - 1 - i + 1 = k - i by omega, ← hy (k - 1 - i) (by omega)]
      refine sum_congr rfl fun j hj => ?_
      congr 2
      exact Int.natAbs_eq_natAbs_iff.mpr (Or.inr (by have := mem_range.mp hj; omega))
    rw [this, show ((i : ℤ) - k).natAbs = k - i by omega]
    ring
  · rw [ite_eq_left rfl, beta, betaOf, sub_self, Int.natAbs_zero, hr, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [show ((i : ℤ) - ((i - 1 - j : ℕ) : ℤ)).natAbs = j + 1 by have := mem_range.mp hj; omega]

/-- **The determinant recurrence** $\det T_{k+1} = \beta_k \det T_k$ ([golub2013matrix], §4.7.3).
Let $r_0 = 1$, and let $\beta_j \neq 0$ for every $j < k$. Then
$$\det T_{k+1} = \beta_k \det T_k.$$
The proof uses the congruence $\begin{bmatrix} I & \mathcal{E} y \\ 0 & 1 \end{bmatrix}^T
T_{k+1} \begin{bmatrix} I & \mathcal{E} y \\ 0 & 1 \end{bmatrix} = \operatorname{diag}(T_k,
\beta_k)$. -/
theorem det_symmToeplitz_succ (hr : r 0 = 1) {k : ℕ} (hβ : ∀ j < k, beta r j ≠ 0) :
    det (symmToeplitz (k + 1) r) = beta r k * det (symmToeplitz k r) := by
  set T := symmToeplitz (k + 1) r
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    of fun i j => if j = Fin.last k then revSol r k i else if i = j then 1 else 0
  have hP : det P = 1 := by
    rw [det_of_isUpperTriangular]
    · refine prod_eq_one fun i _ => ?_
      simp only [P, of_apply]
      split_ifs with h
      · rw [h, Fin.val_last, revSol_self]
      · rfl
    · intro i j hij
      simp only [P, of_apply]
      have hj : j ≠ Fin.last k := fun h => by
        rw [h] at hij; exact absurd hij (not_lt.mpr (Fin.le_last i))
      rw [ite_eq_right hj, ite_eq_right (fun h => by rw [h] at hij; exact lt_irrefl _ hij)]
  have hcol : ∀ i : Fin (k + 1), (T * P) i (Fin.last k) =
      if (i : ℕ) = k then beta r k else 0 := by
    intro i
    rw [← sum_symmToeplitz_revSol hr hβ i (Fin.is_le i), Matrix.mul_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun j => r ((i : ℤ) - j).natAbs * revSol r k j)]
    simp only [P, of_apply, ite_true, T, symmToeplitz_apply]
  have hsub : (T * P).submatrix Fin.castSucc Fin.castSucc = symmToeplitz k r := by
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, P, of_apply, Fin.castSucc_ne_last, ite_false,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true, T, symmToeplitz_apply,
      Fin.val_castSucc]
  have hTP : det (T * P) = det T := by rw [det_mul, hP, mul_one]
  rw [← hTP, det_succ_column (T * P) (Fin.last k), sum_eq_single (Fin.last k)]
  · rw [hcol, Fin.val_last, ite_eq_left rfl, Fin.succAbove_last, hsub, ← two_mul, pow_mul]
    simp
  · intro i _ hi
    rw [hcol, ite_eq_right (fun h => hi (Fin.ext (by simpa using h))), mul_zero, zero_mul]
  · simp

/-- If $r_0 = 1$ and $\beta_j \neq 0$ for every $j < k$, then
$\det T_k = \beta_0 \beta_1 \cdots \beta_{k-1}$. -/
theorem det_symmToeplitz (hr : r 0 = 1) {k : ℕ} (hβ : ∀ j < k, beta r j ≠ 0) :
    det (symmToeplitz k r) = ∏ j ∈ range k, beta r j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [det_symmToeplitz_succ hr fun j hj => hβ j (by omega), ih fun j hj => hβ j (by omega),
      prod_range_succ, mul_comm]

/-- The unit upper triangular matrix $U \in K^{n \times n}$ of [golub2013matrix] P4.7.2 whose column
$k$ is $(\mathcal{E}_k y^{(k)}, 1, 0, \dots, 0)$: its entry $(i, k)$ is $y^{(k)}_{k-1-i}$ for
$i < k$, $1$ for $i = k$, and $0$ for $i > k$. -/
def unitUpper (r : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i k => revSol r k i

/-- The columns of $T_n U$: for $i \le k$, the entry $(i, k)$ of $T_n U$ is $\beta_k$ if $i = k$ and
$0$ otherwise. -/
private theorem symmToeplitz_mul_unitUpper_apply (hr : r 0 = 1) {n : ℕ}
    (hβ : ∀ j, j + 1 < n → beta r j ≠ 0) (i k : Fin n) (hik : (i : ℕ) ≤ k) :
    (symmToeplitz n r * unitUpper r n) i k = if (i : ℕ) = k then beta r k else 0 := by
  rw [Matrix.mul_apply]
  simp only [unitUpper, of_apply, symmToeplitz_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => r ((i : ℤ) - j).natAbs * revSol r k j),
    sum_mul_revSol k.isLt]
  exact sum_symmToeplitz_revSol hr (fun j hj => hβ j (by omega)) i hik

/-- **The congruence $U^T T U = \operatorname{diag}(\beta)$** ([golub2013matrix] P4.7.2, which
§4.7.6 cites for its bounds). Let $K$ be a field, let $r : \mathbb{N} \to K$ with $r_0 = 1$, and
let $\beta_j \neq 0$ for every $j$ with $j + 1 < n$. Then the unit upper triangular matrix $U$
of the reversed Yule–Walker solutions (`Durbin.unitUpper`) satisfies
$$U^T T_n U = \operatorname{diag}(\beta_0, \dots, \beta_{n-1}).$$
Hence $T_n^{-1} = U \operatorname{diag}(\beta)^{-1} U^T$, which is
`Durbin.inv_symmToeplitz_eq_mul`. -/
theorem transpose_mul_mul_eq_diagonal (hr : r 0 = 1) {n : ℕ}
    (hβ : ∀ j, j + 1 < n → beta r j ≠ 0) :
    (unitUpper r n)ᵀ * symmToeplitz n r * unitUpper r n = diagonal fun k : Fin n => beta r k := by
  have hle : ∀ l k : Fin n, (l : ℕ) ≤ k →
      ((unitUpper r n)ᵀ * symmToeplitz n r * unitUpper r n) l k =
        if l = k then beta r k else 0 := by
    intro l k hlk
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have : ∀ i : Fin n, (unitUpper r n)ᵀ l i * (symmToeplitz n r * unitUpper r n) i k =
        revSol r l i * (if (i : ℕ) = k then beta r k else 0) := by
      intro i
      rw [transpose_apply]
      by_cases hi : (i : ℕ) ≤ l
      · rw [symmToeplitz_mul_unitUpper_apply hr hβ i k (by omega)]
        rfl
      · simp only [unitUpper, of_apply, revSol_of_lt (by omega : (l : ℕ) < i), zero_mul]
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp only [mul_ite, mul_zero, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : l = k
    · subst h; simp
    · rw [ite_eq_right h, revSol_of_lt (by have := Fin.val_injective.ne h; omega), zero_mul]
  have hsymm : ((unitUpper r n)ᵀ * symmToeplitz n r * unitUpper r n)ᵀ =
      (unitUpper r n)ᵀ * symmToeplitz n r * unitUpper r n := by
    rw [transpose_mul, transpose_mul, transpose_transpose, (isSymm_symmToeplitz n r).eq,
      Matrix.mul_assoc]
  ext l k
  rw [diagonal_apply]
  rcases le_total (l : ℕ) k with h | h
  · rw [hle l k h]
    split_ifs with hlk
    · rw [hlk]
    · rfl
  · rw [← hsymm, transpose_apply, hle k l h]
    by_cases hkl : k = l
    · subst hkl; rfl
    · rw [ite_eq_right hkl, ite_eq_right (Ne.symm hkl)]

/-- **The sum of the Yule–Walker solution** ([golub2013matrix], §4.7.6). For every $k$,
$$1 + \sum_{i < k} y^{(k)}_i = \prod_{j < k} (1 + \alpha_j).$$
The proof uses only the recurrence; no definiteness and no condition on the $\beta_j$ are
needed. -/
theorem sum_sol_add_one (k : ℕ) :
    1 + ∑ i ∈ range k, sol r k i = ∏ j ∈ range k, (1 + alpha r j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sol_succ_self, prod_range_succ, ← ih]
    have : ∑ i ∈ range k, sol r (k + 1) i =
        ∑ i ∈ range k, sol r k i + alpha r k * ∑ i ∈ range k, sol r k (k - 1 - i) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => by rw [sol_succ, ite_eq_left (mem_range.mp hi)]
    rw [this, sum_range_reflect (sol r k) k]
    ring

/-- **The Yule–Walker bordering step** ([golub2013matrix], §4.7.3). Let $r : \mathbb{N} \to K$ with
$r_0 = 1$, let $y \in K^k$ with $T_k y = -(r_1, \dots, r_k)^T$, and let $\alpha \in K$ satisfy
$$\alpha (1 + r^T y) = -(r_{k+1} + r^T \mathcal{E}_k y), \qquad r = (r_1, \dots, r_k)^T.$$
Then
$$T_{k+1} \begin{bmatrix} y + \alpha \mathcal{E}_k y \\ \alpha \end{bmatrix} = -(r_1, \dots,
  r_{k+1})^T.$$
No invertibility of $T_k$ is used. -/
theorem bordered_solve (hr : r 0 = 1) {k : ℕ} {y : Fin k → K}
    (hy : symmToeplitz k r *ᵥ y = fun i : Fin k => -r ((i : ℕ) + 1)) (α : K)
    (hα : α * (1 + ∑ i : Fin k, r ((i : ℕ) + 1) * y i) =
      -(r (k + 1) + ∑ i : Fin k, r (k - i) * y i)) :
    symmToeplitz (k + 1) r *ᵥ Fin.snoc (α := fun _ => K) (y + α • (exchange k *ᵥ y)) α =
      fun i : Fin (k + 1) => -r ((i : ℕ) + 1) := by
  rw [Levinson.bordered_solve hr (-r (k + 1)) hy hy α (by rw [hα]; ring)]
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

/-- The coefficients $(1, y^{(k)}_0, \dots, y^{(k)}_{k-1})$ of the Szegő polynomial
$p_k(z) = 1 + \sum_{m=1}^{k} y^{(k)}_{m-1} z^m$: the coefficient of $z^m$ is $1$ for $m = 0$ and
$y^{(k)}_{m-1}$ for $m \ge 1$. The reversed polynomial $p_k^*$ has the coefficients
`Durbin.revSol r k`. -/
def fwdSol (r : ℕ → K) (k m : ℕ) : K := if m = 0 then 1 else sol r k (m - 1)

/-- **The Szegő recursion** $p_{k+1}^* = z \, p_k^* + \alpha_k \, p_k$, coefficient by coefficient:
the coefficient of $z^l$ in $p_{k+1}^*$ is the coefficient of $z^{l-1}$ in $p_k^*$ (zero for
$l = 0$) plus $\alpha_k$ times the coefficient of $z^l$ in $p_k$. -/
theorem revSol_succ (k l : ℕ) :
    revSol r (k + 1) l = (if l = 0 then 0 else revSol r k (l - 1)) + alpha r k * fwdSol r k l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [revSol, ite_eq_left (Nat.succ_pos k), show k + 1 - 1 - 0 = k by omega, sol_succ_self,
      fwdSol, ite_eq_left rfl, ite_eq_left rfl]
    ring
  rw [ite_eq_right hl.ne', fwdSol, ite_eq_right hl.ne']
  rcases lt_trichotomy l (k + 1) with h | rfl | h
  · rw [revSol, ite_eq_left h, sol_succ, ite_eq_left (by omega), revSol, ite_eq_left (by omega),
      show k - 1 - (k + 1 - 1 - l) = l - 1 by omega, show k + 1 - 1 - l = k - 1 - (l - 1) by omega]
  · rw [revSol_self, show k + 1 - 1 = k by omega, revSol_self, sol_of_le r le_rfl, mul_zero,
      add_zero]
  · rw [revSol_of_lt h, revSol_of_lt (by omega), sol_of_le r (by omega), mul_zero, add_zero]

/-- The coefficients of $p_k$ vanish beyond degree $k$. -/
theorem fwdSol_of_lt {k m : ℕ} (h : k < m) : fwdSol r k m = 0 := by
  rw [fwdSol, ite_eq_right (by omega), sol_of_le r (by omega)]

/-- The matrix $U$ of `Durbin.unitUpper` is unit upper triangular, so $\det U = 1$. -/
theorem det_unitUpper (r : ℕ → K) (n : ℕ) : (unitUpper r n).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [unitUpper]
  · intro i k hik
    exact revSol_of_lt hik

/-- **The factorization $T_n^{-1} = U \operatorname{diag}(\beta)^{-1} U^T$** ([golub2013matrix],
§4.7.6, P4.7.2). Let $K$ be a field, let $r : \mathbb{N} \to K$ with $r_0 = 1$, and let
$\beta_j \neq 0$ for every $j < n$. Then
$$T_n^{-1} = U \operatorname{diag}(\beta_0^{-1}, \dots, \beta_{n-1}^{-1}) \, U^T,$$
where $U$ is the matrix of `Durbin.unitUpper`. This follows from
`Durbin.transpose_mul_mul_eq_diagonal`. -/
theorem inv_symmToeplitz_eq_mul (hr : r 0 = 1) {n : ℕ}
    (hβ : ∀ j < n, beta r j ≠ 0) :
    (symmToeplitz n r)⁻¹ =
      unitUpper r n * diagonal (fun k : Fin n => (beta r k)⁻¹) * (unitUpper r n)ᵀ := by
  have hUTU := transpose_mul_mul_eq_diagonal hr (n := n) fun j hj => hβ j (by omega)
  have hdetUt : IsUnit (unitUpper r n)ᵀ.det := by
    rw [det_transpose, det_unitUpper]; exact isUnit_one
  have hTU : symmToeplitz n r * unitUpper r n =
      ((unitUpper r n)ᵀ)⁻¹ * diagonal (fun k : Fin n => beta r k) := by
    rw [← hUTU]
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hdetUt, Matrix.one_mul]
  have hD : (diagonal fun k : Fin n => beta r k) *
      diagonal (fun k : Fin n => (beta r k)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hβ k k.isLt)
  refine inv_eq_right_inv ?_
  calc symmToeplitz n r * (unitUpper r n * diagonal (fun k : Fin n => (beta r k)⁻¹) *
        (unitUpper r n)ᵀ)
      = (symmToeplitz n r * unitUpper r n) * diagonal (fun k : Fin n => (beta r k)⁻¹) *
          (unitUpper r n)ᵀ := by simp only [Matrix.mul_assoc]
    _ = ((unitUpper r n)ᵀ)⁻¹ * ((diagonal fun k : Fin n => beta r k) *
          diagonal (fun k : Fin n => (beta r k)⁻¹)) * (unitUpper r n)ᵀ := by
        rw [hTU]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, nonsing_inv_mul _ hdetUt]

end Durbin

/-! ### Levinson's recurrence -/

namespace Levinson

variable {K : Type*} [Field K]

/-- The new last entry of Levinson's recurrence at a vector $x$ of order $k$: $\mu(x) = (b_k -
\sum_{i < k} r_{k-i} x_i) / \beta_k = (b_k - r^T \mathcal{E}_k x) / \beta_k$, with the value $0$
when $\beta_k = 0$. Its value at $x^{(k)}$ is `Levinson.mu r b k`. -/
def muOf (r b : ℕ → K) (k : ℕ) (x : ℕ → K) : K :=
  (b k - ∑ i ∈ range k, r (k - i) * x i) / Durbin.beta r k

/-- **Levinson's recurrence** ([golub2013matrix] (4.7.2)–(4.7.3), the specification of Algorithm
4.7.2), for vectors indexed by $\mathbb{N}$ as in `Durbin.sol`. The solution $x^{(k)}$ of
$T_k x = (b_0, \dots, b_{k-1})^T$ is defined by $x^{(0)} = 0$ and
$$x^{(k+1)} = \begin{bmatrix} x^{(k)} + \mu_k \mathcal{E}_k y^{(k)} \\ \mu_k \end{bmatrix},
  \qquad \mu_k = \frac{b_k - r^T \mathcal{E}_k x^{(k)}}{\beta_k},$$
where $y^{(k)}$ and $\beta_k$ are those of Durbin's recurrence and $\mu_k$ is
`Levinson.mu r b k`. The vector $x^{(k)}$ is zero from index $k$ on. -/
def sol (r b : ℕ → K) : ℕ → ℕ → K
  | 0 => fun _ => 0
  | k + 1 =>
    let x := sol r b k
    fun i => if i < k then x i + muOf r b k x * Durbin.sol r k (k - 1 - i)
      else if i = k then muOf r b k x else 0

/-- The last entries $\mu_k = (b_k - \sum_{i < k} r_{k-i} x^{(k)}_i) / \beta_k$ of Levinson's
recurrence, with the value $0$ when $\beta_k = 0$. -/
def mu (r b : ℕ → K) (k : ℕ) : K := muOf r b k (sol r b k)

/-- One step of Levinson's recurrence: $x^{(k+1)}_i = x^{(k)}_i + \mu_k y^{(k)}_{k-1-i}$ for
$i < k$, $x^{(k+1)}_k = \mu_k$, and $x^{(k+1)}_i = 0$ for $i > k$. -/
theorem sol_succ (r b : ℕ → K) (k i : ℕ) :
    sol r b (k + 1) i =
      if i < k then sol r b k i + mu r b k * Durbin.sol r k (k - 1 - i) else if i = k then mu r b k
      else 0 := rfl

variable {r : ℕ → K}

/-- Levinson's recurrence solves the systems of every order, for vectors indexed by $\mathbb{N}$.
Let $r_0 = 1$, and let $\beta_j \neq 0$ for every $j < k$. Then for every $i < k$,
$$\sum_{j < k} r_{|i-j|} \, x^{(k)}_j = b_i.$$
-/
theorem sum_symmToeplitz_sol (hr : r 0 = 1) (b : ℕ → K) {k : ℕ}
    (hβ : ∀ j < k, Durbin.beta r j ≠ 0) :
    ∀ i < k, ∑ j ∈ range k, r ((i : ℤ) - j).natAbs * sol r b k j = b i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have h := bordered_sum hr (Durbin.sum_symmToeplitz_sol hr fun j hj => hβ j (by omega))
      (ih fun j hj => hβ j (by omega)) (mu r b k) (div_mul_cancel₀ _ (hβ k (by omega)))
    intro i hi
    rw [← h i hi]
    rfl

/-- **Correctness of Levinson's recurrence** ([golub2013matrix], §4.7.3). Let $K$ be a field, let
$r : \mathbb{N} \to K$ with $r_0 = 1$, let $b : \mathbb{N} \to K$, and let $\beta_j \neq 0$ for
every $j < k$. Then the vector $x^{(k)}$ of `Levinson.sol` satisfies
$$T_k x^{(k)} = (b_0, \dots, b_{k-1})^T.$$
-/
theorem symmToeplitz_mulVec_sol (hr : r 0 = 1) (b : ℕ → K) {k : ℕ}
    (hβ : ∀ j < k, Durbin.beta r j ≠ 0) :
    symmToeplitz k r *ᵥ (fun i : Fin k => sol r b k i) = fun i : Fin k => b i := by
  funext i
  rw [symmToeplitz_mulVec_apply]
  exact sum_symmToeplitz_sol hr b hβ i i.isLt

/-- **The bordering of an unsymmetric Toeplitz matrix** ([golub2013matrix], (4.7.12) to (4.7.13);
the book leaves the formulas to P4.7.11). Let $\rho : \mathbb{Z} \to K$ with $\rho_0 = 1$, let
$T_k$ be the Toeplitz matrix with the entries $\rho_{j-i}$, and put $r_j = \rho_j$ and
$p_j = \rho_{-j}$, so that
$$T_{k+1} = \begin{bmatrix} T_k & \mathcal{E} r \\ p^T \mathcal{E} & 1 \end{bmatrix}, \qquad r =
  (r_1, \dots, r_k)^T, \quad p = (p_1, \dots, p_k)^T.$$
Let $y, w, x, b \in K^k$ and $b' \in K$ with $T_k^T y = -r$, $T_k w = -p$ and $T_k x = b$, and
let $\alpha, \nu, \mu \in K$ satisfy
$$\alpha (1 + r^T w) = -(r_{k+1} + r^T \mathcal{E} y), \qquad \nu (1 + p^T y) = -(p_{k+1} + p^T
  \mathcal{E} w), \qquad \mu (1 + p^T y) = b' - p^T \mathcal{E} x.$$
Then
$$T_{k+1}^T \begin{bmatrix} y + \alpha \mathcal{E} w \\ \alpha \end{bmatrix} = -(r_1, \dots,
  r_{k+1})^T, \qquad T_{k+1} \begin{bmatrix} w + \nu \mathcal{E} y \\ \nu \end{bmatrix} = -(p_1,
  \dots, p_{k+1})^T, \qquad T_{k+1} \begin{bmatrix} x + \mu \mathcal{E} y \\ \mu \end{bmatrix} =
  \begin{bmatrix} b \\ b' \end{bmatrix}.$$
-/
theorem bordered_solve_toeplitz {ρ : ℤ → K} (hρ : ρ 0 = 1) {k : ℕ} {y w x b : Fin k → K}
    (b' : K)
    (hy : (toeplitz ρ : Matrix (Fin k) (Fin k) K)ᵀ *ᵥ y = fun i : Fin k => -ρ (((i : ℕ) : ℤ) + 1))
    (hw : (toeplitz ρ : Matrix (Fin k) (Fin k) K) *ᵥ w =
      fun i : Fin k => -ρ (-(((i : ℕ) : ℤ) + 1)))
    (hx : (toeplitz ρ : Matrix (Fin k) (Fin k) K) *ᵥ x = b) (α ν μ : K)
    (hα : α * (1 + ∑ i : Fin k, ρ (((i : ℕ) : ℤ) + 1) * w i) =
      -(ρ ((k : ℤ) + 1) + ∑ i : Fin k, ρ ((k : ℤ) - (i : ℕ)) * y i))
    (hν : ν * (1 + ∑ i : Fin k, ρ (-(((i : ℕ) : ℤ) + 1)) * y i) =
      -(ρ (-((k : ℤ) + 1)) + ∑ i : Fin k, ρ (((i : ℕ) : ℤ) - k) * w i))
    (hμ : μ * (1 + ∑ i : Fin k, ρ (-(((i : ℕ) : ℤ) + 1)) * y i) =
      b' - ∑ i : Fin k, ρ (((i : ℕ) : ℤ) - k) * x i) :
    (toeplitz ρ : Matrix (Fin (k + 1)) (Fin (k + 1)) K)ᵀ *ᵥ
        Fin.snoc (α := fun _ => K) (y + α • (exchange k *ᵥ w)) α =
          (fun i : Fin (k + 1) => -ρ (((i : ℕ) : ℤ) + 1)) ∧
      (toeplitz ρ : Matrix (Fin (k + 1)) (Fin (k + 1)) K) *ᵥ
        Fin.snoc (α := fun _ => K) (w + ν • (exchange k *ᵥ y)) ν =
          (fun i : Fin (k + 1) => -ρ (-(((i : ℕ) : ℤ) + 1))) ∧
      (toeplitz ρ : Matrix (Fin (k + 1)) (Fin (k + 1)) K) *ᵥ
        Fin.snoc (α := fun _ => K) (x + μ • (exchange k *ᵥ y)) μ =
          Fin.snoc (α := fun _ => K) b b' := by
  have hsnoc : ∀ f : ℤ → K, Fin.snoc (α := fun _ => K) (fun i : Fin k => f (((i : ℕ) : ℤ) + 1))
      (f ((k : ℤ) + 1)) = fun i : Fin (k + 1) => f (((i : ℕ) : ℤ) + 1) := by
    intro f
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  refine ⟨?_, ?_, toeplitz_bordered_solve hρ b' hy hx μ hμ⟩
  · -- the transposed system is the bordering of the reflected Toeplitz matrix
    rw [transpose_toeplitz] at hy ⊢
    rw [← hsnoc fun d => -ρ d]
    refine toeplitz_bordered_solve (ρ := fun d => ρ (-d)) (by simpa using hρ) _ ?_ hy α ?_
    · simpa [transpose_toeplitz] using hw
    · simp only [neg_neg, neg_sub]
      rw [hα]
      ring
  · rw [← hsnoc fun d => -ρ (-d)]
    refine toeplitz_bordered_solve hρ _ hy hw ν ?_
    rw [hν]
    ring

end Levinson

/-! ### Trench's inverse -/

namespace Trench

open Durbin

variable {K : Type*} [Field K] {r : ℕ → K}

/-- The last entry $\gamma = 1 / \beta_m = 1 / (1 + r^T y^{(m)})$ of $T_{m+1}^{-1}$
([golub2013matrix] (4.7.4)), with the value $0$ when $\beta_m = 0$. -/
def gamma (r : ℕ → K) (m : ℕ) : K := 1 / beta r m

/-- The other entries $v = \gamma \, \mathcal{E}_m y^{(m)} \in K^m$ of the last column of
$T_{m+1}^{-1}$ ([golub2013matrix] (4.7.4)). -/
def lastCol (r : ℕ → K) (m : ℕ) : Fin m → K :=
  gamma r m • (exchange m *ᵥ fun i : Fin m => sol r m i)

private theorem isUnit_det_symmToeplitz (hr : r 0 = 1) {k : ℕ} (hβ : ∀ j < k, beta r j ≠ 0) :
    IsUnit (symmToeplitz k r).det := by
  rw [det_symmToeplitz hr hβ]
  exact (prod_ne_zero_iff.mpr fun j hj => hβ j (mem_range.mp hj)).isUnit

/-- **The last column of $T_{m+1}^{-1}$** ([golub2013matrix] (4.7.4)). Let $K$ be a field, let
$r : \mathbb{N} \to K$ with $r_0 = 1$, and let $\beta_j \neq 0$ for every $j \le m$. Then the
last column of $T_{m+1}^{-1}$ is
$$\begin{bmatrix} v \\ \gamma \end{bmatrix}, \qquad \gamma = \frac{1}{\beta_m}, \quad v = \gamma
  \, \mathcal{E}_m y^{(m)}.$$
By symmetry this is also the last row. -/
theorem inv_symmToeplitz_last (hr : r 0 = 1) {m : ℕ} (hβ : ∀ j < m + 1, beta r j ≠ 0) :
    (fun i => (symmToeplitz (m + 1) r)⁻¹ i (Fin.last m)) =
      Fin.snoc (α := fun _ => K) (lastCol r m) (gamma r m) := by
  have hdet := isUnit_det_symmToeplitz hr hβ
  have hw : Fin.snoc (α := fun _ => K) (lastCol r m) (gamma r m) =
      fun i : Fin (m + 1) => gamma r m * revSol r m i := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [Fin.snoc_castSucc, lastCol, Pi.smul_apply, exchange_mulVec_apply, smul_eq_mul,
        revSol, Fin.val_castSucc, i.isLt, ite_true, Fin.val_rev]
      congr 2
      omega
  have hTw : symmToeplitz (m + 1) r *ᵥ Fin.snoc (α := fun _ => K) (lastCol r m) (gamma r m) =
      Pi.single (Fin.last m) 1 := by
    funext i
    rw [hw, symmToeplitz_mulVec_apply (v := fun j => gamma r m * revSol r m j)]
    rw [show (∑ j ∈ range (m + 1), r ((i : ℤ) - j).natAbs * (gamma r m * revSol r m j)) =
        gamma r m * ∑ j ∈ range (m + 1), r ((i : ℤ) - j).natAbs * revSol r m j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => mul_left_comm _ _ _]
    rw [sum_symmToeplitz_revSol hr (fun j hj => hβ j (by omega)) i (Fin.is_le i),
      Pi.single_apply]
    by_cases h : i = Fin.last m
    · rw [ite_eq_left (by rw [h, Fin.val_last]), ite_eq_left h, gamma, one_div,
        inv_mul_cancel₀ (hβ m (by omega))]
    · rw [ite_eq_right (fun h' => h (Fin.ext (by rw [Fin.val_last]; exact h'))), ite_eq_right h,
        mul_zero]
  calc (fun i => (symmToeplitz (m + 1) r)⁻¹ i (Fin.last m))
      = (symmToeplitz (m + 1) r)⁻¹ *ᵥ Pi.single (Fin.last m) 1 := by
        rw [mulVec_single_one]; rfl
    _ = (symmToeplitz (m + 1) r)⁻¹ *ᵥ (symmToeplitz (m + 1) r *ᵥ
          Fin.snoc (α := fun _ => K) (lastCol r m) (gamma r m)) := by rw [hTw]
    _ = _ := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- **Trench's formula for the leading block of $T_{m+1}^{-1}$** ([golub2013matrix] (4.7.4),
$B = A^{-1} + v v^T / \gamma$). Let $K$ be a field, let $r : \mathbb{N} \to K$ with $r_0 = 1$,
and let $\beta_j \neq 0$ for every $j \le m$. Then the leading $m \times m$ block of
$T_{m+1}^{-1}$ is
$$T_m^{-1} + \frac{1}{\gamma} \, v v^T,$$
with $\gamma$ and $v$ as in `Trench.inv_symmToeplitz_last`. -/
theorem inv_symmToeplitz_eq (hr : r 0 = 1) {m : ℕ} (hβ : ∀ j < m + 1, beta r j ≠ 0) :
    (symmToeplitz (m + 1) r)⁻¹.submatrix Fin.castSucc Fin.castSucc =
      (symmToeplitz m r)⁻¹ + (gamma r m)⁻¹ • vecMulVec (lastCol r m) (lastCol r m) := by
  have hdetT := isUnit_det_symmToeplitz hr hβ
  have hdetA := isUnit_det_symmToeplitz hr fun j (hj : j < m) => hβ j (by omega)
  have hγ : gamma r m ≠ 0 := one_div_ne_zero (hβ m (by omega))
  have hBsymm : ∀ i j, (symmToeplitz (m + 1) r)⁻¹ i j = (symmToeplitz (m + 1) r)⁻¹ j i := by
    intro i j
    have : ((symmToeplitz (m + 1) r)⁻¹)ᵀ = (symmToeplitz (m + 1) r)⁻¹ := by
      rw [transpose_nonsing_inv, (isSymm_symmToeplitz (m + 1) r).eq]
    exact congrFun (congrFun this j) i
  have hlast : ∀ j : Fin m,
      (symmToeplitz (m + 1) r)⁻¹ (Fin.last m) (Fin.castSucc j) = lastCol r m j := by
    intro j
    rw [hBsymm]
    simpa using congrFun (inv_symmToeplitz_last hr hβ) (Fin.castSucc j)
  have eT : ∀ a b : Fin m,
      symmToeplitz (m + 1) r (Fin.castSucc a) (Fin.castSucc b) = symmToeplitz m r a b :=
    fun _ _ => rfl
  -- `A B₁₁ = I − (ℰ r') vᵀ`, from the leading block of `T B = I`
  have hAB : symmToeplitz m r * (symmToeplitz (m + 1) r)⁻¹.submatrix Fin.castSucc Fin.castSucc =
      1 - vecMulVec (exchange m *ᵥ fun i : Fin m => r ((i : ℕ) + 1)) (lastCol r m) := by
    ext i j
    have hTB := congrFun (congrFun (mul_nonsing_inv _ hdetT) (Fin.castSucc i)) (Fin.castSucc j)
    have e2 : symmToeplitz (m + 1) r (Fin.castSucc i) (Fin.last m) = r ((Fin.rev i : ℕ) + 1) := by
      rw [symmToeplitz_apply, Fin.val_castSucc, Fin.val_last, Fin.val_rev]
      congr 1
      omega
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, e2] at hTB
    simp only [Matrix.one_apply, Fin.castSucc_inj, eT] at hTB
    rw [Matrix.sub_apply, vecMulVec_apply, exchange_mulVec_apply, Matrix.mul_apply,
      Matrix.one_apply, ← hTB]
    simp only [submatrix_apply]
    ring
  have hy : symmToeplitz m r *ᵥ (fun i : Fin m => sol r m i) =
      -(fun i : Fin m => r ((i : ℕ) + 1)) := by
    rw [symmToeplitz_mulVec_sol hr fun j hj => hβ j (by omega)]
    rfl
  have hEy : symmToeplitz m r *ᵥ (exchange m *ᵥ fun i : Fin m => sol r m i) =
      -(exchange m *ᵥ fun i : Fin m => r ((i : ℕ) + 1)) := by
    rw [mulVec_mulVec, ← exchange_mul_symmToeplitz m r, ← mulVec_mulVec, hy, mulVec_neg]
  have hAinv : (symmToeplitz m r)⁻¹ *ᵥ (exchange m *ᵥ fun i : Fin m => r ((i : ℕ) + 1)) =
      -(exchange m *ᵥ fun i : Fin m => sol r m i) := by
    have : (exchange m *ᵥ fun i : Fin m => r ((i : ℕ) + 1)) =
        symmToeplitz m r *ᵥ (-(exchange m *ᵥ fun i : Fin m => sol r m i)) := by
      rw [mulVec_neg, hEy, neg_neg]
    rw [this, mulVec_mulVec, nonsing_inv_mul _ hdetA, one_mulVec]
  have hB11 : (symmToeplitz (m + 1) r)⁻¹.submatrix Fin.castSucc Fin.castSucc =
      (symmToeplitz m r)⁻¹ *
        (symmToeplitz m r * (symmToeplitz (m + 1) r)⁻¹.submatrix Fin.castSucc Fin.castSucc) := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdetA, Matrix.one_mul]
  have hvm : ∀ u : Fin m → K, (symmToeplitz m r)⁻¹ * vecMulVec u (lastCol r m) =
      vecMulVec ((symmToeplitz m r)⁻¹ *ᵥ u) (lastCol r m) := by
    intro u
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, sum_mul, mul_assoc]
  have hv : (exchange m *ᵥ fun i : Fin m => sol r m i) = (gamma r m)⁻¹ • lastCol r m := by
    rw [lastCol, smul_smul, inv_mul_cancel₀ hγ, one_smul]
  rw [hB11, hAB, Matrix.mul_sub, Matrix.mul_one, hvm, hAinv, hv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Equation (4.7.5)** of [golub2013matrix], §4.7.4. Let $K$ be a field, let
$r : \mathbb{N} \to K$ with $r_0 = 1$, let $\beta_j \neq 0$ for every $j \le m$, and let
$B = T_{m+1}^{-1}$. For an index $i < m$ write $\bar i = m - 1 - i$. Then for all $i, j < m$,
$$b_{ij} = b_{\bar j \bar i} + \frac{v_i v_j - v_{\bar j} v_{\bar i}}{\gamma},$$
with $\gamma$ and $v$ as in `Trench.inv_symmToeplitz_last`. So the entries of $T_{m+1}^{-1}$
above its last row are determined by the entries further down its persymmetric image.

Indices start at $0$: the book's $b_{n-j, n-i}$ is the entry $(\bar j, \bar i)$ here, and
$\bar i$ is `Fin.rev i`. -/
theorem inv_symmToeplitz_apply_succ (hr : r 0 = 1) {m : ℕ} (hβ : ∀ j < m + 1, beta r j ≠ 0)
    (i j : Fin m) :
    (symmToeplitz (m + 1) r)⁻¹ (Fin.castSucc i) (Fin.castSucc j) =
      (symmToeplitz (m + 1) r)⁻¹ (Fin.castSucc (Fin.rev j)) (Fin.castSucc (Fin.rev i)) +
        (lastCol r m i * lastCol r m j - lastCol r m (Fin.rev j) * lastCol r m (Fin.rev i)) /
          gamma r m := by
  have h := inv_symmToeplitz_eq hr hβ
  have e : ∀ a b : Fin m, (symmToeplitz (m + 1) r)⁻¹ (Fin.castSucc a) (Fin.castSucc b) =
      (symmToeplitz m r)⁻¹ a b + (gamma r m)⁻¹ * (lastCol r m a * lastCol r m b) := by
    intro a b
    have := congrFun (congrFun h a) b
    simpa [vecMulVec_apply] using this
  rw [e, e, (isPersymmetric_symmToeplitz m r).inv i j, div_eq_mul_inv]
  ring

end Trench

/-! ### Ordered fields: the sums of the solutions -/

namespace Durbin

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : ℕ → K}

/-- Over a linearly ordered field, the triangle inequality gives the companion of
`Durbin.sum_sol_add_one`: for every $k$,
$$1 + \sum_{i < k} |y^{(k)}_i| \le \prod_{j < k} (1 + |\alpha_j|).$$
-/
theorem one_add_sum_abs_sol_le (k : ℕ) :
    1 + ∑ i ∈ range k, |sol r k i| ≤ ∏ j ∈ range k, (1 + |alpha r j|) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sol_succ_self, prod_range_succ]
    have h1 : ∑ i ∈ range k, |sol r (k + 1) i| ≤
        ∑ i ∈ range k, |sol r k i| + |alpha r k| * ∑ i ∈ range k, |sol r k i| := by
      calc ∑ i ∈ range k, |sol r (k + 1) i|
          ≤ ∑ i ∈ range k, (|sol r k i| + |alpha r k| * |sol r k (k - 1 - i)|) :=
            sum_le_sum fun i hi => by
              rw [sol_succ, ite_eq_left (mem_range.mp hi), ← abs_mul]
              exact abs_add_le _ _
        _ = _ := by
            rw [sum_add_distrib, ← mul_sum, sum_range_reflect (fun i => |sol r k i|) k]
    calc 1 + (∑ i ∈ range k, |sol r (k + 1) i| + |alpha r k|)
        ≤ (1 + ∑ i ∈ range k, |sol r k i|) * (1 + |alpha r k|) := by
          nlinarith [abs_nonneg (alpha r k)]
      _ ≤ (∏ j ∈ range k, (1 + |alpha r j|)) * (1 + |alpha r k|) :=
        mul_le_mul_of_nonneg_right ih (by positivity)

/-- **Equation (4.7.7)** of [golub2013matrix], §4.7.6. Let $K$ be a linearly ordered field. If the
reflection coefficients $\alpha_0, \dots, \alpha_{k-1}$ are nonnegative, then
$$\sum_{i < k} |y^{(k)}_i| = \prod_{j < k} (1 + \alpha_j) - 1.$$
-/
theorem sum_abs_sol_eq {k : ℕ} (h : ∀ j < k, 0 ≤ alpha r j) :
    ∑ i ∈ range k, |sol r k i| = ∏ j ∈ range k, (1 + alpha r j) - 1 := by
  have hnn : ∀ i, 0 ≤ sol r k i := by
    induction k with
    | zero => intro i; exact le_rfl
    | succ k ih =>
      have ih := ih fun j hj => h j (by omega)
      intro i
      rw [sol_succ]
      split_ifs
      · exact add_nonneg (ih i) (mul_nonneg (h k (by omega)) (ih _))
      · exact h k (by omega)
      · exact le_rfl
  rw [← sum_sol_add_one, add_sub_cancel_left]
  exact sum_congr rfl fun i _ => abs_of_nonneg (hnn i)

end Durbin

/-! ### Positive definite real Toeplitz matrices -/

namespace Durbin

open Trench

variable {r : ℕ → ℝ}

/-- **The $\beta_k$ of a positive definite Toeplitz matrix are positive** ([golub2013matrix],
§4.7.3). Let $r : \mathbb{N} \to \mathbb{R}$ with $r_0 = 1$, and let $T_n$ be positive definite.
Then $\beta_k > 0$ for every $k < n$.

The book says "the denominator is positive because $T_{k+1}$ is positive definite". The number
$\beta_k$ is the value of the quadratic form of $T_n$ at
$(\mathcal{E}_k y^{(k)}, 1, 0, \dots, 0)$. -/
theorem beta_pos (hr : r 0 = 1) {n : ℕ} (hT : (symmToeplitz n r).PosDef) :
    ∀ k < n, 0 < beta r k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hβ : ∀ j < k, beta r j ≠ 0 := fun j hj => (ih j hj (by omega)).ne'
  set x : Fin n → ℝ := fun i => revSol r k i with hxdef
  have hx : x ≠ 0 := fun h => by
    have := congrFun h ⟨k, hk⟩
    simp [x] at this
  have hq : star x ⬝ᵥ (symmToeplitz n r *ᵥ x) = beta r k := by
    rw [star_trivial, dotProduct_comm, dotProduct]
    have h1 : ∀ i : Fin n, (symmToeplitz n r *ᵥ x) i * x i =
        (∑ j ∈ range n, r ((i : ℤ) - j).natAbs * revSol r k j) * revSol r k i :=
      fun i => by rw [symmToeplitz_mulVec_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i,
      Fin.sum_univ_eq_sum_range (fun i => (∑ j ∈ range n, r ((i : ℤ) - j).natAbs *
        revSol r k j) * revSol r k i) n, sum_mul_revSol hk]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [sum_mul_revSol hk, sum_symmToeplitz_revSol hr hβ i
        (by have := mem_range.mp hi; omega)]]
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq' (range (k + 1)) k, ite_eq_left (self_mem_range_succ k), revSol_self, mul_one]
  rw [← hq]
  exact hT.dotProduct_mulVec_pos hx

/-- **The reflection coefficients of a positive definite Toeplitz matrix** ([golub2013matrix],
§4.7.6). Let $r : \mathbb{N} \to \mathbb{R}$ with $r_0 = 1$, and let $T_n$ be positive definite.
Then $|\alpha_k| < 1$ for every $k$ with $k + 1 < n$.

The book says "in exact arithmetic these scalars satisfy $|\alpha_k| < 1$". -/
theorem abs_alpha_lt_one (hr : r 0 = 1) {n : ℕ} (hT : (symmToeplitz n r).PosDef) {k : ℕ}
    (hk : k + 1 < n) : |alpha r k| < 1 := by
  have h0 := beta_pos hr hT k (by omega)
  have h1 := beta_pos hr hT (k + 1) hk
  rw [beta_succ h0.ne'] at h1
  have : 0 < 1 - alpha r k ^ 2 := pos_of_mul_pos_left h1 h0.le
  rw [← sq_lt_one_iff_abs_lt_one]
  linarith

/-- **Positive definiteness of a symmetric Toeplitz matrix by Durbin's recurrence**
([golub2013matrix], §4.7.3 and §4.7.7). Let $r : \mathbb{N} \to \mathbb{R}$ with $r_0 = 1$. Then
$T_n$ is positive definite if and only if $\beta_k > 0$ for every $k < n$.

The proof uses the congruence $U^T T_n U = \operatorname{diag}(\beta)$ with $U$ unit upper
triangular. -/
theorem posDef_symmToeplitz_iff (hr : r 0 = 1) {n : ℕ} :
    (symmToeplitz n r).PosDef ↔ ∀ k < n, 0 < beta r k := by
  refine ⟨beta_pos hr, fun h => ?_⟩
  have hU : IsUnit (unitUpper r n) :=
    (isUnit_iff_isUnit_det _).mpr (by rw [det_unitUpper]; exact isUnit_one)
  rw [← Matrix.IsUnit.posDef_star_left_conjugate_iff hU, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial,
    transpose_mul_mul_eq_diagonal hr fun j hj => (h j (by omega)).ne', posDef_diagonal_iff]
  exact fun k => h k k.isLt

/-- **The lower bounds of (4.7.6)** of [golub2013matrix], §4.7.6. Let
$r : \mathbb{N} \to \mathbb{R}$ with $r_0 = 1$, let $T_{m+1}$ be positive definite, and let
$\alpha_j$ be its reflection coefficients. Then
$$\max\Bigl\{\frac{1}{\prod_{j < m} (1 - \alpha_j^2)}, \frac{1}{\prod_{j < m} (1 -
  \alpha_j)}\Bigr\} \le \|T_{m+1}^{-1}\|_1.$$

The book prints both bounds with an extra factor $1 / (n - 1)$; the statement here is stronger.
The norm $\|\cdot\|_1$ is `Matrix.lpOpNorm 1`, the norm induced by the vector $1$-norm. The last
column of $T_{m+1}^{-1}$ is $\gamma (\mathcal{E} y, 1)$ with
$\gamma = 1 / \prod_j (1 - \alpha_j^2)$, and its absolute sum is at least $\gamma$ and at least
$\gamma \, |1 + \sum_i y_i| = \gamma \prod_j (1 + \alpha_j)$. -/
theorem max_inv_prod_le_lpOpNorm_one_inv (hr : r 0 = 1) {m : ℕ}
    (hT : (symmToeplitz (m + 1) r).PosDef) :
    max (1 / ∏ j ∈ range m, (1 - alpha r j ^ 2)) (1 / ∏ j ∈ range m, (1 - alpha r j)) ≤
      lpOpNorm 1 (symmToeplitz (m + 1) r)⁻¹ := by
  have hβpos := beta_pos hr hT
  have hβ : ∀ j < m + 1, beta r j ≠ 0 := fun j hj => (hβpos j hj).ne'
  have hα : ∀ j < m, |alpha r j| < 1 := fun j hj => abs_alpha_lt_one hr hT (by omega)
  have hcol := sum_norm_le_lpOpNorm_one (symmToeplitz (m + 1) r)⁻¹ (Fin.last m)
  rw [Fin.sum_univ_castSucc] at hcol
  have e : ∀ i, (symmToeplitz (m + 1) r)⁻¹ i (Fin.last m) =
      Fin.snoc (α := fun _ => ℝ) (lastCol r m) (gamma r m) i :=
    fun i => congrFun (inv_symmToeplitz_last hr hβ) i
  simp only [e, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs] at hcol
  have hγpos : 0 < gamma r m := one_div_pos.mpr (hβpos m (by omega))
  have hsum : ∑ i : Fin m, |lastCol r m i| = gamma r m * ∑ i ∈ range m, |sol r m i| := by
    simp only [lastCol, Pi.smul_apply, exchange_mulVec_apply, smul_eq_mul, abs_mul,
      abs_of_pos hγpos, ← mul_sum]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => |sol r m i|) m]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  rw [hsum, abs_of_pos hγpos] at hcol
  have hSnn : 0 ≤ ∑ i ∈ range m, |sol r m i| := sum_nonneg fun i _ => abs_nonneg _
  have hγ : gamma r m = 1 / ∏ j ∈ range m, (1 - alpha r j ^ 2) := by
    rw [gamma, beta_eq_prod fun j hj => hβ j (by omega)]
  have hS : ∏ j ∈ range m, (1 + alpha r j) ≤ 1 + ∑ i ∈ range m, |sol r m i| := by
    rw [← sum_sol_add_one]
    exact (add_le_add_iff_left 1).mpr ((le_abs_self _).trans (abs_sum_le_sum_abs _ _))
  refine max_le ?_ ?_
  · rw [← hγ]
    nlinarith
  · have hQ : 0 < ∏ j ∈ range m, (1 + alpha r j) :=
      prod_pos fun j hj => by have := hα j (mem_range.mp hj); rw [abs_lt] at this; linarith
    have hP : 0 < ∏ j ∈ range m, (1 - alpha r j) :=
      prod_pos fun j hj => by have := hα j (mem_range.mp hj); rw [abs_lt] at this; linarith
    have hprod : ∏ j ∈ range m, (1 - alpha r j ^ 2) =
        (∏ j ∈ range m, (1 - alpha r j)) * ∏ j ∈ range m, (1 + alpha r j) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by ring
    have h1 : 1 / ∏ j ∈ range m, (1 - alpha r j) = gamma r m * ∏ j ∈ range m, (1 + alpha r j) := by
      rw [hγ, hprod]
      field_simp
    rw [h1]
    nlinarith

/-! ### Cybenko's upper bound -/

/-- The truncated $\ell^1$ norms of $p_k$ are bounded: for all $k$ and $l$,
$$\sum_{m \le l} |[z^m] \, p_k| \le \prod_{j < k} (1 + |\alpha_j|),$$
where $[z^m] \, p_k$ is the coefficient of $z^m$ in the Szegő polynomial $p_k$. -/
theorem sum_abs_fwdSol_le (k l : ℕ) :
    ∑ m ∈ range (l + 1), |fwdSol r k m| ≤ ∏ j ∈ range k, (1 + |alpha r j|) := by
  calc ∑ m ∈ range (l + 1), |fwdSol r k m|
      ≤ ∑ m ∈ range (l + k + 1), |fwdSol r k m| :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun _ _ _ => abs_nonneg _
    _ = ∑ m ∈ range (k + 1), |fwdSol r k m| := by
        refine (sum_subset (range_subset_range.mpr (by omega)) fun m _ hm => ?_).symm
        rw [fwdSol_of_lt (by simp only [mem_range] at hm; omega), abs_zero]
    _ = 1 + ∑ i ∈ range k, |sol r k i| := by
        rw [sum_range_succ', fwdSol, ite_eq_left rfl, abs_one, add_comm]
        congr 1
    _ ≤ _ := one_add_sum_abs_sol_le k

/-- The row sums of the matrix of reversed solutions in the form that the induction needs: $\sum_{k
\le N} |v^{(k)}_l| \le 1 + \sum_{j < N} |\alpha_j| \sum_{m \le l} |[z^m] \, p_j|$, where
$v^{(k)} = (\mathcal{E}_k y^{(k)}, 1)$. -/
private theorem sum_abs_revSol_le_aux (N l : ℕ) :
    ∑ k ∈ range (N + 1), |revSol r k l| ≤
      1 + ∑ j ∈ range N, |alpha r j| * ∑ m ∈ range (l + 1), |fwdSol r j m| := by
  induction N generalizing l with
  | zero =>
    rw [sum_range_one, range_zero, sum_empty, add_zero, revSol]
    split_ifs <;> simp
  | succ N ih =>
    rw [sum_range_succ']
    have hk : ∀ k, |revSol r (k + 1) l| ≤
        |if l = 0 then 0 else revSol r k (l - 1)| + |alpha r k| * |fwdSol r k l| := fun k => by
      rw [revSol_succ, ← abs_mul]
      exact abs_add_le _ _
    have hsum := sum_le_sum fun k (_ : k ∈ range (N + 1)) => hk k
    rw [sum_add_distrib] at hsum
    have hnn : ∀ j, 0 ≤ |alpha r j| * ∑ m ∈ range (l + 1), |fwdSol r j m| :=
      fun j => mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp only [ite_true, abs_zero, sum_const_zero, zero_add] at hsum
      rw [revSol_self]
      simp only [zero_add, sum_range_one, abs_one] at hsum ⊢
      linarith
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at hsum
      rw [revSol_of_lt (by omega), abs_zero, add_zero]
      have ih' := ih l'
      have hsplit : ∑ j ∈ range (N + 1), |alpha r j| * ∑ m ∈ range (l' + 1 + 1), |fwdSol r j m| =
          ∑ j ∈ range (N + 1), |alpha r j| * ∑ m ∈ range (l' + 1), |fwdSol r j m| +
            ∑ j ∈ range (N + 1), |alpha r j| * |fwdSol r j (l' + 1)| := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [sum_range_succ, mul_add]
      have hmono : ∑ j ∈ range N, |alpha r j| * ∑ m ∈ range (l' + 1), |fwdSol r j m| ≤
          ∑ j ∈ range (N + 1), |alpha r j| * ∑ m ∈ range (l' + 1), |fwdSol r j m| :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun j _ _ =>
          mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      rw [hsplit]
      linarith

/-- **The row sums of $U$**, the main estimate behind Cybenko's bound. For all $N$ and $l$, the
entries $l$ of the reversed solutions $v^{(k)} = (\mathcal{E}_k y^{(k)}, 1)$, $k \le N$, satisfy
$$\sum_{k \le N} |v^{(k)}_l| \le \prod_{j < N} (1 + |\alpha_j|).$$
-/
theorem sum_abs_revSol_le (N l : ℕ) :
    ∑ k ∈ range (N + 1), |revSol r k l| ≤ ∏ j ∈ range N, (1 + |alpha r j|) := by
  refine (sum_abs_revSol_le_aux N l).trans ?_
  rw [prod_one_add_ordered]
  gcongr with j hj
  rw [show {i ∈ range N | i < j} = range j by
    ext i
    simp only [mem_filter, mem_range] at hj ⊢
    omega]
  exact sum_abs_fwdSol_le j l

/-- The column sums of $U$: for $k < n$, $\sum_{i < n} |v^{(k)}_i| \le \prod_{j < k} (1 +
|\alpha_j|)$, where $v^{(k)} = (\mathcal{E}_k y^{(k)}, 1)$.
-/
private theorem sum_abs_revSol_col_le {k n : ℕ} (hk : k < n) :
    ∑ i ∈ range n, |revSol r k i| ≤ ∏ j ∈ range k, (1 + |alpha r j|) := by
  have h1 : ∑ i ∈ range n, |revSol r k i| = ∑ i ∈ range (k + 1), |revSol r k i| := by
    refine (sum_subset (range_subset_range.mpr (by omega)) fun i _ hi => ?_).symm
    rw [revSol_of_lt (by simp only [mem_range] at hi; omega), abs_zero]
  rw [h1, sum_range_succ, revSol_self, abs_one]
  have h2 : ∑ i ∈ range k, |revSol r k i| = ∑ i ∈ range k, |sol r k i| := by
    rw [← sum_range_reflect (fun i => |sol r k i|) k]
    exact sum_congr rfl fun i hi => by rw [revSol, ite_eq_left (mem_range.mp hi)]
  rw [h2, add_comm]
  exact one_add_sum_abs_sol_le k

/-- **Cybenko's upper bound (4.7.6)** ([golub2013matrix], §4.7.6, where it is quoted without proof;
Cybenko 1980). Let $r : \mathbb{N} \to \mathbb{R}$ with $r_0 = 1$, let $T_{m+1}$ be positive
definite, and let $\alpha_j$ be its reflection coefficients. Then
$$\|T_{m+1}^{-1}\|_1 \le \prod_{j < m} \frac{1 + |\alpha_j|}{1 - |\alpha_j|}.$$

The norm $\|\cdot\|_1$ is `Matrix.lpOpNorm 1`. The proof uses
$T^{-1} = U \operatorname{diag}(\beta)^{-1} U^T$ (`Durbin.inv_symmToeplitz_eq_mul`). The columns
of $U$ have absolute sums at most $\prod_{j < k} (1 + |\alpha_j|)$, and its rows at most
$\prod_{j < m} (1 + |\alpha_j|)$ (`Durbin.sum_abs_revSol_le`, from the Szegő recursion
`Durbin.revSol_succ`). Finally $\prod_{j < k} (1 + |\alpha_j|) / \beta_k \le \prod_{j < m} 1 /
(1 - |\alpha_j|)$. -/
theorem lpOpNorm_one_inv_le (hr : r 0 = 1) {m : ℕ} (hT : (symmToeplitz (m + 1) r).PosDef) :
    lpOpNorm 1 (symmToeplitz (m + 1) r)⁻¹ ≤
      ∏ j ∈ range m, (1 + |alpha r j|) / (1 - |alpha r j|) := by
  have hβpos := beta_pos hr hT
  have hβ : ∀ j < m + 1, beta r j ≠ 0 := fun j hj => (hβpos j hj).ne'
  have hα : ∀ j < m, |alpha r j| < 1 := fun j hj => abs_alpha_lt_one hr hT (by omega)
  have hpos : ∀ j < m, 0 < 1 - |alpha r j| := fun j hj => by linarith [hα j hj]
  have hinv := inv_symmToeplitz_eq_mul hr hβ
  -- the constants
  have hQk : ∀ k ≤ m, (∏ j ∈ range k, (1 + |alpha r j|)) * (beta r k)⁻¹ ≤
      ∏ j ∈ range m, (1 - |alpha r j|)⁻¹ := by
    intro k hk
    have hβk : beta r k =
        (∏ j ∈ range k, (1 - |alpha r j|)) * ∏ j ∈ range k, (1 + |alpha r j|) := by
      rw [beta_eq_prod fun j hj => hβ j (by omega), ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by rw [← sq_abs]; ring
    have hPk : 0 < ∏ j ∈ range k, (1 + |alpha r j|) := prod_pos fun j _ => by positivity
    have hPM : (∏ j ∈ range k, (1 + |alpha r j|)) *
        ((∏ j ∈ range k, (1 - |alpha r j|)) * ∏ j ∈ range k, (1 + |alpha r j|))⁻¹ =
          (∏ j ∈ range k, (1 - |alpha r j|))⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hPk.ne', mul_one]
    rw [hβk, hPM, ← prod_inv_distrib]
    refine prod_le_prod_of_subset_of_one_le₀ (range_subset_range.mpr hk)
      (fun j hj => (inv_pos.mpr (hpos j (by have := mem_range.mp hj; omega))).le)
      fun j hj _ => ?_
    have := hpos j (mem_range.mp hj)
    exact (one_le_inv₀ this).mpr (by linarith [abs_nonneg (alpha r j)])
  have hQ : 0 ≤ ∏ j ∈ range m, (1 - |alpha r j|)⁻¹ :=
    prod_nonneg fun j hj => (inv_pos.mpr (hpos j (mem_range.mp hj))).le
  have hfinal : (∏ j ∈ range m, (1 - |alpha r j|)⁻¹) * ∏ j ∈ range m, (1 + |alpha r j|) =
      ∏ j ∈ range m, (1 + |alpha r j|) / (1 - |alpha r j|) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_comm]
  rw [← hfinal]
  refine lpOpNorm_one_le_of_forall_sum_le (mul_nonneg hQ (prod_nonneg fun j _ => by positivity))
    fun l => ?_
  -- the column `l` of `T⁻¹`
  have hentry : ∀ i, ‖(symmToeplitz (m + 1) r)⁻¹ i l‖ ≤
      ∑ k : Fin (m + 1), |revSol r k i| * (beta r k)⁻¹ * |revSol r k l| := by
    intro i
    rw [hinv, Matrix.mul_apply, Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    rw [mul_diagonal, transpose_apply, abs_mul, abs_mul, abs_inv, abs_of_pos (hβpos k k.isLt)]
    rfl
  calc ∑ i, ‖(symmToeplitz (m + 1) r)⁻¹ i l‖
      ≤ ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), |revSol r k i| * (beta r k)⁻¹ * |revSol r k l| :=
        sum_le_sum fun i _ => hentry i
    _ = ∑ k : Fin (m + 1), (∑ i : Fin (m + 1), |revSol r k i|) * (beta r k)⁻¹ *
          |revSol r k l| := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [sum_mul, sum_mul]
    _ ≤ ∑ k : Fin (m + 1), (∏ j ∈ range m, (1 - |alpha r j|)⁻¹) * |revSol r k l| := by
        refine sum_le_sum fun k _ => ?_
        have hcol : ∑ i : Fin (m + 1), |revSol r k i| ≤ ∏ j ∈ range k, (1 + |alpha r j|) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => |revSol r k i|) (m + 1)]
          exact sum_abs_revSol_col_le k.isLt
        have hβinv : 0 ≤ (beta r k)⁻¹ := (inv_pos.mpr (hβpos k k.isLt)).le
        calc (∑ i : Fin (m + 1), |revSol r k i|) * (beta r k)⁻¹ * |revSol r k l|
            ≤ (∏ j ∈ range k, (1 + |alpha r j|)) * (beta r k)⁻¹ * |revSol r k l| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcol hβinv) (abs_nonneg _)
          _ ≤ (∏ j ∈ range m, (1 - |alpha r j|)⁻¹) * |revSol r k l| :=
              mul_le_mul_of_nonneg_right (hQk k (by have := k.isLt; omega)) (abs_nonneg _)
    _ = (∏ j ∈ range m, (1 - |alpha r j|)⁻¹) * ∑ k ∈ range (m + 1), |revSol r k l| := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => |revSol r k l|) (m + 1)]
    _ ≤ (∏ j ∈ range m, (1 - |alpha r j|)⁻¹) * ∏ j ∈ range m, (1 + |alpha r j|) :=
        mul_le_mul_of_nonneg_left (sum_abs_revSol_le m l) hQ

end Durbin
