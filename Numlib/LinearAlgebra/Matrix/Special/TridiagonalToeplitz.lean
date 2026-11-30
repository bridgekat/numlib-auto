/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.LinearAlgebra.Matrix`, beside `Mathlib.LinearAlgebra.Matrix.Circulant`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Numlib.Analysis.Matrix.SpectralNorm
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.SpecialFunctions.Trigonometric.CosSum
import Numlib.LinearAlgebra.Matrix.Special.Hessenberg
import Numlib.LinearAlgebra.Matrix.Special.MMatrix

/-!
# The symmetric tridiagonal Toeplitz matrix and its discrete sine eigenbasis

For real numbers $a$ and $b$, the matrix $\operatorname{tridiag}(a, b, a)$ is the $n \times n$ real
matrix with $b$ on the diagonal, $a$ on the two off-diagonals and $0$ elsewhere. For every $a$ and
$b$ it is diagonalized by the **discrete sine vectors** $q_k$, $k = 0, \dots, n - 1$, with entries
$(q_k)_j = \sin((j + 1) \theta_k)$ at the angles $\theta_k = (k + 1)\pi / (n + 1)$; the eigenvalue
of $q_k$ is $b + 2 a \cos \theta_k$. The whole argument is the identity $\sin((j - 1)\theta) +
\sin((j + 1)\theta) = 2 \cos \theta \sin(j\theta)$ at $\theta = \theta_k$. In the first and the last
row the missing neighbour is supplied by the boundary values $\sin 0 = 0$ and
$\sin((n + 1)\theta_k) = 0$; this is why the sine vectors are the eigenvectors of a *tridiagonal*
Toeplitz matrix. The sine vectors are pairwise orthogonal with squared length $(n + 1)/2$, so they
give an orthonormal eigenbasis; the spectrum consists of exactly the $n$ numbers
$b + 2 a \cos \theta_k$, and the quadratic form lies between $b - 2|a| \cos(\pi/(n+1))$ and
$b + 2|a| \cos(\pi/(n+1))$.

For the model Laplacian $T = \operatorname{tridiag}(-1, 2, -1)$ the module also gives positive
definiteness, the explicit inverse (the discrete Green's function $(T^{-1})_{jk} = (\min(j, k) +
1)(n - \max(j, k))/(n + 1)$), the comparison vector $w_j = (j + 1)(n - j)/2$ with
$T w = \mathbf{1}$, the M-matrix property, and the spectral condition number
$\cot^2(\pi/(2(n + 1)))$. Further sections treat the sine and cosine vectors at an arbitrary angle
and the second-difference matrices of [golub2013matrix], §4.8, the corner-modified matrices
$Y_{\gamma,\delta}$ of [golub2013matrix], §12.1.7, with their DCT-II eigenvectors, and the general
matrix $\operatorname{tridiag}(a, b, c)$. This is the model problem of [saad2003iterative], §2.2.3
and §2.2.6, and of [kress1998numerical], §4.

## Main definitions

* `Matrix.symmTridiagonalToeplitz`: the matrix $\operatorname{tridiag}(a, b, a)$.
* `Matrix.sineVec`: the discrete sine vector $q_k$.
* `Matrix.sineOrthonormalBasis`: the normalized vectors $\sqrt{2/(n+1)} \, q_k$, an orthonormal
  basis of $\mathbb{R}^n$.
* `Matrix.sinAngleVec`, `Matrix.cosAngleVec`: the vectors $s(\theta)$ and $c(\theta)$ of
  [golub2013matrix] (4.8.15).
* `Matrix.secondDifferenceDN`, `Matrix.secondDifferenceNN`, `Matrix.secondDifferencePeriodic`: the
  second-difference matrices of [golub2013matrix] (4.8.8)–(4.8.10).
* `Matrix.cornerTridiagonal`, `Matrix.cosineIIVec`: the matrix $Y_{\gamma,\delta}$ of
  [golub2013matrix] (12.1.7) and the DCT-II vectors.
* `Matrix.tridiagonalToeplitz`: the matrix $\operatorname{tridiag}(a, b, c)$.

## Main results

* `Matrix.symmTridiagonalToeplitz_mulVec_sineVec`: $\operatorname{tridiag}(a, b, a) \, q_k = (b + 2
  a \cos \theta_k) \, q_k$.
* `Matrix.dotProduct_sineVec`: $q_k \cdot q_l = (n + 1)/2$ if $k = l$, and $0$ otherwise.
* `Matrix.symmTridiagonalToeplitz_hasEigenvalue_iff`: the eigenvalues of
  $\operatorname{tridiag}(a, b, a)$ are exactly the numbers $b + 2 a \cos \theta_k$.
* `Matrix.isSymmetricBoundedBy_symmTridiagonalToeplitz`: the quadratic form of
  $\operatorname{tridiag}(a, b, a)$ lies between $(b - 2|a| \cos(\pi/(n+1))) \|x\|^2$ and
  $(b + 2|a| \cos(\pi/(n+1))) \|x\|^2$.
* `Matrix.posDef_symmTridiagonalToeplitz_neg_one_two`: the model Laplacian is positive definite.
* `Matrix.symmTridiagonalToeplitz_mulVec_sinAngleVec`,
  `Matrix.symmTridiagonalToeplitz_mulVec_cosAngleVec`: the identities (4.8.16) and (4.8.17) of
  [golub2013matrix] for the sine and cosine vectors at any angle.
* `Matrix.inv_symmTridiagonalToeplitz_neg_one_two_apply`: the inverse of the model Laplacian is the
  discrete Green's function.
* `Matrix.isMMatrix_symmTridiagonalToeplitz_neg_one_two`: the model Laplacian is an M-matrix.
* `Matrix.condNumber_symmTridiagonalToeplitz_neg_one_two`: the spectral condition number of the
  model Laplacian is $\cot^2(\pi/(2(n + 1)))$.
* `Matrix.cornerTridiagonal_one_one_mulVec_cosineIIVec`, `Matrix.dotProduct_cosineIIVec`: the DCT-II
  vectors are mutually orthogonal eigenvectors of $Y_{1,1}$.
* `Matrix.tridiagonalToeplitz_hasEigenvalue_iff`: if $a c \ge 0$, the eigenvalues of
  $\operatorname{tridiag}(a, b, c)$ are exactly the numbers $b + 2 \sqrt{ac} \cos \theta_k$.

## Implementation notes

* Indices of vectors and matrices start at $0$: a vector is $v = (v_0, \dots, v_{n-1})$. The unit
  vectors follow [golub2013matrix] and are numbered from $1$: $e_1$ is `Pi.single 0 1` and $e_n$ is
  `Pi.single ⟨n - 1, _⟩ 1`.
* The eigenvalue statements are about `Matrix.toEuclideanLin` of the matrix, and the spectral norm
  is the operator norm of the scoped instances `Matrix.Norms.L2Operator`.
* The module does not treat differential equations: the fact that these matrices discretize $-u''$
  is not stated here. The two-dimensional five-point Laplacian is the Kronecker sum of two of these
  matrices, in `Numlib.LinearAlgebra.Matrix.KroneckerSum`. The eigenvector matrices of the
  second-difference matrices (DST-II, DCT-I and the discrete Fourier transform) are in
  `Numlib.Analysis.Fourier.Transform.SineCosineTransform` and
  `Numlib.Analysis.Fourier.Finite.Circulant`.
-/

open Finset
open scoped Real Matrix

namespace Matrix

variable {n : ℕ} (a b : ℝ)

/-! ### The matrix -/

/-- The **symmetric tridiagonal Toeplitz matrix** $\operatorname{tridiag}(a, b, a)$: the
$n \times n$ real matrix with entries
$$t_{ij} = \begin{cases} b & \text{if } i = j, \\ a & \text{if } |i - j| = 1, \\ 0 &
  \text{otherwise.} \end{cases}$$
-/
def symmTridiagonalToeplitz (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then b else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then a else 0

/-- The entries of $\operatorname{tridiag}(a, b, a)$: $b$ if $i = j$, $a$ if $i + 1 = j$ or
$j + 1 = i$, and $0$ otherwise. -/
theorem symmTridiagonalToeplitz_apply (i j : Fin n) :
    symmTridiagonalToeplitz n a b i j =
      if i = j then b else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then a else 0 := rfl

/-- The entries of $\operatorname{tridiag}(a, b, a)$, with the condition $i = j$ stated for the
indices as natural numbers. -/
theorem symmTridiagonalToeplitz_apply' (i j : Fin n) :
    symmTridiagonalToeplitz n a b i j =
      if (i : ℕ) = j then b else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then a else 0 := by
  rw [symmTridiagonalToeplitz_apply]
  simp only [Fin.ext_iff]

/-- The diagonal entries of $\operatorname{tridiag}(a, b, a)$ are $b$. -/
@[simp]
theorem symmTridiagonalToeplitz_apply_self (i : Fin n) :
    symmTridiagonalToeplitz n a b i i = b := by simp [symmTridiagonalToeplitz_apply]

/-- If $i + 1 = j$, then the entry $(i, j)$ of $\operatorname{tridiag}(a, b, a)$ is $a$. -/
theorem symmTridiagonalToeplitz_apply_succ {i j : Fin n} (h : (i : ℕ) + 1 = j) :
    symmTridiagonalToeplitz n a b i j = a := by
  rw [symmTridiagonalToeplitz_apply']
  split_ifs <;> first | rfl | (exfalso; omega)

/-- If $i + 1 < j$ or $j + 1 < i$, then the entry $(i, j)$ of $\operatorname{tridiag}(a, b, a)$ is
$0$. -/
theorem symmTridiagonalToeplitz_apply_of_one_lt {i j : Fin n}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : symmTridiagonalToeplitz n a b i j = 0 := by
  rw [symmTridiagonalToeplitz_apply']
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The matrix $\operatorname{tridiag}(a, b, a)$ is symmetric. -/
theorem symmTridiagonalToeplitz_isSymm : (symmTridiagonalToeplitz n a b).IsSymm := by
  ext i j
  rw [transpose_apply, symmTridiagonalToeplitz_apply', symmTridiagonalToeplitz_apply']
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The matrix $\operatorname{tridiag}(a, b, a)$ is Hermitian, since it is real and symmetric. -/
theorem symmTridiagonalToeplitz_isHermitian : (symmTridiagonalToeplitz n a b).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, star_trivial, symmTridiagonalToeplitz_apply',
    symmTridiagonalToeplitz_apply']
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The matrix $\operatorname{tridiag}(a, b, a)$ is tridiagonal in the sense of
`Matrix.IsTridiagonal`. -/
theorem symmTridiagonalToeplitz_isTridiagonal :
    (symmTridiagonalToeplitz n a b).IsTridiagonal := by
  rintro i j (⟨k, hjk, hki⟩ | ⟨k, hik, hkj⟩)
  · exact symmTridiagonalToeplitz_apply_of_one_lt a b
      (Or.inr (by have h1 : (j : ℕ) < k := hjk; have h2 : (k : ℕ) < i := hki; omega))
  · exact symmTridiagonalToeplitz_apply_of_one_lt a b
      (Or.inl (by have h1 : (i : ℕ) < k := hik; have h2 : (k : ℕ) < j := hkj; omega))

/-! ### The action on a vector -/

/-- The **zero padding** $\tilde v$ of a vector $v = (v_0, \dots, v_{n-1})$: the sequence on
$\mathbb{N}$ with $\tilde v_m = v_{m-1}$ for $1 \le m \le n$ and $\tilde v_m = 0$ for $m = 0$
and $m > n$.

With the padding, the three-term row of a tridiagonal matrix has the same form in the first, the
last and the interior rows: the padding supplies the missing neighbours. -/
def padZero (v : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => if h : m < n then v ⟨m, h⟩ else 0

/-- The zero padding vanishes at $0$: $\tilde v_0 = 0$. -/
@[simp]
theorem padZero_zero (v : Fin n → ℝ) : padZero v 0 = 0 := rfl

/-- The zero padding at $m + 1$ is $v_m$ if $m < n$, and $0$ otherwise. -/
theorem padZero_succ (v : Fin n → ℝ) (m : ℕ) :
    padZero v (m + 1) = if h : m < n then v ⟨m, h⟩ else 0 := rfl

/-- For every index $i$ of $v$, the zero padding at $i + 1$ is $v_i$. -/
@[simp]
theorem padZero_val_succ (v : Fin n → ℝ) (i : Fin n) :
    padZero v ((i : ℕ) + 1) = v i := by
  rw [padZero_succ, dite_eq_left i.isLt]

/-- The zero padding vanishes beyond $n$: $\tilde v_m = 0$ for $m > n$. -/
theorem padZero_of_lt (v : Fin n → ℝ) {m : ℕ} (hm : n < m) : padZero v m = 0 := by
  cases m with
  | zero => rfl
  | succ m => rw [padZero_succ, dite_eq_right (by omega)]

/-- For $c \in \mathbb{R}$ and $m \in \mathbb{N}$, the sum $\sum_{j : j = m} c v_j$ over the indices
of $v$ is $c \tilde v_{m+1}$. -/
theorem sum_ite_val_eq_mul_padZero (c : ℝ) (v : Fin n → ℝ) (m : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = m then c * v j else 0) = c * padZero v (m + 1) := by
  have h : ∀ j : Fin n, (if (j : ℕ) = m then c * v j else 0)
      = if (j : ℕ) = m then c * padZero v ((j : ℕ) + 1) else 0 := by
    intro j; rw [padZero_val_succ]
  rw [Finset.sum_congr rfl fun j _ => h j,
    Fin.sum_univ_eq_sum_range fun j => if j = m then c * padZero v (j + 1) else 0,
    Finset.sum_ite_eq' (Finset.range n) m fun j => c * padZero v (j + 1)]
  by_cases hm : m < n
  · rw [ite_eq_left (Finset.mem_range.2 hm)]
  · rw [ite_eq_right fun hmem => hm (Finset.mem_range.1 hmem), padZero_of_lt v (by omega),
      mul_zero]

/-- For $c \in \mathbb{R}$ and $m \in \mathbb{N}$, the sum $\sum_{j : j + 1 = m} c v_j$ over the
indices of $v$ is $c \tilde v_m$. -/
theorem sum_ite_val_add_one_eq_mul_padZero (c : ℝ) (v : Fin n → ℝ) (m : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) + 1 = m then c * v j else 0) = c * padZero v m := by
  cases m with
  | zero => simp
  | succ m =>
    have h : ∀ j : Fin n, ((j : ℕ) + 1 = m + 1) = ((j : ℕ) = m) := fun j => by simp
    simp only [h]
    exact sum_ite_val_eq_mul_padZero c v m

/-- The three-term row of $\operatorname{tridiag}(a, b, a)$. For a vector $v$ with zero padding
$\tilde v$ and every index $i$,
$$(\operatorname{tridiag}(a, b, a) \, v)_i = a \tilde v_i + b \tilde v_{i+1} + a \tilde
  v_{i+2}.$$
The formula is the same for the first, the last and the interior rows. -/
theorem symmTridiagonalToeplitz_mulVec_apply (v : Fin n → ℝ) (i : Fin n) :
    (symmTridiagonalToeplitz n a b *ᵥ v) i
      = a * padZero v (i : ℕ) + b * padZero v ((i : ℕ) + 1) + a * padZero v ((i : ℕ) + 2) := by
  have hsplit : ∀ j : Fin n, symmTridiagonalToeplitz n a b i j * v j
      = (if (j : ℕ) + 1 = (i : ℕ) then a * v j else 0)
        + (if (j : ℕ) = (i : ℕ) then b * v j else 0)
        + (if (j : ℕ) = (i : ℕ) + 1 then a * v j else 0) := by
    intro j
    rw [symmTridiagonalToeplitz_apply']
    split_ifs <;> first | (exfalso; omega) | ring
  rw [mulVec, dotProduct]
  simp only [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_val_add_one_eq_mul_padZero,
    sum_ite_val_eq_mul_padZero, sum_ite_val_eq_mul_padZero]

/-! ### The discrete sine vectors -/

/-- The **discrete sine vector** $q_k$ for $k = 0, \dots, n - 1$: the vector with entries
$$(q_k)_j = \sin\left(\frac{(j + 1)(k + 1)\pi}{n + 1}\right), \qquad j = 0, \dots, n - 1.$$
It is an eigenvector of every matrix $\operatorname{tridiag}(a, b, a)$
(`Matrix.symmTridiagonalToeplitz_mulVec_sineVec`). -/
noncomputable def sineVec (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun j => Real.sin (((j : ℕ) + 1) * (((k : ℕ) + 1) * π / (n + 1)))

/-- The entries of a discrete sine vector: $(q_k)_j = \sin((j + 1)(k + 1)\pi/(n + 1))$. -/
theorem sineVec_apply (k j : Fin n) :
    sineVec n k j = Real.sin (((j : ℕ) + 1) * (((k : ℕ) + 1) * π / (n + 1))) := rfl

/-- The angle $\theta_k = (k + 1)\pi/(n + 1)$ is positive. This is why every discrete sine vector is
nonzero. -/
theorem angle_pos (n : ℕ) (k : Fin n) : 0 < (((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1) := by
  positivity

/-- The angle $\theta_k = (k + 1)\pi/(n + 1)$ is less than $\pi$. This is why the $n$ eigenvalues
$b + 2 a \cos \theta_k$ are distinct when $a \neq 0$. -/
theorem angle_lt_pi (n : ℕ) (k : Fin n) : (((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1) < π := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk : ((k : ℕ) : ℝ) + 1 < (n : ℝ) + 1 := by
    have : ((k : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
    linarith
  rw [div_lt_iff₀ hn]
  nlinarith [Real.pi_pos]

/-- Distinct indices $k \neq l$ give distinct angles $\theta_k \neq \theta_l$. -/
private theorem angle_inj {k l : Fin n}
    (h : (((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)
      = (((l : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) : k = l := by
  have hc : π / ((n : ℝ) + 1) ≠ 0 := ne_of_gt (div_pos Real.pi_pos (by positivity))
  have h1 : (((k : ℕ) : ℝ) + 1) * (π / ((n : ℝ) + 1))
      = (((l : ℕ) : ℝ) + 1) * (π / ((n : ℝ) + 1)) := by
    rw [← mul_div_assoc, ← mul_div_assoc]; exact h
  have h3 : ((k : ℕ) : ℝ) = ((l : ℕ) : ℝ) := by
    have := mul_right_cancel₀ hc h1; linarith
  exact Fin.ext (by exact_mod_cast h3)

/-!
### Sine and cosine vectors at an arbitrary angle

At an arbitrary angle $\theta$ the sine and cosine vectors are eigenvectors of
$\operatorname{tridiag}(a, b, a)$ up to residuals in the first and the last row. The discrete sine
vector $q_k$ is the sine vector at $\theta_k$, the angle at which the residual vanishes.
-/

section AngleVec

/-- The **sine vector** at the angle $\theta \in \mathbb{R}$: the vector
$s(\theta) \in \mathbb{R}^n$ with entries $\sin((k + 1)\theta)$, $k = 0, \dots, n - 1$. This is
the vector $s(\theta) = (s_1, \dots, s_n)$, $s_k = \sin(k\theta)$, of [golub2013matrix]
(4.8.15). -/
noncomputable def sinAngleVec (n : ℕ) (θ : ℝ) : Fin n → ℝ :=
  fun k => Real.sin (((k : ℕ) + 1) * θ)

/-- The **cosine vector** at the angle $\theta \in \mathbb{R}$: the vector
$c(\theta) \in \mathbb{R}^n$ with entries $c_k = \cos(k\theta)$, $k = 0, \dots, n - 1$. This is
the vector $c(\theta) = (c_0, \dots, c_{n-1})$ of [golub2013matrix] (4.8.15). -/
noncomputable def cosAngleVec (n : ℕ) (θ : ℝ) : Fin n → ℝ :=
  fun k => Real.cos ((k : ℕ) * θ)

/-- The entry $k$ of the sine vector $s(\theta)$ is $\sin((k + 1)\theta)$. -/
theorem sinAngleVec_apply (θ : ℝ) (k : Fin n) :
    sinAngleVec n θ k = Real.sin (((k : ℕ) + 1) * θ) := rfl

/-- The entry $k$ of the cosine vector $c(\theta)$ is $\cos(k\theta)$. -/
theorem cosAngleVec_apply (θ : ℝ) (k : Fin n) : cosAngleVec n θ k = Real.cos ((k : ℕ) * θ) := rfl

/-- The discrete sine vector $q_k$ is the sine vector $s(\theta_k)$ at the angle
$\theta_k = (k + 1)\pi/(n + 1)$. -/
theorem sineVec_eq_sinAngleVec (k : Fin n) :
    sineVec n k = sinAngleVec n ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) := rfl

/-- If $v_j = g(j + 1)$ for every index $j$, for some $g : \mathbb{N} \to \mathbb{R}$, then the zero
padding of $v$ agrees with $g$ at $1, \dots, n$. -/
private theorem padZero_of_forall_eq {v : Fin n → ℝ} {g : ℕ → ℝ}
    (hv : ∀ j : Fin n, v j = g ((j : ℕ) + 1)) {m : ℕ} (hm0 : 0 < m) (hm : m ≤ n) :
    padZero v m = g m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [padZero_succ, dite_eq_left (by omega), hv]

/-- If $v_j = g(j + 1)$ for every index $j$, then $(\operatorname{tridiag}(a, b, a) \, v)_i$ is the
three-term row $a g(i) + b g(i + 1) + a g(i + 2)$, less the term $a g(0)$ in the first row and
the term $a g(n + 1)$ in the last row. -/
private theorem symmTridiagonalToeplitz_mulVec_apply_of_forall_eq {v : Fin n → ℝ} {g : ℕ → ℝ}
    (hv : ∀ j : Fin n, v j = g ((j : ℕ) + 1)) (i : Fin n) :
    (symmTridiagonalToeplitz n a b *ᵥ v) i
      = a * g i + b * g ((i : ℕ) + 1) + a * g ((i : ℕ) + 2)
        - (if (i : ℕ) = 0 then a * g i else 0)
        - (if (i : ℕ) + 1 = n then a * g ((i : ℕ) + 2) else 0) := by
  have hi := i.isLt
  have hA : padZero v (i : ℕ) = if (i : ℕ) = 0 then 0 else g i := by
    split_ifs with h
    · rw [h]
      rfl
    · exact padZero_of_forall_eq hv (by omega) (by omega)
  have hC : padZero v ((i : ℕ) + 2) = if (i : ℕ) + 1 = n then 0 else g ((i : ℕ) + 2) := by
    split_ifs with h
    · exact padZero_of_lt v (by omega)
    · exact padZero_of_forall_eq hv (by omega) (by omega)
  rw [symmTridiagonalToeplitz_mulVec_apply, hA, hC,
    padZero_of_forall_eq hv (by omega) (by omega)]
  split_ifs <;> ring

/-- The entry $i$ of the unit vector $e_n$ is $1$ if $i = n - 1$, and $0$ otherwise. -/
private theorem single_last_apply (hn : 0 < n) (i : Fin n) :
    (Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) i
      = if (i : ℕ) + 1 = n then 1 else 0 := by
  rw [Pi.single_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The entry $i$ of the unit vector $e_1$ is $1$ if $i = 0$, and $0$ otherwise. -/
private theorem single_first_apply (hn : 0 < n) (i : Fin n) :
    (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) i = if (i : ℕ) = 0 then 1 else 0 := by
  rw [Pi.single_apply]
  simp only [Fin.ext_iff]

/-- If $A = B - \theta$ and $C = B + \theta$, then $\sin A + \sin C = 2 \cos \theta \sin B$. -/
private theorem sin_add_sin_of_eq {θ A B C : ℝ} (hA : A = B - θ) (hC : C = B + θ) :
    Real.sin A + Real.sin C = 2 * Real.cos θ * Real.sin B := by
  rw [hA, hC, Real.sin_sub, Real.sin_add]
  ring

/-- If $A = B - \theta$ and $C = B + \theta$, then $\cos A + \cos C = 2 \cos \theta \cos B$. -/
private theorem cos_add_cos_of_eq {θ A B C : ℝ} (hA : A = B - θ) (hC : C = B + θ) :
    Real.cos A + Real.cos C = 2 * Real.cos θ * Real.cos B := by
  rw [hA, hC, Real.cos_sub, Real.cos_add]
  ring

/-- **The sine vector at any angle**, (4.8.16) of [golub2013matrix] for
$\operatorname{tridiag}(a, b, a)$. Let $n \ge 1$ and $\theta \in \mathbb{R}$. Then
$$\operatorname{tridiag}(a, b, a) \, s(\theta) = (b + 2 a \cos \theta) \, s(\theta) - a
  \sin((n + 1)\theta) \, e_n.$$

Row by row this is $\sin((k - 1)\theta) + \sin((k + 1)\theta) = 2 \cos \theta \sin(k\theta)$. In
the first row $\sin 0 = 0$ supplies the missing neighbour, and in the last row the residual
$\sin((n + 1)\theta)$ is left over. For $a = -1$ and $b = 2$ the factor is
$2 - 2 \cos \theta = 4 \sin^2(\theta/2)$. -/
theorem symmTridiagonalToeplitz_mulVec_sinAngleVec (hn : 0 < n) (θ : ℝ) :
    symmTridiagonalToeplitz n a b *ᵥ sinAngleVec n θ
      = (b + 2 * a * Real.cos θ) • sinAngleVec n θ
        - (a * Real.sin (((n : ℝ) + 1) * θ)) • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1 := by
  funext i
  rw [symmTridiagonalToeplitz_mulVec_apply_of_forall_eq a b (g := fun m => Real.sin (m * θ))
    (fun j => by rw [sinAngleVec_apply]; push_cast; ring_nf)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [single_last_apply hn, sinAngleVec_apply]
  have e1 : (if (i : ℕ) = 0 then a * Real.sin (((i : ℕ) : ℝ) * θ) else 0) = 0 := by
    split_ifs with h
    · simp [h]
    · rfl
  have e2 : (if (i : ℕ) + 1 = n then a * Real.sin ((((i : ℕ) + 2 : ℕ) : ℝ) * θ) else 0)
      = a * Real.sin (((n : ℝ) + 1) * θ) * (if (i : ℕ) + 1 = n then 1 else 0) := by
    split_ifs with h
    · have h' : (n : ℝ) = ((i : ℕ) : ℝ) + 1 := by exact_mod_cast h.symm
      rw [h']
      push_cast
      ring_nf
    · ring
  have eB : Real.sin ((((i : ℕ) + 1 : ℕ) : ℝ) * θ) = Real.sin ((((i : ℕ) : ℝ) + 1) * θ) := by
    push_cast
    ring_nf
  rw [e1, e2, eB]
  have key := sin_add_sin_of_eq (θ := θ) (A := ((i : ℕ) : ℝ) * θ)
    (B := (((i : ℕ) : ℝ) + 1) * θ) (C := (((i : ℕ) + 2 : ℕ) : ℝ) * θ)
    (by ring) (by push_cast; ring)
  linear_combination a * key

/-- **The cosine vector at any angle**, (4.8.17) of [golub2013matrix] for
$\operatorname{tridiag}(a, b, a)$. Let $n \ge 2$ and $\theta \in \mathbb{R}$. Then
$$\operatorname{tridiag}(a, b, a) \, c(\theta) = (b + 2 a \cos \theta) \, c(\theta) - a \cos
  \theta \, e_1 - a \cos(n\theta) \, e_n.$$

The first row misses the neighbour $c_{-1} = \cos \theta$, and the last row misses
$c_n = \cos(n\theta)$. -/
theorem symmTridiagonalToeplitz_mulVec_cosAngleVec (hn : 2 ≤ n) (θ : ℝ) :
    symmTridiagonalToeplitz n a b *ᵥ cosAngleVec n θ
      = (b + 2 * a * Real.cos θ) • cosAngleVec n θ
        - (a * Real.cos θ) • Pi.single (⟨0, by omega⟩ : Fin n) 1
        - (a * Real.cos ((n : ℝ) * θ)) • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1 := by
  funext i
  rw [symmTridiagonalToeplitz_mulVec_apply_of_forall_eq a b
    (g := fun m => Real.cos (((m : ℝ) - 1) * θ))
    (fun j => by rw [cosAngleVec_apply]; push_cast; ring_nf)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [single_last_apply (by omega), single_first_apply (by omega), cosAngleVec_apply]
  have e1 : (if (i : ℕ) = 0 then a * Real.cos ((((i : ℕ) : ℝ) - 1) * θ) else 0)
      = a * Real.cos θ * (if (i : ℕ) = 0 then 1 else 0) := by
    split_ifs with h
    · rw [h, Nat.cast_zero, zero_sub, neg_one_mul, Real.cos_neg, mul_one]
    · ring
  have e2 : (if (i : ℕ) + 1 = n then a * Real.cos (((((i : ℕ) + 2 : ℕ) : ℝ) - 1) * θ) else 0)
      = a * Real.cos ((n : ℝ) * θ) * (if (i : ℕ) + 1 = n then 1 else 0) := by
    split_ifs with h
    · have h' : (n : ℝ) = ((i : ℕ) : ℝ) + 1 := by exact_mod_cast h.symm
      rw [h']
      push_cast
      ring_nf
    · ring
  have eB : Real.cos (((((i : ℕ) + 1 : ℕ) : ℝ) - 1) * θ) = Real.cos (((i : ℕ) : ℝ) * θ) := by
    push_cast
    ring_nf
  rw [e1, e2, eB]
  have key := cos_add_cos_of_eq (θ := θ) (A := (((i : ℕ) : ℝ) - 1) * θ)
    (B := ((i : ℕ) : ℝ) * θ) (C := ((((i : ℕ) + 2 : ℕ) : ℝ) - 1) * θ)
    (by ring) (by push_cast; ring)
  linear_combination a * key

end AngleVec

/-- **The eigenpairs of the symmetric tridiagonal Toeplitz matrix.** For all $a, b \in \mathbb{R}$
and every $k = 0, \dots, n - 1$, the discrete sine vector $q_k$ satisfies
$$\operatorname{tridiag}(a, b, a) \, q_k = \left(b + 2 a \cos \frac{(k + 1)\pi}{n + 1}\right)
  q_k.$$

The vector $q_k$ is the sine vector at $\theta_k = (k + 1)\pi/(n + 1)$, at which the residual
$\sin((n + 1)\theta_k)$ of `Matrix.symmTridiagonalToeplitz_mulVec_sinAngleVec` vanishes. -/
theorem symmTridiagonalToeplitz_mulVec_sineVec (k : Fin n) :
    symmTridiagonalToeplitz n a b *ᵥ sineVec n k
      = (b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) • sineVec n k := by
  have hn : 0 < n := k.pos
  have hsin : Real.sin (((n : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) = 0 := by
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show ((n : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
        = ((((k : ℕ) : ℤ) + 1 : ℤ) : ℝ) * π by field_simp; push_cast; ring,
      Real.sin_int_mul_pi]
  rw [sineVec_eq_sinAngleVec, symmTridiagonalToeplitz_mulVec_sinAngleVec a b hn, hsin, mul_zero,
    zero_smul, sub_zero]

/-- Every discrete sine vector $q_k$ is nonzero: its first entry is $\sin \theta_k$ with
$0 < \theta_k < \pi$. -/
theorem sineVec_ne_zero (k : Fin n) : sineVec n k ≠ 0 := by
  have hpos : 0 < sineVec n k ⟨0, k.pos⟩ := by
    rw [sineVec_apply]
    simpa using Real.sin_pos_of_pos_of_lt_pi (angle_pos n k) (angle_lt_pi n k)
  intro h
  rw [h] at hpos
  simp at hpos

/-! ### Orthogonality of the sine basis -/

/-- For $\varphi, \alpha \in \mathbb{R}$ and $M \in \mathbb{N}$, $2 \sin \varphi \sum_{j < M}
\cos(\alpha + 2j\varphi) = \sin(\alpha + 2M\varphi - \varphi) - \sin(\alpha - \varphi)$. -/
private theorem two_sin_mul_sum_cos (φ α : ℝ) (M : ℕ) :
    2 * Real.sin φ * ∑ j ∈ Finset.range M, Real.cos (α + 2 * (j : ℝ) * φ)
      = Real.sin (α + 2 * (M : ℝ) * φ - φ) - Real.sin (α - φ) := by
  have h := Real.two_mul_sin_half_mul_sum_range_cos_add_mul α (2 * φ) M
  rw [mul_div_cancel_left₀ φ two_ne_zero] at h
  convert h using 3 <;> ring_nf

/-- At the angle $\theta_k$ of a discrete sine vector, $\sum_{j < n} \cos(2(j + 1)\theta_k) = -1$.
-/
private theorem sum_cos_two_mul_angle (k : Fin n) :
    ∑ j ∈ Finset.range n,
        Real.cos (2 * ((j : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) = -1 := by
  have hs : Real.sin ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (angle_pos n k) (angle_lt_pi n k))
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hend : (2 * (n : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      = -((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) + (((k : ℕ) : ℤ) + 1 : ℤ) * (2 * π) := by
    push_cast
    field_simp
    ring
  have h := two_sin_mul_sum_cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
    (2 * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) n
  rw [show 2 * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      + 2 * (n : ℝ) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      - ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      = (2 * (n : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) by ring,
    show 2 * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      - ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      = ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) by ring] at h
  simp only [show ∀ j : ℕ, 2 * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      + 2 * (j : ℝ) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      = 2 * ((j : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) from fun j => by ring] at h
  rw [hend, Real.sin_add_int_mul_two_pi, Real.sin_neg] at h
  have h2 : 2 * Real.sin ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      * (∑ j ∈ Finset.range n,
          Real.cos (2 * ((j : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))))
      = 2 * Real.sin ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) * (-1) := by
    rw [h]; ring
  exact mul_left_cancel₀ (by simpa using hs) h2

/-- The squared length of a discrete sine vector: $\sum_j \sin^2((j + 1)\theta_k) = (n + 1)/2$. -/
private theorem sum_sineVec_mul_self (k : Fin n) :
    ∑ j : Fin n, sineVec n k j * sineVec n k j = ((n : ℝ) + 1) / 2 := by
  have hterm : ∀ j : Fin n, sineVec n k j * sineVec n k j
      = 1 / 2 - Real.cos (2 * (((j : ℕ) : ℝ) + 1)
          * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) / 2 := by
    intro j
    have h := Real.cos_two_mul_eq_one_sub
      ((((j : ℕ) : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)))
    rw [sineVec_apply, ← sq, show 2 * (((j : ℕ) : ℝ) + 1)
      * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      = 2 * ((((j : ℕ) : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) by ring]
    linarith
  have hsum : ∑ j ∈ Finset.range n,
      (1 / 2 - Real.cos (2 * ((j : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) / 2)
      = (n : ℝ) / 2 - (∑ j ∈ Finset.range n,
        Real.cos (2 * ((j : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)))) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j,
    Fin.sum_univ_eq_sum_range fun j =>
      1 / 2 - Real.cos (2 * ((j : ℝ) + 1) * ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) / 2,
    hsum, sum_cos_two_mul_angle k]
  ring

/-- **Orthogonality of the discrete sine vectors.** For all $k, l = 0, \dots, n - 1$,
$$q_k \cdot q_l = \begin{cases} (n + 1)/2 & \text{if } k = l, \\ 0 & \text{if } k \neq l.
  \end{cases}$$

Off the diagonal this is the orthogonality of eigenvectors of the symmetric matrix
$\operatorname{tridiag}(1, 0, 1)$ for the distinct eigenvalues $2 \cos \theta_k$. On the
diagonal it is a telescoping sum of cosines. -/
theorem dotProduct_sineVec (k l : Fin n) :
    sineVec n k ⬝ᵥ sineVec n l = if k = l then ((n : ℝ) + 1) / 2 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, dotProduct]
    exact sum_sineVec_mul_self k
  rw [ite_eq_right hkl]
  have hsymm : ∀ v w : Fin n → ℝ, v ⬝ᵥ (symmTridiagonalToeplitz n 1 0 *ᵥ w)
      = (symmTridiagonalToeplitz n 1 0 *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec]
    congr 1
    rw [← vecMul_transpose, symmTridiagonalToeplitz_isSymm]
  have heig : ∀ m : Fin n, symmTridiagonalToeplitz n 1 0 *ᵥ sineVec n m
      = (2 * Real.cos ((((m : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) • sineVec n m := by
    intro m
    rw [symmTridiagonalToeplitz_mulVec_sineVec]
    norm_num
  have hcos : Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      ≠ Real.cos ((((l : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) := fun h =>
    hkl (angle_inj (Real.injOn_cos ⟨(angle_pos n k).le, (angle_lt_pi n k).le⟩
      ⟨(angle_pos n l).le, (angle_lt_pi n l).le⟩ h))
  have h1 := hsymm (sineVec n k) (sineVec n l)
  rw [heig l, heig k, dotProduct_smul, smul_dotProduct] at h1
  simp only [smul_eq_mul] at h1
  have h2 : (2 * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      - 2 * Real.cos ((((l : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)))
      * (sineVec n k ⬝ᵥ sineVec n l) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h' | h'
  · exact absurd (by linarith : Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      = Real.cos ((((l : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) hcos
  · exact h'

/-! ### The orthonormal sine basis -/

/-- The inner product of two discrete sine vectors in `EuclideanSpace ℝ (Fin n)`:
$\langle q_k, q_l \rangle = (n + 1)/2$ if $k = l$, and $0$ otherwise. -/
theorem inner_toLp_sineVec (k l : Fin n) :
    inner ℝ (WithLp.toLp 2 (sineVec n k)) (WithLp.toLp 2 (sineVec n l))
      = if k = l then ((n : ℝ) + 1) / 2 else 0 := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, dotProduct_sineVec]

/-- The normalized discrete sine vectors $\sqrt{2/(n + 1)} \, q_k$ are orthonormal in
$\mathbb{R}^n$. -/
theorem orthonormal_sineVec (n : ℕ) :
    Orthonormal ℝ fun k : Fin n =>
      Real.sqrt (2 / ((n : ℝ) + 1)) • (WithLp.toLp 2 (sineVec n k)) := by
  have hsq : Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1))
      = 2 / ((n : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  refine orthonormal_iff_ite.2 fun k l => ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_toLp_sineVec]
  by_cases h : k = l
  · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, hsq]
    field_simp
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

/-- The **orthonormal sine basis** of $\mathbb{R}^n$ (as `EuclideanSpace ℝ (Fin n)`): the normalized
discrete sine vectors $\sqrt{2/(n + 1)} \, q_k$, $k = 0, \dots, n - 1$.

This basis diagonalizes every matrix $\operatorname{tridiag}(a, b, a)$ at once: the symmetric
tridiagonal Toeplitz matrices of order $n$ share this one eigenbasis. -/
noncomputable def sineOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalBasis.mk (orthonormal_sineVec n)
    ((orthonormal_sineVec n).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- The vector $k$ of the orthonormal sine basis is $\sqrt{2/(n + 1)} \, q_k$. -/
@[simp]
theorem sineOrthonormalBasis_apply (k : Fin n) :
    sineOrthonormalBasis n k = Real.sqrt (2 / ((n : ℝ) + 1)) • (WithLp.toLp 2 (sineVec n k)) := by
  rw [sineOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- The vector $k$ of the orthonormal sine basis is an eigenvector of
$\operatorname{tridiag}(a, b, a)$ with eigenvalue $b + 2 a \cos \theta_k$. -/
theorem toEuclideanLin_symmTridiagonalToeplitz_apply_sineOrthonormalBasis (k : Fin n) :
    toEuclideanLin (symmTridiagonalToeplitz n a b) (sineOrthonormalBasis n k)
      = (b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)))
        • sineOrthonormalBasis n k := by
  have hmul : toEuclideanLin (symmTridiagonalToeplitz n a b)
      (WithLp.toLp 2 (sineVec n k))
      = WithLp.toLp 2 (symmTridiagonalToeplitz n a b *ᵥ sineVec n k) := rfl
  have hsmul : (WithLp.toLp 2
        ((b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) • sineVec n k) :
        EuclideanSpace ℝ (Fin n))
      = (b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)))
        • WithLp.toLp 2 (sineVec n k) := rfl
  rw [sineOrthonormalBasis_apply, map_smul, hmul, symmTridiagonalToeplitz_mulVec_sineVec, hsmul,
    smul_comm]

/-- The vector $k$ of the orthonormal sine basis is an eigenvector of
$\operatorname{tridiag}(a, b, a)$ with eigenvalue $b + 2 a \cos \theta_k$, stated as
`Module.End.HasEigenvector`. -/
theorem sineOrthonormalBasis_hasEigenvector (k : Fin n) :
    Module.End.HasEigenvector (toEuclideanLin (symmTridiagonalToeplitz n a b))
      (b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)))
      (sineOrthonormalBasis n k) :=
  ⟨Module.End.mem_eigenspace_iff.2
    (toEuclideanLin_symmTridiagonalToeplitz_apply_sineOrthonormalBasis a b k),
   (sineOrthonormalBasis n).orthonormal.ne_zero k⟩

/-! ### The spectrum and the quadratic form -/

/-- **The spectrum of the symmetric tridiagonal Toeplitz matrix.** For all
$a, b, \mu \in \mathbb{R}$, $\mu$ is an eigenvalue of $\operatorname{tridiag}(a, b, a)$ if and
only if
$$\mu = b + 2 a \cos \frac{(k + 1)\pi}{n + 1}$$
for some $k = 0, \dots, n - 1$. Thus the sine basis exhausts the spectrum. -/
theorem symmTridiagonalToeplitz_hasEigenvalue_iff (μ : ℝ) :
    Module.End.HasEigenvalue (toEuclideanLin (symmTridiagonalToeplitz n a b)) μ ↔
      ∃ k : Fin n, μ = b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) := by
  refine ⟨fun hμ => ?_, ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hx
    have hsymm : (toEuclideanLin (symmTridiagonalToeplitz n a b)).IsSymmetric :=
      isSymmetric_toEuclideanLin_iff.2 (symmTridiagonalToeplitz_isHermitian a b)
    have hzero : ∀ k : Fin n, inner ℝ (sineOrthonormalBasis n k) x = 0 := by
      intro k
      have h1 : inner ℝ (sineOrthonormalBasis n k)
          (toEuclideanLin (symmTridiagonalToeplitz n a b) x)
          = μ * inner ℝ (sineOrthonormalBasis n k) x := by
        rw [hx, real_inner_smul_right]
      have h2 : inner ℝ (sineOrthonormalBasis n k)
          (toEuclideanLin (symmTridiagonalToeplitz n a b) x)
          = (b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)))
            * inner ℝ (sineOrthonormalBasis n k) x := by
        rw [← hsymm (sineOrthonormalBasis n k) x,
          toEuclideanLin_symmTridiagonalToeplitz_apply_sineOrthonormalBasis,
          real_inner_smul_left]
      have h3 : (μ - (b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))))
          * inner ℝ (sineOrthonormalBasis n k) x = 0 := by
        rw [sub_mul, ← h1, h2, sub_self]
      rcases mul_eq_zero.1 h3 with h' | h'
      · exact absurd (by linarith : μ
          = b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) (hne k)
      · exact h'
    refine hx0 ?_
    rw [← (sineOrthonormalBasis n).sum_repr' x]
    exact Finset.sum_eq_zero fun k _ => by rw [hzero k, zero_smul]
  · rintro ⟨k, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (sineOrthonormalBasis_hasEigenvector a b k)

/-- Let $\lambda_{\min}, \lambda_{\max} \in \mathbb{R}$, and suppose that $\lambda_{\min} \le b + 2
a \cos \theta_k \le \lambda_{\max}$ for every $k$. Then $\operatorname{tridiag}(a, b, a)$ is
symmetric with $\lambda_{\min} \|x\|^2 \le x^T \operatorname{tridiag}(a, b, a) \, x \le
\lambda_{\max} \|x\|^2$ for all $x \in \mathbb{R}^n$.

The proof expands $x$ in the sine eigenbasis. This is the form in which convergence estimates
use the spectrum of the model problem: no eigenvalue is named. The conclusion is
`LinearMap.IsSymmetricBoundedBy`. -/
theorem isSymmetricBoundedBy_symmTridiagonalToeplitz_of_mem_Icc {lmin lmax : ℝ}
    (h : ∀ k : Fin n, b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      ∈ Set.Icc lmin lmax) :
    (toEuclideanLin (symmTridiagonalToeplitz n a b)).IsSymmetricBoundedBy lmin lmax := by
  have hsymm : (toEuclideanLin (symmTridiagonalToeplitz n a b)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.2 (symmTridiagonalToeplitz_isHermitian a b)
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℝ (toEuclideanLin (symmTridiagonalToeplitz n a b) x) x
        = ∑ k : Fin n, (b + 2 * a * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)))
            * inner ℝ (sineOrthonormalBasis n k) x ^ 2 := by
    intro x
    rw [← (sineOrthonormalBasis n).sum_inner_mul_inner
      (toEuclideanLin (symmTridiagonalToeplitz n a b) x) x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsymm x (sineOrthonormalBasis n k),
      toEuclideanLin_symmTridiagonalToeplitz_apply_sineOrthonormalBasis,
      real_inner_smul_right, real_inner_comm (sineOrthonormalBasis n k) x]
    ring
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ ^ 2 = ∑ k : Fin n, inner ℝ (sineOrthonormalBasis n k) x ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, ← (sineOrthonormalBasis n).sum_inner_mul_inner x x]
    exact Finset.sum_congr rfl fun k _ => by
      rw [real_inner_comm (sineOrthonormalBasis n k) x, sq]
  refine ⟨hsymm, fun x => ?_, fun x => ?_⟩
  · rw [RCLike.re_to_real, hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k).1 (sq_nonneg _)
  · rw [RCLike.re_to_real, hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k).2 (sq_nonneg _)

/-- **The quadratic form of the symmetric tridiagonal Toeplitz matrix.** For all
$a, b \in \mathbb{R}$, the matrix $\operatorname{tridiag}(a, b, a)$ is symmetric and for all
$x \in \mathbb{R}^n$
$$\left(b - 2|a| \cos \frac{\pi}{n + 1}\right) \|x\|^2 \le x^T \operatorname{tridiag}(a, b, a)
  \, x \le \left(b + 2|a| \cos \frac{\pi}{n + 1}\right) \|x\|^2.$$

For $n \ge 1$ both bounds are eigenvalues, at $k = 0$ and $k = n - 1$. This sharpens the simple
bound $[b - 2|a|, b + 2|a|]$, and it is why the condition number of the model problem grows like
$(n + 1)^2$. The conclusion is `LinearMap.IsSymmetricBoundedBy`. -/
theorem isSymmetricBoundedBy_symmTridiagonalToeplitz (n : ℕ) (a b : ℝ) :
    (toEuclideanLin (symmTridiagonalToeplitz n a b)).IsSymmetricBoundedBy
      (b - 2 * |a| * Real.cos (π / ((n : ℝ) + 1)))
      (b + 2 * |a| * Real.cos (π / ((n : ℝ) + 1))) := by
  refine isSymmetricBoundedBy_symmTridiagonalToeplitz_of_mem_Icc a b fun k => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk1 : π / ((n : ℝ) + 1) ≤ (((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1) := by
    rw [div_le_div_iff_of_pos_right hn]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  have hupper : Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      ≤ Real.cos (π / ((n : ℝ) + 1)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (angle_lt_pi n k).le hk1
  have hk2 : (((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1) ≤ π - π / ((n : ℝ) + 1) := by
    have hkn : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
    have hrw : π - π / ((n : ℝ) + 1) = (n : ℝ) * π / ((n : ℝ) + 1) := by field_simp; ring
    rw [hrw, div_le_div_iff_of_pos_right hn]
    nlinarith [Real.pi_pos]
  have hlower : -Real.cos (π / ((n : ℝ) + 1))
      ≤ Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (angle_pos n k).le
      (by linarith [div_nonneg Real.pi_pos.le hn.le] : π - π / ((n : ℝ) + 1) ≤ π) hk2
    rwa [Real.cos_pi_sub] at h
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    exact ⟨by nlinarith [hupper, hlower], by nlinarith [hupper, hlower]⟩

/-- If $2|a| < b$, then $\operatorname{tridiag}(a, b, a)$ is positive definite: the diagonal
dominates strictly.

The boundary case $2|a| = b$, which includes the model Laplacian
$\operatorname{tridiag}(-1, 2, -1)$, needs the sharp cosine bound instead: see
`Matrix.posDef_symmTridiagonalToeplitz_neg_one_two`. -/
theorem posDef_symmTridiagonalToeplitz (n : ℕ) {a b : ℝ} (h : 2 * |a| < b) :
    (symmTridiagonalToeplitz n a b).PosDef := by
  rw [posDef_iff_isSymmetricCoercive]
  refine (isSymmetricBoundedBy_symmTridiagonalToeplitz n a b).isSymmetricCoercive ?_
  nlinarith [Real.cos_le_one (π / ((n : ℝ) + 1)), abs_nonneg a]

/-- The half-angle $\pi/(2(n + 1))$ of the model problem has positive sine. -/
private theorem sin_half_angle_pos (n : ℕ) : 0 < Real.sin (π / (2 * ((n : ℝ) + 1))) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- **The model Laplacian is positive definite.** For every $n$, the matrix
$\operatorname{tridiag}(-1, 2, -1)$ of order $n$ is positive definite.

Its eigenvalues are $2 - 2 \cos \theta_k = 4 \sin^2(\theta_k/2)$, which lie in $(0, 4)$. Its
diagonal dominance is not strict, so the proof uses $\cos(\pi/(n + 1)) < 1$. -/
theorem posDef_symmTridiagonalToeplitz_neg_one_two (n : ℕ) :
    (symmTridiagonalToeplitz n (-1) 2).PosDef := by
  rw [posDef_iff_isSymmetricCoercive]
  refine (isSymmetricBoundedBy_symmTridiagonalToeplitz n (-1) 2).isSymmetricCoercive ?_
  have hhalf := sin_half_angle_pos n
  have hcos : Real.cos (π / ((n : ℝ) + 1)) = 1 - 2 * Real.sin (π / (2 * ((n : ℝ) + 1))) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]
    congr 1
    field_simp
  rw [hcos]
  simp only [abs_neg, abs_one]
  nlinarith [hhalf]

/-!
### The model Laplacian: inverse, comparison vector, M-matrix, conditioning

The matrix $T = \operatorname{tridiag}(-1, 2, -1)$ has the explicit inverse $(T^{-1})_{jk} =
(\min(j, k) + 1)(n - \max(j, k))/(n + 1)$, the discrete Green's function of $-u'' = f$ with
homogeneous Dirichlet data: with $x_j = (j + 1)/(n + 1)$ it is $(n + 1) \, G(x_j, x_k)$ for
$G(x, s) = \min(x, s)(1 - \max(x, s))$. The row sums of $T^{-1}$ are the discrete parabola
$(j + 1)(n - j)/2$. This is the *comparison vector* $w$ with $T w = \mathbf{1}$ that the stability
estimate `Matrix.IsMMatrix.norm_inv_mulVec_le` uses. The matrix $T$ is an M-matrix because it is
positive definite, and its spectral condition number is $\cot^2(\pi/(2(n + 1)))$, of order
$(n + 1)^2$.
-/

section NegOneTwo

/-- The three-term row of $\operatorname{tridiag}(-1, 2, -1)$: $(T v)_i = 2 \tilde v_{i+1} - \tilde
v_i - \tilde v_{i+2}$ for the zero padding $\tilde v$ of $v$. -/
private theorem neg_one_two_mulVec_apply (v : Fin n → ℝ) (i : Fin n) :
    (symmTridiagonalToeplitz n (-1) 2 *ᵥ v) i
      = 2 * padZero v ((i : ℕ) + 1) - padZero v (i : ℕ) - padZero v ((i : ℕ) + 2) := by
  rw [symmTridiagonalToeplitz_mulVec_apply]
  ring

/-- The zero padding of the discrete parabola $w_j = (j + 1)(n - j)/2$ is
$m \mapsto m (n + 1 - m)/2$ for $m \le n + 1$; it vanishes at $m = 0$ and $m = n + 1$. -/
private theorem padZero_parabola {m : ℕ} (hm : m ≤ n + 1) :
    padZero (fun j : Fin n => (((j : ℕ) : ℝ) + 1) * ((n : ℝ) - (j : ℕ)) / 2) m
      = (m : ℝ) * ((n : ℝ) + 1 - m) / 2 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [padZero_succ]
    by_cases h : m < n
    · rw [dite_eq_left h]
      push_cast
      ring
    · rw [dite_eq_right h]
      have hmn : m = n := by omega
      subst hmn
      push_cast
      ring

/-- **The comparison vector of the model Laplacian.** For every $n$, the matrix
$\operatorname{tridiag}(-1, 2, -1)$ maps the discrete parabola $w$, $w_j = (j + 1)(n - j)/2$, to
the vector $\mathbf{1}$ whose entries are all $1$:
$$\operatorname{tridiag}(-1, 2, -1) \, w = \mathbf{1}.$$

The second difference of a quadratic sequence is constant, and the parabola vanishes at the
padded ends $j = -1$ and $j = n$. With $x_j = (j + 1) h$ and $h = 1/(n + 1)$,
$w_j = h^{-2} x_j (1 - x_j)/2$, the function that [quarteroni2000numerical], Exercise 12.7,
exhibits ($T_h 1 (x_j) = x_j (1 - x_j)/2$). It is the vector $w$ of
`Matrix.IsMMatrix.norm_inv_mulVec_le` for the two-point boundary value problem. -/
theorem symmTridiagonalToeplitz_neg_one_two_mulVec_parabola (n : ℕ) :
    symmTridiagonalToeplitz n (-1) 2
      *ᵥ (fun j : Fin n => (((j : ℕ) : ℝ) + 1) * ((n : ℝ) - (j : ℕ)) / 2) = 1 := by
  funext i
  have hi : (i : ℕ) + 2 ≤ n + 1 := by omega
  rw [neg_one_two_mulVec_apply, padZero_parabola (by omega), padZero_parabola (by omega),
    padZero_parabola hi, Pi.one_apply]
  push_cast
  ring

/-- The candidate inverse of $\operatorname{tridiag}(-1, 2, -1)$: the discrete Green's function with
entries $(\min(j, k) + 1)(n - \max(j, k))/(n + 1)$. -/
private noncomputable def negOneTwoInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k =>
    (((min (j : ℕ) k : ℕ) : ℝ) + 1) * ((n : ℝ) - (max (j : ℕ) k : ℕ)) / ((n : ℝ) + 1)

/-- The zero padding of column $k$ of the discrete Green's function is $m \mapsto m (n - k)/(n + 1)$
for $m \le k + 1$ and $m \mapsto (k + 1)(n + 1 - m)/(n + 1)$ for $k + 1 < m \le n + 1$: affine
on each side of $m = k + 1$, and zero at $m = 0$ and $m = n + 1$. -/
private theorem padZero_negOneTwoInv_col (k : Fin n) {m : ℕ} (hm : m ≤ n + 1) :
    padZero (fun j => negOneTwoInv n j k) m
      = (if m ≤ (k : ℕ) + 1 then (m : ℝ) * ((n : ℝ) - (k : ℕ))
          else (((k : ℕ) : ℝ) + 1) * ((n : ℝ) + 1 - m)) / ((n : ℝ) + 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [padZero_succ]
    by_cases h : m < n
    · rw [dite_eq_left h]
      simp only [negOneTwoInv, of_apply]
      rcases le_or_gt m k with hmk | hmk
      · rw [min_eq_left hmk, max_eq_right hmk, ite_eq_left (by omega)]
        push_cast
        ring
      · rw [min_eq_right hmk.le, max_eq_left hmk.le, ite_eq_right (by omega)]
        push_cast
        ring
    · rw [dite_eq_right h]
      have hmn : m = n := by omega
      subst hmn
      rw [ite_eq_right (by have := k.isLt; omega)]
      push_cast
      ring

/-- The product of $\operatorname{tridiag}(-1, 2, -1)$ and the discrete Green's function is the
identity: the second difference of the piecewise affine column $k$ vanishes except at $j = k$. -/
private theorem symmTridiagonalToeplitz_neg_one_two_mul_negOneTwoInv (n : ℕ) :
    symmTridiagonalToeplitz n (-1) 2 * negOneTwoInv n = 1 := by
  ext i k
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hi : (i : ℕ) + 2 ≤ n + 1 := by omega
  change (symmTridiagonalToeplitz n (-1) 2 *ᵥ fun j => negOneTwoInv n j k) i = _
  rw [neg_one_two_mulVec_apply, padZero_negOneTwoInv_col k (by omega),
    padZero_negOneTwoInv_col k (by omega), padZero_negOneTwoInv_col k hi, Matrix.one_apply]
  rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
  · have hne : i ≠ k := fun h => by rw [h] at hik; exact lt_irrefl _ hik
    have h1 : (i : ℕ) + 1 ≤ k + 1 := by omega
    have h2 : (i : ℕ) ≤ k + 1 := by omega
    have h3 : (i : ℕ) + 2 ≤ k + 1 := by omega
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right hne]
    push_cast
    ring
  · obtain rfl : i = k := Fin.ext hik
    have h1 : (i : ℕ) + 1 ≤ i + 1 := le_rfl
    have h2 : (i : ℕ) ≤ i + 1 := by omega
    have h3 : ¬ ((i : ℕ) + 2 ≤ i + 1) := by omega
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left rfl]
    field_simp
    push_cast
    ring
  · have hne : i ≠ k := fun h => by rw [h] at hik; exact lt_irrefl _ hik
    have h1 : ¬ ((i : ℕ) + 1 ≤ k + 1) := by omega
    have h3 : ¬ ((i : ℕ) + 2 ≤ k + 1) := by omega
    rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right hne]
    -- at `i = k + 1` the two affine pieces agree, so the row `i` may use either
    rcases eq_or_ne (i : ℕ) (k + 1) with h2 | h2
    · rw [ite_eq_left h2.le, h2]
      push_cast
      ring
    · rw [ite_eq_right (by omega)]
      push_cast
      ring

/-- **The inverse of the model Laplacian.** For all indices $j$ and $k$,
$$\left(\operatorname{tridiag}(-1, 2, -1)^{-1}\right)_{jk} = \frac{(\min(j, k) + 1)(n - \max(j,
  k))}{n + 1}.$$

With $x_j = (j + 1)/(n + 1)$ this is $(n + 1) \, G(x_j, x_k)$ for the Green's function
$G(x, s) = \min(x, s)(1 - \max(x, s))$ of $-u'' = f$ on $(0, 1)$ with homogeneous Dirichlet
data. It is the discrete Green's function of [quarteroni2000numerical], Exercise 12.6
($G^k(x_j) = h \, G(x_j, x_k)$, with $L_h = h^{-2} T$). -/
theorem inv_symmTridiagonalToeplitz_neg_one_two_apply (j k : Fin n) :
    (symmTridiagonalToeplitz n (-1) 2)⁻¹ j k
      = (((min (j : ℕ) k : ℕ) : ℝ) + 1) * ((n : ℝ) - (max (j : ℕ) k : ℕ)) / ((n : ℝ) + 1) := by
  rw [inv_eq_right_inv (symmTridiagonalToeplitz_neg_one_two_mul_negOneTwoInv n)]
  rfl

/-- The model Laplacian $\operatorname{tridiag}(-1, 2, -1)$ is nonsingular. -/
theorem isUnit_symmTridiagonalToeplitz_neg_one_two (n : ℕ) :
    IsUnit (symmTridiagonalToeplitz n (-1) 2) :=
  ⟨⟨_, negOneTwoInv n, symmTridiagonalToeplitz_neg_one_two_mul_negOneTwoInv n,
    mul_eq_one_comm.1 (symmTridiagonalToeplitz_neg_one_two_mul_negOneTwoInv n)⟩, rfl⟩

/-- **The row sums of the inverse of the model Laplacian.** For every index $j$,
$$\sum_k \left(\operatorname{tridiag}(-1, 2, -1)^{-1}\right)_{jk} = \frac{(j + 1)(n - j)}{2}.$$

This is $T^{-1} \mathbf{1} = w$ for the comparison vector $w$ of
`Matrix.symmTridiagonalToeplitz_neg_one_two_mulVec_parabola`. It bounds the sum of the discrete
Green's function in [quarteroni2000numerical], Theorem 12.1, by $(n + 1)^2/8$. -/
theorem inv_symmTridiagonalToeplitz_neg_one_two_sum (j : Fin n) :
    ∑ k, (symmTridiagonalToeplitz n (-1) 2)⁻¹ j k
      = (((j : ℕ) : ℝ) + 1) * ((n : ℝ) - (j : ℕ)) / 2 := by
  have hdet : IsUnit (symmTridiagonalToeplitz n (-1) 2).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_symmTridiagonalToeplitz_neg_one_two n)
  have h : (symmTridiagonalToeplitz n (-1) 2)⁻¹ *ᵥ (1 : Fin n → ℝ)
      = fun j : Fin n => (((j : ℕ) : ℝ) + 1) * ((n : ℝ) - (j : ℕ)) / 2 := by
    rw [← symmTridiagonalToeplitz_neg_one_two_mulVec_parabola n, mulVec_mulVec,
      nonsing_inv_mul _ hdet, one_mulVec]
  have h' := congrFun h j
  simpa [mulVec_apply_eq_sum] using h'

/-- If $a \le 0$, then the off-diagonal entries of $\operatorname{tridiag}(a, b, a)$ are
nonpositive: the entry $(i, j)$ with $i \neq j$ is at most $0$. -/
theorem symmTridiagonalToeplitz_offDiag_nonpos {a : ℝ} (ha : a ≤ 0) (b : ℝ) {i j : Fin n}
    (hij : i ≠ j) : symmTridiagonalToeplitz n a b i j ≤ 0 := by
  rw [symmTridiagonalToeplitz_apply, ite_eq_right hij]
  split_ifs
  · exact ha
  · exact le_rfl

/-- **Diagonally dominant symmetric tridiagonal Toeplitz matrices with nonpositive off-diagonals are
M-matrices.** If $a \le 0$ and $2|a| < b$, then $\operatorname{tridiag}(a, b, a)$ is an
M-matrix.

The proof combines positive definiteness (`Matrix.posDef_symmTridiagonalToeplitz`) with the
Stieltjes criterion `Matrix.IsMMatrix.of_posDef_of_offDiag_nonpos`. -/
theorem isMMatrix_symmTridiagonalToeplitz (n : ℕ) {a b : ℝ} (h : 2 * |a| < b) (ha : a ≤ 0) :
    (symmTridiagonalToeplitz n a b).IsMMatrix :=
  IsMMatrix.of_posDef_of_offDiag_nonpos (posDef_symmTridiagonalToeplitz n h)
    fun _ _ hij => symmTridiagonalToeplitz_offDiag_nonpos ha b hij

/-- **The model Laplacian is an M-matrix** ([quarteroni2000numerical], Exercise 12.2). For every
$n$, the matrix $\operatorname{tridiag}(-1, 2, -1)$ is an M-matrix.

The proof uses that the matrix is positive definite with nonpositive off-diagonal entries. The
explicit inverse `Matrix.inv_symmTridiagonalToeplitz_neg_one_two_apply` is visibly nonnegative
as well. Neither route needs the hint of the source, the continuity of the inverse of
$T + \alpha I$ in $\alpha$. -/
theorem isMMatrix_symmTridiagonalToeplitz_neg_one_two (n : ℕ) :
    (symmTridiagonalToeplitz n (-1) 2).IsMMatrix :=
  IsMMatrix.of_posDef_of_offDiag_nonpos (posDef_symmTridiagonalToeplitz_neg_one_two n)
    fun _ _ hij => symmTridiagonalToeplitz_offDiag_nonpos (by norm_num) 2 hij

section SpectralNorm

open scoped Matrix.Norms.L2Operator

/-- The half-angle $\pi/(2(n + 1))$ of the model problem has nonnegative cosine; the cosine is zero
for $n = 0$. -/
private theorem cos_half_angle_nonneg (n : ℕ) : 0 ≤ Real.cos (π / (2 * ((n : ℝ) + 1))) := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have : 0 < π / (2 * ((n : ℝ) + 1)) := by positivity
    linarith [Real.pi_pos]
  · rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- For every $n$, $1 + \cos(\pi/(n + 1)) = 2 \cos^2(\pi/(2(n + 1)))$. -/
private theorem one_add_cos_angle (n : ℕ) :
    1 + Real.cos (π / ((n : ℝ) + 1)) = 2 * Real.cos (π / (2 * ((n : ℝ) + 1))) ^ 2 := by
  have h := Real.two_add_two_mul_cos (π / ((n : ℝ) + 1))
  rw [div_div, mul_comm ((n : ℝ) + 1) 2] at h
  linarith

/-- For every $n$, $1 - \cos(\pi/(n + 1)) = 2 \sin^2(\pi/(2(n + 1)))$. -/
private theorem one_sub_cos_angle (n : ℕ) :
    1 - Real.cos (π / ((n : ℝ) + 1)) = 2 * Real.sin (π / (2 * ((n : ℝ) + 1))) ^ 2 := by
  have h := Real.two_sub_two_mul_cos (π / ((n : ℝ) + 1))
  rw [div_div, mul_comm ((n : ℝ) + 1) 2] at h
  linarith

/-- Every eigenvalue of the model Laplacian lies in the interval $[4 \sin^2(\pi/(2(n + 1))), 4
\cos^2(\pi/(2(n + 1)))]$. -/
private theorem eigenvalue_neg_one_two_mem_Icc {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (toEuclideanLin (symmTridiagonalToeplitz n (-1) 2)) μ) :
    μ ∈ Set.Icc (4 * Real.sin (π / (2 * ((n : ℝ) + 1))) ^ 2)
      (4 * Real.cos (π / (2 * ((n : ℝ) + 1))) ^ 2) := by
  have h := (isSymmetricBoundedBy_symmTridiagonalToeplitz n (-1) 2).re_mem_Icc_of_hasEigenvalue hμ
  rw [RCLike.re_to_real] at h
  simp only [abs_neg, abs_one] at h
  exact ⟨by linarith [h.1, one_sub_cos_angle n], by linarith [h.2, one_add_cos_angle n]⟩

/-- **The spectral norm of the model Laplacian.** For $n \ge 1$,
$$\|\operatorname{tridiag}(-1, 2, -1)\|_2 = 4 \cos^2 \frac{\pi}{2(n + 1)}.$$
This is the largest eigenvalue, the eigenvalue of the last discrete sine vector. -/
theorem l2_opNorm_symmTridiagonalToeplitz_neg_one_two (hn : 0 < n) :
    ‖symmTridiagonalToeplitz n (-1) 2‖ = 4 * Real.cos (π / (2 * ((n : ℝ) + 1))) ^ 2 := by
  refine (symmTridiagonalToeplitz_isHermitian (-1) 2).l2_opNorm_eq (fun μ hμ => ?_) ?_
  · rw [RCLike.re_to_real]
    have h := eigenvalue_neg_one_two_mem_Icc hμ
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, sq_nonneg (Real.sin (π / (2 * ((n : ℝ) + 1))))]
  · refine ⟨_, (symmTridiagonalToeplitz_hasEigenvalue_iff (-1) 2 _).2 ⟨⟨n - 1, by omega⟩, rfl⟩, ?_⟩
    rw [RCLike.re_to_real]
    have hcast : ((((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℝ) + 1) = (n : ℝ) := by
      rw [Fin.val_mk, Nat.cast_sub hn, Nat.cast_one]
      ring
    have hrw : ((((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)
        = π - π / ((n : ℝ) + 1) := by
      rw [hcast]
      field_simp
      ring
    have hnn : 0 ≤ 2 + 2 * -1 * -Real.cos (π / ((n : ℝ) + 1)) := by
      nlinarith [one_add_cos_angle n, sq_nonneg (Real.cos (π / (2 * ((n : ℝ) + 1))))]
    rw [hrw, Real.cos_pi_sub, abs_of_nonneg hnn]
    linarith [one_add_cos_angle n]

/-- **The spectral norm of the inverse of the model Laplacian.** For $n \ge 1$,
$$\|\operatorname{tridiag}(-1, 2, -1)^{-1}\|_2 = \left(4 \sin^2 \frac{\pi}{2(n +
  1)}\right)^{-1}.$$
This is the reciprocal of the smallest eigenvalue, the eigenvalue of the first discrete sine
vector. -/
theorem l2_opNorm_inv_symmTridiagonalToeplitz_neg_one_two (hn : 0 < n) :
    ‖(symmTridiagonalToeplitz n (-1) 2)⁻¹‖ = (4 * Real.sin (π / (2 * ((n : ℝ) + 1))) ^ 2)⁻¹ := by
  have hpos : 0 < 4 * Real.sin (π / (2 * ((n : ℝ) + 1))) ^ 2 := by
    have := sin_half_angle_pos n
    positivity
  refine (symmTridiagonalToeplitz_isHermitian (-1) 2).l2_opNorm_inv_eq hpos (fun μ hμ => ?_) ?_
  · rw [RCLike.re_to_real]
    exact (eigenvalue_neg_one_two_mem_Icc hμ).1.trans (le_abs_self μ)
  · refine ⟨_, (symmTridiagonalToeplitz_hasEigenvalue_iff (-1) 2 _).2 ⟨⟨0, hn⟩, rfl⟩, ?_⟩
    rw [RCLike.re_to_real]
    simp only [Nat.cast_zero, zero_add, one_mul]
    have hnn : 0 ≤ 2 + 2 * -1 * Real.cos (π / ((n : ℝ) + 1)) := by
      nlinarith [one_sub_cos_angle n, sq_nonneg (Real.sin (π / (2 * ((n : ℝ) + 1))))]
    rw [abs_of_nonneg hnn]
    linarith [one_sub_cos_angle n]

/-- **The spectral condition number of the model Laplacian.** For every $n$ and
$T = \operatorname{tridiag}(-1, 2, -1)$,
$$\|T\|_2 \, \|T^{-1}\|_2 = \cot^2 \frac{\pi}{2(n + 1)},$$
the ratio of the extreme eigenvalues $4 \cos^2(\pi/(2(n + 1)))$ and $4 \sin^2(\pi/(2(n + 1)))$.

This is the estimate $K_2 = O(h^{-2})$ of [quarteroni2000numerical], §12.4.5, for the model
stiffness matrix $h^{-1} T$ (the scaling cancels), and the growth like $(n + 1)^2$ that
motivates preconditioning. For $n = 0$ both norms are $0$ and $\cot(\pi/2) = 0$, so the identity
holds for every $n$. -/
theorem condNumber_symmTridiagonalToeplitz_neg_one_two (n : ℕ) :
    ‖symmTridiagonalToeplitz n (-1) 2‖ * ‖(symmTridiagonalToeplitz n (-1) 2)⁻¹‖
      = Real.cot (π / (2 * ((n : ℝ) + 1))) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : symmTridiagonalToeplitz 0 (-1) 2 = 0 := Subsingleton.elim _ _
    rw [h0, inv_zero, norm_zero, zero_mul, Real.cot_eq_cos_div_sin]
    norm_num
  · rw [l2_opNorm_symmTridiagonalToeplitz_neg_one_two hn,
      l2_opNorm_inv_symmTridiagonalToeplitz_neg_one_two hn, Real.cot_eq_cos_div_sin, div_pow]
    have := sin_half_angle_pos n
    field_simp

/-- The spectral condition number of the model Laplacian satisfies
$\|T\|_2 \, \|T^{-1}\|_2 \le (2(n + 1)/\pi)^2$ for every $n$.

The proof uses $\cot x \le 1/x$ on $(0, \pi/2)$, which holds because $x < \tan x$ there. -/
theorem condNumber_symmTridiagonalToeplitz_neg_one_two_le (n : ℕ) :
    ‖symmTridiagonalToeplitz n (-1) 2‖ * ‖(symmTridiagonalToeplitz n (-1) 2)⁻¹‖
      ≤ (2 * ((n : ℝ) + 1) / π) ^ 2 := by
  rw [condNumber_symmTridiagonalToeplitz_neg_one_two]
  have h0 : 0 ≤ Real.cot (π / (2 * ((n : ℝ) + 1))) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (cos_half_angle_nonneg n) (sin_half_angle_pos n).le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, mul_one]
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, zero_pow two_ne_zero]
    positivity
  have hx : 0 < π / (2 * ((n : ℝ) + 1)) := by positivity
  have hlt : π / (2 * ((n : ℝ) + 1)) < π / 2 := by
    rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have htan := Real.lt_tan hx hlt
  have hcot : Real.cot (π / (2 * ((n : ℝ) + 1))) = (Real.tan (π / (2 * ((n : ℝ) + 1))))⁻¹ := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]
  have hinv : (2 * ((n : ℝ) + 1) / π) = (π / (2 * ((n : ℝ) + 1)))⁻¹ := by rw [inv_div]
  rw [hcot] at h0 ⊢
  rw [hinv]
  exact pow_le_pow_left₀ h0 (inv_anti₀ hx htan.le) 2

end SpectralNorm

end NegOneTwo


/-!
### The second-difference matrices

The Dirichlet–Dirichlet second difference $\mathcal{T}^{(DD)}_n$ is
$\operatorname{tridiag}(-1, 2, -1)$. Its three low-rank modifications in (4.8.8)–(4.8.10) of
[golub2013matrix] are the Dirichlet–Neumann, the Neumann–Neumann and the periodic second difference.
On sine and cosine vectors each of them acts as multiplication by $4 \sin^2(\theta/2)$, up to
residuals in the first and the last row ([golub2013matrix], Lemma 4.8.3). The angles at which the
residuals vanish give their eigensystems. Their eigenvector matrices (DST-II, DCT-I and the discrete
Fourier transform) are in `Numlib.Analysis.Fourier.Transform.SineCosineTransform` and
`Numlib.Analysis.Fourier.Finite.Circulant`.
-/

section SecondDifference

/-- The **Dirichlet–Neumann second difference** ((4.8.8) of [golub2013matrix]):
$$\mathcal{T}^{(DN)}_n = \mathcal{T}^{(DD)}_n - e_n e_{n-1}^T.$$
Its last row is $(\dots, 0, -2, 2)$. For $n = 1$ the correction is absent and the matrix is
$[2]$. -/
def secondDifferenceDN (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  symmTridiagonalToeplitz n (-1) 2
    - of fun (i j : Fin n) => if (i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n then 1 else 0

/-- The **Neumann–Neumann second difference** ((4.8.9) of [golub2013matrix]):
$$\mathcal{T}^{(NN)}_n = \mathcal{T}^{(DN)}_n - e_1 e_2^T.$$
Its first row is $(2, -2, 0, \dots)$ and its last row is $(\dots, 0, -2, 2)$. -/
def secondDifferenceNN (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  secondDifferenceDN n - of fun (i j : Fin n) => if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 0

/-- The **periodic second difference** ((4.8.10) of [golub2013matrix]), for $n \ge 2$:
$$\mathcal{T}^{(P)}_n = \mathcal{T}^{(DD)}_n - e_1 e_n^T - e_n e_1^T.$$

The definition subtracts the indicator matrix of the two corner positions $(0, n - 1)$ and
$(n - 1, 0)$. For $n = 1$ these positions coincide, and the matrix is $[1]$, not the value $[0]$
of the formula. -/
def secondDifferencePeriodic (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  symmTridiagonalToeplitz n (-1) 2 - of fun (i j : Fin n) =>
    if ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) then 1 else 0

/-- A $0/1$ matrix whose ones are in column $m$, in the rows that satisfy a predicate $P$, maps $v$
to the vector with entry $v_m$ in the rows that satisfy $P$ and $0$ elsewhere. -/
private theorem of_ite_mulVec_apply (P : Fin n → Prop) [DecidablePred P] {m : ℕ} (hm : m < n)
    (Q : Fin n → Prop) [DecidablePred Q] (hQ : ∀ j : Fin n, Q j ↔ (j : ℕ) = m)
    (v : Fin n → ℝ) (i : Fin n) :
    ((of fun i j : Fin n => if P i ∧ Q j then (1 : ℝ) else 0) *ᵥ v) i
      = if P i then v ⟨m, hm⟩ else 0 := by
  rw [mulVec, dotProduct, Finset.sum_eq_single ⟨m, hm⟩]
  · have hq : Q ⟨m, hm⟩ := (hQ _).2 rfl
    simp only [of_apply, hq, and_true]
    split_ifs <;> ring
  · intro j _ hj
    have : ¬ Q j := fun h => hj (Fin.ext ((hQ j).1 h))
    simp [this]
  · simp

/-- The Dirichlet–Neumann second difference applied to a vector. For $n \ge 2$ and
$v \in \mathbb{R}^n$,
$$\mathcal{T}^{(DN)}_n v = \mathcal{T}^{(DD)}_n v - v_{n-2} \, e_n.$$
-/
theorem secondDifferenceDN_mulVec (hn : 2 ≤ n) (v : Fin n → ℝ) :
    secondDifferenceDN n *ᵥ v = symmTridiagonalToeplitz n (-1) 2 *ᵥ v
      - v ⟨n - 2, by omega⟩ • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1 := by
  rw [secondDifferenceDN, sub_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [of_ite_mulVec_apply (fun i : Fin n => (i : ℕ) + 1 = n) (m := n - 2) (by omega)
      (fun j : Fin n => (j : ℕ) + 2 = n) (fun j => by omega), single_last_apply (by omega)]
  split_ifs <;> ring

/-- The Neumann–Neumann second difference applied to a vector. For $n \ge 2$ and
$v \in \mathbb{R}^n$,
$$\mathcal{T}^{(NN)}_n v = \mathcal{T}^{(DD)}_n v - v_{n-2} \, e_n - v_1 \, e_1.$$
-/
theorem secondDifferenceNN_mulVec (hn : 2 ≤ n) (v : Fin n → ℝ) :
    secondDifferenceNN n *ᵥ v = symmTridiagonalToeplitz n (-1) 2 *ᵥ v
      - v ⟨n - 2, by omega⟩ • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1
      - v ⟨1, by omega⟩ • Pi.single (⟨0, by omega⟩ : Fin n) 1 := by
  rw [secondDifferenceNN, sub_mulVec, secondDifferenceDN_mulVec hn]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [of_ite_mulVec_apply (fun i : Fin n => (i : ℕ) = 0) (m := 1) (by omega)
      (fun j : Fin n => (j : ℕ) = 1) (fun j => Iff.rfl), single_first_apply (by omega)]
  split_ifs <;> ring

/-- The periodic second difference applied to a vector. For $n \ge 2$ and $v \in \mathbb{R}^n$,
$$\mathcal{T}^{(P)}_n v = \mathcal{T}^{(DD)}_n v - v_{n-1} \, e_1 - v_0 \, e_n.$$
-/
theorem secondDifferencePeriodic_mulVec (hn : 2 ≤ n) (v : Fin n → ℝ) :
    secondDifferencePeriodic n *ᵥ v = symmTridiagonalToeplitz n (-1) 2 *ᵥ v
      - v ⟨n - 1, by omega⟩ • Pi.single (⟨0, by omega⟩ : Fin n) 1
      - v ⟨0, by omega⟩ • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1 := by
  have hsplit : (of fun i j : Fin n =>
        if ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) then (1 : ℝ) else 0)
      = (of fun i j : Fin n => if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then (1 : ℝ) else 0)
        + of fun i j : Fin n => if (i : ℕ) + 1 = n ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := by
    ext i j
    simp only [of_apply, Matrix.add_apply]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [secondDifferencePeriodic, hsplit, sub_mulVec, add_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [of_ite_mulVec_apply (fun i : Fin n => (i : ℕ) = 0) (m := n - 1) (by omega)
      (fun j : Fin n => (j : ℕ) + 1 = n) (fun j => by omega),
    of_ite_mulVec_apply (fun i : Fin n => (i : ℕ) + 1 = n) (m := 0) (by omega)
      (fun j : Fin n => (j : ℕ) = 0) (fun j => Iff.rfl),
    single_first_apply (by omega), single_last_apply (by omega)]
  split_ifs <;> ring

/-- The Dirichlet–Neumann second difference on a sine vector, (4.8.18) of [golub2013matrix]. For
$n \ge 2$ and $\theta \in \mathbb{R}$,
$$\mathcal{T}^{(DN)}_n s(\theta) = 4 \sin^2(\theta/2) \, s(\theta) + \bigl(\sin((n + 1)\theta) -
  \sin((n - 1)\theta)\bigr) e_n.$$
In the notation of the source the residual is $(s_{n+1} - s_{n-1}) e_n$. -/
theorem secondDifferenceDN_mulVec_sinAngleVec (hn : 2 ≤ n) (θ : ℝ) :
    secondDifferenceDN n *ᵥ sinAngleVec n θ
      = (4 * Real.sin (θ / 2) ^ 2) • sinAngleVec n θ
        + (Real.sin (((n : ℝ) + 1) * θ) - Real.sin (((n : ℝ) - 1) * θ))
          • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1 := by
  rw [secondDifferenceDN_mulVec hn, symmTridiagonalToeplitz_mulVec_sinAngleVec (-1) 2 (by omega),
    mul_neg_one, neg_mul, ← sub_eq_add_neg, Real.two_sub_two_mul_cos, sinAngleVec_apply]
  have hcast : (((n - 2 : ℕ) : ℝ) + 1) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  simp only [hcast]
  rw [sub_smul]
  simp only [neg_mul, one_mul, neg_smul, sub_neg_eq_add]
  abel

/-- The Neumann–Neumann second difference on a cosine vector, (4.8.19) of [golub2013matrix]. For
$n \ge 2$ and $\theta \in \mathbb{R}$,
$$\mathcal{T}^{(NN)}_n c(\theta) = 4 \sin^2(\theta/2) \, c(\theta) + \bigl(\cos(n\theta) -
  \cos((n - 2)\theta)\bigr) e_n.$$
In the notation of the source the residual is $(c_n - c_{n-2}) e_n$. The residual $c_1 e_1$ of
(4.8.17) is cancelled by the correction in the first row. -/
theorem secondDifferenceNN_mulVec_cosAngleVec (hn : 2 ≤ n) (θ : ℝ) :
    secondDifferenceNN n *ᵥ cosAngleVec n θ
      = (4 * Real.sin (θ / 2) ^ 2) • cosAngleVec n θ
        + (Real.cos ((n : ℝ) * θ) - Real.cos (((n : ℝ) - 2) * θ))
          • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1 := by
  rw [secondDifferenceNN_mulVec hn, symmTridiagonalToeplitz_mulVec_cosAngleVec (-1) 2 hn,
    mul_neg_one, neg_mul, ← sub_eq_add_neg, Real.two_sub_two_mul_cos, cosAngleVec_apply,
    cosAngleVec_apply]
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  simp only [hcast, Nat.cast_one, one_mul]
  rw [sub_smul]
  simp only [neg_mul, one_mul, neg_smul, sub_neg_eq_add]
  abel

/-- The periodic second difference on a sine vector, (4.8.20) of [golub2013matrix]. For $n \ge 2$
and $\theta \in \mathbb{R}$,
$$\mathcal{T}^{(P)}_n s(\theta) = 4 \sin^2(\theta/2) \, s(\theta) - \sin(n\theta) \, e_1 +
  \bigl(\sin((n + 1)\theta) - \sin \theta\bigr) e_n.$$
In the notation of the source the residual is $-s_n e_1 + (s_{n+1} - s_1) e_n$. -/
theorem secondDifferencePeriodic_mulVec_sinAngleVec (hn : 2 ≤ n) (θ : ℝ) :
    secondDifferencePeriodic n *ᵥ sinAngleVec n θ
      = (4 * Real.sin (θ / 2) ^ 2) • sinAngleVec n θ
        - Real.sin ((n : ℝ) * θ) • Pi.single (⟨0, by omega⟩ : Fin n) 1
        + (Real.sin (((n : ℝ) + 1) * θ) - Real.sin θ)
          • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1 := by
  rw [secondDifferencePeriodic_mulVec hn,
    symmTridiagonalToeplitz_mulVec_sinAngleVec (-1) 2 (by omega), mul_neg_one, neg_mul,
    ← sub_eq_add_neg, Real.two_sub_two_mul_cos, sinAngleVec_apply, sinAngleVec_apply]
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [hcast, Nat.cast_zero, zero_add, one_mul]
  rw [sub_smul]
  simp only [neg_mul, one_mul, neg_smul, sub_neg_eq_add]
  abel

/-- The periodic second difference on a cosine vector, (4.8.21) of [golub2013matrix]. For $n \ge 2$
and $\theta \in \mathbb{R}$,
$$\mathcal{T}^{(P)}_n c(\theta) = 4 \sin^2(\theta/2) \, c(\theta) + \bigl(\cos \theta -
  \cos((n - 1)\theta)\bigr) e_1 + \bigl(\cos(n\theta) - 1\bigr) e_n.$$
In the notation of the source the residual is $(c_1 - c_{n-1}) e_1 + (c_n - 1) e_n$. -/
theorem secondDifferencePeriodic_mulVec_cosAngleVec (hn : 2 ≤ n) (θ : ℝ) :
    secondDifferencePeriodic n *ᵥ cosAngleVec n θ
      = (4 * Real.sin (θ / 2) ^ 2) • cosAngleVec n θ
        + (Real.cos θ - Real.cos (((n : ℝ) - 1) * θ)) • Pi.single (⟨0, by omega⟩ : Fin n) 1
        + (Real.cos ((n : ℝ) * θ) - 1) • Pi.single (⟨n - 1, by omega⟩ : Fin n) 1 := by
  rw [secondDifferencePeriodic_mulVec hn, symmTridiagonalToeplitz_mulVec_cosAngleVec (-1) 2 hn,
    mul_neg_one, neg_mul, ← sub_eq_add_neg, Real.two_sub_two_mul_cos, cosAngleVec_apply,
    cosAngleVec_apply]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [hcast, Nat.cast_zero, zero_mul, Real.cos_zero]
  simp only [sub_smul, neg_mul, one_mul, neg_smul, sub_neg_eq_add]
  abel

end SecondDifference

/-!
### The corner-modified tridiagonal matrix and the DCT-II vectors

The matrix $Y_{\gamma,\delta}$ of the displacement theory of [golub2013matrix], §12.1.7, has ones on
the two off-diagonals and $\gamma$ and $\delta$ in the two diagonal corners. The member $Y_{1,1}$ is
diagonalized by the **DCT-II vectors** $(\cos((2j + 1) k \pi/(2n)))_j$, with eigenvalues
$2 \cos(k\pi/n)$, and these vectors are mutually orthogonal; they are the cosine counterparts of the
discrete sine vectors. The family $Y_{\gamma,\delta}$ is not the family of second-difference
matrices above: $\mathcal{T}^{(DN)}_n$ and $\mathcal{T}^{(NN)}_n$ are not symmetric, and no diagonal
scaling maps one family to the other. The only common member is
$2 I - Y_{0,0} = \mathcal{T}^{(DD)}_n$, and $2 I - Y_{1,1}$ is the *symmetric* Neumann matrix with
diagonal $(1, 2, \dots, 2, 1)$, not the matrix $\mathcal{T}^{(NN)}_n$ of
`Matrix.secondDifferenceNN`.
-/

section CornerTridiagonal

/-- The **corner-modified tridiagonal matrix** $Y_{\gamma,\delta}$ ((12.1.7) of [golub2013matrix]):
the $n \times n$ real matrix with ones on the two off-diagonals, $\gamma$ at $(0, 0)$, $\delta$
at $(n - 1, n - 1)$, and zero elsewhere. It is $\operatorname{tridiag}(1, 0, 1)$ plus the
diagonal matrix of the two corner values.

The corner values are added, so for $n = 1$ the matrix is $[\gamma + \delta]$. -/
noncomputable def cornerTridiagonal (n : ℕ) (γ δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  symmTridiagonalToeplitz n 1 0
    + diagonal fun i : Fin n => (if (i : ℕ) = 0 then γ else 0) + if (i : ℕ) + 1 = n then δ else 0

/-- Without its corners, $Y_{0,0}$ is $\operatorname{tridiag}(1, 0, 1)$. -/
@[simp]
theorem cornerTridiagonal_zero_zero (n : ℕ) :
    cornerTridiagonal n 0 0 = symmTridiagonalToeplitz n 1 0 := by
  simp [cornerTridiagonal]

/-- The matrix $Y_{\gamma,\delta}$ is symmetric. -/
theorem cornerTridiagonal_isSymm (n : ℕ) (γ δ : ℝ) : (cornerTridiagonal n γ δ).IsSymm :=
  IsSymm.add (symmTridiagonalToeplitz_isSymm 1 0) (isSymm_diagonal _)

/-- Off the diagonal, $Y_{\gamma,\delta}$ agrees with $\operatorname{tridiag}(1, 0, 1)$: for
$i \neq l$ the entry $(i, l)$ is $1$ if $|i - l| = 1$, and $0$ otherwise. -/
theorem cornerTridiagonal_apply_of_ne (γ δ : ℝ) {i l : Fin n} (h : i ≠ l) :
    cornerTridiagonal n γ δ i l = if (i : ℕ) + 1 = l ∨ (l : ℕ) + 1 = i then 1 else 0 := by
  rw [cornerTridiagonal, Matrix.add_apply, diagonal_apply_ne _ h, add_zero,
    symmTridiagonalToeplitz_apply', ite_eq_right (fun h' => h (Fin.ext h'))]

/-- Away from the two corners, the diagonal of $Y_{\gamma,\delta}$ is zero: the entry $(i, i)$ is
$0$ for $0 < i < n - 1$. -/
theorem cornerTridiagonal_apply_self (γ δ : ℝ) {i : Fin n} (hi₀ : 0 < (i : ℕ))
    (hi : (i : ℕ) + 1 < n) : cornerTridiagonal n γ δ i i = 0 := by
  rw [cornerTridiagonal, Matrix.add_apply, diagonal_apply_eq, symmTridiagonalToeplitz_apply',
    ite_eq_left rfl, ite_eq_right hi₀.ne', ite_eq_right hi.ne]
  ring

/-- For $0 < i < n - 1$, the row $i$ of $Y_{\gamma,\delta}$ applied to $f$ gives
$f_{i-1} + f_{i+1}$. -/
private theorem cornerTridiagonal_mul_apply_aux (γ δ : ℝ) {i : Fin n} (hi₀ : 0 < (i : ℕ))
    (hi : (i : ℕ) + 1 < n) (f : Fin n → ℝ) :
    ∑ l, cornerTridiagonal n γ δ i l * f l = f ⟨i - 1, by omega⟩ + f ⟨i + 1, hi⟩ := by
  have hterm : ∀ l, cornerTridiagonal n γ δ i l * f l =
      (if (l : ℕ) + 1 = i then f l else 0) + (if (l : ℕ) = i + 1 then f l else 0) := by
    intro l
    by_cases hil : i = l
    · subst hil
      rw [cornerTridiagonal_apply_self γ δ hi₀ hi, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      ring
    · rw [cornerTridiagonal_apply_of_ne γ δ hil]
      split_ifs <;> first | omega | simp
  have h1 := sum_dite_val_add_one_eq i (fun l (_ : (l : ℕ) + 1 = i) => f l)
  have h2 := sum_dite_val_eq_add_one i (fun l (_ : (l : ℕ) = i + 1) => f l)
  simp only [dite_eq_ite] at h1 h2
  rw [sum_congr rfl fun l _ => hterm l, sum_add_distrib, h1, h2, dite_eq_left hi₀,
    dite_eq_left hi]

/-- The matrix $Y_{\gamma,\delta}$ is equal to its transpose. -/
theorem cornerTridiagonal_transpose (γ δ : ℝ) :
    (cornerTridiagonal n γ δ)ᵀ = cornerTridiagonal n γ δ :=
  (cornerTridiagonal_isSymm n γ δ).eq

/-- Let $A$ be an $n \times n$ real matrix and $0 < i < n - 1$. Then $(Y_{\gamma,\delta} A)_{ij} =
a_{i-1,j} + a_{i+1,j}$ for every $j$. -/
theorem cornerTridiagonal_mul_apply (γ δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {i : Fin n}
    (hi₀ : 0 < (i : ℕ)) (hi : (i : ℕ) + 1 < n) (j : Fin n) :
    (cornerTridiagonal n γ δ * A) i j = A ⟨i - 1, by omega⟩ j + A ⟨i + 1, hi⟩ j := by
  rw [Matrix.mul_apply]
  exact cornerTridiagonal_mul_apply_aux γ δ hi₀ hi fun l => A l j

/-- Let $A$ be an $n \times n$ real matrix and $0 < j < n - 1$. Then $(A Y_{\gamma,\delta})_{ij} =
a_{i,j-1} + a_{i,j+1}$ for every $i$. -/
theorem mul_cornerTridiagonal_apply (γ δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    {j : Fin n} (hj₀ : 0 < (j : ℕ)) (hj : (j : ℕ) + 1 < n) :
    (A * cornerTridiagonal n γ δ) i j = A i ⟨j - 1, by omega⟩ + A i ⟨j + 1, hj⟩ := by
  rw [Matrix.mul_apply, ← cornerTridiagonal_mul_apply_aux γ δ hj₀ hj fun l => A i l]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_comm, ← transpose_apply (cornerTridiagonal n γ δ), cornerTridiagonal_transpose]

/-- The link between the displacement operators of [golub2013matrix], §12.1.7, and the
second-difference matrices of [golub2013matrix], §4.8: for every $n$,
$$2 I - Y_{0,0} = \mathcal{T}^{(DD)}_n = \operatorname{tridiag}(-1, 2, -1).$$
-/
theorem two_smul_one_sub_cornerTridiagonal_zero_zero (n : ℕ) :
    (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - cornerTridiagonal n 0 0
      = symmTridiagonalToeplitz n (-1) 2 := by
  ext i j
  rw [cornerTridiagonal_zero_zero, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    symmTridiagonalToeplitz_apply, symmTridiagonalToeplitz_apply]
  split_ifs <;> simp

/-- The **DCT-II vectors**: for $k = 0, \dots, n - 1$, the vector with entries
$$\cos\left(\frac{(2j + 1) k \pi}{2n}\right), \qquad j = 0, \dots, n - 1.$$
Up to the normalization factor $\sqrt{2/n}$ (and $\sqrt{1/n}$ for $k = 0$), these are the
columns of the matrix $\mathcal{C}_n$ of [golub2013matrix] (12.1.13). -/
noncomputable def cosineIIVec (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun j => Real.cos ((2 * ((j : ℕ) : ℝ) + 1) * (k : ℕ) * π / (2 * n))

/-- The entry $j$ of the DCT-II vector $k$ is $\cos((2j + 1) k \pi/(2n))$. -/
theorem cosineIIVec_apply (k j : Fin n) :
    cosineIIVec n k j = Real.cos ((2 * ((j : ℕ) : ℝ) + 1) * (k : ℕ) * π / (2 * n)) := rfl

/-- **The DCT-II vectors are eigenvectors of $Y_{1,1}$.** For every $k = 0, \dots, n - 1$, the
DCT-II vector $q_k$ satisfies
$$Y_{1,1} \, q_k = 2 \cos(k\pi/n) \, q_k.$$

Let $\theta = k\pi/n$. The interior rows are the identity $\cos((2j - 1)\theta/2) + \cos((2j +
3)\theta/2) = 2 \cos \theta \cos((2j + 1)\theta/2)$. In the first row the corner entry $1$
replaces $\cos(-\theta/2) = \cos(\theta/2)$, and in the last row it replaces $\cos((2n +
1)\theta/2) = \cos((2n - 1)\theta/2)$, which holds because $n\theta = k\pi$. -/
theorem cornerTridiagonal_one_one_mulVec_cosineIIVec (k : Fin n) :
    cornerTridiagonal n 1 1 *ᵥ cosineIIVec n k
      = (2 * Real.cos ((k : ℕ) * π / n)) • cosineIIVec n k := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  set θ : ℝ := (k : ℕ) * π / n with hθ
  -- the vector sampled from `g m = cos ((2 m − 1) θ / 2)` at `1, …, n`
  have hv : ∀ j : Fin n, cosineIIVec n k j
      = (fun m : ℕ => Real.cos ((2 * (m : ℝ) - 1) * (θ / 2))) ((j : ℕ) + 1) := by
    intro j
    rw [cosineIIVec_apply, hθ]
    congr 1
    push_cast
    field_simp
    ring
  -- the last row: `cos ((2n + 1) θ / 2) = cos ((2n − 1) θ / 2)` since `n θ = k π`
  have hlast : Real.cos ((2 * ((n : ℝ) + 1) - 1) * (θ / 2))
      = Real.cos ((2 * (n : ℝ) - 1) * (θ / 2)) := by
    have hkπ : (n : ℝ) * θ = (k : ℕ) * π := by rw [hθ]; field_simp
    rw [show (2 * (n : ℝ) - 1) * (θ / 2) = (k : ℕ) * π - θ / 2 by linear_combination hkπ,
      show (2 * ((n : ℝ) + 1) - 1) * (θ / 2) = (k : ℕ) * π + θ / 2 by linear_combination hkπ,
      Real.cos_sub, Real.cos_add, Real.sin_nat_mul_pi]
    ring
  funext i
  rw [cornerTridiagonal, add_mulVec, Pi.add_apply, mulVec_diagonal,
    symmTridiagonalToeplitz_mulVec_apply_of_forall_eq 1 0
      (g := fun m : ℕ => Real.cos ((2 * (m : ℝ) - 1) * (θ / 2))) hv, Pi.smul_apply, smul_eq_mul,
    hv i]
  beta_reduce
  have e1 : (if (i : ℕ) = 0 then 1 * Real.cos ((2 * ((i : ℕ) : ℝ) - 1) * (θ / 2)) else 0)
      = (if (i : ℕ) = 0 then 1 else 0)
        * Real.cos ((2 * (((i : ℕ) + 1 : ℕ) : ℝ) - 1) * (θ / 2)) := by
    split_ifs with h
    · have h' : ((i : ℕ) : ℝ) = 0 := by exact_mod_cast h
      rw [one_mul, one_mul, show (2 * (((i : ℕ) + 1 : ℕ) : ℝ) - 1) * (θ / 2)
        = -((2 * ((i : ℕ) : ℝ) - 1) * (θ / 2)) by push_cast; rw [h']; ring, Real.cos_neg]
    · ring
  have e2 : (if (i : ℕ) + 1 = n then 1 * Real.cos ((2 * (((i : ℕ) + 2 : ℕ) : ℝ) - 1) * (θ / 2))
        else 0)
      = (if (i : ℕ) + 1 = n then 1 else 0)
        * Real.cos ((2 * (((i : ℕ) + 1 : ℕ) : ℝ) - 1) * (θ / 2)) := by
    split_ifs with h
    · have h' : (n : ℝ) = ((i : ℕ) : ℝ) + 1 := by exact_mod_cast h.symm
      rw [one_mul, one_mul, show (2 * (((i : ℕ) + 2 : ℕ) : ℝ) - 1) * (θ / 2)
          = (2 * ((n : ℝ) + 1) - 1) * (θ / 2) by push_cast; rw [h']; ring,
        show (2 * (((i : ℕ) + 1 : ℕ) : ℝ) - 1) * (θ / 2) = (2 * (n : ℝ) - 1) * (θ / 2) by
          push_cast; rw [h'], hlast]
    · ring
  rw [e1, e2]
  have key := cos_add_cos_of_eq (θ := θ) (A := (2 * ((i : ℕ) : ℝ) - 1) * (θ / 2))
    (B := (2 * (((i : ℕ) + 1 : ℕ) : ℝ) - 1) * (θ / 2))
    (C := (2 * (((i : ℕ) + 2 : ℕ) : ℝ) - 1) * (θ / 2)) (by push_cast; ring) (by push_cast; ring)
  linear_combination key

/-- The DCT-II vectors diagonalize the symmetric Neumann second difference $2 I - Y_{1,1}$: the
DCT-II vector $q_k$ is an eigenvector with eigenvalue $4 \sin^2(k\pi/(2n))$. -/
theorem two_smul_one_sub_cornerTridiagonal_one_one_mulVec_cosineIIVec (k : Fin n) :
    ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - cornerTridiagonal n 1 1) *ᵥ cosineIIVec n k
      = (4 * Real.sin ((k : ℕ) * π / (2 * n)) ^ 2) • cosineIIVec n k := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, cornerTridiagonal_one_one_mulVec_cosineIIVec,
    ← sub_smul, show (k : ℕ) * π / (2 * n) = ((k : ℕ) * π / n) / 2 by ring,
    ← Real.two_sub_two_mul_cos]

/-- The angle $k\pi/n$ of a DCT-II vector lies in $[0, \pi)$. -/
private theorem cosineII_angle_mem (k : Fin n) :
    0 ≤ (k : ℕ) * π / n ∧ (k : ℕ) * π / n < π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  have hk : ((k : ℕ) : ℝ) < n := by exact_mod_cast k.isLt
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hn]
  nlinarith [Real.pi_pos]

/-- The squared length of the DCT-II vector $q_k$ is $n$ for $k = 0$ and $n/2$ for $k > 0$. -/
private theorem sum_cosineIIVec_mul_self (k : Fin n) :
    ∑ j : Fin n, cosineIIVec n k j * cosineIIVec n k j
      = if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  split_ifs with hk
  · simp [cosineIIVec_apply, hk]
  have hterm : ∀ j : Fin n, cosineIIVec n k j * cosineIIVec n k j
      = 1 / 2 + Real.cos ((2 * ((j : ℕ) : ℝ) + 1) * ((k : ℕ) * π / n)) / 2 := by
    intro j
    rw [cosineIIVec_apply, ← sq, Real.cos_sq]
    congr 3
    field_simp
  have hψ : Real.sin ((k : ℕ) * π / n) ≠ 0 := by
    have hk0 : (0 : ℝ) < (k : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (cosineII_angle_mem k).2).ne'
  have hsum : ∑ j ∈ Finset.range n, Real.cos ((2 * (j : ℝ) + 1) * ((k : ℕ) * π / n)) = 0 := by
    have h := Real.two_mul_sin_mul_sum_range_cos_odd ((k : ℕ) * π / n) n
    rw [show 2 * (n : ℝ) * ((k : ℕ) * π / n) = ((2 * (k : ℕ) : ℕ) : ℝ) * π by
      push_cast; field_simp, Real.sin_nat_mul_pi] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hψ)
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
    Fin.sum_univ_eq_sum_range fun j => Real.cos ((2 * (j : ℝ) + 1) * ((k : ℕ) * π / n)), hsum]
  ring

/-- **Orthogonality of the DCT-II vectors.** For all $k, l = 0, \dots, n - 1$, the DCT-II vectors
satisfy $q_k \cdot q_l = 0$ for $k \neq l$, and $q_k \cdot q_k = n$ for $k = 0$ and $n/2$ for
$k > 0$.

Off the diagonal this is the orthogonality of eigenvectors of the symmetric matrix $Y_{1,1}$ for
the distinct eigenvalues $2 \cos(k\pi/n)$. On the diagonal it is a telescoping sum of cosines. -/
theorem dotProduct_cosineIIVec (k l : Fin n) :
    cosineIIVec n k ⬝ᵥ cosineIIVec n l
      = if k = l then (if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, dotProduct]
    exact sum_cosineIIVec_mul_self k
  rw [ite_eq_right hkl]
  have hsymm : cosineIIVec n k ⬝ᵥ (cornerTridiagonal n 1 1 *ᵥ cosineIIVec n l)
      = (cornerTridiagonal n 1 1 *ᵥ cosineIIVec n k) ⬝ᵥ cosineIIVec n l := by
    rw [dotProduct_mulVec, ← vecMul_transpose, cornerTridiagonal_isSymm]
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  have hcos : Real.cos ((k : ℕ) * π / n) ≠ Real.cos ((l : ℕ) * π / n) := by
    intro h
    have hk := cosineII_angle_mem k
    have hl := cosineII_angle_mem l
    have heq := Real.injOn_cos ⟨hk.1, hk.2.le⟩ ⟨hl.1, hl.2.le⟩ h
    have hπn : π / n ≠ 0 := div_ne_zero Real.pi_ne_zero hn.ne'
    have h' : ((k : ℕ) : ℝ) * (π / n) = (l : ℕ) * (π / n) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact heq
    exact hkl (Fin.ext (by exact_mod_cast mul_right_cancel₀ hπn h'))
  rw [cornerTridiagonal_one_one_mulVec_cosineIIVec, cornerTridiagonal_one_one_mulVec_cosineIIVec,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsymm
  have h2 : (Real.cos ((l : ℕ) * π / n) - Real.cos ((k : ℕ) * π / n))
      * (cosineIIVec n k ⬝ᵥ cosineIIVec n l) = 0 := by linear_combination hsymm / 2
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hcos))

end CornerTridiagonal
/-!
### The general tridiagonal Toeplitz matrix

A tridiagonal Toeplitz matrix whose two off-diagonals have the *same sign* is similar, through a
diagonal matrix, to a symmetric one, so its spectrum is again a family of cosines. The similarity is
$\operatorname{diag}(1, d, d^2, \dots)$ with $d^2 = a/c$. It turns the two off-diagonals $a$ and $c$
into the common value $c d$, whose square is $a c$.
-/

section General

variable (c : ℝ)

/-- The **tridiagonal Toeplitz matrix** $\operatorname{tridiag}(a, b, c)$: the $n \times n$ real
matrix with $b$ on the diagonal, $a$ on the subdiagonal, $c$ on the superdiagonal and $0$
elsewhere. The matrix $\operatorname{tridiag}(a, b, a)$ of `Matrix.symmTridiagonalToeplitz` is
the case $c = a$. -/
def tridiagonalToeplitz (n : ℕ) (a b c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) = j then b else if (j : ℕ) + 1 = i then a else if (i : ℕ) + 1 = j then c else 0

/-- The entries of $\operatorname{tridiag}(a, b, c)$: $b$ if $i = j$, $a$ if $j + 1 = i$, $c$ if
$i + 1 = j$, and $0$ otherwise. -/
theorem tridiagonalToeplitz_apply (i j : Fin n) :
    tridiagonalToeplitz n a b c i j =
      if (i : ℕ) = j then b else if (j : ℕ) + 1 = i then a else
        if (i : ℕ) + 1 = j then c else 0 := rfl

/-- The symmetric tridiagonal Toeplitz matrix is the case of equal off-diagonals:
`Matrix.symmTridiagonalToeplitz n a b` is `Matrix.tridiagonalToeplitz n a b a`. -/
theorem symmTridiagonalToeplitz_eq_tridiagonalToeplitz (n : ℕ) (a b : ℝ) :
    symmTridiagonalToeplitz n a b = tridiagonalToeplitz n a b a := by
  ext i j
  rw [symmTridiagonalToeplitz_apply', tridiagonalToeplitz_apply]
  split_ifs with h1 h2 h3 h4 <;> first | rfl | omega

/-- The tridiagonal Toeplitz matrix $\operatorname{tridiag}(\beta, \delta, \gamma)$ of order $N + 1$
is the matrix `Matrix.tridiagonalOf` of `Numlib.LinearAlgebra.Matrix.Special.Hessenberg` with the
constant bands $\beta$, $\delta$ and $\gamma$. Thus the results on `Matrix.tridiagonalOf`
(products, bandwidths, matrix-vector products) apply to it. -/
theorem tridiagonalToeplitz_eq_tridiagonalOf (N : ℕ) (β δ γ : ℝ) :
    tridiagonalToeplitz (N + 1) β δ γ = tridiagonalOf (fun _ => β) (fun _ => δ) fun _ => γ := by
  ext i j
  simp only [tridiagonalToeplitz_apply, tridiagonalOf, of_apply]
  split_ifs <;> first | rfl | omega

/-- The three-term row of $\operatorname{tridiag}(a, b, a)$ of order $N + 1$, without the boundary
terms in the first and the last row. For $v \in \mathbb{R}^{N+1}$ and $i = 0, \dots, N$,
$$(\operatorname{tridiag}(a, b, a) \, v)_i = a v_{i-1} + b v_i + a v_{i+1},$$
where the term $a v_{i-1}$ is absent for $i = 0$ and the term $a v_{i+1}$ is absent for $i = N$.
This is `Matrix.tridiagonalOf_mulVec` for constant bands. -/
theorem symmTridiagonalToeplitz_mulVec_apply' {N : ℕ} (a b : ℝ) (v : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    (symmTridiagonalToeplitz (N + 1) a b *ᵥ v) i
      = (if h : 0 < (i : ℕ) then a * v ⟨i - 1, by omega⟩ else 0) + b * v i
        + (if h : (i : ℕ) < N then a * v ⟨i + 1, by omega⟩ else 0) := by
  rw [symmTridiagonalToeplitz_eq_tridiagonalToeplitz, tridiagonalToeplitz_eq_tridiagonalOf,
    tridiagonalOf_mulVec]

/-- **The row bound in the maximum norm.** For $v \in \mathbb{R}^{N+1}$ and every $i$,
$$|(\operatorname{tridiag}(a, b, a) \, v)_i| \le (2|a| + |b|) \, \|v\|_\infty.$$
The absolute row sums of the matrix are at most $2|a| + |b|$. The bound is used for the
stability of the forward scheme for the heat equation in [han2009theoretical], Example 6.3.3. -/
theorem abs_symmTridiagonalToeplitz_mulVec_apply_le {N : ℕ} (a b : ℝ) (v : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    |(symmTridiagonalToeplitz (N + 1) a b *ᵥ v) i| ≤ (2 * |a| + |b|) * ‖v‖ := by
  rw [symmTridiagonalToeplitz_mulVec_apply']
  have hv : ∀ j, |v j| ≤ ‖v‖ := fun j => (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v j)
  have h1 : |if h : 0 < (i : ℕ) then a * v ⟨i - 1, by omega⟩ else 0| ≤ |a| * ‖v‖ := by
    split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg a)
    · rw [abs_zero]; positivity
  have h2 : |if h : (i : ℕ) < N then a * v ⟨i + 1, by omega⟩ else 0| ≤ |a| * ‖v‖ := by
    split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg a)
    · rw [abs_zero]; positivity
  have h3 : |b * v i| ≤ |b| * ‖v‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg b)
  calc _ ≤ |if h : 0 < (i : ℕ) then a * v ⟨i - 1, by omega⟩ else 0| + |b * v i|
        + |if h : (i : ℕ) < N then a * v ⟨i + 1, by omega⟩ else 0| := abs_add_three _ _ _
    _ ≤ |a| * ‖v‖ + |b| * ‖v‖ + |a| * ‖v‖ := add_le_add (add_le_add h1 h3) h2
    _ = (2 * |a| + |b|) * ‖v‖ := by ring

/-- Transposition exchanges the two off-diagonals: $\operatorname{tridiag}(a, b, c)^T =
\operatorname{tridiag}(c, b, a)$. -/
theorem tridiagonalToeplitz_transpose (n : ℕ) (a b c : ℝ) :
    (tridiagonalToeplitz n a b c)ᵀ = tridiagonalToeplitz n c b a := by
  ext i j
  rw [transpose_apply, tridiagonalToeplitz_apply, tridiagonalToeplitz_apply]
  split_ifs <;> first | rfl | omega

/-- The matrix $\operatorname{diag}(1, d, d^2, \dots, d^{n-1})$ as a unit of the matrix ring, for
$d \neq 0$. -/
private noncomputable def diagPowUnit (n : ℕ) {d : ℝ} (hd : d ≠ 0) :
    (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := diagonal fun i : Fin n => d ^ (i : ℕ)
  inv := diagonal fun i : Fin n => (d ^ (i : ℕ))⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp [mul_inv_cancel₀ (pow_ne_zero (i : ℕ) hd)]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp [inv_mul_cancel₀ (pow_ne_zero (i : ℕ) hd)]

/-- The symmetrizing similarity: if $c \neq 0$ and $d^2 = a/c$, then $\operatorname{tridiag}(a, b,
c) \, D = D \, \operatorname{tridiag}(c d, b, c d)$ for
$D = \operatorname{diag}(1, d, d^2, \dots)$. -/
private theorem tridiagonalToeplitz_mul_diagonal_pow (n : ℕ) (a b c d : ℝ) (hc : c ≠ 0)
    (hd : d ^ 2 = a / c) :
    tridiagonalToeplitz n a b c * diagonal (fun i : Fin n => d ^ (i : ℕ))
      = diagonal (fun i : Fin n => d ^ (i : ℕ)) * symmTridiagonalToeplitz n (c * d) b := by
  have hac : c * d ^ 2 = a := by rw [hd]; field_simp
  ext i j
  rw [mul_diagonal, diagonal_mul, tridiagonalToeplitz_apply, symmTridiagonalToeplitz_apply']
  by_cases h1 : (i : ℕ) = j
  · rw [ite_eq_left h1, ite_eq_left h1, h1]
    ring
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (j : ℕ) + 1 = i
  · rw [ite_eq_left h2, ite_eq_left (Or.inr h2), ← h2, pow_succ]
    rw [← hac]
    ring
  rw [ite_eq_right h2]
  by_cases h3 : (i : ℕ) + 1 = j
  · rw [ite_eq_left h3, ite_eq_left (Or.inl h3), ← h3, pow_succ]
    ring
  · rw [ite_eq_right h3, ite_eq_right (by tauto)]
    ring

/-- For $b, t, \mu \in \mathbb{R}$, $\mu = b + 2(-t) \cos \theta_k$ for some $k$ if and only if
$\mu = b + 2 t \cos \theta_k$ for some $k$: the reflection $k \mapsto n - 1 - k$ changes the
sign of $\cos \theta_k$. -/
private theorem exists_eq_add_cos_neg_iff (n : ℕ) (b t μ : ℝ) :
    (∃ k : Fin n, μ = b + 2 * (-t) * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))) ↔
      ∃ k : Fin n, μ = b + 2 * t * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcos : ∀ k : Fin n, Real.cos ((((k.rev : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))
      = -Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) := by
    intro k
    have hval : ((k.rev : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) - (((k : ℕ) : ℝ) + 1) := by
      have hle : (k : ℕ) + 1 ≤ n := k.isLt
      rw [Fin.val_rev, Nat.cast_sub hle]
      push_cast
      ring
    rw [hval, ← Real.cos_pi_sub]
    congr 1
    field_simp
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.rev, by rw [hcos]; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.rev, by rw [hcos]; ring⟩

/-- The spectrum of $\operatorname{tridiag}(a, b, 0)$, which is lower triangular, is $\{b\}$ for
$n \ge 1$ and empty for $n = 0$. -/
private theorem mem_spectrum_tridiagonalToeplitz_super_zero (n : ℕ) (a b μ : ℝ) :
    μ ∈ spectrum ℝ (tridiagonalToeplitz n a b 0) ↔ ∃ _k : Fin n, μ = b := by
  set M : Matrix (Fin n) (Fin n) ℝ :=
    algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ - tridiagonalToeplitz n a b 0 with hM
  have hentry : ∀ i j : Fin n, M i j
      = (if i = j then μ else 0) - tridiagonalToeplitz n a b 0 i j := by
    intro i j
    rw [hM, Matrix.sub_apply, algebraMap_matrix_apply]
    simp
  have hlow : M.IsLowerTriangular := by
    intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have hne : ¬ (i = j) := ne_of_lt hij
    have hne' : ¬ ((i : ℕ) = j) := fun h => hne (Fin.ext h)
    rw [hentry, ite_eq_right hne, tridiagonalToeplitz_apply, ite_eq_right hne',
      ite_eq_right (by omega)]
    split_ifs <;> ring
  have hdiag : ∀ i : Fin n, M i i = μ - b := by
    intro i
    rw [hentry, ite_eq_left rfl, tridiagonalToeplitz_apply, ite_eq_left rfl]
  have hdet : M.det = (μ - b) ^ n := by
    rw [det_of_isLowerTriangular M hlow]
    simp [hdiag]
  rw [spectrum.mem_iff, ← hM, Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, not_not,
    pow_eq_zero_iff', sub_eq_zero]
  constructor
  · rintro ⟨hμ, hn⟩
    exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, hμ⟩
  · rintro ⟨k, hμ⟩
    exact ⟨hμ, by have := k.isLt; omega⟩

/-- **The spectrum of a tridiagonal Toeplitz matrix** whose two off-diagonals have the same sign.
Let $a, b, c \in \mathbb{R}$ with $a c \ge 0$. Then $\mu \in \mathbb{R}$ is an eigenvalue of
$\operatorname{tridiag}(a, b, c)$ if and only if
$$\mu = b + 2 \sqrt{a c} \cos \frac{(k + 1)\pi}{n + 1}$$
for some $k = 0, \dots, n - 1$.

For $a c > 0$ the matrix is similar through $\operatorname{diag}(1, d, d^2, \dots)$ to
$\operatorname{tridiag}(\sqrt{ac}, b, \sqrt{ac})$ up to a sign of the off-diagonal, and that
sign only reflects the family of cosines. For $a c = 0$ the matrix is triangular and its only
eigenvalue is $b$, which the formula also gives. -/
theorem tridiagonalToeplitz_hasEigenvalue_iff (n : ℕ) (a b c : ℝ) (hac : 0 ≤ a * c) (μ : ℝ) :
    Module.End.HasEigenvalue (toEuclideanLin (tridiagonalToeplitz n a b c)) μ ↔
      ∃ k : Fin n, μ = b + 2 * Real.sqrt (a * c)
        * Real.cos ((((k : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1)) := by
  rw [hasEigenvalue_toEuclideanLin_iff]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [mem_spectrum_tridiagonalToeplitz_super_zero]
    simp
  rcases eq_or_ne a 0 with rfl | ha
  · have htr : tridiagonalToeplitz n 0 b c = (tridiagonalToeplitz n c b 0)ᵀ := by
      rw [tridiagonalToeplitz_transpose]
    rw [htr, spectrum_transpose, mem_spectrum_tridiagonalToeplitz_super_zero]
    simp
  -- the nondegenerate case: a diagonal similarity to a symmetric tridiagonal Toeplitz matrix
  have hacpos : 0 < a * c := lt_of_le_of_ne hac (Ne.symm (mul_ne_zero ha hc))
  have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  have hdiv : 0 < a / c := by
    have hrw : a / c = a * c / c ^ 2 := by field_simp
    rw [hrw]
    exact div_pos hacpos hc2
  set d : ℝ := Real.sqrt (a / c) with hddef
  have hd : d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hdiv)
  have hd2 : d ^ 2 = a / c := Real.sq_sqrt hdiv.le
  set u : (Matrix (Fin n) (Fin n) ℝ)ˣ := diagPowUnit n hd with hu
  have huval : (u : Matrix (Fin n) (Fin n) ℝ) = diagonal fun i : Fin n => d ^ (i : ℕ) := rfl
  have hconj : (u : Matrix (Fin n) (Fin n) ℝ) * symmTridiagonalToeplitz n (c * d) b
      * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) = tridiagonalToeplitz n a b c := by
    rw [huval, ← tridiagonalToeplitz_mul_diagonal_pow n a b c d hc hd2, mul_assoc, ← huval,
      u.mul_inv, mul_one]
  rw [← hconj, spectrum.units_conjugate, ← hasEigenvalue_toEuclideanLin_iff,
    symmTridiagonalToeplitz_hasEigenvalue_iff]
  have hsq : (c * d) ^ 2 = a * c := by
    rw [mul_pow, hd2]
    field_simp
  have habs : |c * d| = Real.sqrt (a * c) := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  rcases abs_choice (c * d) with h | h
  · rw [← habs, h]
  · rw [← habs, ← exists_eq_add_cos_neg_iff, h]

/-! ### The centred advection-diffusion matrix $\operatorname{tridiag}(-(1 + p), 2, -(1 - p))$ -/

/-- The negative of a tridiagonal Toeplitz matrix is the tridiagonal Toeplitz matrix of the negated
bands: $-\operatorname{tridiag}(x, y, z) = \operatorname{tridiag}(-x, -y, -z)$. -/
theorem neg_tridiagonalToeplitz (m : ℕ) (x y z : ℝ) :
    -Matrix.tridiagonalToeplitz m x y z = Matrix.tridiagonalToeplitz m (-x) (-y) (-z) := by
  ext i j
  rw [Matrix.neg_apply, Matrix.tridiagonalToeplitz_apply, Matrix.tridiagonalToeplitz_apply]
  split_ifs <;> simp

/-- The matrix of the stabilized centred scheme is the sum of the symmetric model Laplacian and a
multiple of the antisymmetric centred advection matrix: for $p \in \mathbb{R}$,
$$\operatorname{tridiag}(-(1 + p), 2, -(1 - p)) = \operatorname{tridiag}(-1, 2, -1) + p
  \operatorname{tridiag}(-1, 0, 1).$$
-/
theorem tridiagonalToeplitz_eq_add_smul (m : ℕ) (p : ℝ) :
    Matrix.tridiagonalToeplitz m (-(1 + p)) 2 (-(1 - p))
      = Matrix.symmTridiagonalToeplitz m (-1) 2 + p • Matrix.tridiagonalToeplitz m (-1) 0 1 := by
  rw [Matrix.symmTridiagonalToeplitz_eq_tridiagonalToeplitz]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.tridiagonalToeplitz_apply,
    Matrix.tridiagonalToeplitz_apply, Matrix.tridiagonalToeplitz_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The centred advection matrix $\operatorname{tridiag}(-1, 0, 1)$ is antisymmetric, so its
quadratic form is zero: $x^T \operatorname{tridiag}(-1, 0, 1) \, x = 0$ for every
$x \in \mathbb{R}^m$. The advective term adds nothing to the energy of the discrete operator. -/
theorem dotProduct_mulVec_tridiagonalToeplitz_antisymm {m : ℕ} (x : Fin m → ℝ) :
    x ⬝ᵥ (Matrix.tridiagonalToeplitz m (-1) 0 1 *ᵥ x) = 0 := by
  have htr : (Matrix.tridiagonalToeplitz m (-1) 0 1)ᵀ = -Matrix.tridiagonalToeplitz m (-1) 0 1 := by
    rw [Matrix.tridiagonalToeplitz_transpose, neg_tridiagonalToeplitz]
    norm_num
  have h1 : x ⬝ᵥ (Matrix.tridiagonalToeplitz m (-1) 0 1 *ᵥ x)
      = x ⬝ᵥ ((Matrix.tridiagonalToeplitz m (-1) 0 1)ᵀ *ᵥ x) := by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [htr, Matrix.neg_mulVec, dotProduct_neg] at h1
  linarith

/-- The quadratic form of the matrix of the stabilized scheme is that of the model Laplacian, so it
is positive: for every $p \in \mathbb{R}$ and every nonzero $x \in \mathbb{R}^m$,
$$x^T \operatorname{tridiag}(-(1 + p), 2, -(1 - p)) \, x = x^T \operatorname{tridiag}(-1, 2, -1)
  \, x > 0.$$
-/
theorem dotProduct_mulVec_tridiagonalToeplitz_pos {m : ℕ} (p : ℝ) {x : Fin m → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (Matrix.tridiagonalToeplitz m (-(1 + p)) 2 (-(1 - p)) *ᵥ x) := by
  rw [tridiagonalToeplitz_eq_add_smul, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_tridiagonalToeplitz_antisymm, mul_zero, add_zero]
  simpa using (Matrix.posDef_symmTridiagonalToeplitz_neg_one_two m).dotProduct_mulVec_pos hx

/-- **The matrix of the stabilized scheme is an M-matrix** ([quarteroni2000numerical], Exercise
12.13). Let $c > 0$ and $|p| \le 1$. Then $c \operatorname{tridiag}(-(1 + p), 2, -(1 - p))$ is
an M-matrix.

Here $p$ is the number $\mathrm{Pe}^*$ of the source, and the condition $|p| \le 1$ is
$|\mathrm{Pe}^*| \le 1$. The off-diagonal entries $-(1 \pm p)$ are nonpositive, and the
quadratic form is that of the model Laplacian, which is positive definite. -/
theorem isMMatrix_smul_tridiagonalToeplitz {m : ℕ} {c p : ℝ} (hc : 0 < c) (hp : |p| ≤ 1) :
    (c • Matrix.tridiagonalToeplitz m (-(1 + p)) 2 (-(1 - p))).IsMMatrix := by
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  refine Matrix.isMMatrix_of_forall_dotProduct_mulVec_pos (fun x hx => ?_) fun i j hij => ?_
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (dotProduct_mulVec_tridiagonalToeplitz_pos p hx)
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.tridiagonalToeplitz_apply]
    split_ifs with h1 h2 h3
    · exact absurd (Fin.val_injective h1) hij
    · nlinarith
    · nlinarith
    · simp

end General

end Matrix
