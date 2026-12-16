/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.Analysis.Normed.Operator.Spectrum.MinMax
import Numlib.Analysis.Normed.Operator.Spectrum.Normal
import Numlib.Analysis.Normed.Operator.Spectrum.NumericalRange
import Numlib.LinearAlgebra.Eigenspace.Pencil

/-!
# Symmetric-definite and definite pencils

Let $A, B \in \mathbb{K}^{N \times N}$, over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, be
Hermitian. The pencil $A - \lambda B$ is **symmetric-definite** if $B$ is positive definite. Its
eigenvalues are real, and they are the eigenvalues of the Hermitian matrix $W^H A W$ for any $W$
with $W^H B W = I$. This module sorts them decreasingly, $\lambda_0 \ge \dots \ge \lambda_{N-1}$,
and gives their max–min and min–max characterizations by the generalized Rayleigh quotient
$\operatorname{Re}(x^H A x) / \operatorname{Re}(x^H B x)$ and the trace-min principle. The pair
$(A, B)$ is **definite** if its Crawford number
$$c(A, B) = \min_{\|x\|_2 = 1} \sqrt{(x^H A x)^2 + (x^H B x)^2}$$
is positive. The module proves Stewart's perturbation bound for the eigenvalues of a
symmetric-definite pencil in terms of $c(A, B)$, the simultaneous diagonalization of a pair by
congruence, and Gershgorin regions for a real pencil. The presentation follows [golub2013matrix],
§8.7.1–8.7.3, together with G. W. Stewart, *Perturbation bounds for the definite generalized
eigenvalue problem*, Linear Algebra Appl. 23 (1979), and Stewart and Sun, *Matrix Perturbation
Theory*, §VI.1–VI.3.

`Numlib.LinearAlgebra.Eigenspace.Pencil` has the general vocabulary of pencils
(`Matrix.pencilSpectrum`, `Matrix.HasPencilEigenvector`) and the simultaneous diagonalization of a
Hermitian and a positive definite matrix (`Matrix.exists_simultaneous_diagonalization`). This module
continues it for symmetric-definite pencils, where the order of the real eigenvalues enters through
min–max and perturbation theory.

## Main definitions

* `Matrix.pencilEigenvalues`: the eigenvalues of a symmetric-definite pencil, sorted decreasingly.
* `Matrix.crawfordNumber`: the Crawford number $c(A, B)$ of a pair.
* `Matrix.offDiagSum`: the off-diagonal absolute row sum $o_k^A = \sum_{i \neq k} |a_{ki}|$ of a
  real matrix.

## Main results

* `Matrix.pencilEigenvalues_eq_of_conj_eq_one`: the pencil eigenvalues are the sorted eigenvalues of
  $W^H A W$ for every $W$ with $W^H B W = I$.
* `Matrix.pencilSpectrum_eq_range_pencilEigenvalues`: the pencil eigenvalues are the eigenvalues of
  the pencil.
* `Matrix.isGreatest_pencilEigenvalues` and `Matrix.isLeast_pencilEigenvalues`: the max–min and
  min–max characterizations of the pencil eigenvalues by the generalized Rayleigh quotient.
* `Matrix.isLeast_re_trace_conjTranspose_mul_mul`: the trace-min principle of Sameh and Wisniewski,
  $\min \{\operatorname{Re} \operatorname{tr}(V^H A V) : V^H B V = I_k\}$ is the sum of the $k$
  smallest pencil eigenvalues.
* `Matrix.crawfordNumber_pos_of_posDef`: a pair with a positive definite second matrix is definite.
* `Matrix.crawfordNumber_sub_le`: the Crawford number is $1$-Lipschitz in the pair.
* `Matrix.sin_abs_arctan_pencilEigenvalues_sub_le`: Stewart's perturbation theorem, $\sin |\arctan
  \lambda_i - \arctan \mu_i| \le \varepsilon / c(A, B)$.
* `Matrix.isMinOn_pencil_residual`: the generalized Rayleigh quotient minimizes the $B^{-1}$-norm
  residual $\|Ax - \lambda Bx\|_{B^{-1}}$.
* `Matrix.exists_isUnit_conj_diagonal_of_posSemidef_combination`: Theorem 8.7.1 of
  [golub2013matrix], simultaneous diagonalization by congruence when a combination
  $\mu A + (1 - \mu) B$ with $\mu \in [0, 1]$ is positive semidefinite with the right kernel.
* `Matrix.exists_posDef_rotation_of_crawfordNumber_pos_complex`: over $\mathbb{C}$, a definite pair
  has a rotation $\sin\theta \, A + \cos\theta \, B$ that is positive definite.
* `Matrix.exists_abs_sub_le_of_mulVec_eq` and `Matrix.mem_gershgorin_interval`: the Gershgorin
  regions $|h_{kk} - \mu m_{kk}| \le o_k^H + |\mu| \, o_k^M$ of a real pencil and the intervals that
  they bound.

## Implementation notes

* The pencil eigenvalues are defined through a normalizer $W$ with $W^H B W = I$, chosen by
  `Matrix.PosDef.exists_isUnit_conj_eq_one`. They are indexed by `Fin (Fintype.card n)`, from $0$,
  and sorted decreasingly as Mathlib's `Matrix.IsHermitian.eigenvalues₀` are.
* The Crawford number takes the square root, as Stewart does. The display (8.7.4) of
  [golub2013matrix] omits it. With the square root, $c(A, B)$ scales like the matrices, which the
  ratio $\varepsilon / c(A, B)$ of Theorem 8.7.3 needs.
* Theorem 8.7.3 of [golub2013matrix] states $|\arctan \lambda_i - \arctan \mu_i| \le
  \arctan(\varepsilon / c)$. This is false already for $N = 1$: for $A = 0$, $B = 1$,
  $E_A = \sqrt{3}/4$ and $E_B = -1/4$, one has $\varepsilon = 1/2 < c = 1$, and the difference is
  $\pi / 6 > \arctan(1/2)$. Its claim that the perturbed pencil is symmetric-definite also fails.
  `Matrix.sin_abs_arctan_pencilEigenvalues_sub_le` proves the bound on
  $\sin |\arctan \lambda_i - \arctan \mu_i|$, with the positive definiteness of $B + E_B$ as a
  hypothesis. A definite pair stays definite under a perturbation with $\varepsilon < c(A, B)$
  (`Matrix.crawfordNumber_sub_le`).
* The rotation theorem fails over $\mathbb{R}$ for $N = 2$, because the real joint numerical range
  need not be convex: $A = \operatorname{diag}(1, -1)$ and $B = \begin{bmatrix} 0 & 1 \\ 1 & 0
  \end{bmatrix}$ have Crawford number $1$, but every $\sin\theta \, A + \cos\theta \, B$ has trace
  $0$.
* The simultaneous diagonalization rests on
  `Matrix.exists_isUnit_conj_diagonal_of_posSemidef_of_ker_le` (a positive semidefinite $C$ and a
  Hermitian $D$ with $\ker C \subseteq \ker D$), through the simultaneous unitary diagonalization of
  commuting Hermitian matrices, `Matrix.IsHermitian.exists_unitary_conj_diagonal_of_commute` of
  `Numlib.Analysis.Normed.Operator.Spectrum.Normal`.
-/

open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The sorted eigenvalues of a Hermitian matrix depend only on its characteristic polynomial. -/
private theorem eigenvalues₀_eq_of_charpoly_eq {C C' : Matrix n n 𝕜} (hC : C.IsHermitian)
    (hC' : C'.IsHermitian) (h : C.charpoly = C'.charpoly) :
    hC.eigenvalues₀ = hC'.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← hC.sort_roots_charpoly_eq_eigenvalues₀,
    ← hC'.sort_roots_charpoly_eq_eigenvalues₀, h]

omit [DecidableEq n] in
/-- If $A$ is Hermitian, then the congruence $W^H A W$ is Hermitian for every square matrix $W$.
This is Mathlib's `Matrix.isHermitian_conjTranspose_mul_mul`, with `star` for the conjugate
transpose. -/
theorem isHermitian_star_mul_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (W : Matrix n n 𝕜) : (star W * A * W).IsHermitian := by
  rw [star_eq_conjTranspose]; exact isHermitian_conjTranspose_mul_mul W hA

/-- **The sorted eigenvalues of a symmetric-definite pencil.** Let $A \in \mathbb{K}^{N \times N}$
be Hermitian and $B \in \mathbb{K}^{N \times N}$ positive definite. The pencil eigenvalues
$\lambda_0 \ge \dots \ge \lambda_{N-1}$ of $(A, B)$ are the eigenvalues, sorted decreasingly, of
the Hermitian matrix $W^H A W$, where $W$ is a normalizer with $W^H B W = I$. These are the
$\lambda_1 \ge \dots \ge \lambda_n$ of Theorem 8.7.3 of [golub2013matrix], indexed here from
$0$.

The normalizer is chosen by `Matrix.PosDef.exists_isUnit_conj_eq_one`. The eigenvalues do not
depend on it (`Matrix.pencilEigenvalues_eq_of_conj_eq_one`), and they are the eigenvalues of the
pencil (`Matrix.pencilSpectrum_eq_range_pencilEigenvalues`). -/
noncomputable def pencilEigenvalues {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    Fin (Fintype.card n) → ℝ :=
  (isHermitian_star_mul_mul hA hB.exists_isUnit_conj_eq_one.choose).eigenvalues₀

/-- The pencil eigenvalues decrease: $i \le j$ implies $\lambda_j \le \lambda_i$. -/
theorem pencilEigenvalues_antitone {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    Antitone (pencilEigenvalues hA hB) :=
  IsHermitian.eigenvalues₀_antitone _

/-- **Independence of the normalizer.** Let $A$ be Hermitian and $B$ positive definite. For every
$W$ with $W^H B W = I$, the sorted eigenvalues of $W^H A W$ are the pencil eigenvalues of
$(A, B)$.

Two normalizers $W_0$ and $W$ differ by the unitary right factor $U = W_0^{-1} W$, since
$U^H U = W^H B W = I$, and a unitary similarity preserves the characteristic polynomial. -/
theorem pencilEigenvalues_eq_of_conj_eq_one {A B W : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (hW : star W * B * W = 1) :
    (isHermitian_star_mul_mul hA W).eigenvalues₀ = pencilEigenvalues hA hB := by
  obtain ⟨hW₀u, hW₀⟩ := hB.exists_isUnit_conj_eq_one.choose_spec
  set W₀ := hB.exists_isUnit_conj_eq_one.choose
  have hd : IsUnit W₀.det := (isUnit_iff_isUnit_det W₀).1 hW₀u
  set U := W₀⁻¹ * W with hU
  have hWU : W = W₀ * U := by rw [hU, mul_nonsing_inv_cancel_left _ _ hd]
  have hUU : star U * U = 1 := by
    calc star U * U = star U * (star W₀ * B * W₀) * U := by rw [hW₀, Matrix.mul_one]
      _ = star (W₀ * U) * B * (W₀ * U) := by
        rw [show star (W₀ * U) = star U * star W₀ from star_mul W₀ U]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hWU, hW]
  have hUu : U ∈ unitaryGroup n 𝕜 := mem_unitaryGroup_iff'.2 hUU
  have hC : star W * A * W = star U * (star W₀ * A * W₀) * U := by
    rw [hWU, star_mul]; simp only [Matrix.mul_assoc]
  refine eigenvalues₀_eq_of_charpoly_eq _ _ ?_
  rw [hC, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    mem_unitaryGroup_iff.1 hUu, Matrix.mul_one]

/-- **The pencil eigenvalues are the eigenvalues of the pencil.** Let $A$ be Hermitian and $B$
positive definite. Then the spectrum $\sigma(A, B) = \{\mu \in \mathbb{K} : \det(A - \mu B) =
0\}$ of the pencil is the set of the pencil eigenvalues $\lambda_0, \dots, \lambda_{N-1}$, as
elements of $\mathbb{K}$. -/
theorem pencilSpectrum_eq_range_pencilEigenvalues {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) :
    pencilSpectrum A B = Set.range fun i => (pencilEigenvalues hA hB i : 𝕜) := by
  obtain ⟨hW₀u, hW₀⟩ := hB.exists_isUnit_conj_eq_one.choose_spec
  set W₀ := hB.exists_isUnit_conj_eq_one.choose
  set C := star W₀ * A * W₀
  have hC := isHermitian_star_mul_mul hA W₀
  have hpe : pencilEigenvalues hA hB = hC.eigenvalues₀ := rfl
  rw [hpe, ← pencilSpectrum_mul_mul_of_isUnit A B hW₀u.star hW₀u, hW₀, pencilSpectrum_one]
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots (charpoly_monic C).ne_zero,
    hC.roots_charpoly_eq_eigenvalues₀]
  simp [eq_comm]

/-- If $W^H B W = I$, then the Rayleigh quotient of $W^H A W$ at $y$ is the generalized Rayleigh
quotient $\operatorname{Re}(x^H A x) / \operatorname{Re}(x^H B x)$ at $x = W y$. -/
private theorem rayleighQuotient_toEuclideanLin_conj {A B W : Matrix n n 𝕜}
    (hW : star W * B * W = 1) (y : EuclideanSpace 𝕜 n) :
    (toEuclideanLin (star W * A * W)).rayleighQuotient y =
      RCLike.re (star (W *ᵥ WithLp.ofLp y) ⬝ᵥ A *ᵥ (W *ᵥ WithLp.ofLp y)) /
        RCLike.re (star (W *ᵥ WithLp.ofLp y) ⬝ᵥ B *ᵥ (W *ᵥ WithLp.ofLp y)) := by
  have hform : ∀ M : Matrix n n 𝕜, star (W *ᵥ WithLp.ofLp y) ⬝ᵥ M *ᵥ (W *ᵥ WithLp.ofLp y) =
      star (WithLp.ofLp y) ⬝ᵥ (star W * M * W) *ᵥ WithLp.ofLp y := fun M => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, star_eq_conjTranspose]
  rw [hform, hform, hW, one_mulVec, LinearMap.rayleighQuotient]
  congr 1
  · rw [← inner_conj_symm, RCLike.conj_re, EuclideanSpace.inner_eq_star_dotProduct,
      toEuclideanLin_apply, WithLp.ofLp_toLp, dotProduct_comm]
  · rw [@norm_sq_eq_re_inner 𝕜, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq n] in
/-- Let $\Phi : V \to V'$ be a linear equivalence, and let $f : V \to \mathbb{R}$ and
$g : V' \to \mathbb{R}$ satisfy $g(\Phi y) = f(y)$. For a relation $R$ and a dimension $d$, the
set of $c$ such that $R(c, g(x))$ holds at all nonzero $x$ of some $d$-dimensional subspace of
$V'$ equals the set of $c$ such that $R(c, f(y))$ holds at all nonzero $y$ of some
$d$-dimensional subspace of $V$. This transports the Courant–Fischer sets along $\Phi$. -/
theorem setOf_exists_submodule_eq {V V' : Type*} [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup V'] [Module 𝕜 V'] (Φ : V ≃ₗ[𝕜] V') {f : V → ℝ} {g : V' → ℝ}
    (hfg : ∀ y, g (Φ y) = f y) (d : ℕ) (R : ℝ → ℝ → Prop) :
    {c : ℝ | ∃ S : Submodule 𝕜 V', Module.finrank 𝕜 S = d ∧ ∀ x ∈ S, x ≠ 0 → R c (g x)} =
      {c : ℝ | ∃ S : Submodule 𝕜 V, Module.finrank 𝕜 S = d ∧ ∀ y ∈ S, y ≠ 0 → R c (f y)} := by
  ext c
  constructor
  · rintro ⟨S, hS, hSc⟩
    refine ⟨S.map (Φ.symm : V' →ₗ[𝕜] V), by rw [LinearEquiv.finrank_map_eq, hS], ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hx0
    have hx0' : x ≠ 0 := fun h => hx0 (by simp [h])
    have := hSc x hx hx0'
    rwa [← Φ.apply_symm_apply x, hfg] at this
  · rintro ⟨S, hS, hSc⟩
    refine ⟨S.map (Φ : V →ₗ[𝕜] V'), by rw [LinearEquiv.finrank_map_eq, hS], ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hy0
    have hy0' : y ≠ 0 := fun h => hy0 (by simp [h])
    rw [LinearEquiv.coe_toLinearMap, hfg]
    exact hSc y hy hy0'

/-- If $B$ is positive definite, there is a linear equivalence $\Phi$, the substitution $x = W y$
with $W^H B W = I$, that carries the Rayleigh quotient of $W^H A W$ to the generalized Rayleigh
quotient $\operatorname{Re}(x^H A x) / \operatorname{Re}(x^H B x)$. -/
private theorem exists_linearEquiv_rayleighQuotient_eq {A B : Matrix n n 𝕜} (hB : B.PosDef) :
    ∃ Φ : EuclideanSpace 𝕜 n ≃ₗ[𝕜] (n → 𝕜), ∀ y,
      RCLike.re (star (Φ y) ⬝ᵥ A *ᵥ Φ y) / RCLike.re (star (Φ y) ⬝ᵥ B *ᵥ Φ y) =
        (toEuclideanLin (star hB.exists_isUnit_conj_eq_one.choose * A *
          hB.exists_isUnit_conj_eq_one.choose)).rayleighQuotient y := by
  obtain ⟨hWu, hW⟩ := hB.exists_isUnit_conj_eq_one.choose_spec
  refine ⟨(WithLp.linearEquiv 2 𝕜 (n → 𝕜)).trans (toLinearEquiv' _ hWu.invertible), fun y => ?_⟩
  exact (rayleighQuotient_toEuclideanLin_conj hW y).symm

/-- **Courant–Fischer for a symmetric-definite pencil** ([golub2013matrix], §8.7.1). Let $A$ be
Hermitian and $B$ positive definite, and let $0 \le i < N$. The $i$-th pencil eigenvalue
$\lambda_i$ is the greatest $c \in \mathbb{R}$ for which some subspace
$S \subseteq \mathbb{K}^N$ of dimension $i + 1$ satisfies
$$c \le \frac{\operatorname{Re}(x^H A x)}{\operatorname{Re}(x^H B x)} \quad \text{for all
  nonzero } x \in S.$$

The proof substitutes $x = W y$ with $W^H B W = I$ in
`LinearMap.IsSymmetric.isGreatest_eigenvalues` for $W^H A W$. Since $W$ is invertible, the
subspaces correspond with their dimensions. -/
theorem isGreatest_pencilEigenvalues {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (i : Fin (Fintype.card n)) :
    IsGreatest {c : ℝ | ∃ S : Submodule 𝕜 (n → 𝕜), Module.finrank 𝕜 S = (i : ℕ) + 1 ∧
      ∀ x ∈ S, x ≠ 0 →
        c ≤ RCLike.re (star x ⬝ᵥ A *ᵥ x) / RCLike.re (star x ⬝ᵥ B *ᵥ x)}
      (pencilEigenvalues hA hB i) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_rayleighQuotient_eq (A := A) hB
  rw [setOf_exists_submodule_eq Φ hΦ _ (· ≤ ·)]
  exact (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_star_mul_mul hA _)).isGreatest_eigenvalues
    finrank_euclideanSpace i

/-- **Min–max for a symmetric-definite pencil.** Let $A$ be Hermitian and $B$ positive definite, and
let $0 \le i < N$. The $i$-th pencil eigenvalue $\lambda_i$ is the least $c \in \mathbb{R}$ for
which some subspace $S \subseteq \mathbb{K}^N$ of dimension $N - i$ satisfies
$$\frac{\operatorname{Re}(x^H A x)}{\operatorname{Re}(x^H B x)} \le c \quad \text{for all
  nonzero } x \in S.$$
This is the min–max form of `Matrix.isGreatest_pencilEigenvalues`. -/
theorem isLeast_pencilEigenvalues {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    (i : Fin (Fintype.card n)) :
    IsLeast {c : ℝ | ∃ S : Submodule 𝕜 (n → 𝕜), Module.finrank 𝕜 S = Fintype.card n - i ∧
      ∀ x ∈ S, x ≠ 0 →
        RCLike.re (star x ⬝ᵥ A *ᵥ x) / RCLike.re (star x ⬝ᵥ B *ᵥ x) ≤ c}
      (pencilEigenvalues hA hB i) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_rayleighQuotient_eq (A := A) hB
  rw [setOf_exists_submodule_eq Φ hΦ _ fun c r => r ≤ c]
  exact (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_star_mul_mul hA _)).isLeast_eigenvalues
    finrank_euclideanSpace i

/-- For $V \in \mathbb{K}^{N \times k}$ with columns $v_a$, the entry $(a, b)$ of $V^H C V$ is the
inner product $\langle v_a, C v_b \rangle$ in Euclidean space. -/
private theorem conjTranspose_mul_mul_apply {k : ℕ} (C : Matrix n n 𝕜) (V : Matrix n (Fin k) 𝕜)
    (a b : Fin k) :
    (Vᴴ * C * V) a b = inner 𝕜 (WithLp.toLp 2 (V.col a))
      (toEuclideanLin C (WithLp.toLp 2 (V.col b))) := by
  simp only [EuclideanSpace.inner_toLp_toLp, toEuclideanLin_toLp, Matrix.mul_apply,
    conjTranspose_apply, col_apply, dotProduct, mulVec, Finset.sum_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- **The trace-min principle** of Sameh and Wisniewski ([golub2013matrix], §10.6.5). Let $A$ be
Hermitian and $B$ positive definite, and let $k \le N$. Then
$$\min \left\{ \operatorname{Re} \operatorname{tr}(V^H A V) : V \in \mathbb{K}^{N \times k}, \
  V^H B V = I_k \right\} = \sum_{i < k} \lambda_{i + N - k},$$
the sum of the $k$ smallest pencil eigenvalues. Moreover the minimum is attained at a $V$ with
$V^H B V = I_k$ and $V^H A V = \operatorname{diag}(\lambda_{N-k}, \dots, \lambda_{N-1})$, whose
columns are pencil eigenvectors: $A v_j = \lambda_{j + N - k} B v_j$ for $j < k$.

With a normalizer $W$, $W^H B W = I$, the feasible $V$ are the $W X$ with $X^H X = I_k$, and
$\operatorname{Re} \operatorname{tr}(V^H A V) = \operatorname{Re} \operatorname{tr}(X^H (W^H A
W) X)$. So this is Ky Fan's minimum principle
`LinearMap.IsSymmetric.sum_eigenvalues_le_sum_re_inner` for $W^H A W$, whose sorted eigenvalues
are the pencil eigenvalues (`Matrix.pencilEigenvalues_eq_of_conj_eq_one`). The minimizer is
$W X$, where the columns of $X$ are the eigenvectors of $W^H A W$ for the $k$ smallest
eigenvalues. -/
theorem isLeast_re_trace_conjTranspose_mul_mul {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) {k : ℕ} (hkn : k ≤ Fintype.card n) :
    IsLeast {t : ℝ | ∃ V : Matrix n (Fin k) 𝕜, Vᴴ * B * V = 1 ∧
        t = RCLike.re (Vᴴ * A * V).trace}
        (∑ i : Fin k, pencilEigenvalues hA hB ⟨i + (Fintype.card n - k), by omega⟩) ∧
      ∃ V : Matrix n (Fin k) 𝕜, Vᴴ * B * V = 1 ∧
        Vᴴ * A * V = diagonal (fun i : Fin k =>
          (pencilEigenvalues hA hB ⟨i + (Fintype.card n - k), by omega⟩ : 𝕜)) ∧
        ∀ j : Fin k, A *ᵥ V.col j =
          (pencilEigenvalues hA hB ⟨j + (Fintype.card n - k), by omega⟩ : 𝕜) • (B *ᵥ V.col j) := by
  set low : Fin k → ℝ := fun i => pencilEigenvalues hA hB ⟨i + (Fintype.card n - k), by omega⟩
    with hlowdef
  obtain ⟨W, hWu, hWstar⟩ := hB.exists_isUnit_conj_eq_one
  have hWs : star W = Wᴴ := star_eq_conjTranspose W
  have hW : Wᴴ * B * W = 1 := by rw [← hWs]; exact hWstar
  have hC := isHermitian_star_mul_mul hA W
  have hμ := pencilEigenvalues_eq_of_conj_eq_one hA hB hWstar
  set T := toEuclideanLin (star W * A * W) with hTdef
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hC
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hev : ∀ i, hT.eigenvalues hn i = pencilEigenvalues hA hB i := fun i => by rw [← hμ]; rfl
  have hlow : ∀ i : Fin k, low i = hT.eigenvalues hn ⟨i + (Fintype.card n - k), by omega⟩ :=
    fun i => by rw [hev]
  have hdet := (isUnit_iff_isUnit_det W).1 hWu
  -- `B = W⁻ᴴ W⁻¹`
  have hB' : B = (W⁻¹)ᴴ * W⁻¹ := by
    have h1 : (W⁻¹)ᴴ * (Wᴴ * B * W) * W⁻¹ = B := by
      rw [conjTranspose_nonsing_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        nonsing_inv_mul _ (by rw [det_conjTranspose]; exact hdet.star), Matrix.one_mul,
        Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [← h1, hW, Matrix.mul_one]
  -- the attaining matrix
  set X : Matrix n (Fin k) 𝕜 := Matrix.of fun a i =>
    (hT.eigenvectorBasis hn ⟨i + (Fintype.card n - k), by omega⟩) a with hX
  have hXcol : ∀ i, WithLp.toLp 2 (X.col i) =
      hT.eigenvectorBasis hn ⟨i + (Fintype.card n - k), by omega⟩ := fun i => rfl
  have hXX : Xᴴ * X = 1 := by
    rw [conjTranspose_mul_self_eq_one_iff_orthonormal]
    simp only [hXcol]
    exact (hT.eigenvectorBasis hn).orthonormal.comp _ (fun i j h => Fin.ext (by
      have := congrArg Fin.val h; simp at this; omega))
  have hXCX : Xᴴ * (star W * A * W) * X = diagonal fun i => (low i : 𝕜) := by
    ext i j
    rw [conjTranspose_mul_mul_apply, ← hTdef, hXcol, hXcol, hT.apply_eigenvectorBasis,
      inner_smul_right, OrthonormalBasis.inner_eq_ite, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [hlow]
    · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp [hij, hij']
  -- the feasible matrices
  have hfeas : ∀ X' : Matrix n (Fin k) 𝕜, X'ᴴ * X' = 1 → (W * X')ᴴ * B * (W * X') = 1 :=
    fun X' h => by
      rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc B,
        ← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, h]
  have hconj : ∀ X' : Matrix n (Fin k) 𝕜,
      (W * X')ᴴ * A * (W * X') = X'ᴴ * (star W * A * W) * X' := fun X' => by
    rw [conjTranspose_mul, hWs]
    simp only [Matrix.mul_assoc]
  -- the columns of `W X` are eigenvectors of the pencil
  have heig : ∀ j, A *ᵥ (W * X).col j = (low j : 𝕜) • (B *ᵥ (W * X).col j) := by
    intro j
    have hx : (star W * A * W) *ᵥ X.col j = (low j : 𝕜) • X.col j := by
      have h := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn
        ⟨j + (Fintype.card n - k), by omega⟩)
      rw [← hXcol, ← hlow] at h
      simpa [hTdef, toEuclideanLin_toLp, Matrix.mul_assoc] using h
    have hcol : (W * X).col j = W *ᵥ X.col j := by
      ext r
      simp [Matrix.mul_apply, mulVec, dotProduct]
    have hWT : (W⁻¹)ᴴ * Wᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one]
    have hA1 : A *ᵥ (W *ᵥ X.col j) = (W⁻¹)ᴴ *ᵥ ((star W * A * W) *ᵥ X.col j) := by
      simp only [hWs, mulVec_mulVec, ← Matrix.mul_assoc, hWT, Matrix.one_mul]
    have hB1 : B *ᵥ (W *ᵥ X.col j) = (W⁻¹)ᴴ *ᵥ X.col j := by
      rw [hB', mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
    rw [hcol, hA1, hB1, hx, mulVec_smul]
  refine ⟨⟨⟨W * X, hfeas X hXX, ?_⟩, ?_⟩, W * X, hfeas X hXX, by rw [hconj, hXCX], heig⟩
  · rw [hconj, hXCX, trace_diagonal, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  · rintro t ⟨V, hV, rfl⟩
    set X' := W⁻¹ * V with hX'
    have hVX : V = W * X' := by
      rw [hX', ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
    have hXX' : X'ᴴ * X' = 1 := by
      rw [← hV, hB', hX', conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have horth : Orthonormal 𝕜 fun i => WithLp.toLp 2 (X'.col i) :=
      conjTranspose_mul_self_eq_one_iff_orthonormal.1 hXX'
    have hky := hT.sum_eigenvalues_le_sum_re_inner hn horth hkn
    rw [hVX, hconj, trace, map_sum]
    simp only [diag_apply, conjTranspose_mul_mul_apply, ← hTdef]
    simp only [hlow]
    refine hky.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [inner_re_symm]

omit [DecidableEq n] in
/-- The real part $\operatorname{Re}(x^H M x)$ of the quadratic form of a matrix $M$ at a vector $x$
of Euclidean space.

For Hermitian $A$ and $B$, the pairs $(\operatorname{Re}(x^H A x), \operatorname{Re}(x^H B x))$
over the unit sphere form the joint numerical range, whose distance to the origin is the
Crawford number. -/
noncomputable abbrev reQuadForm (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) : ℝ :=
  RCLike.re (star (WithLp.ofLp x) ⬝ᵥ M *ᵥ WithLp.ofLp x)

omit [DecidableEq n] in
/-- For real $t$, $\operatorname{Re}((tx)^H M (tx)) = t^2 \operatorname{Re}(x^H M x)$. -/
private theorem qf_smul (M : Matrix n n 𝕜) (t : ℝ) (x : EuclideanSpace 𝕜 n) :
    reQuadForm M ((t : 𝕜) • x) = t ^ 2 * reQuadForm M x := by
  simp only [reQuadForm, WithLp.ofLp_smul, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
    RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul,
    RCLike.re_ofReal_mul]
  ring

/-- $|\operatorname{Re}(x^H M x)| \le \|M\|_2 \, \|x\|^2$. -/
private theorem abs_qf_le (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    |reQuadForm M x| ≤ lpOpNorm 2 M * ‖x‖ ^ 2 := by
  have h1 : star (WithLp.ofLp x) ⬝ᵥ M *ᵥ WithLp.ofLp x = inner 𝕜 x (lpCLM 2 M x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, lpCLM_apply, dotProduct_comm]
  rw [reQuadForm, h1]
  calc |RCLike.re (inner 𝕜 x (lpCLM 2 M x))| ≤ ‖(inner 𝕜 x (lpCLM 2 M x) : 𝕜)‖ :=
        RCLike.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖lpCLM 2 M x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (lpOpNorm 2 M * ‖x‖) := by gcongr; exact (lpCLM 2 M).le_opNorm x
    _ = lpOpNorm 2 M * ‖x‖ ^ 2 := by ring

omit [DecidableEq n] in
/-- **The Crawford number** of a pair $A, B \in \mathbb{K}^{N \times N}$ ([golub2013matrix],
(8.7.4), with Stewart's square root):
$$c(A, B) = \inf_{\|x\|_2 = 1} \sqrt{\operatorname{Re}(x^H A x)^2 + \operatorname{Re}(x^H B
  x)^2}.$$
For Hermitian $A$ and $B$, the pair is **definite** if $c(A, B) > 0$.

The display of the source omits the square root. With it, the number scales like the matrices,
which the ratio $\varepsilon / c(A, B)$ of Theorem 8.7.3 needs. For Hermitian matrices the
quadratic forms are real, and the infimum is a minimum when $N \ge 1$, because the unit sphere
is compact. For $N = 0$ the unit sphere is empty and $c(A, B) = 0$. -/
noncomputable def crawfordNumber (A B : Matrix n n 𝕜) : ℝ :=
  ⨅ x : Metric.sphere (0 : EuclideanSpace 𝕜 n) 1,
    Real.sqrt (reQuadForm A x ^ 2 + reQuadForm B x ^ 2)

omit [DecidableEq n] in
/-- The Crawford number is nonnegative. -/
theorem crawfordNumber_nonneg (A B : Matrix n n 𝕜) : 0 ≤ crawfordNumber A B :=
  Real.iInf_nonneg fun _ => Real.sqrt_nonneg _

omit [DecidableEq n] in
/-- **The pointwise Crawford bound.** For all $A$, $B$ and every $x \in \mathbb{K}^N$,
$$c(A, B) \, \|x\|^2 \le \sqrt{\operatorname{Re}(x^H A x)^2 + \operatorname{Re}(x^H B x)^2}.$$
This follows from the homogeneity of degree two of both sides. -/
theorem crawfordNumber_le_norm_mul (A B : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    crawfordNumber A B * ‖x‖ ^ 2 ≤ Real.sqrt (reQuadForm A x ^ 2 + reQuadForm B x ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, zero_pow two_ne_zero, mul_zero]; exact Real.sqrt_nonneg _
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : EuclideanSpace 𝕜 n := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace 𝕜 n) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1
    rw [RCLike.ofReal_inv]
    exact norm_smul_inv_norm hx
  have hle : crawfordNumber A B ≤ Real.sqrt (reQuadForm A u ^ 2 + reQuadForm B u ^ 2) := by
    unfold crawfordNumber
    exact ciInf_le (f := fun y : Metric.sphere (0 : EuclideanSpace 𝕜 n) 1 =>
      Real.sqrt (reQuadForm A y ^ 2 + reQuadForm B y ^ 2))
      ⟨0, by rintro _ ⟨y, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨u, hu⟩
  have hxu : x = ((‖x‖ : ℝ) : 𝕜) • u := by
    rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hn.ne', RCLike.ofReal_one, one_smul]
  have hscale : Real.sqrt (reQuadForm A x ^ 2 + reQuadForm B x ^ 2) =
      ‖x‖ ^ 2 * Real.sqrt (reQuadForm A u ^ 2 + reQuadForm B u ^ 2) := by
    have hA' : reQuadForm A x = ‖x‖ ^ 2 * reQuadForm A u := by
      conv_lhs => rw [hxu]
      exact qf_smul A ‖x‖ u
    have hB' : reQuadForm B x = ‖x‖ ^ 2 * reQuadForm B u := by
      conv_lhs => rw [hxu]
      exact qf_smul B ‖x‖ u
    rw [hA', hB', show (‖x‖ ^ 2 * reQuadForm A u) ^ 2 + (‖x‖ ^ 2 * reQuadForm B u) ^ 2 =
      (‖x‖ ^ 2) ^ 2 * (reQuadForm A u ^ 2 + reQuadForm B u ^ 2) by ring,
      Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [hscale, mul_comm]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- The pair of quadratic forms changes little under a perturbation: the distance between
$(\operatorname{Re}(x^H (A + E_A) x), \operatorname{Re}(x^H (B + E_B) x))$ and
$(\operatorname{Re}(x^H A x), \operatorname{Re}(x^H B x))$ is at most $\varepsilon \|x\|^2$,
with $\varepsilon = \sqrt{\|E_A\|_2^2 + \|E_B\|_2^2}$. -/
private theorem norm_pair_sub_le (A B EA EB : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖((reQuadForm (A + EA) x : ℂ) + reQuadForm (B + EB) x * Complex.I) -
        ((reQuadForm A x : ℂ) + reQuadForm B x * Complex.I)‖ ≤
      Real.sqrt (lpOpNorm 2 EA ^ 2 + lpOpNorm 2 EB ^ 2) * ‖x‖ ^ 2 := by
  have hA : reQuadForm (A + EA) x = reQuadForm A x + reQuadForm EA x := by
    simp only [reQuadForm, add_mulVec, dotProduct_add, map_add]
  have hB : reQuadForm (B + EB) x = reQuadForm B x + reQuadForm EB x := by
    simp only [reQuadForm, add_mulVec, dotProduct_add, map_add]
  have heq : ((reQuadForm (A + EA) x : ℂ) + reQuadForm (B + EB) x * Complex.I) -
      ((reQuadForm A x : ℂ) + reQuadForm B x * Complex.I)
      = (reQuadForm EA x : ℂ) + reQuadForm EB x * Complex.I := by
    rw [hA, hB]; push_cast; ring
  rw [heq, Complex.norm_add_mul_I]
  have h1 := abs_qf_le EA x
  have h2 := abs_qf_le EB x
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 2), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h1' := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h2' := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [h1', h2']

/-- **The Crawford number is $1$-Lipschitz in the pair** (Stewart and Sun, *Matrix Perturbation
Theory*, §VI.1.3). For all $A, B, E_A, E_B \in \mathbb{K}^{N \times N}$,
$$c(A, B) - \varepsilon \le c(A + E_A, B + E_B), \qquad \varepsilon = \sqrt{\|E_A\|_2^2 +
  \|E_B\|_2^2}.$$

So a definite pair stays definite under perturbations with $\varepsilon < c(A, B)$. This is the
correct form of the claim of Theorem 8.7.3 of [golub2013matrix] that the perturbed pencil is
symmetric-definite. The norm $\|\cdot\|_2$ is the spectral norm `Matrix.lpOpNorm 2`. -/
theorem crawfordNumber_sub_le (A B EA EB : Matrix n n 𝕜) :
    crawfordNumber A B - Real.sqrt (lpOpNorm 2 EA ^ 2 + lpOpNorm 2 EB ^ 2) ≤
      crawfordNumber (A + EA) (B + EB) := by
  rcases isEmpty_or_nonempty (Metric.sphere (0 : EuclideanSpace 𝕜 n) 1) with he | hne
  · rw [crawfordNumber, crawfordNumber, Real.iInf_of_isEmpty, Real.iInf_of_isEmpty]
    linarith [Real.sqrt_nonneg (lpOpNorm 2 EA ^ 2 + lpOpNorm 2 EB ^ 2)]
  conv_rhs => unfold crawfordNumber
  refine le_ciInf fun x => ?_
  have hx : ‖(x : EuclideanSpace 𝕜 n)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hc := crawfordNumber_le_norm_mul A B x
  have hd := norm_pair_sub_le A B EA EB x
  rw [hx, one_pow, mul_one] at hc hd
  rw [← Complex.norm_add_mul_I] at hc
  change _ ≤ Real.sqrt (reQuadForm (A + EA) x ^ 2 + reQuadForm (B + EB) x ^ 2)
  rw [← Complex.norm_add_mul_I (reQuadForm (A + EA) x)]
  have := norm_sub_norm_le ((reQuadForm A x : ℂ) + reQuadForm B x * Complex.I)
    ((reQuadForm (A + EA) x : ℂ) + reQuadForm (B + EB) x * Complex.I)
  rw [norm_sub_rev] at this
  linarith

omit [DecidableEq n] in
/-- If $N \ge 1$ and $B$ is positive definite, then the pair $(A, B)$ is definite: $c(A, B) > 0$.
The matrix $A$ is arbitrary. -/
theorem crawfordNumber_pos_of_posDef [Nonempty n] (A : Matrix n n 𝕜) {B : Matrix n n 𝕜}
    (hB : B.PosDef) : 0 < crawfordNumber A B := by
  -- the minimum of the continuous positive `re (xᴴ B x)` on the compact sphere
  have hcont : Continuous fun x : EuclideanSpace 𝕜 n => reQuadForm B x := by
    unfold reQuadForm; fun_prop
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hpos : ∀ x : EuclideanSpace 𝕜 n, x ≠ 0 → 0 < reQuadForm B x := fun x hx => by
    have := hB.dotProduct_mulVec_pos (x := WithLp.ofLp x) (by simpa using hx)
    exact (RCLike.pos_iff.1 this).1
  have hx₀0 : x₀ ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; exact zero_ne_one hx₀
  have hm := hpos x₀ hx₀0
  have : Nonempty (Metric.sphere (0 : EuclideanSpace 𝕜 n) 1) := ⟨⟨x₀, hx₀⟩⟩
  refine lt_of_lt_of_le hm ?_
  unfold crawfordNumber
  refine le_ciInf fun x => ?_
  calc reQuadForm B x₀ ≤ reQuadForm B x := hmin x.2
    _ = Real.sqrt (reQuadForm B x ^ 2) := (Real.sqrt_sq (hpos x fun h => by
        have := x.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
        exact zero_ne_one this).le).symm
    _ ≤ Real.sqrt (reQuadForm A x ^ 2 + reQuadForm B x ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (reQuadForm A x)])


/-! ### Stewart's perturbation theorem -/

section Planar

/-- For $b > 0$, $\sin(\arctan(a / b)) = a / \sqrt{a^2 + b^2}$. -/
private theorem sin_arctan_div {a b : ℝ} (hb : 0 < b) :
    Real.sin (Real.arctan (a / b)) = a / Real.sqrt (a ^ 2 + b ^ 2) := by
  have h : Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
    rw [show 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg b), Real.sqrt_sq hb.le]
  rw [Real.sin_arctan, h]
  field_simp

/-- For $b > 0$, $\cos(\arctan(a / b)) = b / \sqrt{a^2 + b^2}$. -/
private theorem cos_arctan_div {a b : ℝ} (hb : 0 < b) :
    Real.cos (Real.arctan (a / b)) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have h : Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
    rw [show 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg b), Real.sqrt_sq hb.le]
  rw [Real.cos_arctan, h]
  field_simp

/-- Cauchy–Schwarz in the plane: $|xb - ay| \le \sqrt{x^2 + y^2} \, \sqrt{a^2 + b^2}$. -/
private theorem abs_cross_le (x y a b : ℝ) :
    |x * b - a * y| ≤ Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  nlinarith [sq_nonneg (x * a + y * b)]

/-- The planar angle estimate behind Stewart's theorem: if $b, b' > 0$, $0 \le \varepsilon < c$,
$r > 0$, $\sqrt{a^2 + b^2} \ge c r$ and $\sqrt{(a' - a)^2 + (b' - b)^2} \le \varepsilon r$, then
$|\arctan(a'/b') - \arctan(a/b)| \le \arcsin(\varepsilon / c)$. -/
private theorem abs_arctan_div_sub_le {a b a' b' c ε r : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (hε : 0 ≤ ε) (hεc : ε < c) (hr : 0 < r) (hu : c * r ≤ Real.sqrt (a ^ 2 + b ^ 2))
    (hd : Real.sqrt ((a' - a) ^ 2 + (b' - b) ^ 2) ≤ ε * r) :
    |Real.arctan (a' / b') - Real.arctan (a / b)| ≤ Real.arcsin (ε / c) := by
  have hc : 0 < c := hε.trans_lt hεc
  set U := Real.sqrt (a ^ 2 + b ^ 2) with hU
  set U' := Real.sqrt (a' ^ 2 + b' ^ 2) with hU'
  set D := Real.sqrt ((a' - a) ^ 2 + (b' - b) ^ 2) with hD
  have hU0 : 0 < U := Real.sqrt_pos.2 (by positivity)
  have hU'0 : 0 < U' := Real.sqrt_pos.2 (by positivity)
  have hU2 : U ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hD2 : D ^ 2 = (a' - a) ^ 2 + (b' - b) ^ 2 := Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hDU : D < U := hd.trans_lt ((mul_lt_mul_of_pos_right hεc hr).trans_le hu)
  set θ := Real.arctan (a' / b') - Real.arctan (a / b) with hθ
  have hsin : Real.sin θ = (a' * b - a * b') / (U' * U) := by
    rw [hθ, Real.sin_sub, sin_arctan_div hb', cos_arctan_div hb, cos_arctan_div hb',
      sin_arctan_div hb]
    field_simp
    ring
  have hcos : Real.cos θ = (a' * a + b' * b) / (U' * U) := by
    rw [hθ, Real.cos_sub, cos_arctan_div hb', cos_arctan_div hb, sin_arctan_div hb',
      sin_arctan_div hb]
    field_simp
    ring
  -- `cos θ > 0`
  have hdot : 0 < a' * a + b' * b := by nlinarith [hD2, hU2, mul_self_lt_mul_self hD0 hDU]
  have hcos0 : 0 < Real.cos θ := by rw [hcos]; positivity
  have hθlt : |θ| < Real.pi / 2 := by
    have h1 := Real.neg_pi_div_two_lt_arctan (a' / b')
    have h2 := Real.arctan_lt_pi_div_two (a' / b')
    have h3 := Real.neg_pi_div_two_lt_arctan (a / b)
    have h4 := Real.arctan_lt_pi_div_two (a / b)
    rw [abs_lt]
    constructor
    · by_contra h
      push Not at h
      have : Real.cos θ ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
    · by_contra h
      push Not at h
      have : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
      linarith
  -- `|sin θ| ≤ ε / c`
  have hcross : |a' * b - a * b'| ≤ D * U' := by
    have h := abs_cross_le (a' - a) (b' - b) a' b'
    rw [show (a' - a) * b' - a' * (b' - b) = a' * b - a * b' by ring] at h
    exact h
  have hsinle : |Real.sin θ| ≤ ε / c := by
    rw [hsin, abs_div, abs_of_pos (by positivity : 0 < U' * U), div_le_div_iff₀ (by positivity) hc]
    calc |a' * b - a * b'| * c ≤ D * U' * c := by gcongr
      _ = U' * (c * D) := by ring
      _ ≤ U' * (ε * U) := by
          refine mul_le_mul_of_nonneg_left ?_ hU'0.le
          calc c * D ≤ c * (ε * r) := mul_le_mul_of_nonneg_left hd hc.le
            _ = ε * (c * r) := by ring
            _ ≤ ε * U := mul_le_mul_of_nonneg_left hu hε
      _ = ε * (U' * U) := by ring
  have hθ' := abs_lt.1 hθlt
  have hsabs : Real.sin |θ| = |Real.sin θ| := by
    rcases le_or_gt 0 θ with h | h
    · have h1 : θ ≤ Real.pi := by linarith [hθ'.2, Real.pi_pos]
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h h1)]
    · have h1 : -Real.pi < θ := by linarith [hθ'.1, Real.pi_pos]
      rw [abs_of_neg h, Real.sin_neg, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h h1)]
  calc |θ| = Real.arcsin (Real.sin |θ|) :=
        (Real.arcsin_sin (by linarith [abs_nonneg θ, Real.pi_pos]) hθlt.le).symm
    _ ≤ Real.arcsin (ε / c) := Real.arcsin_le_arcsin (by rw [hsabs]; exact hsinle)

/-- If $\lambda$ and $\mu$ are the greatest elements of two Courant–Fischer sets for the functions
$R$ and $R'$ at the same dimension, and $\arctan R(x) - \delta \le \arctan R'(x)$ for every
nonzero $x$, with $\delta \ge 0$, then $\arctan \lambda - \delta \le \arctan \mu$. -/
private theorem arctan_sub_le_of_isGreatest {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {i : ℕ} {R R' : V → ℝ} {l m δ : ℝ} (hδ : 0 ≤ δ)
    (hl : IsGreatest {c : ℝ | ∃ S : Submodule 𝕜 V, Module.finrank 𝕜 S = i ∧
      ∀ x ∈ S, x ≠ 0 → c ≤ R x} l)
    (hm : IsGreatest {c : ℝ | ∃ S : Submodule 𝕜 V, Module.finrank 𝕜 S = i ∧
      ∀ x ∈ S, x ≠ 0 → c ≤ R' x} m)
    (h : ∀ x, x ≠ 0 → Real.arctan (R x) - δ ≤ Real.arctan (R' x)) :
    Real.arctan l - δ ≤ Real.arctan m := by
  rcases le_or_gt (Real.arctan l - δ) (-(Real.pi / 2)) with h1 | h1
  · exact h1.trans (Real.neg_pi_div_two_lt_arctan m).le
  have h2 : Real.arctan l - δ < Real.pi / 2 := by
    linarith [Real.arctan_lt_pi_div_two l]
  set c' := Real.tan (Real.arctan l - δ)
  have hc' : Real.arctan c' = Real.arctan l - δ := Real.arctan_tan h1 h2
  obtain ⟨S, hS, hSl⟩ := hl.1
  have hmem : c' ∈ {c : ℝ | ∃ S : Submodule 𝕜 V, Module.finrank 𝕜 S = i ∧
      ∀ x ∈ S, x ≠ 0 → c ≤ R' x} := by
    refine ⟨S, hS, fun x hx hx0 => ?_⟩
    rw [← Real.arctan_strictMono.le_iff_le, hc']
    have := Real.arctan_strictMono.monotone (hSl x hx hx0)
    linarith [h x hx0]
  rw [← hc']
  exact Real.arctan_strictMono.monotone (hm.2 hmem)

end Planar

/-- **Stewart's perturbation theorem for definite pencils**, corrected form of Theorem 8.7.3 of
[golub2013matrix] (G. W. Stewart, Linear Algebra Appl. 23 (1979)). Let $A$ and $A + E_A$ be
Hermitian, let $B$ and $B + E_B$ be positive definite, let
$\varepsilon = \sqrt{\|E_A\|_2^2 + \|E_B\|_2^2}$, and let $c = c(A, B)$ be the Crawford number,
with $\varepsilon < c$. Let $\lambda_i$ and $\mu_i$ be the pencil eigenvalues of $(A, B)$ and of
$(A + E_A, B + E_B)$. Then for every $i$,
$$\sin |\arctan \lambda_i - \arctan \mu_i| \le \frac{\varepsilon}{c}.$$

The source states $|\arctan \lambda_i - \arctan \mu_i| \le \arctan(\varepsilon / c)$. This is
false: for $N = 1$, $A = 0$, $B = 1$, $E_A = \sqrt{3}/4$ and $E_B = -1/4$, one has
$\varepsilon = 1/2 < c = 1$, and the difference is $\pi / 6 > \arctan(1/2)$. The claim of the
source that the perturbed pencil is symmetric-definite is also false, so the positive
definiteness of $B + E_B$ is a hypothesis here; a definite pair stays definite by
`Matrix.crawfordNumber_sub_le`.

At each $x \neq 0$, the points $u = (x^H B x, x^H A x)$ and
$u' = (x^H (B + E_B) x, x^H (A + E_A) x)$ of the right half-plane satisfy $|u| \ge c \|x\|^2$
(`Matrix.crawfordNumber_le_norm_mul`) and $|u' - u| \le \varepsilon \|x\|^2$. So their angles,
the arctangents of the two Rayleigh quotients, differ by at most $\arcsin(\varepsilon / c)$, and
the max–min characterization `Matrix.isGreatest_pencilEigenvalues` transfers the bound to each
index. -/
theorem sin_abs_arctan_pencilEigenvalues_sub_le {A B EA EB : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) (hA' : (A + EA).IsHermitian) (hB' : (B + EB).PosDef)
    (hε : Real.sqrt (lpOpNorm 2 EA ^ 2 + lpOpNorm 2 EB ^ 2) < crawfordNumber A B)
    (i : Fin (Fintype.card n)) :
    Real.sin |Real.arctan (pencilEigenvalues hA hB i) -
        Real.arctan (pencilEigenvalues hA' hB' i)| ≤
      Real.sqrt (lpOpNorm 2 EA ^ 2 + lpOpNorm 2 EB ^ 2) / crawfordNumber A B := by
  set ε := Real.sqrt (lpOpNorm 2 EA ^ 2 + lpOpNorm 2 EB ^ 2) with hεdef
  set c := crawfordNumber A B with hcdef
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hc : 0 < c := hε0.trans_lt hε
  set δ := Real.arcsin (ε / c) with hδ
  have hδ0 : 0 ≤ δ := Real.arcsin_nonneg.2 (div_nonneg hε0 hc.le)
  have hδle : δ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  set R : (n → 𝕜) → ℝ := fun x =>
    RCLike.re (star x ⬝ᵥ A *ᵥ x) / RCLike.re (star x ⬝ᵥ B *ᵥ x)
  set R' : (n → 𝕜) → ℝ := fun x =>
    RCLike.re (star x ⬝ᵥ (A + EA) *ᵥ x) / RCLike.re (star x ⬝ᵥ (B + EB) *ᵥ x)
  -- the pointwise bound
  have hpt : ∀ x : n → 𝕜, x ≠ 0 → |Real.arctan (R' x) - Real.arctan (R x)| ≤ δ := by
    intro x hx
    set X : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
    have hX : X ≠ 0 := by simpa [X] using hx
    have hr : 0 < ‖X‖ ^ 2 := by positivity
    have hb := (RCLike.pos_iff.1 (hB.dotProduct_mulVec_pos hx)).1
    have hb' := (RCLike.pos_iff.1 (hB'.dotProduct_mulVec_pos hx)).1
    have hu := crawfordNumber_le_norm_mul A B X
    have hd := norm_pair_sub_le A B EA EB X
    rw [show ((reQuadForm (A + EA) X : ℂ) + reQuadForm (B + EB) X * Complex.I) -
        ((reQuadForm A X : ℂ) + reQuadForm B X * Complex.I)
      = ((reQuadForm (A + EA) X - reQuadForm A X : ℝ) : ℂ) +
        (reQuadForm (B + EB) X - reQuadForm B X : ℝ) * Complex.I by
        push_cast; ring, Complex.norm_add_mul_I] at hd
    exact abs_arctan_div_sub_le hb hb' hε0 hε hr hu hd
  have hl := isGreatest_pencilEigenvalues hA hB i
  have hm := isGreatest_pencilEigenvalues hA' hB' i
  have h1 := arctan_sub_le_of_isGreatest (R := R) (R' := R') hδ0 hl hm fun x hx =>
    by linarith [(abs_le.1 (hpt x hx)).1]
  have h2 := arctan_sub_le_of_isGreatest (R := R') (R' := R) hδ0 hm hl fun x hx =>
    by linarith [(abs_le.1 (hpt x hx)).2]
  have habs : |Real.arctan (pencilEigenvalues hA hB i) -
      Real.arctan (pencilEigenvalues hA' hB' i)| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hεc1 : ε / c ≤ 1 := (div_le_one hc).2 hε.le
  calc Real.sin |Real.arctan (pencilEigenvalues hA hB i) -
        Real.arctan (pencilEigenvalues hA' hB' i)| ≤ Real.sin δ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (Real.arctan
          (pencilEigenvalues hA hB i) - Real.arctan (pencilEigenvalues hA' hB' i)),
          Real.pi_pos]) hδle habs
    _ = ε / c := Real.sin_arcsin (by linarith [div_nonneg hε0 hc.le]) hεc1

/-- **The generalized Rayleigh quotient minimizes the $B^{-1}$-norm residual** ([golub2013matrix],
(8.7.6)–(8.7.7)). Let $A \in \mathbb{R}^{N \times N}$, let $B \in \mathbb{R}^{N \times N}$ be
positive definite, and let $x \neq 0$. Then the function
$$\lambda \mapsto (Ax - \lambda Bx)^T B^{-1} (Ax - \lambda Bx) = \|Ax - \lambda
  Bx\|_{B^{-1}}^2$$
on $\mathbb{R}$ attains its minimum at $\lambda = x^T A x / x^T B x$.

The symmetry of $A$ that the source assumes is not needed. The function is the quadratic $x^T A
B^{-1} A x - 2 \lambda \, x^T A x + \lambda^2 \, x^T B x$. -/
theorem isMinOn_pencil_residual {A B : Matrix n n ℝ} (hB : B.PosDef)
    {x : n → ℝ} (hx : x ≠ 0) :
    IsMinOn (fun μ : ℝ => (A *ᵥ x - μ • B *ᵥ x) ⬝ᵥ B⁻¹ *ᵥ (A *ᵥ x - μ • B *ᵥ x)) Set.univ
      ((x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x)) := by
  have hBu : IsUnit B.det := (isUnit_iff_isUnit_det B).1 hB.isUnit
  have hBs : Bᵀ = B := by
    have := hB.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hp : 0 < x ⬝ᵥ B *ᵥ x := by simpa using hB.dotProduct_mulVec_pos hx
  set p := x ⬝ᵥ B *ᵥ x
  set q := x ⬝ᵥ A *ᵥ x
  set r := A *ᵥ x ⬝ᵥ B⁻¹ *ᵥ (A *ᵥ x)
  have hBB : B⁻¹ *ᵥ (B *ᵥ x) = x := by rw [mulVec_mulVec, nonsing_inv_mul _ hBu, one_mulVec]
  have e1 : A *ᵥ x ⬝ᵥ B⁻¹ *ᵥ (B *ᵥ x) = q := by
    rw [hBB, dotProduct_comm]
  have e2 : B *ᵥ x ⬝ᵥ B⁻¹ *ᵥ (A *ᵥ x) = q := by
    rw [← vecMul_transpose, hBs, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hBu,
      one_mulVec]
  have e3 : B *ᵥ x ⬝ᵥ B⁻¹ *ᵥ (B *ᵥ x) = p := by rw [hBB, dotProduct_comm]
  have hf : ∀ μ : ℝ, (A *ᵥ x - μ • B *ᵥ x) ⬝ᵥ B⁻¹ *ᵥ (A *ᵥ x - μ • B *ᵥ x) =
      r - 2 * μ * q + μ ^ 2 * p := fun μ => by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, e1, e2, e3]
    ring
  intro μ _
  simp only [Set.mem_ofPred_eq, hf]
  have : r - 2 * (q / p) * q + (q / p) ^ 2 * p + p * (μ - q / p) ^ 2 =
      r - 2 * μ * q + μ ^ 2 * p := by
    field_simp
    ring
  nlinarith [mul_nonneg hp.le (sq_nonneg (μ - q / p))]

/-! ### Simultaneous diagonalization by congruence -/

/-- Let $C$ be positive semidefinite and $D$ Hermitian with $\ker C \subseteq \ker D$. Then one
invertible congruence diagonalizes both: there are an invertible $X$ and diagonal matrices
$\operatorname{diag}(c)$, $\operatorname{diag}(e)$ with
$$X^H C X = \operatorname{diag}(c), \qquad X^H D X = \operatorname{diag}(e).$$
This is the key step of Theorem 8.7.1 of [golub2013matrix].

Write $C = V \operatorname{diag}(d) V^H$. Then $W = V \operatorname{diag}(w)$, with
$w_i = d_i^{-1/2}$ where $d_i \neq 0$ and $w_i = 1$ where $d_i = 0$, makes $W^H C W = P$ a
diagonal projection with entries $0$ and $1$. The matrix $W^H D W$ vanishes on the kernel
coordinates, so it commutes with $P$, and a simultaneous unitary diagonalization of the two
(`Matrix.IsHermitian.exists_unitary_conj_diagonal_of_commute`) finishes the proof. -/
theorem exists_isUnit_conj_diagonal_of_posSemidef_of_ker_le {C D : Matrix n n 𝕜}
    (hC : C.PosSemidef) (hD : D.IsHermitian)
    (hker : ∀ x, C *ᵥ x = 0 → D *ᵥ x = 0) :
    ∃ X : Matrix n n 𝕜, IsUnit X ∧ ∃ c e : n → 𝕜,
      star X * C * X = diagonal c ∧ star X * D * X = diagonal e := by
  classical
  have hCh := hC.isHermitian
  set V : Matrix n n 𝕜 := (hCh.eigenvectorUnitary : Matrix n n 𝕜) with hVdef
  set d := hCh.eigenvalues with hd
  have hd0 : ∀ i, 0 ≤ d i := hC.eigenvalues_nonneg
  have hV : star V * C * V = diagonal (fun i => (d i : 𝕜)) := hCh.star_eigenvectorUnitary_mul_mul
  have hVu : V ∈ unitaryGroup n 𝕜 := hCh.eigenvectorUnitary.2
  set w : n → ℝ := fun i => if 0 < d i then (Real.sqrt (d i))⁻¹ else 1 with hw
  have hw0 : ∀ i, w i ≠ 0 := fun i => by
    simp only [hw]; split_ifs with h
    · exact inv_ne_zero (Real.sqrt_pos.2 h).ne'
    · exact one_ne_zero
  set W := V * diagonal (fun i => (w i : 𝕜)) with hWdef
  have hWu : IsUnit W := by
    refine (Unitary.isUnit_coe (U := ⟨V, hVu⟩)).mul ?_
    rw [isUnit_diagonal]; exact Pi.isUnit_iff.2 fun i => (RCLike.ofReal_ne_zero.2 (hw0 i)).isUnit
  set p : n → 𝕜 := fun i => if 0 < d i then 1 else 0 with hp
  have hpw : ∀ i, (w i : 𝕜) * (d i : 𝕜) * (w i : 𝕜) = p i := fun i => by
    simp only [hw, hp]; split_ifs with h
    · have hs := Real.sq_sqrt (hd0 i)
      have hs0 := (Real.sqrt_pos.2 h).ne'
      set r := Real.sqrt (d i)
      have key : r⁻¹ * d i * r⁻¹ = 1 := by rw [← hs]; field_simp
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, key, RCLike.ofReal_one]
    · have : d i = 0 := le_antisymm (not_lt.1 h) (hd0 i)
      simp [this]
  have hstarW : star W = diagonal (fun i => (w i : 𝕜)) * star V := by
    rw [hWdef, star_mul, star_eq_conjTranspose (diagonal _), diagonal_conjTranspose]
    congr 2; funext i; simp
  have hWC : star W * C * W = diagonal p := by
    rw [hstarW, show diagonal (fun i => (w i : 𝕜)) * star V * C * (V * diagonal fun i => (w i : 𝕜))
      = diagonal (fun i => (w i : 𝕜)) * (star V * C * V) * diagonal fun i => (w i : 𝕜) by
        simp only [Matrix.mul_assoc], hV, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; exact hpw i
  set D₁ := star W * D * W with hD₁
  have hD₁h : D₁.IsHermitian := by
    rw [hD₁, star_eq_conjTranspose]; exact isHermitian_conjTranspose_mul_mul W hD
  -- `D₁` vanishes on the kernel columns
  have hcol : ∀ i j, p j = 0 → D₁ i j = 0 := by
    intro i j hj
    have hdj : d j = 0 := by
      by_contra h
      have : 0 < d j := lt_of_le_of_ne (hd0 j) (Ne.symm h)
      simp [hp, this] at hj
    have hCW : C *ᵥ (W *ᵥ Pi.single j 1) = 0 := by
      have hVV : V * star V = 1 := mem_unitaryGroup_iff.1 hVu
      have hC' : C = V * diagonal (fun i => (d i : 𝕜)) * star V := by
        rw [← hV]; simp only [← Matrix.mul_assoc, hVV, Matrix.one_mul]
        rw [Matrix.mul_assoc, hVV, Matrix.mul_one]
      rw [hC', hWdef, mulVec_mulVec]
      have : V * diagonal (fun i => (d i : 𝕜)) * star V * (V * diagonal fun i => (w i : 𝕜)) =
          V * diagonal (fun i => (d i : 𝕜) * w i) := by
        rw [show V * diagonal (fun i => (d i : 𝕜)) * star V * (V * diagonal fun i => (w i : 𝕜)) =
          V * diagonal (fun i => (d i : 𝕜)) * (star V * V) * diagonal fun i => (w i : 𝕜) by
            simp only [Matrix.mul_assoc], mem_unitaryGroup_iff'.1 hVu, Matrix.mul_one,
          Matrix.mul_assoc, diagonal_mul_diagonal]
      rw [this, ← mulVec_mulVec, diagonal_mulVec_single, hdj]
      simp
    have := hker _ hCW
    have h2 : D₁ *ᵥ Pi.single j 1 = 0 := by
      rw [hD₁, ← mulVec_mulVec, ← mulVec_mulVec, this, mulVec_zero]
    have h3 := congrFun h2 i
    rwa [mulVec_single_one, col_apply] at h3
  have hcomm : Commute (diagonal p) D₁ := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hi : p i = 0
    · have : D₁ i j = 0 := by
        have h := congrFun (congrFun hD₁h i) j
        rw [conjTranspose_apply, hcol j i hi, star_zero] at h
        exact h.symm
      rw [this, mul_zero, zero_mul]
    by_cases hj : p j = 0
    · rw [hcol i j hj, mul_zero, zero_mul]
    · have hpi : p i = 1 := by simp only [hp] at hi ⊢; split_ifs at hi ⊢ <;> simp_all
      have hpj : p j = 1 := by simp only [hp] at hj ⊢; split_ifs at hj ⊢ <;> simp_all
      rw [hpi, hpj, one_mul, mul_one]
  have hPh : (diagonal p).IsHermitian := by
    rw [← hWC, star_eq_conjTranspose]; exact isHermitian_conjTranspose_mul_mul W hC.isHermitian
  obtain ⟨U, hU, c, e, hc, he⟩ := hPh.exists_unitary_conj_diagonal_of_commute hD₁h hcomm
  refine ⟨W * U, hWu.mul (Unitary.isUnit_coe (U := ⟨U, hU⟩)), c, e, ?_, ?_⟩
  · rw [star_mul, show star U * star W * C * (W * U) = star U * (star W * C * W) * U by
      simp only [Matrix.mul_assoc], hWC, hc]
  · rw [star_mul, show star U * star W * D * (W * U) = star U * D₁ * U by
      simp only [hD₁, Matrix.mul_assoc], he]

/-- **Simultaneous diagonalization of a semidefinite combination** (Theorem 8.7.1 of
[golub2013matrix]). Let $A$ and $B$ be Hermitian, let $\mu \in [0, 1]$, and let
$C = \mu A + (1 - \mu) B$ be positive semidefinite with $\ker C = \ker A \cap \ker B$. Then
there are an invertible $X$ and real vectors $a$ and $b$ with
$$X^H A X = \operatorname{diag}(a), \qquad X^H B X = \operatorname{diag}(b).$$

For $\mu \neq 0$, diagonalize $C$ and $B$ by
`Matrix.exists_isUnit_conj_diagonal_of_posSemidef_of_ker_le`, since $\ker C \subseteq \ker B$,
and read off $A = \mu^{-1}(C - (1 - \mu) B)$. For $\mu = 0$, $C = B$ and
$\ker B \subseteq \ker A$. -/
theorem exists_isUnit_conj_diagonal_of_posSemidef_combination {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hC : ((μ : 𝕜) • A + ((1 - μ : ℝ) : 𝕜) • B).PosSemidef)
    (hker : ∀ x, ((μ : 𝕜) • A + ((1 - μ : ℝ) : 𝕜) • B) *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ B *ᵥ x = 0) :
    ∃ X : Matrix n n 𝕜, IsUnit X ∧ ∃ a b : n → ℝ,
      star X * A * X = diagonal (fun i => (a i : 𝕜)) ∧
        star X * B * X = diagonal (fun i => (b i : 𝕜)) := by
  set C := (μ : 𝕜) • A + ((1 - μ : ℝ) : 𝕜) • B with hCdef
  have hdiag : ∀ {X M : Matrix n n 𝕜} {d : n → 𝕜}, M.IsHermitian → star X * M * X = diagonal d →
      ∃ a : n → ℝ, star X * M * X = diagonal fun i => (a i : 𝕜) := by
    intro X M d hM h
    have hh : (diagonal d).IsHermitian := by
      rw [← h, star_eq_conjTranspose]; exact isHermitian_conjTranspose_mul_mul X hM
    obtain ⟨a, rfl⟩ : ∃ a : n → ℝ, d = fun i => (a i : 𝕜) :=
      ⟨fun i => RCLike.re (d i), funext fun i =>
        (RCLike.conj_eq_iff_re.1 (isHermitian_diagonal_iff.1 hh i).star_eq).symm⟩
    exact ⟨a, h⟩
  rcases eq_or_ne μ 0 with rfl | hμ0
  · have hCB : C = B := by simp [hCdef]
    rw [hCB] at hC hker
    obtain ⟨X, hX, c, e, hc, he⟩ := exists_isUnit_conj_diagonal_of_posSemidef_of_ker_le hC hA
      fun x hx => ((hker x).1 hx).1
    obtain ⟨a, ha⟩ := hdiag hA he
    obtain ⟨b, hb⟩ := hdiag hB hc
    exact ⟨X, hX, a, b, ha, hb⟩
  · obtain ⟨X, hX, c, e, hc, he⟩ := exists_isUnit_conj_diagonal_of_posSemidef_of_ker_le hC hB
      fun x hx => ((hker x).1 hx).2
    have hAC : A = ((μ : 𝕜)⁻¹) • (C - ((1 - μ : ℝ) : 𝕜) • B) := by
      rw [hCdef, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 hμ0),
        one_smul]
    have hXA : star X * A * X = diagonal ((μ : 𝕜)⁻¹ • (c - ((1 - μ : ℝ) : 𝕜) • e)) := by
      rw [hAC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hc,
        Matrix.mul_smul, Matrix.smul_mul, he]
      ext i j
      by_cases h : i = j <;> simp [h]
    obtain ⟨a, ha⟩ := hdiag hA hXA
    obtain ⟨b, hb⟩ := hdiag hB he
    exact ⟨X, hX, a, b, ha, hb⟩

omit [DecidableEq n] in
/-- For a Hermitian matrix $M$ over $\mathbb{C}$, the quadratic form $v^H M v$ is real. -/
private theorem star_dotProduct_mulVec_eq_ofReal {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (v : n → ℂ) : star v ⬝ᵥ M *ᵥ v = ((star v ⬝ᵥ M *ᵥ v).re : ℂ) :=
  Complex.ext (by simp) (by simpa using hM.im_star_dotProduct_mulVec_self v)

omit [DecidableEq n] in
/-- **Definite pairs are rotations of pairs with a positive definite second matrix** (Crawford 1976;
Stewart and Sun, *Matrix Perturbation Theory*, Theorem VI.1.18). Let
$A, B \in \mathbb{C}^{N \times N}$ be Hermitian with $c(A, B) > 0$. Then there is
$\theta \in \mathbb{R}$ such that $\sin\theta \, A + \cos\theta \, B$ is positive definite.

The joint numerical range $\{(x^H B x + i \, x^H A x) / \|x\|^2\}$ is the numerical range of
$B + iA$. It is convex by the Toeplitz–Hausdorff theorem (`LinearMap.convex_numericalRange`),
and its closure misses the disc of radius $c(A, B)$ about $0$. A real linear functional $z
\mapsto \alpha \operatorname{Re} z + \beta \operatorname{Im} z$ that separates it from $0$
(`geometric_hahn_banach_compact_closed`) gives $\theta = \arg(\alpha + \beta i)$. Over
$\mathbb{R}$ the statement is false for $N = 2$: $A = \operatorname{diag}(1, -1)$ and $B =
\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ have $c(A, B) = 1$, since the real joint range is
the unit circle, but every $\sin\theta \, A + \cos\theta \, B$ has trace $0$. -/
theorem exists_posDef_rotation_of_crawfordNumber_pos_complex {A B : Matrix n n ℂ}
    (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hc : 0 < crawfordNumber A B) :
    ∃ θ : ℝ, ((Real.sin θ : ℂ) • A + (Real.cos θ : ℂ) • B).PosDef := by
  classical
  set c := crawfordNumber A B
  have hherm : ∀ θ : ℝ, ((Real.sin θ : ℂ) • A + (Real.cos θ : ℂ) • B).IsHermitian := fun θ =>
    (hA.smul (Complex.conj_ofReal _)).add (hB.smul (Complex.conj_ofReal _))
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨0, posDef_iff_dotProduct_mulVec.2 ⟨hherm 0, fun x hx => ?_⟩⟩
    exact absurd (Subsingleton.elim x 0) hx
  set T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := toEuclideanLin (B + Complex.I • A)
  -- the values of the numerical range
  have hinner : ∀ x : EuclideanSpace ℂ n, (inner ℂ x (T x) : ℂ) =
      (reQuadForm B x : ℂ) + (reQuadForm A x : ℂ) * Complex.I := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [T, toEuclideanLin_apply, WithLp.ofLp_toLp, add_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, reQuadForm]
    rw [star_dotProduct_mulVec_eq_ofReal hB, star_dotProduct_mulVec_eq_ofReal hA]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hself : ∀ x : EuclideanSpace ℂ n, (inner ℂ x x : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hmem : ∀ z ∈ T.numericalRange, c ≤ ‖z‖ := by
    rintro z ⟨x, hx, rfl⟩
    have hn2 : 0 < ‖x‖ ^ 2 := by positivity
    rw [hinner, hself, norm_div, Complex.norm_add_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hn2.le, le_div_iff₀ hn2, add_comm]
    exact crawfordNumber_le_norm_mul A B x
  set S := closure T.numericalRange
  have hS : Convex ℝ S := (LinearMap.convex_numericalRange T).closure
  have hS0 : (0 : ℂ) ∉ S := by
    have hsub : S ⊆ {z : ℂ | c ≤ ‖z‖} :=
      closure_minimal hmem (isClosed_le continuous_const continuous_norm)
    intro h
    have := hsub h
    simp only [Set.mem_ofPred_eq, norm_zero] at this
    linarith
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (convex_singleton (0 : ℂ)) isCompact_singleton hS isClosed_closure
    (Set.disjoint_singleton_left.2 hS0)
  have hu : 0 < u := by simpa using hfu 0 rfl
  have hfz : ∀ z : ℂ, f z = f 1 * z.re + f Complex.I * z.im := by
    intro z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [show (z.re : ℂ) + z.im * Complex.I = z.re • (1 : ℂ) + z.im • Complex.I by
      rw [Complex.real_smul, Complex.real_smul, mul_one], map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  set α := f 1
  set β := f Complex.I
  set w : ℂ := (α : ℂ) + (β : ℂ) * Complex.I with hwdef
  have hwre : w.re = α := by simp [hwdef]
  have hwim : w.im = β := by simp [hwdef]
  -- a value of the numerical range
  have hval : ∀ x : EuclideanSpace ℂ n, x ≠ 0 →
      u < (α * reQuadForm B x + β * reQuadForm A x) / ‖x‖ ^ 2 := by
    intro x hx
    have hzS : inner ℂ x (T x) / inner ℂ x x ∈ S := subset_closure ⟨x, hx, rfl⟩
    have h := huv.trans (hfv _ hzS)
    rw [hfz, hinner, hself, Complex.div_ofReal_re, Complex.div_ofReal_im] at h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, Complex.add_im, Complex.mul_im,
      add_zero, zero_add] at h
    rw [add_div, mul_div_assoc, mul_div_assoc]
    exact h
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : α = 0 := by rw [← hwre, h0, Complex.zero_re]
    have h2 : β = 0 := by rw [← hwim, h0, Complex.zero_im]
    obtain ⟨i⟩ := hn
    have hx : (EuclideanSpace.single i (1 : ℂ)) ≠ 0 := by
      simp
    have := hval _ hx
    rw [h1, h2] at this
    simp at this
    linarith
  refine ⟨Complex.arg w, posDef_iff_dotProduct_mulVec.2 ⟨hherm _, fun y hy => ?_⟩⟩
  set x : EuclideanSpace ℂ n := WithLp.toLp 2 y
  have hx : x ≠ 0 := by simpa [x] using hy
  have hn2 : 0 < ‖x‖ ^ 2 := by positivity
  have hpos : 0 < α * reQuadForm B x + β * reQuadForm A x :=
    (div_pos_iff_of_pos_right hn2).1 (hu.trans (hval x hx))
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    star_dotProduct_mulVec_eq_ofReal hA, star_dotProduct_mulVec_eq_ofReal hB, smul_eq_mul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.zero_lt_real, Complex.cos_arg hw0, Complex.sin_arg, hwre, hwim]
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  change 0 < β / ‖w‖ * reQuadForm A x + α / ‖w‖ * reQuadForm B x
  rw [show β / ‖w‖ * reQuadForm A x + α / ‖w‖ * reQuadForm B x =
    (α * reQuadForm B x + β * reQuadForm A x) / ‖w‖ by ring]
  exact div_pos hpos hnw

/-! ### Gershgorin regions of a real pencil -/

section Gershgorin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The off-diagonal absolute row sum of a real matrix $A$: $o_k^A = \sum_{i \neq k} |a_{ki}|$. -/
noncomputable def offDiagSum (A : Matrix ι ι ℝ) (k : ι) : ℝ :=
  ∑ i ∈ Finset.univ.erase k, |A k i|

/-- The off-diagonal absolute row sum $o_k^A$ is nonnegative. -/
theorem offDiagSum_nonneg (A : Matrix ι ι ℝ) (k : ι) : 0 ≤ offDiagSum A k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Gershgorin's theorem for a real pencil** ([cartis2022evaluation], (9.3.6)–(9.3.7)). Let $H, M$
be real square matrices, $\mu \in \mathbb{R}$, and $u \neq 0$ with $Hu = \mu M u$. Then for some
index $k$,
$$|h_{kk} - \mu \, m_{kk}| \le o_k^H + |\mu| \, o_k^M.$$
-/
theorem exists_abs_sub_le_of_mulVec_eq {H M : Matrix ι ι ℝ} {μ : ℝ} {u : ι → ℝ} (hu : u ≠ 0)
    (h : H *ᵥ u = μ • M *ᵥ u) :
    ∃ k, |H k k - μ * M k k| ≤ offDiagSum H k + |μ| * offDiagSum M k := by
  have hv : (H - μ • M) *ᵥ u = 0 := by rw [sub_mulVec, smul_mulVec, h, sub_self]
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (H - μ • M)) 0 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [toLin'_apply, hv, zero_smul]), hu⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
  refine ⟨k, ?_⟩
  rw [Metric.mem_closedBall, dist_comm, Real.dist_eq, sub_zero] at hk
  refine hk.trans ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, offDiagSum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (by rw [abs_mul])

/-- The interval of a Gershgorin region of a pencil ([cartis2022evaluation], §9.3.1). Let
$h, m, o_H, o_M, \mu \in \mathbb{R}$ with $0 \le o_M < m$ and
$|h - \mu m| \le o_H + |\mu| \, o_M$. Then
$$\min\left( \frac{h - o_H}{m - o_M}, \frac{h - o_H}{m + o_M} \right) \le \mu \le \max\left(
  \frac{h + o_H}{m - o_M}, \frac{h + o_H}{m + o_M} \right).$$
-/
theorem mem_gershgorin_interval {h m oH oM μ : ℝ} (hoM : 0 ≤ oM) (hm : oM < m)
    (hμ : |h - μ * m| ≤ oH + |μ| * oM) :
    min ((h - oH) / (m - oM)) ((h - oH) / (m + oM)) ≤ μ ∧
      μ ≤ max ((h + oH) / (m - oM)) ((h + oH) / (m + oM)) := by
  have h1 : 0 < m - oM := by linarith
  have h2 : 0 < m + oM := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.1 hμ
  rcases le_or_gt 0 μ with hμ0 | hμ0
  · rw [abs_of_nonneg hμ0] at hlo hhi
    exact ⟨(min_le_right _ _).trans ((div_le_iff₀ h2).2 (by nlinarith)),
      le_max_of_le_left ((le_div_iff₀ h1).2 (by nlinarith))⟩
  · rw [abs_of_neg hμ0] at hlo hhi
    exact ⟨(min_le_left _ _).trans ((div_le_iff₀ h1).2 (by nlinarith)),
      le_max_of_le_right ((le_div_iff₀ h2).2 (by nlinarith))⟩

end Gershgorin

end Matrix
