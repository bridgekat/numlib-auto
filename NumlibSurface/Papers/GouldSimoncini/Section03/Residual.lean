/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.JacobiReconstruction
import NumlibSurface.Papers.GouldSimoncini.Section02

set_option linter.style.longLine false in
/-!
# Gould and Simoncini, Section 3.2: Bounds on the decrease of the gradients of the objective functions

This module formalizes §3.2 of [gould2020error]: bounds on the residual
$r_k = g + H x_k + \mu_k x_k$ of the GLTR iterates (1.4) and the GLRT iterates (1.5). Let
$H \in \mathbb{R}^{n \times n}$ be symmetric and let $g$ have grade $m$. The Lanczos process gives
orthonormal bases $v_1, \dots, v_k$ of the Krylov spaces $\mathcal{K}_k$ and symmetric tridiagonal
matrices $T_k = V_k^T H V_k$ with off-diagonal entries $\gamma_i > 0$ (3.8)–(3.9). Their
eigenvalues, the Ritz values $\theta_{1,k} < \dots < \theta_{k,k}$, interlace (3.10) and lie in
$[\lambda_+^{\min}, \lambda_+^{\max}]$ (3.11). In Lanczos coordinates $x_k = V_k y_k$ solves
$(T_k + \mu_k I) y_k = -\|g\| e_1$ with $T_k + \mu_k I$ positive definite (3.13), and the
residual is $r_k = \gamma_k (e_k^T y_k) v_{k+1}$ (3.15). The decay bound of Demko, Moss and Smith
for inverses of banded matrices (Lemma 3.3) applied to the entry $(k, 1)$ of
$(T_k + \mu_k I)^{-1}$ gives Theorem 3.4:
$$\|r_k\| \le \|g\| \frac{2 \gamma_k \kappa_k}{\theta_{k,k} + \mu_k}
  \Bigl(\frac{\sqrt{\kappa_k} - 1}{\sqrt{\kappa_k} + 1}\Bigr)^{k-1},$$
where $\kappa_k = (\theta_{k,k} + \mu_k)/(\theta_{1,k} + \mu_k)$. Corollaries 3.5–3.8 bound the
factors in front, and turn the bounds into iteration counts for the test $\|r_k\| \le \epsilon$.

The proofs specialize `Numlib.Optimization.Subproblem.KrylovConvergence`,
`Numlib.Optimization.Subproblem.Krylov`, `Numlib.NumericalLinearAlgebra.Krylov.Lanczos` and
`Matrix.abs_inv_apply_le_rpow_of_hasBandwidth` to the operator $x \mapsto H x$ on
`EuclideanSpace ℝ (Fin n)`.

## Main definitions

* Equations (3.8)–(3.11), `GouldSimoncini.lanczosVec`, `GouldSimoncini.lanczosT`,
  `GouldSimoncini.lanczosGamma` and `GouldSimoncini.ritz`: the Lanczos vectors $v_j$, the Lanczos
  matrices $T_k$, their entries $\gamma_k$, and the increasing Ritz values $\theta_{i,k}$.
* Equation (3.19), `GouldSimoncini.kappa`: the condition number
  $\kappa_k(\mu) = (\theta_{k,k} + \mu)/(\theta_{1,k} + \mu)$ of $T_k + \mu I$.
* Corollaries 3.6 and 3.8, `GouldSimoncini.kappaStar`: $\kappa_* = \max_{1 \le k \le m} \kappa_k$.

## Main results

* Equation (3.8), `GouldSimoncini.eq_3_8`: the Lanczos relation
  $H V_k = V_k T_k + \gamma_k v_{k+1} e_k^T$, and $v_1, \dots, v_k$ is an orthonormal basis of
  $\mathcal{K}_k$.
* Equation (3.9), `GouldSimoncini.eq_3_9`: $T_k$ is a Jacobi matrix with distinct eigenvalues.
* Equation (3.10), `GouldSimoncini.eq_3_10`: Cauchy interlacing
  $\theta_{i,k+1} \le \theta_{i,k} \le \theta_{i+1,k+1}$.
* Equation (3.11), `GouldSimoncini.eq_3_11`: the extreme Ritz values move outwards, from
  $g^T H g / \|g\|^2$ to $\lambda_+^{\min}$ and $\lambda_+^{\max}$.
* Equations (3.12)–(3.13), `GouldSimoncini.eq_3_13`: $V_k^T g = \|g\| e_1$, $V_k^T H V_k = T_k$,
  $(T_k + \mu_k I) y_k = -\|g\| e_1$, and $T_k + \mu_k I$ is positive definite.
* Equations (3.14)–(3.15), `GouldSimoncini.eq_3_15`:
  $\|r_k\| = \gamma_k |e_k^T y_k| = \gamma_k \|g\| |e_k^T (T_k + \mu_k I)^{-1} e_1|$.
* Equation (3.16), `GouldSimoncini.eq_3_16`: $0 \le \gamma_k \le \|T_{k+1}\| \le \|H\|$.
* Lemma 3.3, `GouldSimoncini.lemma_3_3`: the decay bound of Demko, Moss and Smith.
* Equation (3.17), `GouldSimoncini.eq_3_17`: the constant of Lemma 3.3 is at most
  $2/\lambda_{\min}(M)$.
* The remark after (3.17), `GouldSimoncini.remark_3_17`: the constant is $1/\lambda_{\min}(M)$ if
  and only if $\kappa(M) \ge 3 + 2\sqrt2$.
* Equations (3.18)–(3.19), `GouldSimoncini.eq_3_18`: the extreme eigenvalues and the condition
  number of $T_k + \mu I$.
* Theorem 3.4, `GouldSimoncini.theorem_3_4`: the residual bound (3.20) for GLTR and GLRT.
* Corollary 3.5, `GouldSimoncini.corollary_3_5`: the bound (3.23) for GLTR.
* Corollary 3.6, `GouldSimoncini.corollary_3_6`: the iteration count (3.26) for GLTR.
* Corollary 3.7, `GouldSimoncini.corollary_3_7`: the bound (3.28) for GLRT.
* Corollary 3.8, `GouldSimoncini.corollary_3_8`: the iteration count (3.30) for GLRT.
* Footnote 4, `GouldSimoncini.footnote_4`: $0 \le \mu_1 \le \mu_k \le \mu_m$ and
  $\|x_1\| \le \|x_k\| \le \|x_m\|$ for GLTR.

## Conventions

* Indices of vectors and matrices start at $0$: `GouldSimoncini.lanczosVec g H j` is $v_{j+1}$,
  `GouldSimoncini.ritz g H k i` is $\theta_{i+1,k}$, and $e_1$ is `Pi.single ⟨0, _⟩ 1`.
* The extreme Ritz values $\theta_{1,k}$ and $\theta_{k,k}$ are `⨅ i, ritz g H k i` and
  `⨆ i, ritz g H k i`. The extreme eigenvalues of a positive definite matrix are the infimum and
  the supremum of `Matrix.IsHermitian.eigenvalues`.
* The spectral norm $\|H\|$ is the operator norm of `Matrix.toEuclideanCLM H`.
* A GLTR iterate is described with its Krylov multiplier,
  `GouldSimoncini.IsKrylovTrustRegionMultiplier`; for a GLRT iterate $\mu_k = \sigma \|x_k\|^{p-2}$.
* The residual $r_k$ is `GouldSimoncini.lagrangianGradient g H μ x`.

## Deviations from the source

* **Equation (3.10)** (typo). The printed interlacing inequalities have $k$ and $k + 1$
  swapped; the intended Cauchy interlacing is $\theta_{i,k+1} \le \theta_{i,k} \le
  \theta_{i+1,k+1}$, as (3.11) shows. See `GouldSimoncini.eq_3_10`.
* **Equation (3.10)** (generalization). The inequalities hold for every $k$, not only $k < m$.
  See `GouldSimoncini.eq_3_10`.
* **The remark after (3.17)** (typo). The printed threshold $\kappa(M) \ge \sqrt{1 + \sqrt2}$
  has the square root misplaced; the intended threshold is $\sqrt{\kappa(M)} \ge 1 + \sqrt2$,
  that is $\kappa(M) \ge 3 + 2\sqrt2$. See `GouldSimoncini.remark_3_17`.
* **Equation (3.13)** (reading). The source leaves implicit why $T_k + \mu_k I$ is positive
  definite; the step is the absence of a hard case on Krylov spaces. See `GouldSimoncini.eq_3_13`.
* **Lemma 3.3** (generalization). The bandwidth $\beta = 0$ is allowed. See
  `GouldSimoncini.lemma_3_3`.
* **Theorem 3.4** (typo). The iterate $x_k^*$ is the iterate $x_k$. See
  `GouldSimoncini.theorem_3_4`.
* **Theorem 3.4 and Corollaries 3.5 and 3.7** (reading). The bounds are stated for $g \ne 0$ and
  $1 \le k \le m$. See `GouldSimoncini.theorem_3_4`.
* **Corollary 3.6** (typo). The printed bound on $k$ is reversed and divides by $\log t_* < 0$;
  the intended statement, which the printed proof shows, is that the test holds for
  $k \ge \min[m, \lceil \log(\cdot) / \log(1/t_*) \rceil + 1]$. See
  `GouldSimoncini.corollary_3_6`.
* **Corollary 3.8** (typo). The same reversal as in Corollary 3.6, and the statement refers to
  (1.4) for (1.5). See `GouldSimoncini.corollary_3_8`.
-/

open Metric Set Matrix
open scoped RealInnerProductSpace Krylov

noncomputable section

namespace GouldSimoncini

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}

/-- The operator $\hat H : x \mapsto H x$ of a matrix $H$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥ" => (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The linear map $x \mapsto H x$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥₗ" => ((Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

/-! ### The Lanczos vectors, the Lanczos matrices and the Ritz values -/

section Lanczos

variable (g H)

/-- **Equations (3.8)–(3.11)** of [gould2020error], the Lanczos vectors. The **Lanczos vectors**
$v_1, v_2, \dots$ of $(H, g)$ are the vectors produced by the Lanczos process started at
$v_1 = g / \|g\|$: for $k \le m$, the grade of $g$, the vectors $v_1, \dots, v_k$ form an
orthonormal basis of $\mathcal{K}_k$, and $v_j = 0$ for $j > m$.

Indices start at $0$: `lanczosVec g H j` is $v_{j+1}$. The definition is `Arnoldi.vec` of the
operator $x \mapsto H x$. The Lanczos matrix $T_k$, the coefficient $\gamma_k$ and the Ritz values
$\theta_{i,k}$ are `GouldSimoncini.lanczosT`, `GouldSimoncini.lanczosGamma` and
`GouldSimoncini.ritz`. -/
abbrev lanczosVec (j : ℕ) : EuclideanSpace ℝ (Fin n) := Arnoldi.vec Ĥₗ g j

/-- **Equation (3.9)** of [gould2020error]. The **Lanczos matrix** $T_k$ of $(H, g)$: the real
symmetric tridiagonal $k \times k$ matrix with diagonal entries $\delta_i = v_i^T H v_i$ and
off-diagonal entries $\gamma_1, \dots, \gamma_{k-1}$. It is `Lanczos.tridiag` of the operator
$x \mapsto H x$, with indices from $0$. -/
abbrev lanczosT (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Lanczos.tridiag Ĥₗ g k

/-- **Equation (3.8)** of [gould2020error]. The **Lanczos coefficient** $\gamma_k$ of $(H, g)$, the
entry $(k, k + 1)$ of $T_{k+1}$ (with indices from $1$). It is the off-diagonal coefficient
`Lanczos.beta` at $k - 1$; it is positive for $1 \le k < m$ and $0$ for $k \ge m$, where $m$ is the
grade of $g$. At $k = 0$ the natural-number subtraction gives $\gamma_0 = \gamma_1$; only
$k \ge 1$ is used. -/
abbrev lanczosGamma (k : ℕ) : ℝ := Lanczos.beta Ĥₗ g (k - 1)

/-- **Equations (3.9)–(3.11)** of [gould2020error]. The **Ritz values**
$\theta_{1,k} \le \theta_{2,k} \le \dots \le \theta_{k,k}$, the eigenvalues of $T_k$ in increasing
order. Indices start at $0$: `ritz g H k i` is $\theta_{i+1,k}$. It is `Lanczos.ritzValues`, which
sorts in decreasing order, read backwards. -/
abbrev ritz (k : ℕ) (i : Fin k) : ℝ := Lanczos.ritzValues Ĥₗ g k i.rev

variable {g H}

/-- The Ritz values increase: $\theta_{i,k} \le \theta_{j,k}$ for $i \le j$. -/
theorem ritz_monotone (k : ℕ) : Monotone (ritz g H k) := fun _ _ hij =>
  Matrix.IsHermitian.sortedEigenvalues_antitone _ (Fin.rev_le_rev.2 hij)

/-- Below the grade the Ritz values are distinct: for $k \le m$,
$\theta_{1,k} < \dots < \theta_{k,k}$. -/
theorem ritz_strictMono {k : ℕ} (hk : k ≤ grade g H) : StrictMono (ritz g H k) := fun _ _ hij =>
  Lanczos.ritzValues_strictAnti hk (Fin.rev_lt_rev.2 hij)

/-- The least Ritz value $\theta_{1,k}$ is the infimum of the Ritz values of
`Lanczos.ritzValues`. -/
theorem iInf_ritz (k : ℕ) : ⨅ i, ritz g H k i = ⨅ i, Lanczos.ritzValues Ĥₗ g k i :=
  Fin.revPerm.iInf_comp

/-- The greatest Ritz value $\theta_{k,k}$ is the supremum of `Lanczos.ritzValues`. -/
theorem iSup_ritz (k : ℕ) : ⨆ i, ritz g H k i = ⨆ i, Lanczos.ritzValues Ĥₗ g k i :=
  Fin.revPerm.iSup_comp

/-- Every Ritz value is at least the least one: $\theta_{1,k} \le \theta_{i,k}$. -/
theorem iInf_ritz_le {k : ℕ} (i : Fin k) : ⨅ j, ritz g H k j ≤ ritz g H k i :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- Every Ritz value is at most the greatest one: $\theta_{i,k} \le \theta_{k,k}$. -/
theorem ritz_le_iSup {k : ℕ} (i : Fin k) : ritz g H k i ≤ ⨆ j, ritz g H k j :=
  le_ciSup (Set.finite_range _).bddAbove i

/-- The least Ritz value is the first one: $\min_i \theta_{i,k} = \theta_{1,k}$. -/
theorem iInf_ritz_eq {k : ℕ} (hk : 0 < k) : ⨅ i, ritz g H k i = ritz g H k ⟨0, hk⟩ :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  le_antisymm (iInf_ritz_le _) (le_ciInf fun i => ritz_monotone k (Nat.zero_le i.1))

/-- The Ritz values of $T_1$: $\theta_{1,1} = \max_i \theta_{i,1}$. -/
theorem iSup_ritz_one : ⨆ i, ritz g H 1 i = ritz g H 1 0 := ciSup_unique

/-- The Ritz values of $T_1$: $\min_i \theta_{i,1} = \theta_{1,1}$. -/
theorem iInf_ritz_one : ⨅ i, ritz g H 1 i = ritz g H 1 0 := ciInf_unique

/-- For $k \le m$, the least eigenvalue $\theta_1$ of the compression of $H$ to $\mathcal{K}_k$
(`Subproblem.leftmost`) is the least Ritz value $\theta_{1,k}$. -/
theorem leftmost_compressionL_eq_iInf_ritz (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ grade g H) :
    Subproblem.leftmost (Subproblem.isSymmetric_compressionL (K := krylovSpace g H k)
      (isSymmetric_toEuclideanCLM hH)) = ⨅ i, ritz g H k i := by
  rw [iInf_ritz]
  exact (Subproblem.leftmost_rightmost_compressionL_eq_ritzValues
    (isSymmetric_toEuclideanCLM hH) hk).1

/-- For $k \le m$, the greatest eigenvalue of the compression of $H$ to $\mathcal{K}_k$
(`Subproblem.rightmost`) is the greatest Ritz value $\theta_{k,k}$. -/
theorem rightmost_compressionL_eq_iSup_ritz (hH : H.IsHermitian) {k : ℕ} (hk : k ≤ grade g H) :
    Subproblem.rightmost (Subproblem.isSymmetric_compressionL (K := krylovSpace g H k)
      (isSymmetric_toEuclideanCLM hH)) = ⨆ i, ritz g H k i := by
  rw [iSup_ritz]
  exact (Subproblem.leftmost_rightmost_compressionL_eq_ritzValues
    (isSymmetric_toEuclideanCLM hH) hk).2

end Lanczos

/-! ### The Lanczos relation (3.8) and the Lanczos matrix (3.9) -/

section Relation

/-- The image of the first $k$ indices:
$\{v_j : j < k\} = \{v_{i} : i \in \operatorname{Fin} k\}$. -/
private theorem range_fin_eq_image_Iio {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.range (fun i : Fin k => f i) = f '' Set.Iio k := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

/-- **Equation (3.8)** of [gould2020error], the Lanczos relation $H V_k = V_k T_k + \gamma_k v_{k+1}
e_k^T$. Let $H \in \mathbb{R}^{n \times n}$ be symmetric, $g \in \mathbb{R}^n$ and $k \ge 1$, and
write $V_k y = \sum_{j=1}^{k} y_j v_j$ for $y \in \mathbb{R}^k$. Then:

* for every $y \in \mathbb{R}^k$,
  $$H V_k y = V_k T_k y + \gamma_k y_k v_{k+1};$$
* the columns $v_1, \dots, v_k$ of $V_k$ span $\mathcal{K}_k$;
* if $k \le m$, they are orthonormal, so they form an orthonormal basis of $\mathcal{K}_k$.

Indices start at $0$: $v_{j+1}$ is `GouldSimoncini.lanczosVec g H j`, and $y_k$ is the entry
$k - 1$ of `y`. The relation specializes `Subproblem.lanczos_apply_add_smul`, the basis property
`Arnoldi.span_vec` and `Arnoldi.orthonormal`. -/
theorem eq_3_8 (hH : H.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    (∀ y : Fin k → ℝ, Ĥ (∑ j, y j • lanczosVec g H j) =
      ∑ i, (lanczosT g H k *ᵥ y) i • lanczosVec g H i +
        (lanczosGamma g H k * y ⟨k - 1, by omega⟩) • lanczosVec g H k) ∧
    Submodule.span ℝ (Set.range fun i : Fin k => lanczosVec g H i) = krylovSpace g H k ∧
    (k ≤ grade g H → Orthonormal ℝ fun i : Fin k => lanczosVec g H i) := by
  refine ⟨fun y => ?_, ?_, fun hkm => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h := Subproblem.lanczos_apply_add_smul (g := g) (isSymmetric_toEuclideanCLM hH) m y 0
    simp only [zero_smul, add_zero] at h
    exact h
  · rw [range_fin_eq_image_Iio (lanczosVec g H) k]
    exact Arnoldi.span_vec _ g k
  · exact (Arnoldi.orthonormal Ĥₗ g).comp (Fin.castLE hkm) (Fin.castLE_injective hkm)

/-- The Lanczos coefficient is positive before the grade: $\gamma_k > 0$ for $1 \le k < m$. -/
theorem lanczosGamma_pos {k : ℕ} (hk : 1 ≤ k) (hkm : k < grade g H) : 0 < lanczosGamma g H k :=
  lt_of_le_of_ne (Lanczos.beta_nonneg _ _ _) fun h => by
    have h2 : grade g H ≤ k - 1 + 1 := (Lanczos.beta_eq_zero_iff (A := Ĥₗ) g (k - 1)).1 h.symm
    omega

/-- The Lanczos coefficient vanishes from the grade on: $\gamma_k = 0$ for $k \ge m$, $k \ge 1$. -/
theorem lanczosGamma_eq_zero {k : ℕ} (hk : 1 ≤ k) (hkm : grade g H ≤ k) : lanczosGamma g H k = 0 :=
  (Lanczos.beta_eq_zero_iff (A := Ĥₗ) g (k - 1)).2 (show grade g H ≤ k - 1 + 1 by omega)

/-- **Equation (3.9)** of [gould2020error]. Let $k \le m$. Then $T_k$ is a symmetric tridiagonal
matrix whose off-diagonal entries are the Lanczos coefficients,
$$(T_k)_{i,i+1} = (T_k)_{i+1,i} = \gamma_i > 0 \qquad (1 \le i < k),$$
so $T_k$ is irreducible, a Jacobi matrix (`Matrix.IsJacobiMatrix`). Its eigenvalues, the Ritz
values, are distinct:
$$\theta_{1,k} < \theta_{2,k} < \dots < \theta_{k,k}.$$

Indices start at $0$: the entry $(i, i + 1)$ of the source is the entry $(i - 1, i)$ of
`GouldSimoncini.lanczosT g H k`. The matrix $H$ need not be symmetric, because $T_k$ is symmetric
by construction; for symmetric $H$ it is the matrix of the Lanczos relation
(`GouldSimoncini.eq_3_8`). The proof specializes `Lanczos.isJacobiMatrix_tridiag_of_le_grade` and
`Lanczos.ritzValues_strictAnti`. -/
theorem eq_3_9 {k : ℕ} (hk : k ≤ grade g H) :
    (lanczosT g H k).IsJacobiMatrix ∧
    (∀ i j : Fin k, (j : ℕ) = i + 1 → lanczosT g H k i j = lanczosGamma g H j ∧
      lanczosT g H k j i = lanczosGamma g H j ∧ 0 < lanczosGamma g H j) ∧
    StrictMono (ritz g H k) := by
  refine ⟨Lanczos.isJacobiMatrix_tridiag_of_le_grade _ g hk, fun i j hij => ?_,
    ritz_strictMono hk⟩
  have hj : (j : ℕ) - 1 = i := by omega
  refine ⟨?_, ?_, lanczosGamma_pos (by omega) (by omega)⟩
  · rw [lanczosT, Lanczos.tridiag_apply, ite_eq_right (by omega), ite_eq_left hij.symm,
      lanczosGamma, hj]
  · rw [lanczosT, Lanczos.tridiag_apply, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hij.symm, lanczosGamma, hj]

end Relation

/-! ### Interlacing of the Ritz values (3.10)–(3.11) -/

section Interlacing

/-- **Equation (3.10)** of [gould2020error], Cauchy interlacing. For every $k$ and
$1 \le i \le k$,
$$\theta_{i,k+1} \le \theta_{i,k} \le \theta_{i+1,k+1}.$$

**Typo.** The source prints $\theta_{i,k} \le \theta_{i,k+1} \le \theta_{i+1,k}$, with $k$ and
$k + 1$ swapped. As printed, this is literally false: it contradicts
$\theta_{1,k+1} \le \theta_{1,k}$ in (3.11) of the source, and it fails for
$H = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $g = e_1$, where
$\theta_{1,1} = 0 > -1 = \theta_{1,2}$. The intended statement is the standard Cauchy interlacing,
stated here.

**Generalization.** The source assumes $k < m$. The inequalities hold for every $k$ and every
matrix $H$, because $T_k$ is the leading principal submatrix of the symmetric matrix $T_{k+1}$.

Indices start at $0$: `ritz g H k i` is $\theta_{i+1,k}$. The proof specializes
`Lanczos.ritzValues_succ_interlace`, which is Corollary 8.1.7 of [golub2013matrix]. -/
theorem eq_3_10 (k : ℕ) (i : Fin k) :
    ritz g H (k + 1) i.castSucc ≤ ritz g H k i ∧ ritz g H k i ≤ ritz g H (k + 1) i.succ := by
  have h := Lanczos.ritzValues_succ_interlace Ĥₗ g i.rev
  simp only [ritz, Fin.rev_castSucc, Fin.rev_succ]
  exact h

/-- The least Ritz value does not increase: $\theta_{1,k+1} \le \theta_{1,k}$ for $k \ge 1$. -/
theorem iInf_ritz_succ_le {k : ℕ} (hk : 1 ≤ k) :
    ⨅ i, ritz g H (k + 1) i ≤ ⨅ i, ritz g H k i :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  le_ciInf fun i => (iInf_ritz_le i.castSucc).trans (eq_3_10 k i).1

/-- The greatest Ritz value does not decrease: $\theta_{k,k} \le \theta_{k+1,k+1}$ for $k \ge 1$. -/
theorem iSup_ritz_le_succ {k : ℕ} (hk : 1 ≤ k) :
    ⨆ i, ritz g H k i ≤ ⨆ i, ritz g H (k + 1) i :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  ciSup_le fun i => (eq_3_10 k i).2.trans (ritz_le_iSup i.succ)

/-- The least Ritz value decreases along the Lanczos process: $\theta_{1,l} \le \theta_{1,k}$ for
$1 \le k \le l$. -/
theorem iInf_ritz_anti {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    ⨅ i, ritz g H l i ≤ ⨅ i, ritz g H k i := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih => exact (iInf_ritz_succ_le (hk.trans hkl)).trans ih

/-- The greatest Ritz value increases along the Lanczos process: $\theta_{k,k} \le \theta_{l,l}$
for $1 \le k \le l$. -/
theorem iSup_ritz_mono {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    ⨆ i, ritz g H k i ≤ ⨆ i, ritz g H l i := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih => exact ih.trans (iSup_ritz_le_succ (hk.trans hkl))

/-- The first Ritz value is the Rayleigh quotient of $g$: for $g \neq 0$,
$$\theta_{1,1} = \frac{g^T H g}{\|g\|^2}.$$ -/
theorem ritz_one (hg : g ≠ 0) : ritz g H 1 0 = ⟪g, Ĥ g⟫ / ‖g‖ ^ 2 := by
  have hT := Matrix.isHermitian_iff_isSymm.mpr (Lanczos.tridiag_isSymm Ĥₗ g 1)
  have hroots := hT.roots_charpoly_eq_sortedEigenvalues
  have hchar : (Lanczos.tridiag Ĥₗ g 1).charpoly =
      Polynomial.X - Polynomial.C (Lanczos.tridiag Ĥₗ g 1 0 0) := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
    rfl
  rw [hchar, Polynomial.roots_X_sub_C] at hroots
  have h0 : hT.sortedEigenvalues 0 = Lanczos.tridiag Ĥₗ g 1 0 0 := by
    simpa using hroots.symm
  have halpha : Lanczos.tridiag Ĥₗ g 1 0 0 = ⟪g, Ĥ g⟫ / ‖g‖ ^ 2 := by
    rw [Lanczos.tridiag_apply, ite_eq_left rfl, Lanczos.alpha, Arnoldi.coeff, Fin.val_zero,
      Arnoldi.vec_zero _ _ hg]
    simp only [RCLike.ofReal_real_eq_id, id, map_smul, inner_smul_left,
      inner_smul_right, RCLike.re_to_real, conj_trivial, ContinuousLinearMap.coe_coe]
    have := norm_pos_iff.2 hg
    field_simp
  rw [ritz, Lanczos.ritzValues, ← halpha, ← h0]
  rfl

/-- At the grade $m$, the Ritz values are the eigenvalues of $H$ met by $g$: the set
$\{\theta_{i,m}\}$ is $\{\lambda_j : j \in \mathcal{I}_+\}$. -/
theorem range_ritz_grade (hH : H.IsHermitian) :
    Set.range (ritz g H (grade g H)) = hH.eigenvalues '' (IPlus hH g : Set (Fin n)) := by
  have hsym : LinearMap.IsSymmetric Ĥₗ := isSymmetric_toEuclideanCLM hH
  have hm : Module.finrank ℝ (Krylov.subspace Ĥₗ g (grade g H)) = grade g H := by
    rw [Krylov.finrank_subspace, min_self]
  have hC := compression.isSymmetric Ĥₗ (Krylov.subspace Ĥₗ g (grade g H)) hsym
  have hiff := Lanczos.hasEigenvalue_compression_grade_iff hH.eigenvectorBasis
    (lam := hH.eigenvalues) hsym g (toEuclideanCLM_eigenvectorBasis hH)
  have hr := Lanczos.ritzValues_eq_eigenvalues_compression g hsym hm
  have h1 : Set.range (ritz g H (grade g H)) = Set.range (hC.eigenvalues hm) := by
    rw [← hr]
    exact Fin.revPerm.surjective.range_comp _
  rw [h1]
  ext θ
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, mem_IPlus]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj, hjθ⟩ := (hiff _).1 (hC.hasEigenvalue_eigenvalues hm i)
    exact ⟨j, hj, hjθ⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi⟩ := hC.exists_eigenvalues_eq hm ((hiff _).2 ⟨j, hj, rfl⟩)
    exact ⟨i, by exact_mod_cast hi⟩

/-- At the grade, the least Ritz value is the least eigenvalue met by $g$:
$\theta_{1,m} = \lambda_+^{\min}$. -/
theorem lambdaPlusMin_eq_iInf_ritz (hH : H.IsHermitian) :
    lambdaPlusMin hH g = ⨅ i, ritz g H (grade g H) i := by
  change sInf (Set.range fun j : IPlus hH g => hH.eigenvalues j) =
    sInf (Set.range (ritz g H (grade g H)))
  rw [range_ritz_grade hH, Set.image_eq_range]
  rfl

/-- At the grade, the greatest Ritz value is the greatest eigenvalue met by $g$:
$\theta_{m,m} = \lambda_+^{\max}$. -/
theorem lambdaPlusMax_eq_iSup_ritz (hH : H.IsHermitian) :
    lambdaPlusMax hH g = ⨆ i, ritz g H (grade g H) i := by
  change sSup (Set.range fun j : IPlus hH g => hH.eigenvalues j) =
    sSup (Set.range (ritz g H (grade g H)))
  rw [range_ritz_grade hH, Set.image_eq_range]
  rfl

/-- **Equation (3.11)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric,
$g \in \mathbb{R}^n$ with grade $m$, and $1 \le k < m$. Then
$$\lambda_+^{\min} = \theta_{1,m} \le \theta_{1,k+1} \le \theta_{1,k} \le \theta_{1,1} =
  \frac{g^T H g}{\|g\|^2} \le \theta_{k,k} \le \theta_{k+1,k+1} \le \theta_{m,m} =
  \lambda_+^{\max},$$
where $\lambda_+^{\min}$ and $\lambda_+^{\max}$ are the extreme eigenvalues met by $g$ (3.3).

The least and the greatest Ritz values $\theta_{1,k}$ and $\theta_{k,k}$ are written as the
infimum and the supremum of `GouldSimoncini.ritz g H k`, and $\theta_{1,1}$ is `ritz g H 1 0`. The
condition $g \neq 0$ of the source follows from $m > 1$. The inner inequalities come from the
interlacing `GouldSimoncini.eq_3_10`; the identification at the grade comes from
`Lanczos.hasEigenvalue_compression_grade_iff`. -/
theorem eq_3_11 (hH : H.IsHermitian) {k : ℕ} (hk : 1 ≤ k) (hkm : k < grade g H) :
    lambdaPlusMin hH g = ⨅ i, ritz g H (grade g H) i ∧
    ⨅ i, ritz g H (grade g H) i ≤ ⨅ i, ritz g H (k + 1) i ∧
    ⨅ i, ritz g H (k + 1) i ≤ ⨅ i, ritz g H k i ∧
    ⨅ i, ritz g H k i ≤ ritz g H 1 0 ∧
    ritz g H 1 0 = ⟪g, Ĥ g⟫ / ‖g‖ ^ 2 ∧
    ritz g H 1 0 ≤ ⨆ i, ritz g H k i ∧
    ⨆ i, ritz g H k i ≤ ⨆ i, ritz g H (k + 1) i ∧
    ⨆ i, ritz g H (k + 1) i ≤ ⨆ i, ritz g H (grade g H) i ∧
    ⨆ i, ritz g H (grade g H) i = lambdaPlusMax hH g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp [grade] at hkm
  refine ⟨lambdaPlusMin_eq_iInf_ritz hH, iInf_ritz_anti (by omega) hkm, iInf_ritz_succ_le hk,
    ?_, ritz_one hg, ?_, iSup_ritz_le_succ hk, iSup_ritz_mono (by omega) hkm,
    (lambdaPlusMax_eq_iSup_ritz hH).symm⟩
  · rw [← iInf_ritz_one]
    exact iInf_ritz_anti le_rfl hk
  · rw [← iSup_ritz_one]
    exact iSup_ritz_mono le_rfl hk

end Interlacing

/-! ### Norm bounds for matrices -/

section Norms

/-- Every entry of a square real matrix is bounded by its spectral norm:
$|A_{ij}| \le \|A\|$, the operator norm of `Matrix.toEuclideanCLM A`. -/
theorem abs_entry_le_opNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    |A i j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (EuclideanSpace.single j (1 : ℝ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le (Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j 1)) i
  simpa [Matrix.mulVec_single_one] using h2

/-- The squared Euclidean norm of a vector is the dot product with itself. -/
private theorem norm_sq_eq_dotProduct {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  simp [sq]

/-- For symmetric $H$ and $k \le m$, $\|T_k\| \le \|H\|$ for the spectral norms, because
$T_k = V_k^T H V_k$ with orthonormal $V_k$. -/
theorem opNorm_lanczosT_le (hH : H.IsHermitian) {k : ℕ} (hkm : k ≤ grade g H) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (lanczosT g H k)‖ ≤ ‖Ĥ‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_)
    have : y = 0 := Subsingleton.elim _ _
    simp [this]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsym := isSymmetric_toEuclideanCLM hH
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  set Ty := (lanczosT g H (m + 1)) *ᵥ y.ofLp
  set Qy := ∑ j : Fin (m + 1), y.ofLp j • lanczosVec g H j
  set QTy := ∑ j : Fin (m + 1), Ty j • lanczosVec g H j
  have hrel0 := Subproblem.lanczos_apply_add_smul (g := g) hsym m y.ofLp 0
  simp only [zero_smul, add_zero] at hrel0
  have hrel : Ĥ Qy = QTy + (Lanczos.beta Ĥₗ g m * y.ofLp (Fin.last m)) • lanczosVec g H (m + 1) :=
    hrel0
  -- `H Q y = Q T y + β y_m v_{m+1}` with orthogonal summands
  have horth : ⟪QTy, (Lanczos.beta Ĥₗ g m * y.ofLp (Fin.last m)) • lanczosVec g H (m + 1)⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, Subproblem.inner_vec_succ_sum, mul_zero]
  have hpy : ‖QTy‖ ^ 2 ≤ ‖Ĥ Qy‖ ^ 2 := by
    rw [hrel, norm_add_sq_real, horth]
    linarith [sq_nonneg ‖(Lanczos.beta Ĥₗ g m * y.ofLp (Fin.last m)) • lanczosVec g H (m + 1)‖]
  have hQTy : ‖QTy‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (lanczosT g H (m + 1)) y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Subproblem.inner_sum_vec_sum hkm, norm_sq_eq_dotProduct,
      Matrix.ofLp_toEuclideanCLM]
  have hQy : ‖Qy‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Subproblem.inner_sum_vec_sum hkm, norm_sq_eq_dotProduct]
  have hHQ : ‖Ĥ Qy‖ ≤ ‖Ĥ‖ * ‖y‖ := by
    refine (ContinuousLinearMap.le_opNorm Ĥ Qy).trans (le_of_eq ?_)
    rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hQy
    rw [hQy]
  have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (lanczosT g H (m + 1)) y‖ ^ 2 ≤ (‖Ĥ‖ * ‖y‖) ^ 2 := by
    rw [← hQTy]
    exact hpy.trans (pow_le_pow_left₀ (norm_nonneg _) hHQ 2)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

end Norms

/-! ### The reduced systems (3.12)–(3.13) and the residual (3.14)–(3.16) -/

section Reduced

/-- Let $H$ be symmetric, $g \ne 0$ with grade $m$ and $1 \le k \le m$. A Krylov multiplier $\mu$
of a GLTR iterate (1.4) for $\mathcal{K}_k$ satisfies $\mu > -\theta_{1,k}$. -/
theorem IsKrylovTrustRegionMultiplier.neg_iInf_ritz_lt (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H) {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (h : IsKrylovTrustRegionMultiplier g H δ k x μ) : -(⨅ i, ritz g H k i) < μ := by
  rw [← leftmost_compressionL_eq_iInf_ritz hH hkm]
  exact h.neg_leftmost_lt hH hg hk

/-- The multiplier $\mu = \sigma \|x\|^{p-2}$ of a GLRT iterate (1.5) lies to the right of the
Ritz threshold: for $g \ne 0$, $\sigma > 0$, $p > 2$ and $k \ge 1$, $\mu > -\theta_1$, where
$\theta_1$ is the least eigenvalue of the compression of $H$ to $\mathcal{K}_k$. -/
theorem IsKrylovRegularizationIterate.neg_leftmost_lt (hH : H.IsHermitian) (hg : g ≠ 0)
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin n)}
    (h : IsKrylovRegularizationIterate g H σ p k x) :
    -Subproblem.leftmost (Subproblem.isSymmetric_compressionL (K := krylovSpace g H k)
      (isSymmetric_toEuclideanCLM hH)) < σ * ‖x‖ ^ (p - 2) :=
  (Subproblem.neg_leftmost_lt_of_isMinOn_regModel_krylov (isSymmetric_toEuclideanCLM hH) hg hσ hp
    hk h.mem (isKrylovRegularizationIterate_iff_isMinOn.1 h).2).1

/-- The multiplier $\mu = \sigma \|x\|^{p-2}$ of a GLRT iterate (1.5) satisfies
$\mu > -\theta_{1,k}$ for $g \ne 0$, $\sigma > 0$, $p > 2$ and $1 \le k \le m$. -/
theorem IsKrylovRegularizationIterate.neg_iInf_ritz_lt (hH : H.IsHermitian) (hg : g ≠ 0)
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H)
    {x : EuclideanSpace ℝ (Fin n)} (h : IsKrylovRegularizationIterate g H σ p k x) :
    -(⨅ i, ritz g H k i) < σ * ‖x‖ ^ (p - 2) := by
  rw [← leftmost_compressionL_eq_iInf_ritz hH hkm]
  exact h.neg_leftmost_lt hH hg hσ hp hk

/-- For $g \ne 0$, $1 \le k \le m$ and $\mu > -\theta_{1,k}$, the matrix $T_k + \mu I$ is positive
definite. -/
theorem posDef_lanczosT_add (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ grade g H) {μ : ℝ} (hμ : -(⨅ i, ritz g H k i) < μ) :
    (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine Subproblem.posDef_tridiag_add (isSymmetric_toEuclideanCLM hH) hg hkm ?_
  rwa [leftmost_compressionL_eq_iInf_ritz hH hkm]

/-- The Lanczos vectors carry $H$ to $T_k$: for symmetric $H$ and every $k$,
$v_i^T H v_j = (T_k)_{ij}$ for $i, j < k$, that is, $V_k^T H V_k = T_k$. -/
theorem inner_lanczosVec_apply (hH : H.IsHermitian) {k : ℕ} (i j : Fin k) :
    ⟪lanczosVec g H i, Ĥ (lanczosVec g H j)⟫ = lanczosT g H k i j := by
  have h := congrFun (congrFun (Lanczos.hessenbergSq_eq_map_tridiag g
    (isSymmetric_toEuclideanCLM hH) k) i) j
  simpa [Arnoldi.hessenbergSq, Arnoldi.coeff] using h

/-- The first column of the Lanczos coordinates of $g$: for $g \ne 0$, $1 \le k \le m$ and
$i < k$, $v_{i+1}^T g = \|g\| \delta_{i0}$. -/
theorem inner_lanczosVec_self (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H)
    (i : Fin k) : ⟪lanczosVec g H i, g⟫ = (Pi.single (⟨0, hk⟩ : Fin k) ‖g‖ : Fin k → ℝ) i := by
  have hg' : g = ‖g‖ • lanczosVec g H 0 := by
    rw [lanczosVec, Arnoldi.vec_zero _ _ hg, smul_smul, RCLike.ofReal_real_eq_id, id,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hg), one_smul]
  have hi' : ⟪lanczosVec g H i, g⟫ = ‖g‖ * ⟪lanczosVec g H i, lanczosVec g H 0⟫ := by
    rw [← real_inner_smul_right, ← hg']
  rw [hi']
  by_cases hi : i = ⟨0, hk⟩
  · subst hi
    rw [Pi.single_eq_same, real_inner_self_eq_norm_sq,
      Arnoldi.norm_vec_eq_one_of_lt_grade _ _ (show 0 < grade g H by omega)]
    ring
  · rw [Pi.single_eq_of_ne hi, Arnoldi.inner_vec_eq_zero _ _ (fun h => hi (Fin.ext h)),
      mul_zero]

/-- **Equations (3.12)–(3.13)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric, $g \ne 0$ with grade $m$, and $1 \le k \le m$. Then:

* (3.12) $V_k^T g = \|g\| e_1$, that is, $v_i^T g = \|g\| \delta_{i1}$;
* $V_k^T H V_k = T_k$, that is, $v_i^T H v_j = (T_k)_{ij}$;
* (3.13) if $x_k \in \mathcal{K}_k$ and $g + H x_k + \mu_k x_k$ is orthogonal to $\mathcal{K}_k$,
  then $x_k = V_k y_k$ with $y_k = V_k^T x_k$, and
  $$(T_k + \mu_k I) y_k = -\|g\| e_1;$$
* if $x_k$ is a GLTR iterate (1.4) with Krylov multiplier $\mu_k$, or a GLRT iterate (1.5) with
  $\mu_k = \sigma \|x_k\|^{p-2}$ ($\sigma > 0$, $p > 2$), then $T_k + \mu_k I$ is positive
  definite.

**Reading.** The source derives the definiteness from Theorem 2.1 and leaves a step implicit:
Theorem 2.1 for the compressed data gives $\mu_k > -\theta_{1,k}$ because the eigenvectors of the
irreducible $T_k$ have nonzero first components, so no hard case occurs on Krylov spaces
(`Subproblem.krylov_no_hardCase`).

Indices start at $0$, so $e_1$ is `Pi.single ⟨0, hk⟩ 1` and $v_i$ is
`GouldSimoncini.lanczosVec g H (i - 1)`. The Galerkin condition of (3.13) holds for both kinds of
iterates (`GouldSimoncini.IsKrylovTrustRegionMultiplier.galerkin` and
`GouldSimoncini.IsKrylovRegularizationIterate.galerkin_and_nonneg`). The proof specializes
`Subproblem.lanczos_galerkin` and `Subproblem.posDef_tridiag_add`. -/
theorem eq_3_13 (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H) :
    (∀ i : Fin k, ⟪lanczosVec g H i, g⟫ = (Pi.single (⟨0, hk⟩ : Fin k) ‖g‖ : Fin k → ℝ) i) ∧
    (∀ i j : Fin k, ⟪lanczosVec g H i, Ĥ (lanczosVec g H j)⟫ = lanczosT g H k i j) ∧
    (∀ (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)), x ∈ krylovSpace g H k →
      (∀ v ∈ krylovSpace g H k, ⟪lagrangianGradient g H μ x, v⟫ = 0) →
      x = ∑ i : Fin k, ⟪lanczosVec g H i, x⟫ • lanczosVec g H i ∧
      (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ (fun i => ⟪lanczosVec g H i, x⟫) =
        -(Pi.single (⟨0, hk⟩ : Fin k) ‖g‖ : Fin k → ℝ)) ∧
    (∀ (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      IsKrylovTrustRegionMultiplier g H δ k x μ →
        (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef) ∧
    (∀ (σ p : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 < σ → 2 < p →
      IsKrylovRegularizationIterate g H σ p k x →
        (lanczosT g H k + (σ * ‖x‖ ^ (p - 2)) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef) := by
  refine ⟨inner_lanczosVec_self hg hk hkm, inner_lanczosVec_apply hH, fun μ x hx hgal => ?_,
    fun δ x μ h => posDef_lanczosT_add hH hg hk hkm (h.neg_iInf_ritz_lt hH hg hk hkm),
    fun σ p x hσ hp h => posDef_lanczosT_add hH hg hk hkm (h.neg_iInf_ritz_lt hH hg hσ hp hk hkm)⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
  rw [h0]
  exact ⟨Subproblem.eq_sum_inner_vec hx,
    (Subproblem.lanczos_galerkin (isSymmetric_toEuclideanCLM hH) hg hkm hx hgal).1⟩

/-- **Equations (3.14)–(3.15)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric, $g \ne 0$ with grade $m$, $1 \le k \le m$, and let $x_k \in \mathcal{K}_k$ be such that
the residual
$$r_k = g + H x_k + \mu_k x_k \tag{3.14}$$
is orthogonal to $\mathcal{K}_k$, with $y_k = V_k^T x_k$ as in (3.13). Then
$r_k = \gamma_k (e_k^T y_k) v_{k+1}$ and $\|r_k\| = \gamma_k |e_k^T y_k|$. If moreover
$T_k + \mu_k I$ is invertible, then
$$\|r_k\| = \gamma_k \|g\| \, \bigl|e_k^T (T_k + \mu_k I)^{-1} e_1\bigr|. \tag{3.15}$$

The residual is `GouldSimoncini.lagrangianGradient g H μ x`. Indices start at $0$: $e_k^T y_k$ is
$v_k^T x_k$, which is `⟪lanczosVec g H (k - 1), x⟫`, $v_{k+1}$ is `lanczosVec g H k`, and the
entry $(k, 1)$ of the inverse is the entry $(k - 1, 0)$ of the Lean matrix. The proof specializes
`Subproblem.krylov_lanczos_coordinates`. -/
theorem eq_3_15 (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H)
    {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ krylovSpace g H k)
    (hgal : ∀ v ∈ krylovSpace g H k, ⟪lagrangianGradient g H μ x, v⟫ = 0) :
    lagrangianGradient g H μ x =
        (lanczosGamma g H k * ⟪lanczosVec g H (k - 1), x⟫) • lanczosVec g H k ∧
      ‖lagrangianGradient g H μ x‖ = lanczosGamma g H k * |⟪lanczosVec g H (k - 1), x⟫| ∧
      (IsUnit (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)) →
        ‖lagrangianGradient g H μ x‖ = lanczosGamma g H k * ‖g‖ *
          |(lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ ⟨k - 1, by omega⟩ ⟨0, hk⟩|) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsym := isSymmetric_toEuclideanCLM hH
  set y : Fin (m + 1) → ℝ := fun j => ⟪lanczosVec g H j, x⟫ with hy
  have hsy : ∑ j, y j • lanczosVec g H j = x := (Subproblem.eq_sum_inner_vec hx).symm
  obtain ⟨hrel, -, -, -⟩ := Subproblem.krylov_lanczos_coordinates hsym hg hkm y y μ
  have hsys := (Subproblem.lanczos_galerkin hsym hg hkm hx hgal).1
  rw [hsy, hsys, neg_add_cancel] at hrel
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hrel
  have hr : lagrangianGradient g H μ x =
      (lanczosGamma g H (m + 1) * ⟪lanczosVec g H (m + 1 - 1), x⟫) • lanczosVec g H (m + 1) :=
    hrel
  have hnorm : ‖lagrangianGradient g H μ x‖ =
      lanczosGamma g H (m + 1) * |⟪lanczosVec g H (m + 1 - 1), x⟫| := by
    rw [hr]
    exact Subproblem.norm_beta_smul_vec_succ m _
  refine ⟨hr, hnorm, fun hT => ?_⟩
  set G := lanczosT g H (m + 1) + μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  have hinv : y = G⁻¹ *ᵥ (-(Pi.single 0 ‖g‖ : Fin (m + 1) → ℝ)) := by
    rw [← hsys, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).1 hT), Matrix.one_mulVec]
  have hlast := congrFun hinv (Fin.last m)
  have hcol : (G⁻¹ *ᵥ (Pi.single 0 ‖g‖ : Fin (m + 1) → ℝ)) (Fin.last m) =
      ‖g‖ * G⁻¹ (Fin.last m) 0 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [Matrix.mulVec_neg, Pi.neg_apply, hcol] at hlast
  rw [hnorm, mul_assoc]
  congr 1
  have : ⟪lanczosVec g H (m + 1 - 1), x⟫ = y (Fin.last m) := rfl
  rw [this, hlast, abs_neg, abs_mul, abs_of_nonneg (norm_nonneg g)]
  rfl

/-- **Equation (3.16)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric, with
spectral norm $\|H\|$, let $g$ have grade $m$ and $k \ge 1$. Then
$0 \le \gamma_k \le \|H\|$. If $k < m$, then moreover $\gamma_k > 0$ is the entry $(k, k + 1)$ of
$T_{k+1}$, and
$$\gamma_k = e_k^T T_{k+1} e_{k+1} \le \|T_{k+1}\| = \|V_{k+1}^T H V_{k+1}\| \le \|H\|.$$

The norms are the operator norms of `Matrix.toEuclideanCLM`. The bound $\gamma_k \le \|H\|$ for
every $k$ is `Subproblem.beta_le_opNorm`; for $k \ge m$ it holds because $\gamma_k = 0$. -/
theorem eq_3_16 (hH : H.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ lanczosGamma g H k ∧ lanczosGamma g H k ≤ ‖Ĥ‖ ∧
    (k < grade g H → 0 < lanczosGamma g H k ∧
      lanczosGamma g H k = lanczosT g H (k + 1) ⟨k - 1, by omega⟩ ⟨k, by omega⟩ ∧
      lanczosT g H (k + 1) ⟨k - 1, by omega⟩ ⟨k, by omega⟩ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (lanczosT g H (k + 1))‖ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (lanczosT g H (k + 1))‖ ≤ ‖Ĥ‖) := by
  refine ⟨Lanczos.beta_nonneg _ _ _, Subproblem.beta_le_opNorm _, fun hkm => ?_⟩
  have hentry : lanczosGamma g H k = lanczosT g H (k + 1) ⟨k - 1, by omega⟩ ⟨k, by omega⟩ :=
    ((eq_3_9 (show k + 1 ≤ grade g H by omega)).2.1 ⟨k - 1, by omega⟩ ⟨k, by omega⟩
      (by simp; omega)).1.symm
  refine ⟨lanczosGamma_pos hk hkm, hentry, ?_, ?_⟩
  · exact (le_abs_self _).trans (abs_entry_le_opNorm _ _ _)
  · exact opNorm_lanczosT_le hH (show k + 1 ≤ grade g H by omega)

end Reduced

/-! ### The decay bound of Demko, Moss and Smith (Lemma 3.3, (3.17)) -/

section Decay

variable {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}

/-- **Lemma 3.3** of [gould2020error] (Theorem 2.4 of [demko1984decay]). Let
$M \in \mathbb{R}^{N \times N}$ be symmetric positive definite with bandwidth $\beta$, that is,
$M_{ij} = 0$ whenever $|i - j| > \beta$. Let $\lambda_{\min}(M) \le \lambda_{\max}(M)$ be its
extreme eigenvalues and $\kappa = \kappa(M) = \lambda_{\max}(M) / \lambda_{\min}(M)$. Then for all
$i, j$,
$$|(M^{-1})_{ij}| \le c \, t^{|i - j| / \beta}, \qquad
  c = \frac{1}{\lambda_{\min}(M)} \max\Bigl(1, \frac{(\sqrt\kappa + 1)^2}{2\kappa}\Bigr), \qquad
  t = \frac{\sqrt\kappa - 1}{\sqrt\kappa + 1}.$$

**Generalization.** The source assumes $\beta > 0$. For $\beta = 0$ the exponent is
$|i - j| / 0 = 0$ in Lean, and the bound still holds.

The bandwidth is `Matrix.HasUpperBandwidth M β`; by symmetry $M$ also has lower bandwidth
$\beta$. The extreme eigenvalues are the infimum and the supremum of
`Matrix.IsHermitian.eigenvalues`, and the power is `Real.rpow`. The proof specializes
`Matrix.abs_inv_apply_le_rpow_of_hasBandwidth`. -/
theorem lemma_3_3 (hM : M.PosDef) {β : ℕ} (hu : M.HasUpperBandwidth β) (i j : Fin N) :
    |M⁻¹ i j| ≤ 1 / (⨅ k, hM.1.eigenvalues k) *
      max 1 ((√((⨆ k, hM.1.eigenvalues k) / ⨅ k, hM.1.eigenvalues k) + 1) ^ 2 /
        (2 * ((⨆ k, hM.1.eigenvalues k) / ⨅ k, hM.1.eigenvalues k))) *
      ((√((⨆ k, hM.1.eigenvalues k) / ⨅ k, hM.1.eigenvalues k) - 1) /
        (√((⨆ k, hM.1.eigenvalues k) / ⨅ k, hM.1.eigenvalues k) + 1)) ^
      ((((i : ℤ) - j).natAbs : ℝ) / β) := by
  have hT : Mᵀ = M := by simpa using hM.1.eq
  have hl : M.HasLowerBandwidth β := by
    rw [← hT]
    exact Matrix.hasLowerBandwidth_transpose_iff.2 hu
  exact Matrix.abs_inv_apply_le_rpow_of_hasBandwidth hM hl hu i j

/-- A positive definite matrix of positive order has $\lambda_{\min}(M) > 0$ and
$\lambda_{\min}(M) \le \lambda_{\max}(M)$. -/
private theorem iInf_eigenvalues_pos [NeZero N] (hM : M.PosDef) :
    0 < ⨅ k, hM.1.eigenvalues k ∧ ⨅ k, hM.1.eigenvalues k ≤ ⨆ k, hM.1.eigenvalues k := by
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := hM.1.eigenvalues)
  refine ⟨hk₀ ▸ hM.eigenvalues_pos k₀, ?_⟩
  exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (le_ciSup (Set.finite_range _).bddAbove 0)

/-- **Equation (3.17)** of [gould2020error]. In Lemma 3.3 the constant satisfies
$$c \le \frac{2}{\lambda_{\min}(M)},$$
for every symmetric positive definite $M \in \mathbb{R}^{N \times N}$.

For $N = 0$ both sides are $0$. The proof uses $\kappa(M) \ge 1$ and
`Matrix.max_one_sqrt_add_one_sq_div_le_two`. -/
theorem eq_3_17 (hM : M.PosDef) :
    1 / (⨅ k, hM.1.eigenvalues k) *
        max 1 ((√((⨆ k, hM.1.eigenvalues k) / ⨅ k, hM.1.eigenvalues k) + 1) ^ 2 /
          (2 * ((⨆ k, hM.1.eigenvalues k) / ⨅ k, hM.1.eigenvalues k))) ≤
      2 / (⨅ k, hM.1.eigenvalues k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ha, hab⟩ := iInf_eigenvalues_pos hM
  have hκ : 1 ≤ (⨆ k, hM.1.eigenvalues k) / ⨅ k, hM.1.eigenvalues k := by
    rwa [one_le_div ha]
  calc 1 / (⨅ k, hM.1.eigenvalues k) * max 1 _
      ≤ 1 / (⨅ k, hM.1.eigenvalues k) * 2 :=
        mul_le_mul_of_nonneg_left (Matrix.max_one_sqrt_add_one_sq_div_le_two hκ) (by positivity)
    _ = 2 / (⨅ k, hM.1.eigenvalues k) := by ring

/-- **The remark after (3.17)** of [gould2020error]. For $\kappa > 0$,
$$\max\Bigl(1, \frac{(\sqrt\kappa + 1)^2}{2\kappa}\Bigr) = 1 \iff \kappa \ge (1 + \sqrt2)^2 =
  3 + 2\sqrt2.$$
Hence the constant of Lemma 3.3 is $c = 1/\lambda_{\min}(M)$ exactly when
$\kappa(M) \ge 3 + 2\sqrt2 \approx 5.83$.

**Typo.** The source states that $c = 1/\lambda_{\min}(M)$ as long as
$\kappa(M) \ge \sqrt{1 + \sqrt2} \approx 1.55$, with the square root on the wrong side. As
printed, this is literally false at $\kappa = 2$, where $(\sqrt2 + 1)^2/4 > 1$. The intended
threshold is
$\sqrt{\kappa(M)} \ge 1 + \sqrt2$, stated here. -/
theorem remark_3_17 : (1 + √2) ^ 2 = 3 + 2 * √2 ∧
    ∀ κ : ℝ, 0 < κ → (max 1 ((√κ + 1) ^ 2 / (2 * κ)) = 1 ↔ 3 + 2 * √2 ≤ κ) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : (1 + √2) ^ 2 = 3 + 2 * √2 := by nlinarith
  refine ⟨hsq, fun κ hκ => ?_⟩
  rw [max_eq_left_iff, div_le_one (by positivity), ← hsq, ← Real.le_sqrt (by positivity) hκ.le]
  have hs := Real.sq_sqrt hκ.le
  have hs0 := Real.sqrt_nonneg κ
  constructor
  · intro h
    by_contra hlt
    have hlt' := not_le.1 hlt
    nlinarith
  · intro h
    nlinarith

end Decay

/-! ### The condition numbers (3.18)–(3.19) -/

section Condition

variable (g H) in
/-- **Equation (3.19)** of [gould2020error]. The **condition number**
$$\kappa_k(\mu) = \frac{\theta_{k,k} + \mu}{\theta_{1,k} + \mu}$$
of $T_k + \mu I$, where $\theta_{1,k}$ and $\theta_{k,k}$ are the least and the greatest Ritz
values. At the multiplier $\mu = \mu_k$ it is the number $\kappa_k$ of (3.19).

The extreme Ritz values are the infimum and the supremum of `GouldSimoncini.ritz g H k`. If
$\theta_{1,k} + \mu = 0$, the value is $0$; for $k = 0$ it is $\mu / \mu$. For $1 \le k \le m$ it is
`Subproblem.krylovCond` (`GouldSimoncini.kappa_eq_krylovCond`). -/
def kappa (k : ℕ) (μ : ℝ) : ℝ := ((⨆ i, ritz g H k i) + μ) / ((⨅ i, ritz g H k i) + μ)

/-- The defining formula $\kappa_k(\mu) = (\theta_{k,k} + \mu) / (\theta_{1,k} + \mu)$. -/
theorem kappa_def (k : ℕ) (μ : ℝ) :
    kappa g H k μ = ((⨆ i, ritz g H k i) + μ) / ((⨅ i, ritz g H k i) + μ) := rfl

/-- For $k \le m$, $\kappa_k(\mu)$ is the condition number `Subproblem.krylovCond` of the shifted
compression of $H$ to $\mathcal{K}_k$. -/
theorem kappa_eq_krylovCond (hH : H.IsHermitian) {k : ℕ} (hkm : k ≤ grade g H) (μ : ℝ) :
    kappa g H k μ = Subproblem.krylovCond (isSymmetric_toEuclideanCLM hH) g k μ := by
  rw [kappa, Subproblem.krylovCond, leftmost_compressionL_eq_iInf_ritz hH hkm,
    rightmost_compressionL_eq_iSup_ritz hH hkm]

/-- The least Ritz value is at most the greatest: $\theta_{1,k} \le \theta_{k,k}$ for $k \ge 1$. -/
theorem iInf_ritz_le_iSup {k : ℕ} (hk : 1 ≤ k) : ⨅ i, ritz g H k i ≤ ⨆ i, ritz g H k i :=
  (iInf_ritz_le ⟨0, hk⟩).trans (ritz_le_iSup _)

/-- For $k \ge 1$ and $\mu > -\theta_{1,k}$, $\kappa_k(\mu) \ge 1$. -/
theorem one_le_kappa {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : -(⨅ i, ritz g H k i) < μ) :
    1 ≤ kappa g H k μ := by
  rw [kappa, one_le_div (by linarith)]
  linarith [iInf_ritz_le_iSup (g := g) (H := H) hk]

/-- Below the grade the extreme Ritz values differ: $\theta_{1,k} < \theta_{k,k}$ for
$2 \le k \le m$. -/
theorem iInf_ritz_lt_iSup {k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ grade g H) :
    ⨅ i, ritz g H k i < ⨆ i, ritz g H k i :=
  (iInf_ritz_le ⟨0, by omega⟩).trans_lt
    ((ritz_strictMono hkm (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ from
      Fin.mk_lt_mk.2 one_pos)).trans_le (ritz_le_iSup _))

/-- For $2 \le k \le m$ and $\mu > -\theta_{1,k}$, $\kappa_k(\mu) > 1$. -/
theorem one_lt_kappa {k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ grade g H) {μ : ℝ}
    (hμ : -(⨅ i, ritz g H k i) < μ) : 1 < kappa g H k μ := by
  rw [kappa, one_lt_div (by linarith)]
  linarith [iInf_ritz_lt_iSup (g := g) (H := H) hk hkm]

/-- At $k = 1$ the condition number is $1$: $\kappa_1(\mu) = 1$ whenever
$\theta_{1,1} + \mu \neq 0$. -/
theorem kappa_one {μ : ℝ} (hμ : ritz g H 1 0 + μ ≠ 0) : kappa g H 1 μ = 1 := by
  rw [kappa, iSup_ritz_one, iInf_ritz_one, div_self hμ]

/-- The range of the eigenvalues of a Hermitian matrix is the range of its sorted eigenvalues. -/
private theorem range_eigenvalues_eq_range_sortedEigenvalues {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    Set.range hA.eigenvalues = Set.range hA.sortedEigenvalues := by
  have h1 : Set.range hA.eigenvalues = Set.range hA.eigenvalues₀ :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.surjective.range_comp _
  have h2 : Set.range hA.sortedEigenvalues = Set.range hA.eigenvalues₀ :=
    (finCongr (Fintype.card_fin m).symm).surjective.range_comp _
  rw [h1, h2]

/-- The eigenvalues of $T_k + \mu I$ are the shifted Ritz values $\theta_{i,k} + \mu$, as sets. -/
theorem range_eigenvalues_lanczosT_add {k : ℕ} {μ : ℝ}
    (hP : (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian) :
    Set.range hP.eigenvalues = Set.range fun i => ritz g H k i + μ := by
  have hT := Matrix.isHermitian_iff_isSymm.mpr (Lanczos.tridiag_isSymm Ĥₗ g k)
  have hshift : lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ) =
      algebraMap ℝ (Matrix (Fin k) (Fin k) ℝ) μ + lanczosT g H k := by
    rw [Algebra.algebraMap_eq_smul_one, add_comm]
  have hritz : Set.range (ritz g H k) = Set.range hT.sortedEigenvalues :=
    Fin.revPerm.surjective.range_comp _
  rw [← hP.spectrum_real_eq_range_eigenvalues, hshift, ← spectrum.singleton_add_eq,
    hT.spectrum_real_eq_range_eigenvalues, range_eigenvalues_eq_range_sortedEigenvalues,
    ← hritz, Set.singleton_add, ← Set.range_comp]
  congr 1
  funext i
  simp [add_comm]

/-- The infimum of a shifted finite family: $\min_i (f_i + c) = \min_i f_i + c$. -/
private theorem iInf_add_const {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) (c : ℝ) :
    ⨅ i, (f i + c) = (⨅ i, f i) + c := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := f)
  refine le_antisymm ((ciInf_le (Set.finite_range _).bddBelow i₀).trans (by rw [hi₀]))
    (le_ciInf fun i => by linarith [ciInf_le (Set.finite_range f).bddBelow i])

/-- The supremum of a shifted finite family: $\max_i (f_i + c) = \max_i f_i + c$. -/
private theorem iSup_add_const {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) (c : ℝ) :
    ⨆ i, (f i + c) = (⨆ i, f i) + c := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (ciSup_le fun i => by linarith [le_ciSup (Set.finite_range f).bddAbove i])
    ((le_ciSup (Set.finite_range _).bddAbove i₀).trans' (by rw [hi₀]))

/-- **Equations (3.18)–(3.19)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric, $g \neq 0$ with grade $m$, $1 \le k \le m$, and $\mu > -\theta_{1,k}$ (for instance
the multiplier $\mu_k$ of a GLTR or GLRT iterate, by (3.13)). Then $T_k + \mu I$ is positive
definite, with extreme eigenvalues
$$\lambda_{\min}(T_k + \mu I) = \theta_{1,k} + \mu \le \lambda_{\max}(T_k + \mu I) =
  \theta_{k,k} + \mu, \tag{3.18}$$
which are distinct when $k \ge 2$, and with spectral condition number
$$\kappa(T_k + \mu I) = \frac{\theta_{k,k} + \mu}{\theta_{1,k} + \mu} = \kappa_k(\mu) \ge 1.
  \tag{3.19}$$
Moreover $\kappa_k(\mu)$ is the condition number `Subproblem.krylovCond` of the backbone.

The extreme eigenvalues of $T_k + \mu I$ are the infimum and the supremum of
`Matrix.IsHermitian.eigenvalues`, for the Hermitian property that comes with positive
definiteness. -/
theorem eq_3_18 (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H)
    {μ : ℝ} (hμ : -(⨅ i, ritz g H k i) < μ) :
    ∃ hP : (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef,
      ⨅ i, hP.1.eigenvalues i = (⨅ i, ritz g H k i) + μ ∧
      ⨆ i, hP.1.eigenvalues i = (⨆ i, ritz g H k i) + μ ∧
      (2 ≤ k → ⨅ i, hP.1.eigenvalues i < ⨆ i, hP.1.eigenvalues i) ∧
      (⨆ i, hP.1.eigenvalues i) / (⨅ i, hP.1.eigenvalues i) = kappa g H k μ ∧
      1 ≤ kappa g H k μ ∧
      kappa g H k μ = Subproblem.krylovCond (isSymmetric_toEuclideanCLM hH) g k μ := by
  have hP := posDef_lanczosT_add hH hg hk hkm hμ
  have hrange := range_eigenvalues_lanczosT_add (g := g) (H := H) hP.1
  have hmin : ⨅ i, hP.1.eigenvalues i = (⨅ i, ritz g H k i) + μ := by
    rw [← iInf_add_const (by omega)]
    change sInf (Set.range _) = sInf (Set.range _)
    rw [hrange]
  have hmax : ⨆ i, hP.1.eigenvalues i = (⨆ i, ritz g H k i) + μ := by
    rw [← iSup_add_const (by omega)]
    change sSup (Set.range _) = sSup (Set.range _)
    rw [hrange]
  refine ⟨hP, hmin, hmax, fun hk2 => ?_, by rw [hmin, hmax, kappa], one_le_kappa hk hμ,
    kappa_eq_krylovCond hH hkm μ⟩
  rw [hmin, hmax]
  linarith [iInf_ritz_lt_iSup (g := g) (H := H) hk2 hkm]

end Condition

/-! ### Theorem 3.4 and Corollaries 3.5–3.8 -/

section Bounds

/-- The residual bound behind Theorem 3.4: let $H$ be symmetric, $g \ne 0$, $1 \le k \le m$, and
let $x \in \mathcal{K}_k$ with $g + H x + \mu x \perp \mathcal{K}_k$ and $\mu > -\theta_{1,k}$.
Then, with $\kappa = \kappa_k(\mu)$,
$$\|g + H x + \mu x\| \le \|g\| \frac{2 \gamma_k \kappa}{\theta_{k,k} + \mu}
  \Bigl(\frac{\sqrt\kappa - 1}{\sqrt\kappa + 1}\Bigr)^{k-1}.$$
This specializes `Subproblem.krylov_residual_le_beta`. -/
theorem norm_lagrangianGradient_le (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ grade g H) {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ krylovSpace g H k)
    (hgal : ∀ v ∈ krylovSpace g H k, ⟪lagrangianGradient g H μ x, v⟫ = 0)
    (hμ : -(⨅ i, ritz g H k i) < μ) :
    ‖lagrangianGradient g H μ x‖ ≤
      ‖g‖ * (2 * lanczosGamma g H k * kappa g H k μ / ((⨆ i, ritz g H k i) + μ)) *
        ((√(kappa g H k μ) - 1) / (√(kappa g H k μ) + 1)) ^ (k - 1) := by
  have hμ' := hμ
  rw [← leftmost_compressionL_eq_iInf_ritz hH hkm] at hμ'
  have h := Subproblem.krylov_residual_le_beta (isSymmetric_toEuclideanCLM hH) hg hk hx hgal hμ'
  rwa [← kappa_eq_krylovCond hH hkm, rightmost_compressionL_eq_iSup_ritz hH hkm] at h

/-- **Theorem 3.4** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric,
$g \neq 0$ with grade $m$, and $1 \le k \le m$. Let $x_k$ be

* (i) a GLTR iterate (1.4) with Krylov multiplier $\mu_k$, or
* (ii) a GLRT iterate (1.5) with $\sigma > 0$, $p > 2$, and $\mu_k = \sigma \|x_k\|^{p-2}$.

Let $r_k = g + H x_k + \mu_k x_k$ be the residual (3.14), $\kappa_k = \kappa_k(\mu_k)$ the
condition number (3.19), and $\gamma_k$ the entry $(k, k + 1)$ of $T_{k+1}$. Then
$$\|r_k\| \le \|g\| \Bigl(\frac{2 \gamma_k \kappa_k}{\theta_{k,k} + \mu_k}\Bigr)
  \Bigl(\frac{\sqrt{\kappa_k} - 1}{\sqrt{\kappa_k} + 1}\Bigr)^{k-1}. \tag{3.20}$$

**Typo.** The source writes the iterate as $x_k^*$; it is the iterate $x_k$ of (1.4) or (1.5).

**Reading.** The source leaves the range of $k$ and the condition $g \neq 0$ implicit; they are
$1 \le k \le m$ and $g \ne 0$, where $T_k$, $\theta_{i,k}$ and $\kappa_k$ are defined.

The two cases are the two conjuncts. The GLTR iterate is described by its Krylov multiplier
(`GouldSimoncini.IsKrylovTrustRegionMultiplier`); every GLTR iterate has one
(`GouldSimoncini.isKrylovTrustRegionIterate_iff`). The proof combines (3.13), Lemma 3.3 with
$\beta = 1$ and (3.17) applied to $T_k + \mu_k I$, and (3.15); it specializes
`Subproblem.krylov_residual_le_beta`. -/
theorem theorem_3_4 (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ grade g H) :
    (∀ (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      IsKrylovTrustRegionMultiplier g H δ k x μ →
      ‖lagrangianGradient g H μ x‖ ≤
        ‖g‖ * (2 * lanczosGamma g H k * kappa g H k μ / ((⨆ i, ritz g H k i) + μ)) *
          ((√(kappa g H k μ) - 1) / (√(kappa g H k μ) + 1)) ^ (k - 1)) ∧
    (∀ (σ p : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 < σ → 2 < p →
      IsKrylovRegularizationIterate g H σ p k x →
      ‖lagrangianGradient g H (σ * ‖x‖ ^ (p - 2)) x‖ ≤
        ‖g‖ * (2 * lanczosGamma g H k * kappa g H k (σ * ‖x‖ ^ (p - 2)) /
            ((⨆ i, ritz g H k i) + σ * ‖x‖ ^ (p - 2))) *
          ((√(kappa g H k (σ * ‖x‖ ^ (p - 2))) - 1) /
            (√(kappa g H k (σ * ‖x‖ ^ (p - 2))) + 1)) ^ (k - 1)) :=
  ⟨fun _ _ _ h => norm_lagrangianGradient_le hH hg hk hkm h.mem h.galerkin
      (h.neg_iInf_ritz_lt hH hg hk hkm),
    fun _ _ _ hσ hp h => norm_lagrangianGradient_le hH hg hk hkm h.mem
      (h.galerkin_and_nonneg hH hσ hp).1 (h.neg_iInf_ritz_lt hH hg hσ hp hk hkm)⟩

/-- **Corollary 3.5** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric with
spectral norm $\|H\|$, $g \neq 0$ with grade $m$, $\delta \in \mathbb{R}$, $1 \le k \le m$, and let
$x_k$ be a GLTR iterate (1.4) with Krylov multiplier $\mu_k$. Then the residual (3.14) satisfies
$$\|r_k\| \le \|g\| \Bigl(\frac{2 \delta \|H\| \kappa_k}{\|g\|}\Bigr)
  \Bigl(\frac{\sqrt{\kappa_k} - 1}{\sqrt{\kappa_k} + 1}\Bigr)^{k-1}. \tag{3.23}$$

**Reading.** As in Theorem 3.4, $g \neq 0$ and $1 \le k \le m$.

$\|H\|$ is the operator norm of `Matrix.toEuclideanCLM H`. The proof combines (3.16), (3.20) and
$1/(\theta_{k,k} + \mu_k) \le \delta/\|g\|$ (3.24); it specializes
`Subproblem.krylov_residual_bound_trustRegion`. -/
theorem corollary_3_5 (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ grade g H) {δ μ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : IsKrylovTrustRegionMultiplier g H δ k x μ) :
    ‖lagrangianGradient g H μ x‖ ≤
      ‖g‖ * (2 * δ * ‖Ĥ‖ * kappa g H k μ / ‖g‖) *
        ((√(kappa g H k μ) - 1) / (√(kappa g H k μ) + 1)) ^ (k - 1) := by
  obtain ⟨hx, hxδ, hm⟩ := (isKrylovTrustRegionMultiplier_iff_compression hH).1 h
  have hb := Subproblem.krylov_residual_bound_trustRegion (isSymmetric_toEuclideanCLM hH) hg hk
    hx hxδ hm
  rw [← kappa_eq_krylovCond hH hkm] at hb
  have hg0 : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  calc ‖lagrangianGradient g H μ x‖ ≤ _ := hb
    _ = _ := by rw [Subproblem.convFactor_def]; field_simp

/-- **Corollary 3.7** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric with
spectral norm $\|H\|$, $g \neq 0$ with grade $m$, $\sigma > 0$, $p > 2$, $1 \le k \le m$, and let
$x_k$ be a GLRT iterate (1.5), with $\mu_k = \sigma \|x_k\|^{p-2}$. Then the residual (3.14)
satisfies
$$\|r_k\| \le \|g\| \Bigl(\frac{2 \|H\| \kappa_k}{\|g\|}\Bigr)
  \Bigl(\frac{\mu_k}{\sigma}\Bigr)^{\frac{1}{p-2}}
  \Bigl(\frac{\sqrt{\kappa_k} - 1}{\sqrt{\kappa_k} + 1}\Bigr)^{k-1}. \tag{3.28}$$

**Reading.** As in Theorem 3.4, $g \neq 0$ and $1 \le k \le m$.

The proof combines (3.16), (3.20) and (3.29); it specializes
`Subproblem.krylov_gradient_bound_regularization`. -/
theorem corollary_3_7 (hH : H.IsHermitian) (hg : g ≠ 0) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p)
    {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H) {x : EuclideanSpace ℝ (Fin n)}
    (h : IsKrylovRegularizationIterate g H σ p k x) :
    ‖lagrangianGradient g H (σ * ‖x‖ ^ (p - 2)) x‖ ≤
      ‖g‖ * (2 * ‖Ĥ‖ * kappa g H k (σ * ‖x‖ ^ (p - 2)) / ‖g‖) *
        (σ * ‖x‖ ^ (p - 2) / σ) ^ (1 / (p - 2)) *
        ((√(kappa g H k (σ * ‖x‖ ^ (p - 2))) - 1) /
          (√(kappa g H k (σ * ‖x‖ ^ (p - 2))) + 1)) ^ (k - 1) := by
  have hb := Subproblem.krylov_gradient_bound_regularization (isSymmetric_toEuclideanCLM hH) hg hσ
    hp hk h.mem (isKrylovRegularizationIterate_iff_isMinOn.1 h).2
  rw [← kappa_eq_krylovCond hH hkm] at hb
  have hg0 : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  calc ‖lagrangianGradient g H (σ * ‖x‖ ^ (p - 2)) x‖ ≤ _ := hb
    _ = _ := by rw [Subproblem.convFactor_def]; field_simp

/-- Nested GLTR iterates increase: let $H$ be symmetric, $\delta > 0$ and $1 \le k \le l$, and let
$\mu_k$, $\mu_l$ be Krylov multipliers of $x_k$, $x_l$ (for $\mathcal{K}_k$ and $\mathcal{K}_l$).
Then $\mu_k \le \mu_l$ and $\|x_k\| \le \|x_l\|$. This specializes
`Subproblem.krylov_multiplier_mono_trustRegion`. -/
theorem IsKrylovTrustRegionMultiplier.mono (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 < δ) {k l : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) {xk xl : EuclideanSpace ℝ (Fin n)} {μk μl : ℝ}
    (hxk : IsKrylovTrustRegionMultiplier g H δ k xk μk)
    (hxl : IsKrylovTrustRegionMultiplier g H δ l xl μl) : μk ≤ μl ∧ ‖xk‖ ≤ ‖xl‖ := by
  have hsym := isSymmetric_toEuclideanCLM hH
  obtain ⟨s, hsδ, hmin⟩ := Subproblem.exists_isMinOn_closedBall g Ĥ hδ.le
  obtain ⟨μs, hμs⟩ := (Subproblem.isMinOn_closedBall_iff hsym hδ hsδ).1 hmin
  obtain ⟨hk', hkδ, hmk⟩ := (isKrylovTrustRegionMultiplier_iff_compression hH).1 hxk
  obtain ⟨hl', hlδ, hml⟩ := (isKrylovTrustRegionMultiplier_iff_compression hH).1 hxl
  obtain ⟨⟨h1, -⟩, h2, -⟩ := Subproblem.krylov_multiplier_mono_trustRegion hsym hδ hk hkl hk' hkδ
    hmk hl' hlδ hml hμs hsδ
  exact ⟨h1, h2⟩

/-- **Footnote 4** of [gould2020error] (a result of Lukšan, Matonoha and Vlček). Let $H$ be
symmetric, $\delta > 0$, $g$ with grade $m$, $1 \le k \le m$, and let $\mu_1$, $\mu_k$, $\mu_m$
be the Krylov multipliers of GLTR iterates (1.4) $x_1$, $x_k$, $x_m$. Then
$$0 \le \mu_1 \le \mu_k \le \mu_m \quad \text{and} \quad \|x_1\| \le \|x_k\| \le \|x_m\|.$$

The footnote states the inequalities for the multipliers; those for the norms are (A.3) of the
source. The proof specializes `Subproblem.krylov_multiplier_mono_trustRegion`, through
`GouldSimoncini.IsKrylovTrustRegionMultiplier.mono`. -/
theorem footnote_4 (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ grade g H) {x₁ xk xm : EuclideanSpace ℝ (Fin n)} {μ₁ μk μm : ℝ}
    (h₁ : IsKrylovTrustRegionMultiplier g H δ 1 x₁ μ₁)
    (hxk : IsKrylovTrustRegionMultiplier g H δ k xk μk)
    (hxm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) :
    0 ≤ μ₁ ∧ μ₁ ≤ μk ∧ μk ≤ μm ∧ ‖x₁‖ ≤ ‖xk‖ ∧ ‖xk‖ ≤ ‖xm‖ := by
  obtain ⟨h1, h2⟩ := h₁.mono hH hδ le_rfl hk hxk
  obtain ⟨h3, h4⟩ := hxk.mono hH hδ hk hkm hxm
  exact ⟨h₁.nonneg, h1, h3, h2, h4⟩

/-- Beyond the grade the Krylov multiplier conditions are those at the grade: if $k \ge m$ and
$\mu$ is a Krylov multiplier of $x$ for $\mathcal{K}_k$, then it is one for $\mathcal{K}_m$. -/
theorem IsKrylovTrustRegionMultiplier.of_grade_le {δ : ℝ} {k : ℕ} (hk : grade g H ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (h : IsKrylovTrustRegionMultiplier g H δ k x μ) :
    IsKrylovTrustRegionMultiplier g H δ (grade g H) x μ := by
  have hK := (krylovSpace_eq_of_grade_le (g := g) (H := H) hk).1
  exact ⟨hK ▸ h.mem, h.norm_le, h.nonneg, h.complementarity,
    fun v hv => h.galerkin v (hK ▸ hv), fun v hv => h.inner_nonneg v (hK ▸ hv)⟩

variable (g H) in
/-- **Corollaries 3.6 and 3.8** of [gould2020error], the constant $\kappa_*$. For a sequence of
multipliers $(\mu_k)_{k \ge 1}$, the **largest condition number**
$$\kappa_* = \max_{1 \le k \le m} \kappa_k(\mu_k),$$
where $m$ is the grade of $g$ and $\kappa_k(\mu)$ is (3.19).

The maximum is a supremum over the finite set $\{1, \dots, m\}$; it is $0$ when $m = 0$. -/
def kappaStar (μ : ℕ → ℝ) : ℝ := ⨆ k : Finset.Icc 1 (grade g H), kappa g H k (μ k)

/-- Each $\kappa_k(\mu_k)$ with $1 \le k \le m$ is at most $\kappa_*$. -/
theorem kappa_le_kappaStar (μ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H) :
    kappa g H k (μ k) ≤ kappaStar g H μ :=
  le_ciSup (f := fun k : Finset.Icc 1 (grade g H) => kappa g H k (μ k))
    (Set.finite_range _).bddAbove ⟨k, Finset.mem_Icc.2 ⟨hk, hkm⟩⟩

/-- $\kappa_*$ is at most any common upper bound $c$ of the numbers $\kappa_k(\mu_k)$,
$1 \le k \le m$, when $m \ge 1$. -/
theorem kappaStar_le {μ : ℕ → ℝ} {c : ℝ} (hm : 1 ≤ grade g H)
    (h : ∀ k, 1 ≤ k → k ≤ grade g H → kappa g H k (μ k) ≤ c) : kappaStar g H μ ≤ c := by
  have : Nonempty (Finset.Icc 1 (grade g H)) := ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, hm⟩⟩⟩
  exact ciSup_le fun k => h k (Finset.mem_Icc.1 k.2).1 (Finset.mem_Icc.1 k.2).2

/-- The geometric tail of the iteration bounds: if $\epsilon > 0$, $1 \le \kappa \le \kappa_*$,
$\kappa_* > 1$, $0 \le B$ and
$$N = \Bigl\lceil \log\frac{B \kappa_*}{\epsilon} \Big/ \log\frac{1}{t_*} \Bigr\rceil + 1 \le k,
  \qquad t_* = \frac{\sqrt{\kappa_*} - 1}{\sqrt{\kappa_*} + 1},$$
then $B \kappa \, t^{k-1} \le \epsilon$ for $t = (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$. -/
private theorem mul_pow_le_of_ceil_le {ε B κ κs : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 1 ≤ κ)
    (hκs : κ ≤ κs) (hκs1 : 1 < κs) {k : ℕ}
    (hN : ⌈Real.log (B * κs / ε) / Real.log (1 / ((√κs - 1) / (√κs + 1)))⌉₊ + 1 ≤ k) :
    B * κ * ((√κ - 1) / (√κ + 1)) ^ (k - 1) ≤ ε := by
  have ht0 := Subproblem.convFactor_pos hκs1
  have ht1 := Subproblem.convFactor_lt_one κs
  have htk0 := Subproblem.convFactor_nonneg hκ
  have htk := Subproblem.convFactor_le_convFactor hκs
  simp only [Subproblem.convFactor_def] at ht0 ht1 htk0 htk
  set t := (√κs - 1) / (√κs + 1)
  have hceil := Subproblem.mul_pow_le_one_of_ceil (A := B * κs / ε) ht0 ht1
  have hpow : t ^ (k - 1) ≤ t ^ ⌈Real.log (B * κs / ε) / Real.log (1 / t)⌉₊ :=
    pow_le_pow_of_le_one ht0.le ht1.le (by omega)
  calc B * κ * ((√κ - 1) / (√κ + 1)) ^ (k - 1) ≤ B * κs * t ^ (k - 1) := by
        gcongr
    _ ≤ B * κs * t ^ ⌈Real.log (B * κs / ε) / Real.log (1 / t)⌉₊ := by
        gcongr
    _ = ε * (B * κs / ε * t ^ ⌈Real.log (B * κs / ε) / Real.log (1 / t)⌉₊) := by
        field_simp
    _ ≤ ε * 1 := by gcongr
    _ = ε := mul_one ε

/-- **Corollary 3.6** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric with spectral norm $\|H\|$, $g \neq 0$ with grade $m$, $\epsilon > 0$, and let $x_k$ be
GLTR iterates (1.4) with Krylov multipliers $\mu_k$ for all $k \ge 1$. Let
$\kappa_* = \max_{1 \le k \le m} \kappa_k$ and $t_* = (\sqrt{\kappa_*} - 1)/(\sqrt{\kappa_*} + 1)$.
Then the residual test $\|r_k\| \le \epsilon$ (3.25) holds as soon as
$$k \ge \min\Bigl[m, \Bigl\lceil \log\Bigl(\frac{2 \delta \|H\| \kappa_*}{\epsilon}\Bigr) \Big/
  \log\frac{1}{t_*} \Bigr\rceil + 1\Bigr] \quad \text{and} \quad k \ge 1. \tag{3.26}$$

**Typo.** The source prints (3.26) as an upper bound on $k$ ("$k \le$") and with $\log t_*$ in
the denominator, which is negative; as printed, it fails already for $k = 1$ in small examples.
The intended statement, a lower bound
with $\log(1/t_*)$, is what the proof of the source shows from (3.27) and $r_m = 0$.

The ceiling is `Nat.ceil`. If $\kappa_* = 1$, then $m \le 1$ and the test holds for every
$k \ge 1$. The proof uses `GouldSimoncini.corollary_3_5`, the monotonicity of
$\kappa \mapsto (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$ (`Subproblem.convFactor_le_convFactor`), and
$r_k = 0$ for $k \ge m$ (`GouldSimoncini.krylov_grade_isCritical`). -/
theorem corollary_3_6 (hH : H.IsHermitian) (hg : g ≠ 0) {δ ε : ℝ} (hε : 0 < ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ : ℕ → ℝ}
    (hx : ∀ k, 1 ≤ k → IsKrylovTrustRegionMultiplier g H δ k (x k) (μ k)) {k : ℕ}
    (hk : max 1 (min (grade g H)
      (⌈Real.log (2 * δ * ‖Ĥ‖ * kappaStar g H μ / ε) /
        Real.log (1 / ((√(kappaStar g H μ) - 1) / (√(kappaStar g H μ) + 1)))⌉₊ + 1)) ≤ k) :
    ‖lagrangianGradient g H (μ k) (x k)‖ ≤ ε := by
  have hk1 : 1 ≤ k := le_of_max_le_left hk
  rcases le_or_gt (grade g H) k with hmk | hkm
  · rw [krylov_grade_isCritical ((hx k hk1).of_grade_le hmk), norm_zero]
    exact hε.le
  have hN := le_of_max_le_right hk
  rw [min_le_iff] at hN
  have hN : _ ≤ k := hN.resolve_left (by omega)
  have hxk := hx k hk1
  have hμk := hxk.neg_iInf_ritz_lt hH hg hk1 hkm.le
  have hκs1 : 1 < kappaStar g H μ :=
    (one_lt_kappa (by omega) le_rfl ((hx _ (by omega)).neg_iInf_ritz_lt hH hg (by omega)
      le_rfl)).trans_le (kappa_le_kappaStar μ (by omega) le_rfl)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hxk.norm_le
  have hb := corollary_3_5 hH hg hk1 hkm.le hxk
  have hg0 : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  rw [show ‖g‖ * (2 * δ * ‖Ĥ‖ * kappa g H k (μ k) / ‖g‖) = 2 * δ * ‖Ĥ‖ * kappa g H k (μ k) by
    field_simp] at hb
  refine hb.trans (mul_pow_le_of_ceil_le hε (by positivity) (one_le_kappa hk1 hμk)
    (kappa_le_kappaStar μ hk1 hkm.le) hκs1 ?_)
  simpa only [mul_assoc] using hN

/-- **Corollary 3.8** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric with spectral norm $\|H\|$, $g \neq 0$ with grade $m$, $\sigma > 0$, $p > 2$,
$\epsilon > 0$, and let $x_k$ be GLRT iterates (1.5) for all $k \ge 1$, with
$\mu_k = \sigma \|x_k\|^{p-2}$. Let $\kappa_* = \max_{1 \le k \le m} \kappa_k$ and
$t_* = (\sqrt{\kappa_*} - 1)/(\sqrt{\kappa_*} + 1)$. Then the residual test
$\|r_k\| \le \epsilon$ (3.25) holds as soon as
$$k \ge \min\Bigl[m, \Bigl\lceil \log\Bigl(\frac{2 \|H\| \kappa_*}{\epsilon}
  \Bigl(\frac{\mu_m}{\sigma}\Bigr)^{\frac{1}{p-2}}\Bigr) \Big/ \log\frac{1}{t_*}
  \Bigr\rceil + 1\Bigr] \quad \text{and} \quad k \ge 1. \tag{3.30}$$

**Typo.** The source prints (3.30) as an upper bound on $k$, with $\log t_*$ in the
denominator, and for the iteration (1.4), as in Corollary 3.6. The intended statement is about the
GLRT iterates (1.5), as the proof via Corollary 3.7 shows, and gives a lower bound on $k$ with
$\log(1/t_*)$.

The ceiling is `Nat.ceil`. The proof uses `GouldSimoncini.corollary_3_7`, the bound
$0 \le \mu_k \le \mu_m$ (`Subproblem.krylov_multiplier_mono_regularization`), and $r_k = 0$ for
$k \ge m$ (`GouldSimoncini.krylov_grade_isCritical_regularization`). -/
theorem corollary_3_8 (hH : H.IsHermitian) (hg : g ≠ 0) {σ p ε : ℝ} (hσ : 0 < σ) (hp : 2 < p)
    (hε : 0 < ε) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, 1 ≤ k → IsKrylovRegularizationIterate g H σ p k (x k)) {k : ℕ}
    (hk : max 1 (min (grade g H)
      (⌈Real.log (2 * ‖Ĥ‖ * kappaStar g H (fun k => σ * ‖x k‖ ^ (p - 2)) / ε *
          (σ * ‖x (grade g H)‖ ^ (p - 2) / σ) ^ (1 / (p - 2))) /
        Real.log (1 / ((√(kappaStar g H (fun k => σ * ‖x k‖ ^ (p - 2))) - 1) /
          (√(kappaStar g H (fun k => σ * ‖x k‖ ^ (p - 2))) + 1)))⌉₊ + 1)) ≤ k) :
    ‖lagrangianGradient g H (σ * ‖x k‖ ^ (p - 2)) (x k)‖ ≤ ε := by
  set μ : ℕ → ℝ := fun k => σ * ‖x k‖ ^ (p - 2) with hμdef
  have hk1 : 1 ≤ k := le_of_max_le_left hk
  rcases le_or_gt (grade g H) k with hmk | hkm
  · have hxm := ((krylovSpace_eq_of_grade_le (g := g) (H := H) hmk).2.2 σ p (x k)).1 (hx k hk1)
    rw [krylov_grade_isCritical_regularization hH hσ hp hxm, norm_zero]
    exact hε.le
  have hN := le_of_max_le_right hk
  rw [min_le_iff] at hN
  have hN : _ ≤ k := hN.resolve_left (by omega)
  have hxk := hx k hk1
  have hμk := hxk.neg_iInf_ritz_lt hH hg hσ hp hk1 hkm.le
  have hκs1 : 1 < kappaStar g H μ :=
    (one_lt_kappa (by omega) le_rfl ((hx _ (by omega)).neg_iInf_ritz_lt hH hg hσ hp (by omega)
      le_rfl)).trans_le (kappa_le_kappaStar μ (by omega) le_rfl)
  -- `μ_k ≤ μ_m`
  obtain ⟨s, hs⟩ := Subproblem.exists_isMinOn_regModel g Ĥ hσ hp
  have hmono := (Subproblem.krylov_multiplier_mono_regularization (isSymmetric_toEuclideanCLM hH)
    hσ hp hk1 hkm.le (hx k hk1).mem (isKrylovRegularizationIterate_iff_isMinOn.1 (hx k hk1)).2
    (hx _ (by omega)).mem (isKrylovRegularizationIterate_iff_isMinOn.1 (hx _ (by omega))).2
    hs).1.1
  have hμ0 : 0 ≤ μ k := by positivity
  have hpow : (μ k / σ) ^ (1 / (p - 2)) ≤ (μ (grade g H) / σ) ^ (1 / (p - 2)) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hmono hσ.le)
      (by have : 0 < p - 2 := by linarith
          positivity)
  have hb := corollary_3_7 hH hg hσ hp hk1 hkm.le hxk
  have hg0 : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  rw [show ‖g‖ * (2 * ‖Ĥ‖ * kappa g H k (σ * ‖x k‖ ^ (p - 2)) / ‖g‖) =
    2 * ‖Ĥ‖ * kappa g H k (σ * ‖x k‖ ^ (p - 2)) by field_simp] at hb
  have hκk := one_le_kappa hk1 hμk
  refine hb.trans ?_
  have h2 := mul_pow_le_of_ceil_le hε
    (B := 2 * ‖Ĥ‖ * (μ (grade g H) / σ) ^ (1 / (p - 2))) (by positivity) hκk
    (kappa_le_kappaStar μ hk1 hkm.le) hκs1 (k := k) (by
      convert hN using 4
      simp only [hμdef]
      ring_nf)
  calc 2 * ‖Ĥ‖ * kappa g H k (σ * ‖x k‖ ^ (p - 2)) * (σ * ‖x k‖ ^ (p - 2) / σ) ^ (1 / (p - 2)) *
        ((√(kappa g H k (σ * ‖x k‖ ^ (p - 2))) - 1) /
          (√(kappa g H k (σ * ‖x k‖ ^ (p - 2))) + 1)) ^ (k - 1)
      ≤ 2 * ‖Ĥ‖ * kappa g H k (μ k) * (μ (grade g H) / σ) ^ (1 / (p - 2)) *
        ((√(kappa g H k (μ k)) - 1) / (√(kappa g H k (μ k)) + 1)) ^ (k - 1) := by
        have := Subproblem.convFactor_nonneg hκk
        rw [Subproblem.convFactor_def] at this
        gcongr
    _ = 2 * ‖Ĥ‖ * (μ (grade g H) / σ) ^ (1 / (p - 2)) * kappa g H k (μ k) *
        ((√(kappa g H k (μ k)) - 1) / (√(kappa g H k (μ k)) + 1)) ^ (k - 1) := by ring
    _ ≤ ε := h2

end Bounds

end GouldSimoncini
