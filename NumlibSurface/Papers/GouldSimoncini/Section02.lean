/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Numlib.Optimization.Subproblem.KrylovConvergence
import NumlibSurface.Papers.GouldSimoncini.Section01

/-!
# Gould and Simoncini, Section 2: Solutions from the Krylov space and beyond

This module formalizes Section 2 of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric with eigenvalues $\lambda_i$ and orthonormal eigenvectors $u_i$, and let
$\lambda_1 = \min_i \lambda_i$. Theorems 2.1 and 2.2 characterize the global solutions of the
trust-region subproblem (1.1) and of the regularization subproblem (1.2): a solution $x_*$ solves
$(H + \mu_* I) x_* = -g$ with $H + \mu_* I$ positive semidefinite, and it is unique when $g$ is not
orthogonal to the $\lambda_1$-eigenspace. The section then compares the solution $x_m$ from the
Krylov space $\mathcal{K}_m$, where the Krylov spaces stop growing, with $x_*$: the decomposition
(2.2)–(2.3) of $g$ over the eigenvectors met by $g$, the bound (2.10) on the multiplier of $x_m$,
the fact that $x_m$ is a critical point of the full problem, the criterion for $x_m$ to solve the
full problem, and the local-minimizer criterion of footnote 2.

The proofs specialize `Numlib.Optimization.Subproblem.TrustRegion`,
`Numlib.Optimization.Subproblem.Regularization`, `Numlib.Optimization.Subproblem.Multiplier`,
`Numlib.Optimization.Subproblem.Krylov` and `Numlib.Optimization.Subproblem.KrylovConvergence` to
the operator $x \mapsto H x$ on `EuclideanSpace ℝ (Fin n)`, and use `Krylov.grade` for the index
$m$.

## Main definitions

* Section 2, `GouldSimoncini.lambdaMin` and `GouldSimoncini.lambdaMax`: the extreme eigenvalues
  $\lambda_1$ and $\lambda_n$.
* Section 2, `GouldSimoncini.grade`: the grade $m$ of $g$ with respect to $H$.
* Section 2, `GouldSimoncini.IPlus`: the index set $\mathcal{I}_+ = \{j \mid g^T u_j \neq 0\}$.
* Equations (2.10) and (3.3), `GouldSimoncini.lambdaPlusMin` and `GouldSimoncini.lambdaPlusMax`:
  $\lambda_+^{\min} = \min_{j \in \mathcal{I}_+} \lambda_j$ and
  $\lambda_+^{\max} = \max_{j \in \mathcal{I}_+} \lambda_j$.
* Equations (2.9)–(2.11), `GouldSimoncini.IsKrylovTrustRegionMultiplier`: $\mu$ is the Lagrange
  multiplier of the Krylov trust-region problem (1.4) at $x$.
* Theorem 2.1 as printed, `GouldSimoncini.theorem_2_1_printed`; footnote 1 as printed,
  `GouldSimoncini.footnote_1_printed`; (2.10) as printed, `GouldSimoncini.eq_2_10_printed`: the
  printed statements, which are false.

## Main results

* Section 2, `GouldSimoncini.lambdaMin_eq_leftmost` and `GouldSimoncini.lambdaMax_eq_rightmost`:
  the extreme eigenvalues are those of the backbone.
* Theorem 2.1, `GouldSimoncini.theorem_2_1`: the characterization of the solutions of (1.1), with
  the corrected strict bound.
* Theorem 2.1, `GouldSimoncini.theorem_2_1_printed_counterexample`: the printed strict bound
  $\mu_* > \max(0, -\lambda_1)$ fails.
* Theorem 2.2, `GouldSimoncini.theorem_2_2`: the characterization of the solutions of (1.2).
* Section 2, decomposition of $g$ (cf. (2.3)), `GouldSimoncini.eq_2_3`: $g$ and $H^i g$ are
  combinations of the $u_j$, $j \in \mathcal{I}_+$, so
  $\mathcal{K}_k \subseteq \operatorname{span}\{u_j\}_{j \in \mathcal{I}_+}$.
* Section 2, `GouldSimoncini.krylovSpace_eq_of_grade_le`: $\mathcal{K}_k = \mathcal{K}_m$ for
  $k \ge m$, so the Krylov iterates stagnate after step $m$.
* Footnote 1, `GouldSimoncini.grade_eq_card_image_IPlus`: the grade is the number of distinct
  eigenvalues $\lambda_j$, $j \in \mathcal{I}_+$; `GouldSimoncini.grade_le_card_IPlus`: it is at
  most $|\mathcal{I}_+|$, with equality exactly for distinct eigenvalues;
  `GouldSimoncini.footnote_1_counterexample`: it need not be $|\mathcal{I}_+|$.
* Equations (2.9)–(2.11), `GouldSimoncini.isKrylovTrustRegionIterate_iff`: the GLTR iterates are
  the vectors with a Krylov multiplier; `GouldSimoncini.IsKrylovTrustRegionMultiplier.unique`: the
  multiplier is unique.
* Section 3.2, `GouldSimoncini.IsKrylovTrustRegionMultiplier.neg_leftmost_lt`: a Krylov multiplier
  satisfies $\mu > -\theta_{1,k}$, so $T_k + \mu I$ is positive definite.
* Equation (2.10), `GouldSimoncini.eq_2_10`: $\mu_m \ge 0$ and $\mu_m > -\lambda_+^{\min}$;
  `GouldSimoncini.eq_2_10_counterexample`: the printed bound fails.
* Section 2, `GouldSimoncini.krylov_grade_isCritical` and
  `GouldSimoncini.krylov_grade_isCritical_regularization`: $x_m$ is a critical point of the full
  problem.
* Section 2, `GouldSimoncini.krylov_grade_solves_iff`,
  `GouldSimoncini.krylov_grade_solves_iff_regularization` and
  `GouldSimoncini.neg_lambdaMin_lt_of_krylov_grade`: $x_m$ solves the full problem if and only if
  its multiplier is at least $-\lambda_1$, which holds when $\lambda_+^{\min} = \lambda_1$.
* Footnote 2, `GouldSimoncini.footnote_2`: a local minimizer $x_m$ with $\mu_m < -\lambda_1$ has
  $\mu_m > -\lambda_2$.

## Conventions

* The eigenvalues $\lambda_i$ are `hH.eigenvalues i` and the orthonormal eigenvectors $u_i$ are
  `hH.eigenvectorBasis i`, for `hH : H.IsHermitian`. They are not sorted. "$g^T u_i \neq 0$ for
  some $1 \le i \le n_1$" is read as: some $i$ with $\lambda_i = \lambda_1$ has
  $\langle u_i, g \rangle \neq 0$. This is equivalent to $g$ not being orthogonal to the
  $\lambda_1$-eigenspace, so it does not depend on the choice of the eigenbasis.
* The index $m$ of the paper is the grade `GouldSimoncini.grade g H`. With this reading all claims
  about $x_m$ hold, because $\mathcal{K}_k = \mathcal{K}_m$ for $k \ge m$.
* The multiplier of the Krylov problem (1.4) is described by `IsKrylovTrustRegionMultiplier`, the
  conditions (2.1) for the data compressed to $\mathcal{K}_k$.

## Deviations from the source

* **Theorem 2.1** (correction). The printed strict bound $\mu_* > \max(0, -\lambda_1)$ fails for
  interior solutions where the eigenvector hypothesis holds; the multiplier satisfies
  $\mu_* \ge 0$ and $\mu_* > -\lambda_1$. See `GouldSimoncini.theorem_2_1`.
* **Footnote 1** (correction). $|\mathcal{I}_+|$ need not be the grade: it differs when
  eigenvalues met by $g$ repeat, and then $\mathcal{K}_{|\mathcal{I}_+|} \ne
  \operatorname{span}\{u_j\}_{j \in \mathcal{I}_+}$; $m$ is read as the grade. See
  `GouldSimoncini.grade_eq_card_image_IPlus`.
* **Equation (2.10)** (correction). The printed bound $\mu_m > \max(0, -\lambda_+^{\min})$ fails for
  interior Krylov solutions; $\mu_m \ge 0$ and $\mu_m > -\lambda_+^{\min}$. See
  `GouldSimoncini.eq_2_10`.
* **Footnote 2** (typo). The printed "of" is read as "if". See `GouldSimoncini.footnote_2`.
* **Equation (3.3)** (typo). The printed $\lambda_i$ under $\min_{j \in \mathcal{I}_+}$ and
  $\max_{j \in \mathcal{I}_+}$ is $\lambda_j$. See `GouldSimoncini.lambdaPlusMin`.

## Not formalized

* The claim that $\mu_m < -\lambda_1$ forces the hard case with $\mu_* = -\lambda_1$. It is not
  used later in the paper; the comparison of $x_m$ with $x_*$ is
  `GouldSimoncini.krylov_grade_solves_iff`.
* The equality $\mathcal{K}_m = \operatorname{span}\{u_j\}_{j \in \mathcal{I}_+}$: with $m$ the
  grade only the inclusion $\subseteq$ holds (`GouldSimoncini.eq_2_3`), with equality exactly when
  the $\lambda_j$, $j \in \mathcal{I}_+$, are pairwise distinct.
* The restatements (2.4)–(2.8) and (2.12)–(2.13) of the problems in eigenvector coordinates. They
  are only intermediate steps of the source; the conclusions drawn from them are stated directly.
-/

open Metric Set
open scoped RealInnerProductSpace Krylov

noncomputable section

namespace GouldSimoncini

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}

/-- The operator $\hat H : x \mapsto H x$ of a matrix $H$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥ" => (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The shifted operator applied to $x$: $(\hat H + \mu I) x = H x + \mu x$. -/
theorem add_smul_one_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Ĥ + μ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) x = Ĥ x + μ • x := by
  rw [add_apply, smul_apply, one_apply_eq_self]

/-- The shifted system $(\hat H + \mu I) x = -g$ holds if and only if $H x + \mu x = -g$. -/
theorem shifted_iff {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    (Ĥ + μ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) x = -g ↔
      Ĥ x + μ • x = -g := by
  rw [add_smul_one_apply]

/-! ### Eigenvalues and eigenvectors -/

section Eigen

variable (hH : H.IsHermitian)

/-- **Section 2** of [gould2020error], the extreme eigenvalues. For a symmetric matrix $H$, the
**leftmost eigenvalue** is $\lambda_1 = \min_i \lambda_i$.

It is the infimum of `Matrix.IsHermitian.eigenvalues`; for $n = 0$ it is $0$, an empty
infimum. -/
def lambdaMin : ℝ := ⨅ i, hH.eigenvalues i

/-- **Section 2** of [gould2020error], the extreme eigenvalues. For a symmetric matrix $H$, the
**rightmost eigenvalue** is $\lambda_n = \max_i \lambda_i$, the supremum of
`Matrix.IsHermitian.eigenvalues` ($0$ for $n = 0$). -/
def lambdaMax : ℝ := ⨆ i, hH.eigenvalues i

/-- The eigenvectors of a symmetric matrix: $H u_i = \lambda_i u_i$ for the orthonormal
eigenvectors $u_i$ (`hH.eigenvectorBasis i`) and the eigenvalues $\lambda_i$
(`hH.eigenvalues i`). -/
theorem toEuclideanCLM_eigenvectorBasis (i : Fin n) :
    Ĥ (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
  exact hH.mulVec_eigenvectorBasis i

/-- The matrix eigenvalues $\lambda_i$ are the eigenvalues of the operator $\hat H$ of the
backbone, reindexed by a bijection of `Fin n` with `Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))`. -/
theorem exists_equiv_eigenvalues :
    ∃ σ : Fin n ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), ∀ i,
      hH.eigenvalues i = (isSymmetric_toEuclideanCLM hH).eigenvalues rfl (σ i) := by
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans
    (finCongr finrank_euclideanSpace.symm), fun i => ?_⟩
  exact LinearMap.IsSymmetric.eigenvalues_eq_cast (isSymmetric_toEuclideanCLM hH)
    finrank_euclideanSpace _

/-- **Section 2** of [gould2020error]. The leftmost eigenvalue $\lambda_1$ of $H$ is the leftmost
eigenvalue `Subproblem.leftmost` of the symmetric operator $\hat H$. -/
theorem lambdaMin_eq_leftmost :
    lambdaMin hH = Subproblem.leftmost (isSymmetric_toEuclideanCLM hH) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_eigenvalues hH
  simp only [lambdaMin, Subproblem.leftmost, hσ]
  exact σ.iInf_comp (g := fun j => (isSymmetric_toEuclideanCLM hH).eigenvalues rfl j)

/-- **Section 2** of [gould2020error]. The rightmost eigenvalue $\lambda_n$ of $H$ is the
rightmost eigenvalue `Subproblem.rightmost` of the symmetric operator $\hat H$. -/
theorem lambdaMax_eq_rightmost :
    lambdaMax hH = Subproblem.rightmost (isSymmetric_toEuclideanCLM hH) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_eigenvalues hH
  simp only [lambdaMax, Subproblem.rightmost, hσ]
  exact σ.iSup_comp (g := fun j => (isSymmetric_toEuclideanCLM hH).eigenvalues rfl j)

/-- Every eigenvalue satisfies $\lambda_1 \le \lambda_i$. -/
theorem lambdaMin_le (i : Fin n) : lambdaMin hH ≤ hH.eigenvalues i :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- An orthonormal eigenvector $u_i$ with $\lambda_i = \lambda_1$ is an eigenvector of $\hat H$ for
the backbone leftmost eigenvalue. -/
theorem toEuclideanCLM_eigenvectorBasis_of_eq_lambdaMin {i : Fin n}
    (hi : hH.eigenvalues i = lambdaMin hH) :
    Ĥ (hH.eigenvectorBasis i) =
      Subproblem.leftmost (isSymmetric_toEuclideanCLM hH) • hH.eigenvectorBasis i := by
  rw [toEuclideanCLM_eigenvectorBasis, hi, lambdaMin_eq_leftmost]

end Eigen

/-! ### Theorems 2.1 and 2.2 -/

section Global

variable (hH : H.IsHermitian)

/-- **Theorem 2.1** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric, $g \in \mathbb{R}^n$, $\delta > 0$, and let $x_*$ solve the trust-region subproblem
(1.1). Then there is a Lagrange multiplier $\mu_*$ with
$$(H + \mu_* I) x_* = -g, \qquad \mu_* \ge \max(0, -\lambda_1), \qquad
  \mu_* (\|x_*\|^2 - \delta^2) = 0. \tag{2.1}$$
Moreover, if $\langle u_i, g \rangle \neq 0$ for some $i$ with $\lambda_i = \lambda_1$, then
$\mu_* > -\lambda_1$ and $x_*$ is the unique solution of (1.1).

**Correction.** The source claims $\mu_* > \max(0, -\lambda_1)$ in the second part. This fails for
interior solutions where the eigenvector hypothesis holds, since they have $\mu_* = 0$; see
`GouldSimoncini.theorem_2_1_printed_counterexample`.

The proof specializes `Subproblem.isMinOn_closedBall_iff`,
`Subproblem.neg_leftmost_lt_of_shifted_of_inner_ne_zero` and
`Subproblem.eq_of_isMinOn_closedBall_of_posDef`. -/
theorem theorem_2_1 {δ : ℝ} (hδ : 0 < δ) {xs : EuclideanSpace ℝ (Fin n)}
    (hx : IsTrustRegionSolution g H δ xs) :
    ∃ μ, Ĥ xs + μ • xs = -g ∧ max 0 (-lambdaMin hH) ≤ μ ∧ μ * (‖xs‖ ^ 2 - δ ^ 2) = 0 ∧
      ((∃ i, hH.eigenvalues i = lambdaMin hH ∧ ⟪hH.eigenvectorBasis i, g⟫ ≠ 0) →
        -lambdaMin hH < μ ∧ ∀ y, IsTrustRegionSolution g H δ y → y = xs) := by
  have hsym := isSymmetric_toEuclideanCLM hH
  obtain ⟨hnorm, hmin⟩ := isTrustRegionSolution_iff.1 hx
  obtain ⟨μ, hμ⟩ := (Subproblem.isMinOn_closedBall_iff hsym hδ hnorm).1 hmin
  have hthr := Subproblem.shiftThreshold_le_of_isPositive (hH := hsym) hμ.nonneg hμ.isPositive
  rw [Subproblem.shiftThreshold, ← lambdaMin_eq_leftmost hH] at hthr
  refine ⟨μ, shifted_iff.1 hμ.shifted, hthr, ?_, fun ⟨i, hi, hig⟩ => ?_⟩
  · linear_combination (‖xs‖ + δ) * hμ.complementarity
  have hu := toEuclideanCLM_eigenvectorBasis_of_eq_lambdaMin hH hi
  have hlt := Subproblem.neg_leftmost_lt_of_shifted_of_inner_ne_zero hμ.isPositive hμ.shifted hu hig
  rw [← lambdaMin_eq_leftmost hH] at hlt
  refine ⟨hlt, fun y hy => ?_⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨_, 0, (hH.eigenvectorBasis).orthonormal.ne_zero i⟩⟩
  have hc := ((Subproblem.isSymmetricCoercive_add_smul_iff (hH := hsym) μ).2
    (by rwa [← lambdaMin_eq_leftmost hH])).isCoercive
  exact Subproblem.eq_of_isMinOn_closedBall_of_posDef hsym hμ hnorm hc hy.norm_le
    (isTrustRegionSolution_iff.1 hy).2

/-- **Theorem 2.2** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric,
$g \in \mathbb{R}^n$, $\sigma > 0$, $p > 2$, and let $x_*$ solve the regularization subproblem
(1.2). Then $(H + \mu_* I) x_* = -g$ for the multiplier
$$\mu_* = \sigma \|x_*\|^{p-2} \ge -\lambda_1.$$
Moreover, if $\langle u_i, g \rangle \neq 0$ for some $i$ with $\lambda_i = \lambda_1$, then
$\mu_* > -\lambda_1$ and $x_*$ is the unique solution of (1.2).

The proof specializes `Subproblem.isMinOn_regModel_iff`,
`Subproblem.neg_leftmost_lt_of_shifted_of_inner_ne_zero` and
`Subproblem.eq_of_isMinOn_regModel_of_posDef`. -/
theorem theorem_2_2 {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {xs : EuclideanSpace ℝ (Fin n)}
    (hx : IsRegularizationSolution g H σ p xs) :
    Ĥ xs + (σ * ‖xs‖ ^ (p - 2)) • xs = -g ∧ -lambdaMin hH ≤ σ * ‖xs‖ ^ (p - 2) ∧
      ((∃ i, hH.eigenvalues i = lambdaMin hH ∧ ⟪hH.eigenvectorBasis i, g⟫ ≠ 0) →
        -lambdaMin hH < σ * ‖xs‖ ^ (p - 2) ∧ ∀ y, IsRegularizationSolution g H σ p y → y = xs) := by
  have hsym := isSymmetric_toEuclideanCLM hH
  have hmin := isRegularizationSolution_iff.1 hx
  obtain ⟨hshift, hpos⟩ := (Subproblem.isMinOn_regModel_iff hsym hσ hp).1 hmin
  have hμ0 : 0 ≤ σ * ‖xs‖ ^ (p - 2) := by positivity
  have hle := (Subproblem.neg_leftmost_le_shiftThreshold (hH := hsym)).trans
    (Subproblem.shiftThreshold_le_of_isPositive hμ0 hpos)
  rw [← lambdaMin_eq_leftmost hH] at hle
  refine ⟨shifted_iff.1 hshift, hle, fun ⟨i, hi, hig⟩ => ?_⟩
  have hu := toEuclideanCLM_eigenvectorBasis_of_eq_lambdaMin hH hi
  have hlt := Subproblem.neg_leftmost_lt_of_shifted_of_inner_ne_zero hpos hshift hu hig
  rw [← lambdaMin_eq_leftmost hH] at hlt
  refine ⟨hlt, fun y hy => ?_⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨_, 0, (hH.eigenvectorBasis).orthonormal.ne_zero i⟩⟩
  have hc := ((Subproblem.isSymmetricCoercive_add_smul_iff (hH := hsym) _).2
    (by rwa [← lambdaMin_eq_leftmost hH])).isCoercive
  exact Subproblem.eq_of_isMinOn_regModel_of_posDef hsym hσ hp hmin hc
    (isRegularizationSolution_iff.1 hy)

end Global

/-! ### Theorem 2.1 as printed -/

/-- The operator of the $m \times m$ identity matrix is the identity. -/
theorem toEuclideanCLM_one_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) x = x := by
  rw [map_one, one_apply_eq_self]

/-- **Theorem 2.1** of [gould2020error], as printed. For every symmetric
$H \in \mathbb{R}^{n \times n}$, $g \in \mathbb{R}^n$, $\delta > 0$ and solution $x_*$ of (1.1):
if $\langle u_i, g \rangle \neq 0$ for some $i$ with $\lambda_i = \lambda_1$, then there is a
multiplier $\mu_*$ with $(H + \mu_* I) x_* = -g$, $\mu_* > \max(0, -\lambda_1)$ and
$\mu_* (\|x_*\|^2 - \delta^2) = 0$, and $x_*$ is the unique solution.

This proposition is false (`GouldSimoncini.theorem_2_1_printed_counterexample`); the corrected
statement is `GouldSimoncini.theorem_2_1`. -/
def theorem_2_1_printed : Prop :=
  ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (δ : ℝ) (xs : EuclideanSpace ℝ (Fin n)), 0 < δ → IsTrustRegionSolution g H δ xs →
    (∃ i, hH.eigenvalues i = lambdaMin hH ∧ ⟪hH.eigenvectorBasis i, g⟫ ≠ 0) →
    ∃ μ, Matrix.toEuclideanCLM (𝕜 := ℝ) H xs + μ • xs = -g ∧ max 0 (-lambdaMin hH) < μ ∧
      μ * (‖xs‖ ^ 2 - δ ^ 2) = 0 ∧ ∀ y, IsTrustRegionSolution g H δ y → y = xs

/-- The one-dimensional data of the counterexamples: $g = e_1 \in \mathbb{R}^1$ has norm $1$. -/
theorem norm_single_one : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
  simp

/-- For $H = (1)$ and $g = (1)$ in dimension $1$, the vector $x = -g$ solves (1.1) with
$\delta = 2$: $q(y) = \frac12 \|y + g\|^2 - \frac12 \ge q(-g)$. -/
theorem isTrustRegionSolution_one_neg :
    IsTrustRegionSolution (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1 2
      (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  set e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he : ‖e‖ = 1 := norm_single_one
  refine ⟨by rw [norm_neg, he]; norm_num, fun y _ => ?_⟩
  simp only [q, toEuclideanCLM_one_apply, inner_neg_right, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq, he]
  have := norm_add_sq_real y e
  rw [he, real_inner_comm] at this
  nlinarith [sq_nonneg ‖y + e‖]

/-- **Theorem 2.1** of [gould2020error], the printed strict bound fails. At $n = 1$, $H = (1)$,
$g = (1)$ and $\delta = 2$, the vector $x_* = (-1)$ solves (1.1) and $g^T u_1 \neq 0$, but the only
$\mu$ with $(H + \mu I) x_* = -g$ is $\mu = 0 = \max(0, -\lambda_1)$, an interior solution. So
`GouldSimoncini.theorem_2_1_printed` is false. -/
theorem theorem_2_1_printed_counterexample : ¬ theorem_2_1_printed := by
  intro h
  set e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he : e ≠ 0 := by rw [← norm_ne_zero_iff, norm_single_one]; norm_num
  have hH : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := Matrix.isHermitian_one
  have heasy : ∃ i, hH.eigenvalues i = lambdaMin hH ∧ ⟪hH.eigenvectorBasis i, e⟫ ≠ 0 := by
    refine ⟨0, by rw [lambdaMin, ciInf_unique]; rfl, fun h0 => he ?_⟩
    rw [← (hH.eigenvectorBasis).sum_repr' e, Fin.sum_univ_one, h0, zero_smul]
  obtain ⟨μ, hsh, hgt, -, -⟩ := h 1 e 1 hH 2 (-e) two_pos isTrustRegionSolution_one_neg heasy
  rw [toEuclideanCLM_one_apply, smul_neg, neg_add_eq_sub, sub_eq_neg_self, neg_eq_zero,
    smul_eq_zero] at hsh
  rcases hsh with rfl | h0
  · exact absurd hgt (not_lt.2 (le_max_left _ _))
  · exact he h0

/-! ### The Krylov spaces and the grade -/

section Grade

variable (g H)

/-- **Section 2** of [gould2020error], the index $m$. The **grade** of $g$ with respect to $H$ is
the dimension $m$ of the largest Krylov space,
$$m = \dim \operatorname{span}\{H^i g\}_{i \ge 0}, \qquad \mathcal{K}_k = \mathcal{K}_m
  \text{ for } k \ge m.$$

It is `Krylov.grade` of the operator $x \mapsto H x$. -/
abbrev grade : ℕ :=
  Krylov.grade (Ĥ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) g

variable {g H}

/-- For $g \neq 0$ the grade is positive. -/
theorem grade_pos (hg : g ≠ 0) : 0 < grade g H :=
  Krylov.grade_pos_of_ne_zero _ _ hg

/-- The vector $g$ lies in $\mathcal{K}_m$ for $g \ne 0$. -/
theorem mem_krylovSpace_grade (hg : g ≠ 0) : g ∈ krylovSpace g H (grade g H) :=
  Krylov.self_mem_subspace _ g (grade_pos hg)

/-- The Krylov space $\mathcal{K}_m$ at the grade is $H$-invariant. -/
theorem apply_mem_krylovSpace_grade {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ krylovSpace g H (grade g H)) : Ĥ x ∈ krylovSpace g H (grade g H) :=
  (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1
    (Krylov.subspace_grade_mem_invtSubmodule _ _) x hx

/-- **Section 2** of [gould2020error], stagnation of the Krylov spaces. Let $m$ be the grade of $g$
and $k \ge m$. Then $\mathcal{K}_k = \mathcal{K}_m$, so $\mathcal{K}_m = \dots = \mathcal{K}_n$.
Consequently the Krylov iterates make no progress after step $m$: for every $\delta$, a vector is a
GLTR iterate (1.4) for $k$ if and only if it is one for $m$, and for every $\sigma$, $p$ the same
holds for the GLRT iterates (1.5).

The proof specializes `Krylov.subspace_eq_of_grade_le`. -/
theorem krylovSpace_eq_of_grade_le {k : ℕ} (hk : grade g H ≤ k) :
    krylovSpace g H k = krylovSpace g H (grade g H) ∧
      (∀ (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        IsKrylovTrustRegionIterate g H δ k x ↔ IsKrylovTrustRegionIterate g H δ (grade g H) x) ∧
      ∀ (σ p : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        IsKrylovRegularizationIterate g H σ p k x ↔
          IsKrylovRegularizationIterate g H σ p (grade g H) x := by
  have hK : krylovSpace g H k = krylovSpace g H (grade g H) :=
    Krylov.subspace_eq_of_grade_le _ _ hk
  refine ⟨hK, fun δ x => ?_, fun σ p x => ?_⟩
  · rw [isKrylovTrustRegionIterate_iff_isMinOn, isKrylovTrustRegionIterate_iff_isMinOn, hK]
  · rw [isKrylovRegularizationIterate_iff_isMinOn, isKrylovRegularizationIterate_iff_isMinOn, hK]

end Grade

/-! ### The eigenvectors met by $g$ -/

section IPlus

/-- **Section 2** of [gould2020error], the index set
$$\mathcal{I}_+ = \{j \mid g^T u_j \neq 0\}$$
of the orthonormal eigenvectors $u_j$ = `hH.eigenvectorBasis j` that are not orthogonal to $g$. -/
def IPlus (hH : H.IsHermitian) (g : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j => ⟪hH.eigenvectorBasis j, g⟫ ≠ 0

/-- **Equation (2.10)** of [gould2020error] (used there, defined in (3.3)), the extreme eigenvalues
met by $g$:
$$\lambda_+^{\min} = \min_{j \in \mathcal{I}_+} \lambda_j.$$

**Typo.** (3.3) prints $\min_{j \in \mathcal{I}_+} \lambda_i$; the index is $j$.

The minimum is an infimum over the subtype of $\mathcal{I}_+$; it is $0$ if $g = 0$, when
$\mathcal{I}_+$ is empty. -/
def lambdaPlusMin (hH : H.IsHermitian) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ j : IPlus hH g, hH.eigenvalues j

/-- **Equation (3.3)** of [gould2020error] (defined there, first used in (2.10)), the extreme
eigenvalues met by $g$:
$$\lambda_+^{\max} = \max_{j \in \mathcal{I}_+} \lambda_j.$$

**Typo.** (3.3) prints $\max_{j \in \mathcal{I}_+} \lambda_i$; the index is $j$.

The maximum is a supremum over the subtype of $\mathcal{I}_+$; it is $0$ if $g = 0$, when
$\mathcal{I}_+$ is empty. -/
def lambdaPlusMax (hH : H.IsHermitian) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ j : IPlus hH g, hH.eigenvalues j

variable {hH : H.IsHermitian}

/-- Membership in $\mathcal{I}_+$: $j \in \mathcal{I}_+$ if and only if
$\langle u_j, g \rangle \neq 0$. -/
@[simp]
theorem mem_IPlus {j : Fin n} : j ∈ IPlus hH g ↔ ⟪hH.eigenvectorBasis j, g⟫ ≠ 0 := by
  simp [IPlus]

/-- For $j \notin \mathcal{I}_+$, $\langle u_j, g \rangle = 0$. -/
theorem inner_eq_zero_of_notMem_IPlus {j : Fin n} (hj : j ∉ IPlus hH g) :
    ⟪hH.eigenvectorBasis j, g⟫ = 0 := by
  simpa using hj

/-- For $g \neq 0$ the set $\mathcal{I}_+$ is nonempty. -/
theorem IPlus_nonempty (hg : g ≠ 0) : (IPlus hH g).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  refine hg ?_
  rw [← (hH.eigenvectorBasis).sum_repr' g]
  exact Finset.sum_eq_zero fun j _ => by
    rw [inner_eq_zero_of_notMem_IPlus (by simp [h]), zero_smul]

/-- $\lambda_+^{\min} \le \lambda_j$ for every $j \in \mathcal{I}_+$. -/
theorem lambdaPlusMin_le {j : Fin n} (hj : j ∈ IPlus hH g) :
    lambdaPlusMin hH g ≤ hH.eigenvalues j :=
  ciInf_le (f := fun j : IPlus hH g => hH.eigenvalues j) (Set.finite_range _).bddBelow ⟨j, hj⟩

/-- $\lambda_j \le \lambda_+^{\max}$ for every $j \in \mathcal{I}_+$. -/
theorem le_lambdaPlusMax {j : Fin n} (hj : j ∈ IPlus hH g) :
    hH.eigenvalues j ≤ lambdaPlusMax hH g :=
  le_ciSup (f := fun j : IPlus hH g => hH.eigenvalues j) (Set.finite_range _).bddAbove ⟨j, hj⟩

/-- For $g \neq 0$, the minimum $\lambda_+^{\min}$ is attained at some $j \in \mathcal{I}_+$. -/
theorem exists_eigenvalues_eq_lambdaPlusMin (hg : g ≠ 0) :
    ∃ j ∈ IPlus hH g, hH.eigenvalues j = lambdaPlusMin hH g := by
  have : Nonempty (IPlus hH g) := (IPlus_nonempty hg).to_subtype
  obtain ⟨⟨j, hj⟩, h⟩ := exists_eq_ciInf_of_finite (f := fun j : IPlus hH g => hH.eigenvalues j)
  exact ⟨j, hj, h⟩

/-- For $g \neq 0$, the maximum $\lambda_+^{\max}$ is attained at some $j \in \mathcal{I}_+$. -/
theorem exists_eigenvalues_eq_lambdaPlusMax (hg : g ≠ 0) :
    ∃ j ∈ IPlus hH g, hH.eigenvalues j = lambdaPlusMax hH g := by
  have : Nonempty (IPlus hH g) := (IPlus_nonempty hg).to_subtype
  obtain ⟨⟨j, hj⟩, h⟩ := exists_eq_ciSup_of_finite (f := fun j : IPlus hH g => hH.eigenvalues j)
  exact ⟨j, hj, h⟩

/-- For $g \neq 0$, $\lambda_+^{\min} = \lambda_1$ if and only if some $j \in \mathcal{I}_+$ has
$\lambda_j = \lambda_1$, that is, $\mathcal{I}_+ \cap \{1, \dots, n_1\} \neq \emptyset$ in the
sorted numbering of the paper. -/
theorem lambdaPlusMin_eq_lambdaMin_iff (hg : g ≠ 0) :
    lambdaPlusMin hH g = lambdaMin hH ↔ ∃ j ∈ IPlus hH g, hH.eigenvalues j = lambdaMin hH := by
  constructor
  · intro h
    obtain ⟨j, hj, hjeq⟩ := exists_eigenvalues_eq_lambdaPlusMin (hH := hH) hg
    exact ⟨j, hj, hjeq.trans h⟩
  · rintro ⟨j, hj, hjeq⟩
    have : Nonempty (IPlus hH g) := (IPlus_nonempty hg).to_subtype
    refine le_antisymm (hjeq ▸ lambdaPlusMin_le hj) ?_
    exact le_ciInf fun i => lambdaMin_le hH i

/-- The powers of $\hat H$ on an eigenvector: $H^i u_j = \lambda_j^i u_j$. -/
theorem pow_apply_eigenvectorBasis (hH : H.IsHermitian) (i : ℕ) (j : Fin n) :
    ((Ĥ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ^ i) (hH.eigenvectorBasis j) =
      hH.eigenvalues j ^ i • hH.eigenvectorBasis j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, ContinuousLinearMap.coe_coe,
      toEuclideanCLM_eigenvectorBasis, smul_smul, pow_succ]

/-- **Section 2** of [gould2020error], decomposition of $g$ (cf. (2.3)). Let $H$ be symmetric with
orthonormal eigenvectors $u_j$ and eigenvalues $\lambda_j$. Then
$$g = \sum_{j \in \mathcal{I}_+} (g^T u_j) u_j \quad \text{and} \quad H^i g = \sum_{j \in
  \mathcal{I}_+} \lambda_j^i (g^T u_j) u_j \quad (i \in \mathbb{N}),$$
so every Krylov space satisfies $\mathcal{K}_k \subseteq \operatorname{span}\{u_j\}_{j \in
\mathcal{I}_+}$. -/
theorem eq_2_3 (hH : H.IsHermitian) (g : EuclideanSpace ℝ (Fin n)) :
    g = ∑ j ∈ IPlus hH g, ⟪hH.eigenvectorBasis j, g⟫ • hH.eigenvectorBasis j ∧
      (∀ i : ℕ, ((Ĥ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ^ i) g =
        ∑ j ∈ IPlus hH g, (hH.eigenvalues j ^ i * ⟪hH.eigenvectorBasis j, g⟫) •
          hH.eigenvectorBasis j) ∧
      ∀ k : ℕ, krylovSpace g H k ≤
        Submodule.span ℝ (hH.eigenvectorBasis '' (IPlus hH g : Set (Fin n))) := by
  have hg : g = ∑ j ∈ IPlus hH g, ⟪hH.eigenvectorBasis j, g⟫ • hH.eigenvectorBasis j := by
    conv_lhs => rw [← (hH.eigenvectorBasis).sum_repr' g]
    rw [IPlus, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by
      split_ifs with h
      · rfl
      · rw [not_not.1 h, zero_smul]
  have hpow : ∀ i : ℕ, ((Ĥ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ^ i) g =
      ∑ j ∈ IPlus hH g, (hH.eigenvalues j ^ i * ⟪hH.eigenvectorBasis j, g⟫) •
        hH.eigenvectorBasis j := fun i => by
    conv_lhs => rw [hg]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, pow_apply_eigenvectorBasis hH, smul_smul, mul_comm]
  refine ⟨hg, hpow, fun k => Submodule.span_le.2 ?_⟩
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe]
  rw [hpow]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- **Footnote 1** of [gould2020error]. The grade of $g$ is the number of distinct
eigenvalues met by $g$:
$$\operatorname{grade}(H, g) = \bigl|\{\lambda_j : j \in \mathcal{I}_+\}\bigr|.$$

**Correction.** The source sets $m = |\mathcal{I}_+|$ and calls it the grade, but
$|\mathcal{I}_+|$ need not be the grade. The two numbers differ when two eigenvectors met by $g$
share an eigenvalue; see `GouldSimoncini.footnote_1_counterexample`.

The proof identifies the eigenvalues of the compression of $H$ to $\mathcal{K}_m$ with the
$\lambda_j$, $j \in \mathcal{I}_+$ (`Lanczos.hasEigenvalue_compression_grade_iff`); these $m$
Ritz values are pairwise distinct (`Lanczos.ritzValues_strictAnti`). -/
theorem grade_eq_card_image_IPlus (hH : H.IsHermitian) (g : EuclideanSpace ℝ (Fin n)) :
    grade g H = ((IPlus hH g).image hH.eigenvalues).card := by
  set A := (Ĥ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hsym : A.IsSymmetric := isSymmetric_toEuclideanCLM hH
  set G := Krylov.grade A g
  have hm : Module.finrank ℝ (Krylov.subspace A g G) = G := by
    rw [Krylov.finrank_subspace, min_self]
  have hC := compression.isSymmetric A (Krylov.subspace A g G) hsym
  have hinj : Function.Injective (hC.eigenvalues hm) := by
    rw [← Lanczos.ritzValues_eq_eigenvalues_compression g hsym hm]
    exact (Lanczos.ritzValues_strictAnti le_rfl).injective
  have hiff := Lanczos.hasEigenvalue_compression_grade_iff hH.eigenvectorBasis
    (lam := hH.eigenvalues) hsym g (toEuclideanCLM_eigenvectorBasis hH)
  have himage : (IPlus hH g).image hH.eigenvalues = Finset.univ.image (hC.eigenvalues hm) := by
    ext θ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_IPlus]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := hC.exists_eigenvalues_eq hm ((hiff _).2 ⟨j, hj, rfl⟩)
      exact ⟨i, by exact_mod_cast hi⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj, hjθ⟩ := (hiff _).1 (hC.hasEigenvalue_eigenvalues hm i)
      exact ⟨j, hj, hjθ⟩
  rw [himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Footnote 1** of [gould2020error], consequences. The grade satisfies
$\operatorname{grade}(H, g) \le |\mathcal{I}_+|$, with equality if and only if the eigenvalues
$\lambda_j$, $j \in \mathcal{I}_+$, are pairwise distinct. -/
theorem grade_le_card_IPlus (hH : H.IsHermitian) (g : EuclideanSpace ℝ (Fin n)) :
    grade g H ≤ (IPlus hH g).card ∧
      (grade g H = (IPlus hH g).card ↔ Set.InjOn hH.eigenvalues (IPlus hH g)) := by
  rw [grade_eq_card_image_IPlus hH g]
  exact ⟨Finset.card_image_le, Finset.card_image_iff⟩

end IPlus

/-- **Footnote 1** of [gould2020error], as printed. For every $H \in \mathbb{R}^{n \times n}$, every
$g$, and every orthonormal basis $(u_j)$ of eigenvectors of $H$ (with eigenvalues $\lambda_j$), the
set $\mathcal{I}_+ = \{j \mid g^T u_j \neq 0\}$ has $|\mathcal{I}_+| = \operatorname{grade}(H, g)$
elements, and $\mathcal{K}_{|\mathcal{I}_+|} = \operatorname{span}\{u_j\}_{j \in \mathcal{I}_+}$.

This proposition is false (`GouldSimoncini.footnote_1_counterexample`); the corrected count is
`GouldSimoncini.grade_eq_card_image_IPlus`. -/
def footnote_1_printed : Prop :=
  ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
    (∀ j, Matrix.toEuclideanCLM (𝕜 := ℝ) H (u j) = lam j • u j) →
    (Finset.univ.filter fun j => ⟪u j, g⟫ ≠ 0).card = grade g H ∧
      krylovSpace g H (Finset.univ.filter fun j => ⟪u j, g⟫ ≠ 0).card =
        Submodule.span ℝ (u '' ↑(Finset.univ.filter fun j => ⟪u j, g⟫ ≠ 0))

/-- **Footnote 1** of [gould2020error], the printed count fails. For $H = I_2$,
$g = e_1 + e_2$ and the standard basis $(e_1, e_2)$ as orthonormal eigenbasis, both $e_j$ meet $g$,
so $|\mathcal{I}_+| = 2$, while $\operatorname{grade}(I, g) = 1$. So
`GouldSimoncini.footnote_1_printed` is false. -/
theorem footnote_1_counterexample : ¬ footnote_1_printed := by
  intro h
  set g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  set u := EuclideanSpace.basisFun (Fin 2) ℝ
  have hg : g ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    simp [g] at this
  have hfilter : (Finset.univ.filter fun j => ⟪u j, g⟫ ≠ 0) = Finset.univ := by
    ext j
    fin_cases j <;> simp [u, g, EuclideanSpace.inner_single_left]
  have hgrade : grade g (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    have hA : ((Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
      ext x : 1
      exact toEuclideanCLM_one_apply x
    refine le_antisymm ?_ (grade_pos hg)
    rw [grade, hA, Krylov.grade_le_iff, pow_one, Module.End.one_apply]
    exact Krylov.self_mem_subspace _ g one_pos
  have := (h 2 1 g u (fun _ => 1) fun j => by rw [toEuclideanCLM_one_apply, one_smul]).1
  rw [hfilter, hgrade, Finset.card_univ, Fintype.card_fin] at this
  exact absurd this (by norm_num)

/-! ### The multiplier of the Krylov trust-region problem -/

section KrylovMultiplier

variable (g H)

/-- **Equations (2.9)–(2.11)** of [gould2020error]. For $\delta \in \mathbb{R}$ and
$k \in \mathbb{N}$, a real $\mu$ is the **Lagrange multiplier of the Krylov trust-region problem**
(1.4) at $x$ if $x \in \mathcal{K}_k$, $\|x\| \le \delta$, $\mu \ge 0$,
$\mu (\|x\| - \delta) = 0$, and
$$\langle g + H x + \mu x, v \rangle = 0 \quad \text{and} \quad
  \langle v, (H + \mu I) v \rangle \ge 0 \qquad \text{for all } v \in \mathcal{K}_k.$$
These are the conditions (2.1) for the data $V_k^T g$, $V_k^T H V_k$ compressed to $\mathcal{K}_k$
(`GouldSimoncini.isKrylovTrustRegionMultiplier_iff_compression`); at $k = m$ they are (2.9) and
(2.11), and $\mu_m$ is the multiplier of $x_m$ used in §3 ((3.13)). -/
structure IsKrylovTrustRegionMultiplier (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    Prop where
  /-- The vector lies in the Krylov space $\mathcal{K}_k$. -/
  mem : x ∈ krylovSpace g H k
  /-- The vector is feasible: $\|x\| \le \delta$. -/
  norm_le : ‖x‖ ≤ δ
  /-- The multiplier is nonnegative. -/
  nonneg : 0 ≤ μ
  /-- Complementarity: $\mu (\|x\| - \delta) = 0$. -/
  complementarity : μ * (‖x‖ - δ) = 0
  /-- The gradient of the Lagrangian is orthogonal to $\mathcal{K}_k$. -/
  galerkin : ∀ v ∈ krylovSpace g H k, ⟪lagrangianGradient g H μ x, v⟫ = 0
  /-- $H + \mu I$ is positive semidefinite on $\mathcal{K}_k$. -/
  inner_nonneg : ∀ v ∈ krylovSpace g H k, 0 ≤ ⟪v, Ĥ v + μ • v⟫

variable {g H}

/-- The Krylov multiplier conditions are the trust-region multiplier conditions
`Subproblem.IsTrustRegionMultiplier` for the data compressed to $\mathcal{K}_k$: $P g$ and the
compression `Subproblem.compressionL` of $\hat H$. -/
theorem isKrylovTrustRegionMultiplier_iff_compression (hH : H.IsHermitian) {δ : ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} :
    IsKrylovTrustRegionMultiplier g H δ k x μ ↔ ∃ hx : x ∈ krylovSpace g H k, ‖x‖ ≤ δ ∧
      Subproblem.IsTrustRegionMultiplier ((krylovSpace g H k).orthogonalProjectionOnto g)
        (Subproblem.compressionL Ĥ (krylovSpace g H k)) δ ⟨x, hx⟩ μ := by
  set K := krylovSpace g H k
  have hpos : ∀ hx : x ∈ K, (((Subproblem.compressionL Ĥ K + μ • (1 : K →L[ℝ] K) : K →L[ℝ] K) :
      K →ₗ[ℝ] K).IsPositive ↔ ∀ v ∈ K, 0 ≤ ⟪v, Ĥ v + μ • v⟫) := fun _ => by
    rw [ContinuousLinearMap.isPositive_add_smul_one_iff
      (Subproblem.isSymmetric_compressionL (isSymmetric_toEuclideanCLM hH)) μ]
    refine ⟨fun h v hv => ?_, fun h v => ?_⟩
    · have := h ⟨v, hv⟩
      rwa [real_inner_comm, Subproblem.inner_compressionL_add_smul_apply] at this
    · rw [real_inner_comm, Subproblem.inner_compressionL_add_smul_apply]
      exact h v v.2
  constructor
  · intro h
    refine ⟨h.mem, h.norm_le, h.nonneg, (Subproblem.compressionL_shifted_iff h.mem).2 h.galerkin,
      (hpos h.mem).2 h.inner_nonneg, h.complementarity⟩
  · rintro ⟨hx, hxδ, hm⟩
    exact ⟨hx, hxδ, hm.nonneg, hm.complementarity, (Subproblem.compressionL_shifted_iff hx).1
      hm.shifted, (hpos hx).1 hm.isPositive⟩

/-- **Equations (2.9)–(2.11)** of [gould2020error]. Let $H$ be symmetric and $\delta > 0$. A vector
$x$ is a GLTR iterate (1.4) if and only if it has a Krylov multiplier
(`GouldSimoncini.IsKrylovTrustRegionMultiplier`).

The multiplier is unique (`GouldSimoncini.IsKrylovTrustRegionMultiplier.unique`), and for $g \ne 0$
and $k \ge 1$ it satisfies $\mu > -\theta_{1,k}$
(`GouldSimoncini.IsKrylovTrustRegionMultiplier.neg_leftmost_lt`). The proof combines
`Subproblem.isMinOn_subspace_iff_compression` and `Subproblem.isMinOn_closedBall_iff`. -/
theorem isKrylovTrustRegionIterate_iff (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsKrylovTrustRegionIterate g H δ k x ↔ ∃ μ, IsKrylovTrustRegionMultiplier g H δ k x μ := by
  set K := krylovSpace g H k
  have hsymK := Subproblem.isSymmetric_compressionL (K := K) (isSymmetric_toEuclideanCLM hH)
  rw [isKrylovTrustRegionIterate_iff_isMinOn]
  constructor
  · rintro ⟨hx, hxδ, hmin⟩
    have hxδ' : ‖(⟨x, hx⟩ : K)‖ ≤ δ := hxδ
    have hmin' := (Subproblem.isMinOn_subspace_iff_compression (H := Ĥ) hx).1 hmin
    obtain ⟨μ, hμ⟩ := (Subproblem.isMinOn_closedBall_iff hsymK hδ hxδ').1 hmin'
    exact ⟨μ, (isKrylovTrustRegionMultiplier_iff_compression hH).2 ⟨hx, hxδ, hμ⟩⟩
  · rintro ⟨μ, h⟩
    obtain ⟨hx, hxδ, hμ⟩ := (isKrylovTrustRegionMultiplier_iff_compression hH).1 h
    exact ⟨hx, hxδ, (Subproblem.isMinOn_subspace_iff_compression (H := Ĥ) hx).2
      (hμ.isMinOn hsymK)⟩

/-- **Equations (2.9)–(2.11)** of [gould2020error], uniqueness of the multiplier. Let
$H \in \mathbb{R}^{n \times n}$, $\delta > 0$ and $k \in \mathbb{N}$. If $\mu$ and $\mu'$ are both
Krylov multipliers (`GouldSimoncini.IsKrylovTrustRegionMultiplier`) of the same vector $x$, then
$\mu = \mu'$. -/
theorem IsKrylovTrustRegionMultiplier.unique {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {μ μ' : ℝ} (h : IsKrylovTrustRegionMultiplier g H δ k x μ)
    (h' : IsKrylovTrustRegionMultiplier g H δ k x μ') : μ = μ' := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 := h.complementarity
    have h2 := h'.complementarity
    rw [norm_zero, zero_sub] at h1 h2
    have := hδ.ne'
    rw [(mul_eq_zero.1 h1).resolve_right (neg_ne_zero.2 this),
      (mul_eq_zero.1 h2).resolve_right (neg_ne_zero.2 this)]
  · have h1 := h.galerkin x h.mem
    have h2 := h'.galerkin x h.mem
    simp only [lagrangianGradient_def, inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq, conj_trivial] at h1 h2
    have hn : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
    exact mul_right_cancel₀ hn.ne' (by linarith)

/-- **Section 3.2** of [gould2020error], positive definiteness of $T_k + \mu_k I$. Let $H$ be
symmetric, $g \neq 0$, $\delta \in \mathbb{R}$ and $k \ge 1$. If $\mu$ is a Krylov multiplier at
$x$ for $\mathcal{K}_k$, then $\mu > -\theta_{1,k}$, where $\theta_{1,k}$ is the least eigenvalue
of the compression of $H$ to $\mathcal{K}_k$ (`Subproblem.leftmost` of
`Subproblem.compressionL`), so $T_k + \mu I$ is positive definite. This specializes
`Subproblem.neg_leftmost_lt_of_isTrustRegionMultiplier_krylov`. -/
theorem IsKrylovTrustRegionMultiplier.neg_leftmost_lt (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ}
    {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (h : IsKrylovTrustRegionMultiplier g H δ k x μ) :
    -Subproblem.leftmost (Subproblem.isSymmetric_compressionL (K := krylovSpace g H k)
      (isSymmetric_toEuclideanCLM hH)) < μ := by
  obtain ⟨hx, -, hm⟩ := (isKrylovTrustRegionMultiplier_iff_compression hH).1 h
  exact (Subproblem.neg_leftmost_lt_of_isTrustRegionMultiplier_krylov
    (isSymmetric_toEuclideanCLM hH) hg hk hx hm).1

/-- $H + \mu I$ is positive semidefinite on $\mathcal{K}_k$, in the operator form. -/
theorem IsKrylovTrustRegionMultiplier.inner_add_smul_nonneg {δ : ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (h : IsKrylovTrustRegionMultiplier g H δ k x μ) :
    ∀ v ∈ krylovSpace g H k,
      0 ≤ ⟪v, (Ĥ + μ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) v⟫ :=
  fun v hv => by rw [add_smul_one_apply]; exact h.inner_nonneg v hv

end KrylovMultiplier

/-! ### The Krylov solution at the grade -/

section AtGrade

/-- **Section 2** of [gould2020error], criticality at the grade. Let $m$ be the grade of $g$ and let
$\mu_m$ be the Krylov multiplier of a vector $x_m$ (a GLTR iterate (1.4) for $k = m$). Then
$$g + H x_m + \mu_m x_m = 0,$$
Together with $\|x_m\| \le \delta$, $\mu_m \ge 0$ and $\mu_m (\|x_m\| - \delta) = 0$, which are part
of the multiplier conditions, this says that $x_m$ is a critical point (KKT point) of the full
problem (1.1). The identity is (3.32) of the paper. The matrix $H$ need not be symmetric.

The proof specializes `Subproblem.residual_eq_zero_of_grade_le`. -/
theorem krylov_grade_isCritical {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (h : IsKrylovTrustRegionMultiplier g H δ (grade g H) x μ) :
    lagrangianGradient g H μ x = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have hx := h.mem
    rw [grade, Krylov.grade_zero, krylovSpace, Krylov.subspace_zero, Submodule.mem_bot] at hx
    simp [lagrangianGradient_def, hx]
  · exact Subproblem.residual_eq_zero_of_grade_le (grade_pos hg) le_rfl h.mem h.galerkin

/-- A GLRT iterate (1.5) satisfies the Galerkin condition and the semidefiniteness condition on
$\mathcal{K}_k$: for symmetric $H$, $\sigma > 0$, $p > 2$ and $\mu = \sigma \|x\|^{p-2}$, the
gradient $g + H x + \mu x$ is orthogonal to $\mathcal{K}_k$ and
$\langle v, (H + \mu I) v \rangle \ge 0$ for $v \in \mathcal{K}_k$. -/
theorem IsKrylovRegularizationIterate.galerkin_and_nonneg (hH : H.IsHermitian) {σ p : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : IsKrylovRegularizationIterate g H σ p k x) :
    (∀ v ∈ krylovSpace g H k, ⟪lagrangianGradient g H (σ * ‖x‖ ^ (p - 2)) x, v⟫ = 0) ∧
      ∀ v ∈ krylovSpace g H k, 0 ≤ ⟪v, (Ĥ + (σ * ‖x‖ ^ (p - 2)) •
        (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) v⟫ := by
  obtain ⟨hx, hmin⟩ := isKrylovRegularizationIterate_iff_isMinOn.1 h
  obtain ⟨hgal, hpos⟩ := Subproblem.galerkin_of_isMinOn_regModel_subspace
    (isSymmetric_toEuclideanCLM hH) hσ hp hx hmin
  refine ⟨hgal, fun v hv => ?_⟩
  have := (ContinuousLinearMap.isPositive_add_smul_one_iff
    (Subproblem.isSymmetric_compressionL (isSymmetric_toEuclideanCLM hH)) _).1 hpos ⟨v, hv⟩
  rw [real_inner_comm, Subproblem.inner_compressionL_add_smul_apply] at this
  rwa [add_smul_one_apply]

/-- **Section 2** of [gould2020error], criticality at the grade for (1.2). Let $H$ be symmetric,
$\sigma > 0$, $p > 2$, let $m$ be the grade of $g$, and let $x_m$ be a GLRT iterate (1.5). Then
$$g + H x_m + \sigma \|x_m\|^{p-2} x_m = 0,$$
so $x_m$ is a critical point of $q^R(\cdot, \sigma, p)$. -/
theorem krylov_grade_isCritical_regularization (hH : H.IsHermitian) {σ p : ℝ} (hσ : 0 < σ)
    (hp : 2 < p) {x : EuclideanSpace ℝ (Fin n)}
    (h : IsKrylovRegularizationIterate g H σ p (grade g H) x) :
    lagrangianGradient g H (σ * ‖x‖ ^ (p - 2)) x = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have hx := h.mem
    rw [grade, Krylov.grade_zero, krylovSpace, Krylov.subspace_zero, Submodule.mem_bot] at hx
    simp [lagrangianGradient_def, hx]
  · exact Subproblem.residual_eq_zero_of_grade_le (grade_pos hg) le_rfl h.mem
      (h.galerkin_and_nonneg hH hσ hp).1

/-- Let $H$ be symmetric, $m$ the grade of $g$, and $x \in \mathcal{K}_m$ with
$(H + \mu I) x = -g$ and $H + \mu I$ positive semidefinite on $\mathcal{K}_m$. Then
$\mu > -\lambda_j$ for every $j \in \mathcal{I}_+$. This specializes
`Subproblem.neg_lt_of_shifted_of_invariant` to the invariant subspace $\mathcal{K}_m$. -/
theorem neg_eigenvalues_lt_of_mem_IPlus (hH : H.IsHermitian) {x : EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} (hshift : lagrangianGradient g H μ x = 0)
    (hpos : ∀ v ∈ krylovSpace g H (grade g H),
      0 ≤ ⟪v, (Ĥ + μ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) v⟫)
    {j : Fin n} (hj : j ∈ IPlus hH g) : -hH.eigenvalues j < μ := by
  have hg : g ≠ 0 := by
    rintro rfl; exact (mem_IPlus.1 hj) (inner_zero_right _)
  exact Subproblem.neg_lt_of_shifted_of_invariant (isSymmetric_toEuclideanCLM hH)
    (fun _ hy => apply_mem_krylovSpace_grade hy) (mem_krylovSpace_grade hg)
    (lagrangianGradient_eq_zero_iff.1 hshift) hpos (toEuclideanCLM_eigenvectorBasis hH j)
    (mem_IPlus.1 hj)

/-- **Equation (2.10)** of [gould2020error]. Let $H$ be symmetric, $g \neq 0$, let $m$
be the grade of $g$, and let $\mu_m$ be the Krylov multiplier of a GLTR iterate $x_m$
(`GouldSimoncini.IsKrylovTrustRegionMultiplier` for $k = m$). Then
$$\mu_m \ge 0 \quad \text{and} \quad \mu_m > -\lambda_+^{\min} = -\min_{j \in \mathcal{I}_+}
  \lambda_j.$$

**Correction.** The source prints $\mu_m > \max(0, -\lambda_+^{\min})$. This fails whenever $x_m$
is interior, where $\mu_m = 0$; see `GouldSimoncini.eq_2_10_counterexample`.

The proof shows $\mu_m > -\lambda_j$ for every $j \in \mathcal{I}_+$: $x_m$ solves
$(H + \mu_m I) x_m = -g$ (`GouldSimoncini.krylov_grade_isCritical`), $\mathcal{K}_m$ is
$H$-invariant, and `Subproblem.neg_lt_of_shifted_of_invariant` applies to the eigenvector $u_j$. -/
theorem eq_2_10 (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (h : IsKrylovTrustRegionMultiplier g H δ (grade g H) x μ) :
    0 ≤ μ ∧ -lambdaPlusMin hH g < μ := by
  obtain ⟨j, hj, hjeq⟩ := exists_eigenvalues_eq_lambdaPlusMin (hH := hH) hg
  refine ⟨h.nonneg, ?_⟩
  rw [← hjeq]
  exact neg_eigenvalues_lt_of_mem_IPlus hH (krylov_grade_isCritical h) h.inner_add_smul_nonneg hj

/-- **Equation (2.10)** of [gould2020error], as printed. For every symmetric
$H \in \mathbb{R}^{n \times n}$, $g \neq 0$, $\delta > 0$ and Krylov multiplier $\mu_m$ of a
vector $x_m$ at the grade $m$,
$$\mu_m > \max(0, -\lambda_+^{\min}).$$

This proposition is false (`GouldSimoncini.eq_2_10_counterexample`); the corrected statement is
`GouldSimoncini.eq_2_10`. -/
def eq_2_10_printed : Prop :=
  ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ), g ≠ 0 → 0 < δ →
    IsKrylovTrustRegionMultiplier g H δ (grade g H) x μ → max 0 (-lambdaPlusMin hH g) < μ

/-- **Equation (2.10)** of [gould2020error], the printed bound fails. At $n = 1$, $H = (1)$,
$g = (1)$ and $\delta = 2$, the grade is $m = 1$ and $x_1 = (-1)$ has the Krylov multiplier
$\mu_1 = 0$, an interior Krylov solution; so $\mu_1 > \max(0, -\lambda_+^{\min})$ fails and
`GouldSimoncini.eq_2_10_printed` is false. -/
theorem eq_2_10_counterexample : ¬ eq_2_10_printed := by
  intro h
  set e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he : e ≠ 0 := by rw [← norm_ne_zero_iff, norm_single_one]; norm_num
  have hH : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := Matrix.isHermitian_one
  have hm : IsKrylovTrustRegionMultiplier e 1 2 (grade e 1) (-e) 0 := by
    refine ⟨Submodule.neg_mem _ (mem_krylovSpace_grade he),
      (by rw [norm_neg, norm_single_one]; norm_num), le_rfl, by ring, fun v _ => ?_, fun v _ => ?_⟩
    · simp [lagrangianGradient_def]
    · rw [toEuclideanCLM_one_apply, zero_smul, add_zero, real_inner_self_eq_norm_sq]
      positivity
  exact absurd (h 1 e 1 hH 2 (-e) 0 he two_pos hm) (not_lt.2 (le_max_left _ _))

/-- **Section 2** of [gould2020error], comparison of $x_m$ with $x_*$ for (1.1). Let $H$ be
symmetric, $g \neq 0$, $\delta > 0$, $m$ the grade of $g$, and let $\mu_m$ be the Krylov multiplier
of a GLTR iterate $x_m$. Then $x_m$ solves the full trust-region subproblem (1.1) if and only if
$$\mu_m \ge -\lambda_1.$$

The proof uses `GouldSimoncini.krylov_grade_isCritical`, the sufficiency direction of
`Subproblem.isMinOn_closedBall_iff` and `GouldSimoncini.theorem_2_1`. -/
theorem krylov_grade_solves_iff (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (h : IsKrylovTrustRegionMultiplier g H δ (grade g H) x μ) :
    IsTrustRegionSolution g H δ x ↔ -lambdaMin hH ≤ μ := by
  have hsym := isSymmetric_toEuclideanCLM hH
  have hshift := lagrangianGradient_eq_zero_iff.1 (krylov_grade_isCritical h)
  constructor
  · intro hx
    obtain ⟨μs, hμs, hle, -⟩ := theorem_2_1 hH hδ hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hg (by simpa using hshift.symm)
    have hd := Subproblem.sub_smul_eq_zero_of_shifted hshift (shifted_iff.2 hμs)
    rw [smul_eq_zero, sub_eq_zero] at hd
    rw [hd.resolve_right hx0]
    exact (le_max_right _ _).trans hle
  · intro hle
    rw [lambdaMin_eq_leftmost] at hle
    have hm : Subproblem.IsTrustRegionMultiplier g Ĥ δ x μ :=
      ⟨h.nonneg, hshift, Subproblem.isPositive_add_smul_of_le (hH := hsym) hle, h.complementarity⟩
    exact isTrustRegionSolution_iff.2 ⟨h.norm_le, hm.isMinOn hsym⟩

/-- **Section 2** of [gould2020error], comparison of $x_m$ with $x_*$ for (1.2). Let $H$ be
symmetric, $\sigma > 0$, $p > 2$, $m$ the grade of $g$, and let $x_m$ be a GLRT iterate (1.5).
Then $x_m$ solves the full regularization subproblem (1.2) if and only if
$$\sigma \|x_m\|^{p-2} \ge -\lambda_1.$$

The proof uses `GouldSimoncini.krylov_grade_isCritical_regularization`,
`Subproblem.isMinOn_regModel_iff` and `GouldSimoncini.theorem_2_2`. -/
theorem krylov_grade_solves_iff_regularization (hH : H.IsHermitian) {σ p : ℝ} (hσ : 0 < σ)
    (hp : 2 < p) {x : EuclideanSpace ℝ (Fin n)}
    (h : IsKrylovRegularizationIterate g H σ p (grade g H) x) :
    IsRegularizationSolution g H σ p x ↔ -lambdaMin hH ≤ σ * ‖x‖ ^ (p - 2) := by
  have hsym := isSymmetric_toEuclideanCLM hH
  refine ⟨fun hx => (theorem_2_2 hH hσ hp hx).2.1, fun hle => ?_⟩
  rw [lambdaMin_eq_leftmost] at hle
  exact isRegularizationSolution_iff.2 ((Subproblem.isMinOn_regModel_iff hsym hσ hp).2
    ⟨lagrangianGradient_eq_zero_iff.1 (krylov_grade_isCritical_regularization hH hσ hp h),
      Subproblem.isPositive_add_smul_of_le (hH := hsym) hle⟩)

/-- **Section 2** of [gould2020error], the case $\lambda_+^{\min} = \lambda_1$. Let $H$ be
symmetric, $m$ the grade of $g$, and suppose that some $i \in \mathcal{I}_+$ has
$\lambda_i = \lambda_1$ (equivalently $\lambda_+^{\min} = \lambda_1$,
`GouldSimoncini.lambdaPlusMin_eq_lambdaMin_iff`). Then the Krylov multiplier $\mu_m$ of a GLTR
iterate satisfies $\mu_m > -\lambda_1$, and a GLRT iterate satisfies
$\sigma \|x_m\|^{p-2} > -\lambda_1$ (for $\sigma > 0$, $p > 2$). So, by
`GouldSimoncini.krylov_grade_solves_iff` and
`GouldSimoncini.krylov_grade_solves_iff_regularization`, $x_m$ solves (1.1), respectively (1.2). -/
theorem neg_lambdaMin_lt_of_krylov_grade (hH : H.IsHermitian)
    (heasy : ∃ i ∈ IPlus hH g, hH.eigenvalues i = lambdaMin hH) :
    (∀ (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      IsKrylovTrustRegionMultiplier g H δ (grade g H) x μ → -lambdaMin hH < μ) ∧
      ∀ (σ p : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 < σ → 2 < p →
        IsKrylovRegularizationIterate g H σ p (grade g H) x →
          -lambdaMin hH < σ * ‖x‖ ^ (p - 2) := by
  obtain ⟨i, hi, hieq⟩ := heasy
  refine ⟨fun δ x μ h => ?_, fun σ p x hσ hp h => ?_⟩
  · rw [← hieq]
    exact neg_eigenvalues_lt_of_mem_IPlus hH (krylov_grade_isCritical h) h.inner_add_smul_nonneg hi
  · rw [← hieq]
    exact neg_eigenvalues_lt_of_mem_IPlus hH (krylov_grade_isCritical_regularization hH hσ hp h)
      (h.galerkin_and_nonneg hH hσ hp).2 hi

/-- **Footnote 2** of [gould2020error] (a criterion of [martinez1994local]). Let $H$ be symmetric
with eigenvalues $\lambda_i$, $\delta > 0$, $m$ the grade of $g$, and let $\mu_m$ be the Krylov
multiplier of a GLTR iterate $x_m$ with $\mu_m < -\lambda_1$, so that $x_m$ does not solve (1.1)
but is a critical point (`GouldSimoncini.krylov_grade_isCritical`). If $x_m$ is a local minimizer
of (1.1), then at most one $i$ has $\lambda_i + \mu_m \le 0$, that is,
$$\mu_m > -\lambda_2$$
for the second smallest eigenvalue $\lambda_2$, counted with multiplicity.

**Typo.** The footnote prints "It will only be a local minimizer of $\mu_*^+ > -\lambda_2$"; "of"
is read as "if".

The eigenvalues are unsorted, so $\mu_m > -\lambda_2$ is stated as a bound on the number of
indices. The proof specializes `Subproblem.card_eigenvalues_add_nonpos_le_one_of_isLocalMinOn`. -/
theorem footnote_2 (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} (h : IsKrylovTrustRegionMultiplier g H δ (grade g H) x μ) (hμ : μ < -lambdaMin hH)
    (hloc : IsLocalMinOn (q g H) (closedBall 0 δ) x) :
    (Finset.univ.filter fun i => hH.eigenvalues i + μ ≤ 0).card ≤ 1 := by
  have hsym := isSymmetric_toEuclideanCLM hH
  rw [lambdaMin_eq_leftmost] at hμ
  have hcard := Subproblem.card_eigenvalues_add_nonpos_le_one_of_isLocalMinOn hδ h.norm_le
    h.nonneg hμ (lagrangianGradient_eq_zero_iff.1 (krylov_grade_isCritical h)) hloc
  obtain ⟨σ, hσ⟩ := exists_equiv_eigenvalues hH
  calc (Finset.univ.filter fun i => hH.eigenvalues i + μ ≤ 0).card
      = (Finset.univ.filter fun j => hsym.eigenvalues rfl j + μ ≤ 0).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr (σ.subtypeEquiv fun i => by rw [hσ i])
    _ ≤ 1 := hcard

end AtGrade

end GouldSimoncini
