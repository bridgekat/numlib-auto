/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.MeasureTheory.Constructions.UniformSphere
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity
import NumlibSurface.Papers.LiuRoostaMINRES.Section02

/-!
# Liu and Roosta, Section 3.1: Nonpositive curvature detection

This module formalizes §3.1 of [liu2022minres]. For a real symmetric $A$ and $b \in \mathbb{R}^d$
with grade $g$, the MINRES residuals are $A$-orthogonal and satisfy
$r_{k-1}^\top A r_{k-1} = -\phi_{k-1}^2 c_{k-1}\gamma^{(1)}_k$ (Lemma 3.1), so the NPC condition
(3.3) $c_{k-1}\gamma^{(1)}_k \ge 0$, available at no cost in Algorithm 2.1, certifies that
$r_{k-1}$ is a nonpositive curvature direction (Remark 3.2). Conversely, as long as (3.3) has not
been detected, $T_k \succ 0$ (Theorem 3.3), and, when $g$ equals the number of distinct
eigenvalues of $A$, $A \succeq 0$ (Theorem 3.5). The trailing minors $p_{(k,l)}$ of $T_k$ and
$q_{(k,l)}$ of the block $S_k$ of $R_k$ are then positive (Theorem 3.7). The proofs specialize
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.NonpositiveCurvature`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Minors` and
`Numlib.NumericalLinearAlgebra.Krylov.LanczosTridiag`.

## Main definitions

* §3.1, `LiuRoostaMINRES.S`: the top right $(k-1) \times (k-1)$ block $S_k$ of $R_k$.
* Theorem 3.7, `LiuRoostaMINRES.theorem_3_7_printed`: Theorem 3.7 as printed, a false
  proposition.

## Main results

* Lemma 3.1, `LiuRoostaMINRES.lemma_3_1_a`, `LiuRoostaMINRES.lemma_3_1_b`,
  `LiuRoostaMINRES.lemma_3_1_c`, `LiuRoostaMINRES.lemma_3_1_d`: (3.1a)–(3.1d).
* Equation (3.2), `LiuRoostaMINRES.eq_3_2`: the formulas for $r_k$ and $Ar_k$.
* Remark 3.2, `LiuRoostaMINRES.remark_3_2`: the curvature of $r_{k-1}$ is
  $-c_{k-1}\gamma^{(1)}_k\|r_{k-1}\|^2$, so (3.3) detects an NPC direction.
* Theorem 3.3, `LiuRoostaMINRES.theorem_3_3`: $T_\ell \not\succ 0$ implies (3.3) at some
  $k \le \ell$, and at the first such $\ell$.
* Lemma 3.4, `LiuRoostaMINRES.lemma_3_4_i`, `LiuRoostaMINRES.lemma_3_4_ii`,
  `LiuRoostaMINRES.lemma_3_4_iii`: the Lanczos matrices of a positive semidefinite $A$.
* §3.1, `LiuRoostaMINRES.grade_eq_card_iff`: $g$ is the number of distinct eigenvalues iff $b$
  has a nonzero component in every eigenspace.
* Theorem 3.5, `LiuRoostaMINRES.theorem_3_5`: under that condition, $A \not\succeq 0$ implies
  (3.3) at some $k \le g$.
* Remark 3.6, `LiuRoostaMINRES.remark_3_6`: a uniformly random unit $b$ satisfies the condition
  almost surely.
* Equation (3.4), `LiuRoostaMINRES.eq_3_4`: $p_{(k,l)} = \det T_{(k,l)} > 0$ before detection.
* Equations (3.5)–(3.7), `LiuRoostaMINRES.eq_3_5`, `LiuRoostaMINRES.eq_3_6`,
  `LiuRoostaMINRES.eq_3_7`: $q_{(k,l)}$ as a minor of $S_k$, its recurrence and its closed form.
* Theorem 3.7, `LiuRoostaMINRES.theorem_3_7_counterexample`: Theorem 3.7 fails as printed.
* Theorem 3.7, `LiuRoostaMINRES.theorem_3_7`: $q_{(k,l)} > 0$ before detection.

## Conventions

* "The NPC condition (3.3) holds at $k$" is `MINRES.NonposCurvatureCondition _ b k`, and "it has
  not been detected in iterations $1, \dots, k$" is `MINRES.PosCurvaturePrefix _ b k`.
* $T_k$ is `Lanczos.tridiag`.
* $p_{(k,l)}$ is `MINRES.p`.
* $q_{(k,l)}$ is `MINRES.q`.
* Positive (semi)definiteness is `Matrix.PosDef` (`Matrix.PosSemidef`).

## Deviations from the source

* **Lemma 3.1 (3.1a), (3.1b), (3.1d), Lemma 3.4(i), (3.4), (3.5), (3.7), Theorem 3.7**
  (generalization). The trivial boundary index $0$ is included.
* **Equation (3.2)** (reading). The source gives no range; the identities are stated for
  $k \le g$, the first one for $k \ge 1$.
* **Theorem 3.3** (generalization). The bounds $\ell \le g$ and $k \le g$ are not needed.
* **(3.4), (3.5)** (generalization). The bound $k \le g$ is not needed.
* **Theorem 3.7** (correction). The hypothesis "not detected for $2 \le k \le g$" must include
  $k = 1$; see `LiuRoostaMINRES.theorem_3_7_counterexample`. The corrected hypothesis is "not
  detected in iterations $1, \dots, k$".
-/

open scoped RealInnerProductSpace

namespace LiuRoostaMINRES

variable {d : ℕ}

/-- **Lemma 3.1, (3.1a)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, and let $i \le k \le g$. Then
$$x_i^\top A r_k = 0.$$

**Generalization.** The source requires $1 \le i$; the case $i = 0$ holds since $x_0 = 0$.

$x_i$ is `MINRES.iterate` and $r_k$ is `MINRES.residual`. The proof specializes
`Krylov.IsMinResidualIterate.inner_apply_residual_eq_zero`, since
$x_i \in \mathcal{K}_i(A, b) \subseteq \mathcal{K}_k(A, b)$. -/
theorem lemma_3_1_a {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) :
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b i,
      Matrix.toEuclideanLin A (MINRES.residual (Matrix.toEuclideanLin A) b k)⟫ = 0 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  refine (MINRES.isMinResidualIterate hT hk).inner_apply_residual_eq_zero hT ?_
  simpa using Krylov.subspace_mono _ _ hik (MINRES.iterate_mem_subspace _ b i)

/-- **Lemma 3.1, (3.1b)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, and let $i, k \le g$ with $i \ne k$. Then
$$r_i^\top A r_k = 0.$$

**Generalization.** The source requires $1 \le i, k$; the indices $0$ are included.

The proof specializes `Krylov.IsMinResidualIterate.inner_residual_apply_residual_eq_zero`. -/
theorem lemma_3_1_b {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {i k : ℕ} (hik : i ≠ k)
    (hi : i ≤ Krylov.grade (Matrix.toEuclideanLin A) b)
    (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) :
    ⟪MINRES.residual (Matrix.toEuclideanLin A) b i,
      Matrix.toEuclideanLin A (MINRES.residual (Matrix.toEuclideanLin A) b k)⟫ = 0 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  exact Krylov.IsMinResidualIterate.inner_residual_apply_residual_eq_zero hT hik
    (MINRES.isMinResidualIterate hT hi) (MINRES.isMinResidualIterate hT hk)

/-- **Lemma 3.1, (3.1c)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, and let $1 \le k \le g$. Then
$$r_{k-1}^\top A r_{k-1} = -\phi_{k-1}^2 c_{k-1}\gamma^{(1)}_k.$$

The proof specializes `MINRES.inner_residual_apply_residual_eq`. -/
theorem lemma_3_1_c {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) :
    ⟪MINRES.residual (Matrix.toEuclideanLin A) b (k - 1),
      Matrix.toEuclideanLin A (MINRES.residual (Matrix.toEuclideanLin A) b (k - 1))⟫ =
      -MINRES.phi (Matrix.toEuclideanLin A) b (k - 1) ^ 2 *
        MINRES.c (Matrix.toEuclideanLin A) b (k - 1) *
        MINRES.gamma1 (Matrix.toEuclideanLin A) b k := by
  have h := MINRES.inner_residual_apply_residual_eq (Matrix.isSymmetric_toEuclideanLin_iff.2 hA)
    hk1 hk
  simp only [RCLike.ofReal_real_eq_id, id] at h
  rw [h]
  ring

/-- **Lemma 3.1, (3.1d)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, and let $k \le g$. Then
$$r_k^\top b = \|r_k\|^2.$$

**Generalization.** The source requires $1 \le k$; at $k = 0$, $r_0 = b$.

The proof specializes `Krylov.IsMinResidualIterate.inner_residual_eq_norm_sq`. -/
theorem lemma_3_1_d {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) :
    ⟪MINRES.residual (Matrix.toEuclideanLin A) b k, b⟫ =
      ‖MINRES.residual (Matrix.toEuclideanLin A) b k‖ ^ 2 := by
  simpa using (MINRES.isMinResidualIterate (Matrix.isSymmetric_toEuclideanLin_iff.2 hA)
    hk).inner_residual_eq_norm_sq

/-- **Equation (3.2)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric, let
$b \in \mathbb{R}^d$ with grade $g$, and let $k \le g$. If $k \ge 1$, then
$$r_k = s_k^2 r_{k-1} - \phi_k c_k v_{k+1},$$
and
$$A r_k = \phi_k\bigl(\gamma^{(1)}_{k+1} v_{k+1} + \delta^{(1)}_{k+2} v_{k+2}\bigr).$$

**Reading.** The source gives no range. The identities are stated for $k \le g$, the first one
for $k \ge 1$; at $k = g$ both sides of the second identity are $0$.

The proof specializes `MINRES.residual_recurrence` and `MINRES.apply_residual`. -/
theorem eq_3_2 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) :
    (1 ≤ k → MINRES.residual (Matrix.toEuclideanLin A) b k =
      MINRES.s (Matrix.toEuclideanLin A) b k ^ 2 •
          MINRES.residual (Matrix.toEuclideanLin A) b (k - 1) -
        (MINRES.phi (Matrix.toEuclideanLin A) b k * MINRES.c (Matrix.toEuclideanLin A) b k) •
          MINRES.v (Matrix.toEuclideanLin A) b (k + 1)) ∧
    Matrix.toEuclideanLin A (MINRES.residual (Matrix.toEuclideanLin A) b k) =
      MINRES.phi (Matrix.toEuclideanLin A) b k •
        (MINRES.gamma1 (Matrix.toEuclideanLin A) b (k + 1) •
            MINRES.v (Matrix.toEuclideanLin A) b (k + 1) +
          MINRES.delta1 (Matrix.toEuclideanLin A) b (k + 2) •
            MINRES.v (Matrix.toEuclideanLin A) b (k + 2)) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  refine ⟨fun hk1 => ?_, by simpa using MINRES.apply_residual hT hk⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simpa using MINRES.residual_recurrence hT hk

/-- **Remark 3.2** of [liu2022minres], with the NPC condition (3.3). Let
$A \in \mathbb{R}^{d \times d}$ be symmetric and $b \in \mathbb{R}^d$ with grade $g$.
* For $1 \le k \le g$,
  $$\frac{\langle r_{k-1}, A r_{k-1}\rangle}{\|r_{k-1}\|^2} = -c_{k-1}\gamma^{(1)}_k.$$
* For $1 \le k \le g$, if the NPC condition (3.3) $c_{k-1}\gamma^{(1)}_k \ge 0$ holds, then
  $r_{k-1}$ is an NPC direction of $A$ (Definition 1.2).
* For $\ell \le g$, if $T_\ell \succ 0$ then $c_{k-1}\gamma^{(1)}_k < 0$ for all
  $1 \le k \le \ell$.

The NPC condition (3.3) is `MINRES.NonposCurvatureCondition`; the matrix
$T_\ell$ is `Lanczos.tridiag`.
The proof specializes `MINRES.re_inner_residual_apply_residual_div_norm_sq`,
`MINRES.nonposCurvatureCondition_iff` and `MINRES.posCurvaturePrefix_iff_posDef`. -/
theorem remark_3_2 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} :
    (∀ k, 1 ≤ k → k ≤ Krylov.grade (Matrix.toEuclideanLin A) b →
      ⟪MINRES.residual (Matrix.toEuclideanLin A) b (k - 1),
          Matrix.toEuclideanLin A (MINRES.residual (Matrix.toEuclideanLin A) b (k - 1))⟫ /
          ‖MINRES.residual (Matrix.toEuclideanLin A) b (k - 1)‖ ^ 2 =
        -(MINRES.c (Matrix.toEuclideanLin A) b (k - 1) *
          MINRES.gamma1 (Matrix.toEuclideanLin A) b k)) ∧
    (∀ k, 1 ≤ k → k ≤ Krylov.grade (Matrix.toEuclideanLin A) b →
      MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b k →
        IsNPCDirection A (MINRES.residual (Matrix.toEuclideanLin A) b (k - 1))) ∧
    (∀ ℓ, ℓ ≤ Krylov.grade (Matrix.toEuclideanLin A) b →
      (Lanczos.tridiag (Matrix.toEuclideanLin A) b ℓ).PosDef →
        ∀ k, 1 ≤ k → k ≤ ℓ → MINRES.c (Matrix.toEuclideanLin A) b (k - 1) *
          MINRES.gamma1 (Matrix.toEuclideanLin A) b k < 0) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  refine ⟨fun k hk1 hk => by
      simpa using MINRES.re_inner_residual_apply_residual_div_norm_sq hT hk1 hk,
    fun k hk1 hk h => ⟨MINRES.residual_ne_zero_of_lt_grade hT (by omega), ?_⟩,
    fun ℓ hℓ hpos k hk1 hk => ((MINRES.posCurvaturePrefix_iff_posDef hT hℓ).2 hpos) k hk1 hk⟩
  simpa using (MINRES.nonposCurvatureCondition_iff hT hk1 hk).1 h

/-- **Theorem 3.3** of [liu2022minres] (certificate for $T_k \succ 0$). Let
$A \in \mathbb{R}^{d \times d}$ be symmetric and $b \in \mathbb{R}^d$. If $T_\ell \not\succ 0$,
then the NPC condition (3.3) holds for some $1 \le k \le \ell$. In particular, if $k$ is the
first iteration with $T_k \not\succ 0$, then the NPC condition (3.3) holds at $k$.

**Generalization.** The source assumes $\ell \le g$ and $k \le g$. Neither is needed: if
(3.3) fails at $1, \dots, \ell$ then $\ell \le g$ (`MINRES.PosCurvaturePrefix.le_grade`), and the
proof replaces the case analysis of the source by the $A$-orthogonality of the residuals.

"The first iteration with $T_k \not\succ 0$" is `IsLeast {j | ¬ (Lanczos.tridiag _ b j).PosDef} k`.
The proof specializes `MINRES.exists_nonposCurvatureCondition_of_not_posDef` and
`MINRES.nonposCurvatureCondition_of_isLeast`. -/
theorem theorem_3_3 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} :
    (∀ ℓ, ¬ (Lanczos.tridiag (Matrix.toEuclideanLin A) b ℓ).PosDef →
      ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b k) ∧
    (∀ k, IsLeast {j | ¬ (Lanczos.tridiag (Matrix.toEuclideanLin A) b j).PosDef} k →
      MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b k) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  exact ⟨fun ℓ h => MINRES.exists_nonposCurvatureCondition_of_not_posDef hT h,
    fun k hk => MINRES.nonposCurvatureCondition_of_isLeast hT hk⟩

/-- **Lemma 3.4(i)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric
positive semidefinite, let $b \in \mathbb{R}^d$ with grade $g$, and let $k < g$. Then
$T_k \succ 0$.

**Generalization.** The source states $1 \le k \le g - 1$; $T_0$ is the empty matrix.

The proof specializes `Lanczos.posDef_tridiag_of_isPositive_of_lt_grade`, which uses
$\ker A \cap \mathcal{K}_k(A, b) = 0$ for $k < g$ instead of the interlacing argument of the
source. -/
theorem lemma_3_4_i {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : k < Krylov.grade (Matrix.toEuclideanLin A) b) :
    (Lanczos.tridiag (Matrix.toEuclideanLin A) b k).PosDef :=
  Lanczos.posDef_tridiag_of_isPositive_of_lt_grade (Matrix.isPositive_toEuclideanLin_iff.2 hA) hk

/-- **Lemma 3.4(ii)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric
positive semidefinite and $b \in \operatorname{range} A$ with grade $g$. Then $T_g \succ 0$.

The proof specializes `Lanczos.posDef_tridiag_grade_iff_mem_range`. -/
theorem lemma_3_4_ii {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ∈ LinearMap.range (Matrix.toEuclideanLin A)) :
    (Lanczos.tridiag (Matrix.toEuclideanLin A) b
      (Krylov.grade (Matrix.toEuclideanLin A) b)).PosDef :=
  (Lanczos.posDef_tridiag_grade_iff_mem_range (Matrix.isPositive_toEuclideanLin_iff.2 hA)).2 hb

/-- **Lemma 3.4(iii)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric
positive semidefinite and $b \notin \operatorname{range} A$ with grade $g$. Then
$T_g \succeq 0$ is singular, $\gamma^{(2)}_g = 0$, and $r_{g-1}$ is a zero curvature direction:
$$r_{g-1} \ne 0, \qquad \langle r_{g-1}, A r_{g-1}\rangle = 0.$$

Singularity is $\det T_g = 0$. The proof specializes
`Lanczos.posSemidef_tridiag_of_isPositive`, `Lanczos.posDef_tridiag_grade_iff_mem_range`,
`MINRES.gamma2_grade_eq_zero_of_not_mem_range` and
`MINRES.inner_residual_apply_residual_grade_eq_zero`. -/
theorem lemma_3_4_iii {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ∉ LinearMap.range (Matrix.toEuclideanLin A)) :
    (Lanczos.tridiag (Matrix.toEuclideanLin A) b
        (Krylov.grade (Matrix.toEuclideanLin A) b)).PosSemidef ∧
      (Lanczos.tridiag (Matrix.toEuclideanLin A) b
        (Krylov.grade (Matrix.toEuclideanLin A) b)).det = 0 ∧
      MINRES.gamma2 (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) = 0 ∧
      MINRES.residual (Matrix.toEuclideanLin A) b
        (Krylov.grade (Matrix.toEuclideanLin A) b - 1) ≠ 0 ∧
      ⟪MINRES.residual (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
        Matrix.toEuclideanLin A (MINRES.residual (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1))⟫ = 0 := by
  have hP := Matrix.isPositive_toEuclideanLin_iff.2 hA
  have hT := hP.isSymmetric
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  have hg := Krylov.grade_pos_of_ne_zero (Matrix.toEuclideanLin A) b hb0
  have hpsd := Lanczos.posSemidef_tridiag_of_isPositive (b := b) hP
    (Krylov.grade (Matrix.toEuclideanLin A) b)
  refine ⟨hpsd, ?_, MINRES.gamma2_grade_eq_zero_of_not_mem_range hT hb,
    MINRES.residual_ne_zero_of_lt_grade hT (by omega),
    MINRES.inner_residual_apply_residual_grade_eq_zero hT hb⟩
  by_contra h
  exact hb ((Lanczos.posDef_tridiag_grade_iff_mem_range hP).1
    (hpsd.posDef_iff_det_ne_zero.2 h))

/-- The finset of the distinct eigenvalues of a real symmetric matrix $A$ consists exactly of the
eigenvalues of the operator $x \mapsto Ax$. -/
theorem mem_image_eigenvalues_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    μ ∈ Finset.univ.image hA.eigenvalues ↔
      Module.End.HasEigenvalue (Matrix.toEuclideanLin A) μ := by
  rw [hA.hasEigenvalue_toEuclideanLin_iff]
  simp

/-- **Theorem 3.5** of [liu2022minres] (certificate for $A \succeq 0$). Let
$A \in \mathbb{R}^{d \times d}$ be symmetric and $b \in \mathbb{R}^d$, and assume that the grade
$g$ of $b$ equals the number of distinct eigenvalues of $A$. If $A \not\succeq 0$, then
$T_k \not\succ 0$ for some $k \le g$, and the NPC condition (3.3) holds for some $1 \le k \le g$.

The number of distinct eigenvalues is the cardinality of the image of
`Matrix.IsHermitian.eigenvalues`; positive semidefiniteness
$A \succeq 0$ is `Matrix.PosSemidef`. In fact
$T_g \not\succ 0$. The proof specializes `Lanczos.not_posDef_tridiag_grade_of_grade_eq_card`
and `MINRES.exists_nonposCurvatureCondition_of_grade_eq_card`. -/
theorem theorem_3_5 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)}
    (hg : Krylov.grade (Matrix.toEuclideanLin A) b = (Finset.univ.image hA.eigenvalues).card)
    (hpos : ¬ A.PosSemidef) :
    (∃ k, k ≤ Krylov.grade (Matrix.toEuclideanLin A) b ∧
      ¬ (Lanczos.tridiag (Matrix.toEuclideanLin A) b k).PosDef) ∧
    ∃ k, 1 ≤ k ∧ k ≤ Krylov.grade (Matrix.toEuclideanLin A) b ∧
      MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b k := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hP : ¬ (Matrix.toEuclideanLin A).IsPositive := by
    rwa [Matrix.isPositive_toEuclideanLin_iff]
  exact ⟨⟨_, le_rfl, Lanczos.not_posDef_tridiag_grade_of_grade_eq_card hT
      (mem_image_eigenvalues_iff hA) hg hP⟩,
    MINRES.exists_nonposCurvatureCondition_of_grade_eq_card hT (mem_image_eigenvalues_iff hA) hg hP⟩

/-- **Section 3.1** of [liu2022minres], the discussion before Theorem 3.5. Let
$A \in \mathbb{R}^{d \times d}$ be symmetric with eigenvalues $\lambda_1, \dots, \lambda_d$ and
$b \in \mathbb{R}^d$. The grade $g$ of $b$ equals the number of distinct eigenvalues of $A$ if
and only if $b$ has a nonzero projection on the eigenspace of each eigenvalue:
$$g = |\{\lambda_1, \dots, \lambda_d\}| \iff P_{\lambda_i} b \ne 0 \text{ for all } i.$$

$P_\lambda$ is the orthogonal projection `Submodule.starProjection` onto
`Module.End.eigenspace (Matrix.toEuclideanLin A) λ`. The proof specializes
`Lanczos.grade_eq_card_eigenvalues_iff`. -/
theorem grade_eq_card_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℝ (Fin d)) :
    Krylov.grade (Matrix.toEuclideanLin A) b = (Finset.univ.image hA.eigenvalues).card ↔
      ∀ i, (Module.End.eigenspace (Matrix.toEuclideanLin A) (hA.eigenvalues i)).starProjection b ≠
        0 := by
  rw [Lanczos.grade_eq_card_eigenvalues_iff (Matrix.isSymmetric_toEuclideanLin_iff.2 hA)
    (mem_image_eigenvalues_iff hA) b]
  simp

/-- **Remark 3.6** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric. If $b$
is drawn from the uniform distribution on the unit sphere of $\mathbb{R}^d$, then with
probability one the grade of $b$ equals the number of distinct eigenvalues of $A$, the
assumption of Theorem 3.5.

The distribution is `MeasureTheory.Measure.uniformSphere`. For each eigenvalue pick a nonzero
eigenvector $u$; almost surely $\langle u, b\rangle \ne 0$
(`MeasureTheory.Measure.ae_uniformSphere_inner_ne_zero`), so the projection of $b$ on the
eigenspace is nonzero, and `LiuRoostaMINRES.grade_eq_card_iff` applies. -/
theorem remark_3_6 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    ∀ᵐ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
        ∂MeasureTheory.Measure.uniformSphere (EuclideanSpace ℝ (Fin d)),
      Krylov.grade (Matrix.toEuclideanLin A) (b : EuclideanSpace ℝ (Fin d)) =
        (Finset.univ.image hA.eigenvalues).card := by
  have hne : ∀ i, ∃ u ∈ Module.End.eigenspace (Matrix.toEuclideanLin A) (hA.eigenvalues i),
      u ≠ 0 := fun i =>
    ((hA.hasEigenvalue_toEuclideanLin_iff _).2 ⟨i, rfl⟩).exists_hasEigenvector.imp
      fun u hu => ⟨hu.1, hu.2⟩
  choose u hu hu0 using hne
  have hae : ∀ᵐ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      ∂MeasureTheory.Measure.uniformSphere (EuclideanSpace ℝ (Fin d)),
      ∀ i, ⟪u i, (b : EuclideanSpace ℝ (Fin d))⟫ ≠ 0 :=
    MeasureTheory.ae_all_iff.2 fun i => MeasureTheory.Measure.ae_uniformSphere_inner_ne_zero (hu0 i)
  filter_upwards [hae] with b hb
  refine (grade_eq_card_iff hA _).2 fun i hP => hb i ?_
  rw [← Submodule.starProjection_eq_self_iff.2 (hu i), Submodule.inner_starProjection_left_eq_right,
    hP, inner_zero_right]

/-- **Equation (3.4)** of [liu2022minres] and the claim after it. Let
$A \in \mathbb{R}^{d \times d}$ be symmetric, $b \in \mathbb{R}^d$ and $k \in \mathbb{N}$. For
$l \le k$, $p_{(k,l)}$ is the determinant of the trailing $l \times l$ principal submatrix
$T_{(k,l)}$ of $T_k$,
$$p_{(k,l)} = \det T_{(k,l)} = \det\begin{bmatrix}\alpha_{k-l+1} & \beta_{k-l+2} \\
\beta_{k-l+2} & \ddots & \ddots \\ & \ddots & \ddots & \beta_k \\ && \beta_k & \alpha_k
\end{bmatrix};$$
and if the NPC condition (3.3) has not been detected in iterations $1, \dots, k$, then
$p_{(k,l)} > 0$ for $l \le k$.

**Generalization.** The source states $1 \le l \le k \le g$; here $l = 0$ ($p_{(k,0)} = 1$) is
included, and $k \le g$ follows from the hypothesis of the second part.

$p_{(k,l)}$ is `MINRES.p`; the trailing block has the 0-based indices $k - l, \dots, k - 1$. The
proof specializes `MINRES.p_eq_det_submatrix` and `MINRES.PosCurvaturePrefix.p_pos`. -/
theorem eq_3_4 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ} :
    (∀ l, (hl : l ≤ k) → MINRES.p (Matrix.toEuclideanLin A) b k l =
      ((Lanczos.tridiag (Matrix.toEuclideanLin A) b k).submatrix
        (fun i : Fin l => (⟨k - l + i, by omega⟩ : Fin k))
        (fun j : Fin l => (⟨k - l + j, by omega⟩ : Fin k))).det) ∧
    (MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k →
      ∀ l, l ≤ k → 0 < MINRES.p (Matrix.toEuclideanLin A) b k l) :=
  ⟨fun _ hl => MINRES.p_eq_det_submatrix _ b hl,
    fun h _ hl => h.p_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hl⟩

/-- **Section 3.1** of [liu2022minres], the top right $(k-1) \times (k-1)$ block $S_k$ of
$R_k$: for $A \in \mathbb{R}^{d \times d}$, $b \in \mathbb{R}^d$ and $k \in \mathbb{N}$,
$$S_k = \begin{bmatrix}\delta^{(2)}_2 & \epsilon_3 \\ \gamma^{(2)}_2 & \delta^{(2)}_3 &
\epsilon_4 \\ & \gamma^{(2)}_3 & \ddots & \ddots \\ && \ddots & \ddots & \epsilon_k \\
&&& \gamma^{(2)}_{k-1} & \delta^{(2)}_k\end{bmatrix},$$
the submatrix of $R_k$ = `MINRES.rMatrix` on the rows $1, \dots, k - 1$ and the columns
$2, \dots, k$.

It is indexed by `Fin (k - 1)`, 0-based; the entries are `LiuRoostaMINRES.S_apply`. For $k = 0$
it is the empty matrix. -/
noncomputable def S (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ :=
  (MINRES.rMatrix (MINRES.alpha (Matrix.toEuclideanLin A) b)
    (MINRES.beta (Matrix.toEuclideanLin A) b) k).submatrix
    (fun i => ⟨i, by omega⟩) (fun j => ⟨j + 1, by omega⟩)

/-- The entries of $S_k$, 0-based: $\delta^{(2)}_{i+2}$ at $(i, i)$, $\epsilon_{i+3}$ at
$(i, i + 1)$, $\gamma^{(2)}_{i+1}$ at $(i, i - 1)$, and $0$ elsewhere. -/
theorem S_apply (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (i j : Fin (k - 1)) :
    S A b k i j =
      if (j : ℕ) = i then MINRES.delta2 (Matrix.toEuclideanLin A) b (i + 2)
      else if (j : ℕ) = i + 1 then MINRES.epsilon (Matrix.toEuclideanLin A) b (i + 3)
      else if (j : ℕ) + 1 = i then MINRES.gamma2 (Matrix.toEuclideanLin A) b (i + 1) else 0 := by
  simp only [S, Matrix.submatrix_apply, MINRES.rMatrix_apply, RCLike.ofReal_real_eq_id, id]
  split_ifs <;> first | omega | rfl

/-- **Equation (3.5)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$,
$b \in \mathbb{R}^d$ and $l < k$. Then $q_{(k,l)}$ is the determinant of the trailing
$l \times l$ principal submatrix of $S_k$:
$$q_{(k,l)} = \det\begin{bmatrix}\delta^{(2)}_{k-l+1} & \epsilon_{k-l+2} \\
\gamma^{(2)}_{k-l+1} & \ddots & \ddots \\ & \ddots & \ddots & \epsilon_k \\
&& \gamma^{(2)}_{k-1} & \delta^{(2)}_k\end{bmatrix}.$$

**Generalization.** The source states $1 \le l < k \le g$; here $l = 0$ is included and no
bound $k \le g$ is needed.

$q_{(k,l)}$ is `MINRES.q`; the trailing block of $S_k$ has the 0-based indices
$k - 1 - l, \dots, k - 2$. The proof specializes `MINRES.q_eq_det_submatrix_rMatrix`. -/
theorem eq_3_5 (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) {k l : ℕ}
    (hl : l < k) :
    MINRES.q (Matrix.toEuclideanLin A) b k l = ((S A b k).submatrix
      (fun i : Fin l => (⟨k - 1 - l + i, by omega⟩ : Fin (k - 1)))
      (fun j : Fin l => (⟨k - 1 - l + j, by omega⟩ : Fin (k - 1)))).det := by
  rw [MINRES.q_eq_det_submatrix_rMatrix _ b hl]
  congr 1
  ext i j
  simp only [S, Matrix.submatrix_apply]
  congr 2 <;> omega

/-- **Equation (3.6)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$,
$b \in \mathbb{R}^d$ and $k \in \mathbb{N}$. With $q_{(k,0)} = 1$ and $q_{(k,-1)} = 0$, for
$1 \le l \le k - 1$,
$$q_{(k,l)} = \delta^{(2)}_{k-l+1}q_{(k,l-1)} - \gamma^{(2)}_{k-l+1}\epsilon_{k-l+2}q_{(k,l-2)};$$
that is, $q_{(k,0)} = 1$, $q_{(k,1)} = \delta^{(2)}_k$ for $k \ge 2$, and the three-term
recurrence for $2 \le l \le k - 1$.

The term $q_{(k,-1)} = 0$ of the source is not a value of `MINRES.q`; the case $l = 1$ is stated
separately. The proof specializes `MINRES.q_zero`, `MINRES.q_one` and `MINRES.q_add_two`. -/
theorem eq_3_6 (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) {k : ℕ} :
    MINRES.q (Matrix.toEuclideanLin A) b k 0 = 1 ∧
      (2 ≤ k → MINRES.q (Matrix.toEuclideanLin A) b k 1 =
        MINRES.delta2 (Matrix.toEuclideanLin A) b k) ∧
      ∀ l, 2 ≤ l → l ≤ k - 1 → MINRES.q (Matrix.toEuclideanLin A) b k l =
        MINRES.delta2 (Matrix.toEuclideanLin A) b (k - l + 1) *
            MINRES.q (Matrix.toEuclideanLin A) b k (l - 1) -
          MINRES.gamma2 (Matrix.toEuclideanLin A) b (k - l + 1) *
            MINRES.epsilon (Matrix.toEuclideanLin A) b (k - l + 2) *
            MINRES.q (Matrix.toEuclideanLin A) b k (l - 2) := by
  refine ⟨MINRES.q_zero _ b k, fun hk => MINRES.q_one _ b (by omega), fun l hl2 hl => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  rw [MINRES.q_add_two _ b (by omega), show k - m - 1 = k - (m + 2) + 1 by omega,
    show k - m = k - (m + 2) + 2 by omega]
  simp

/-- **Equation (3.7)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$,
$b \in \mathbb{R}^d$ with grade $g$, and $l < k \le g$. Then
$$q_{(k,l)} = \Bigl(\frac{p_{(k,l)}}{\prod_{i=1}^{l}\gamma^{(2)}_{k-i}} + c_{k-l-1}\sum_{i=1}^{l}
\frac{(-1)^{l-i+1}\gamma^{(1)}_{k-i}\,p_{(k,i-1)}}{\prod_{j=1}^{i}\gamma^{(2)}_{k-j}}\Bigr)
\prod_{i=1}^{l}\beta_{k-i+1}.$$

**Generalization.** The source states $1 \le l$; at $l = 0$ both sides are $1$.

The bound $k \le g$ makes the denominators positive (`MINRES.gamma2_pos_of_lt_grade`). The proof
specializes `MINRES.q_eq`, which is the computation (A.2)–(A.9) of the source. -/
theorem eq_3_7 {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)} {k l : ℕ}
    (hl : l < k) (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) :
    MINRES.q (Matrix.toEuclideanLin A) b k l =
      (MINRES.p (Matrix.toEuclideanLin A) b k l /
          ∏ i ∈ Finset.Icc 1 l, MINRES.gamma2 (Matrix.toEuclideanLin A) b (k - i) +
        MINRES.c (Matrix.toEuclideanLin A) b (k - l - 1) *
          ∑ i ∈ Finset.Icc 1 l, (-1) ^ (l - i + 1) *
            MINRES.gamma1 (Matrix.toEuclideanLin A) b (k - i) *
            MINRES.p (Matrix.toEuclideanLin A) b k (i - 1) /
            ∏ j ∈ Finset.Icc 1 i, MINRES.gamma2 (Matrix.toEuclideanLin A) b (k - j)) *
        ∏ i ∈ Finset.Icc 1 l, MINRES.beta (Matrix.toEuclideanLin A) b (k - i + 1) :=
  MINRES.q_eq _ b hl fun _ hj hj' =>
    (MINRES.gamma2_pos_of_lt_grade (by omega) (by omega)).ne'

/-- **Theorem 3.7** of [liu2022minres] as printed, as a proposition: for every $d$, every
symmetric $A \in \mathbb{R}^{d \times d}$ and every $b \ne 0$ with grade $g$, if the NPC condition
(3.3) has not been detected for $2 \le k \le g$, then
$$q_{(k,l)} > 0, \quad 1 \le l < k \le g.$$

**Correction.** The proposition is false: the hypothesis omits the iteration $k = 1$, which the
proof uses (through Theorem 3.3 and Lemma A.1). See `LiuRoostaMINRES.theorem_3_7_counterexample`;
the corrected statement is `LiuRoostaMINRES.theorem_3_7`.

"(3.3) is not detected at $k$" is `¬ MINRES.NonposCurvatureCondition _ b k`, and $q_{(k,l)}$ is
`MINRES.q`. -/
def theorem_3_7_printed : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
    A.IsHermitian → b ≠ 0 →
    (∀ k, 2 ≤ k → k ≤ Krylov.grade (Matrix.toEuclideanLin A) b →
      ¬ MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b k) →
    ∀ k l, 1 ≤ l → l < k → k ≤ Krylov.grade (Matrix.toEuclideanLin A) b →
      0 < MINRES.q (Matrix.toEuclideanLin A) b k l

/-- **Theorem 3.7** of [liu2022minres], counterexample: `LiuRoostaMINRES.theorem_3_7_printed` is
false. Let $d = 2$,
$$A = \begin{bmatrix} -1 & 1 \\ 1 & 0 \end{bmatrix}, \qquad b = e_1.$$
Then $g = 2$, $v_1 = e_1$, $v_2 = e_2$, $\alpha_1 = -1$, $\beta_2 = 1$, $\alpha_2 = 0$, and
$c_1 = -1/\sqrt2$, $s_1 = 1/\sqrt2$. The NPC condition is detected at $k = 1$
($c_0\gamma^{(1)}_1 = 1 \ge 0$) but not at $k = 2$ ($c_1\gamma^{(1)}_2 = c_1 s_1 = -1/2 < 0$),
and $q_{(2,1)} = \delta^{(2)}_2 = c_1 = -1/\sqrt2 < 0$. MINRES continues after the detection
at $k = 1$, as Remark 2.1 allows, so iteration $2$ is reached. -/
theorem theorem_3_7_counterexample : ¬ theorem_3_7_printed := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, 0] with hAdef
  set b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  set T := Matrix.toEuclideanLin A with hTdef
  have hb0 : b ≠ 0 := by simp [b]
  have hβ1 : MINRES.beta T b 1 = 1 := by simp [b]
  have hv1 : MINRES.v T b 1 = b := by
    have := MINRES.eq_beta_one_smul_v_one (𝕜 := ℝ) T b
    rw [hβ1] at this
    simpa using this.symm
  have hTb : T b = WithLp.toLp 2 ![-1, 1] := by
    ext i; fin_cases i <;> simp [T, b, A, Matrix.toEuclideanLin_apply]
  have h0 := MINRES.apply_v (𝕜 := ℝ) (b := b) hT 0
  simp only [zero_add, MINRES.v_zero, smul_zero, RCLike.ofReal_real_eq_id, id, hv1] at h0
  have hin12 : ⟪b, MINRES.v T b 2⟫ = 0 := by
    have := MINRES.inner_v_v_eq_zero (𝕜 := ℝ) T b (i := 1) (j := 2) (by omega)
    rwa [hv1] at this
  have hα1 : MINRES.alpha T b 1 = -1 := by
    have := congrArg (fun x => ⟪b, x⟫) h0
    simp only [inner_add_right, inner_smul_right, hin12, real_inner_self_eq_norm_sq] at this
    rw [hTb] at this
    have hb1 : ‖b‖ = 1 := by simp [b]
    rw [hb1, show ⟪b, (WithLp.toLp 2 ![-1, 1] : EuclideanSpace ℝ (Fin 2))⟫ = -1 by
      simp [b, EuclideanSpace.inner_single_left]] at this
    linarith
  have hw : MINRES.beta T b 2 • MINRES.v T b 2 = EuclideanSpace.single 1 1 := by
    rw [eq_sub_of_add_eq' h0.symm, hTb, hα1]
    ext i; fin_cases i <;> simp [b]
  have hg : Krylov.grade T b = 2 := by
    refine le_antisymm (by simpa using Krylov.grade_le_finrank T b) ?_
    by_contra hlt
    have h1 : Krylov.grade T b = 1 := by
      have := Krylov.grade_pos_of_ne_zero T b hb0; omega
    have hv := MINRES.v_grade_add_one (A := T) (b := b)
    rw [h1] at hv
    rw [hv, smul_zero] at hw
    exact absurd hw.symm (by simp)
  have hβ2pos := MINRES.beta_pos_of_le_grade (A := T) (b := b) (k := 2) (by omega) (by omega)
  have hv2n : ‖MINRES.v T b 2‖ = 1 := by
    have := (MINRES.orthonormal_v (A := T) (b := b)).1 ⟨1, by omega⟩
    simpa using this
  have hβ2 : MINRES.beta T b 2 = 1 := by
    have := congrArg norm hw
    rw [norm_smul, hv2n, Real.norm_of_nonneg hβ2pos.le] at this
    simpa using this
  have hv2 : MINRES.v T b 2 = EuclideanSpace.single 1 1 := by
    rw [hβ2, one_smul] at hw; exact hw
  have h1 := MINRES.apply_v (𝕜 := ℝ) (b := b) hT 1
  simp only [RCLike.ofReal_real_eq_id, id, hv1] at h1
  have hin23 : ⟪MINRES.v T b 2, MINRES.v T b 3⟫ = 0 :=
    MINRES.inner_v_v_eq_zero (𝕜 := ℝ) T b (i := 2) (j := 3) (by omega)
  have hα2 : MINRES.alpha T b 2 = 0 := by
    have := congrArg (fun x => ⟪MINRES.v T b 2, x⟫) h1
    simp only [inner_add_right, inner_smul_right, real_inner_comm b, hin12, hin23,
      real_inner_self_eq_norm_sq, hv2n] at this
    rw [hv2] at this
    have e : ⟪(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)),
        T (EuclideanSpace.single 1 1)⟫ = 0 := by
      simp [T, A, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin_apply]
    rw [e] at this
    linarith
  have hc0 : MINRES.c T b 0 = -1 := by rw [MINRES.c, MINRES.qr_zero]
  have hγ11 : MINRES.gamma1 T b 1 = -1 := by
    rw [MINRES.gamma1, MINRES.qr.gamma1_one]; exact hα1
  have hγ21 := MINRES.gamma2_pos_of_lt_grade (A := T) (b := b) (k := 1) le_rfl (by omega)
  have hc1 : MINRES.c T b 1 < 0 := by
    have := MINRES.c_mul_gamma2 (A := T) (b := b) (t := 0) hγ21.ne'
    rw [hγ11] at this
    nlinarith
  have hs1 := MINRES.s_pos_of_lt_grade (A := T) (b := b) (k := 1) le_rfl (by omega)
  have hδ : MINRES.delta2 T b 2 = MINRES.c T b 1 := by
    have := MINRES.delta2_add_two T b 0
    rw [hc0, hβ2, hα2] at this
    simpa using this
  have hγ12 : MINRES.gamma1 T b 2 = MINRES.s T b 1 := by
    have := MINRES.gamma1_add_two T b 0
    rw [hc0, hβ2, hα2] at this
    simpa using this
  have hq : MINRES.q T b 2 1 < 0 := by
    rw [MINRES.q_one _ b (by omega), hδ]; exact hc1
  have hnpc : ¬ MINRES.NonposCurvatureCondition T b 2 := by
    rw [MINRES.nonposCurvatureCondition_def]
    simp only [show 2 - 1 = 1 from rfl, hγ12, not_le]
    nlinarith
  have := h 2 A b hA hb0 (fun k hk2 hk => by
    change k ≤ Krylov.grade T b at hk
    obtain rfl : k = 2 := by omega
    exact hnpc) 2 1 le_rfl (by omega) hg.ge
  linarith

/-- **Theorem 3.7** of [liu2022minres], corrected. Let $A \in \mathbb{R}^{d \times d}$ be
symmetric and $b \in \mathbb{R}^d$. If the NPC condition (3.3) has not been detected in
iterations $1, \dots, k$, then
$$q_{(k,l)} > 0 \quad \text{for } 0 \le l < k.$$

**Correction.** The source assumes that the NPC condition is not detected for $2 \le k \le g$.
This is not enough: for $A = \begin{bmatrix} -1 & 1 \\ 1 & 0 \end{bmatrix}$ and $b = e_1$ it is
detected at $k = 1$ only, and $q_{(2,1)} = -1/\sqrt2 < 0$
(`LiuRoostaMINRES.theorem_3_7_counterexample`). The hypothesis here includes $k = 1$ and
concerns the iterations up to $k$ only, which is how the proof uses it; it implies $k \le g$.

**Generalization.** The source states $1 \le l$; the case $l = 0$ ($q_{(k,0)} = 1$) is
included.

The proof specializes `MINRES.PosCurvaturePrefix.q_pos`. -/
theorem theorem_3_7 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) {l : ℕ} (hl : l < k) :
    0 < MINRES.q (Matrix.toEuclideanLin A) b k l :=
  h.q_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hl

end LiuRoostaMINRES
