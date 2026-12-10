/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Numlib.Optimization.Subproblem.Krylov

/-!
# Gould and Simoncini, Section 1: Introduction

This module formalizes the objects of Section 1 of [gould2020error]. For a symmetric matrix
$H \in \mathbb{R}^{n \times n}$ and a vector $g \in \mathbb{R}^n$, the paper studies the
**trust-region subproblem** (1.1), which minimizes $q(x) = g^T x + \frac12 x^T H x$ over
$\|x\| \le \delta$, and the **regularization subproblem** (1.2), which minimizes
$q^R(x, \sigma, p) = q(x) + \frac{\sigma}{p} \|x\|^p$ over $\mathbb{R}^n$. The Krylov methods GLTR
and GLRT generate the minimizers (1.4) and (1.5) of these problems over the Krylov spaces
$\mathcal{K}_k = \operatorname{span}\{H^i g\}_{i=0}^{k-1}$. Their accuracy is measured by the
norm (1.3) of the gradient $g + H x + \mu x$ of the Lagrangian.

Every object is the corresponding backbone object for the operator $x \mapsto H x$ on
`EuclideanSpace ℝ (Fin n)`: the models `Subproblem.quadModel` and `Subproblem.regModel` of
`Numlib.Optimization.Subproblem.Model`, and the Krylov subspaces `Krylov.subspace` of
`Numlib.NumericalLinearAlgebra.Krylov.Subspace`. The existence of the Krylov
iterates follows from the existence theorems of `Numlib.Optimization.Subproblem.TrustRegion` and
`Numlib.Optimization.Subproblem.Regularization`, applied to the data compressed to
$\mathcal{K}_k$ (`Numlib.Optimization.Subproblem.Krylov`).

## Main definitions

* Equation (1.1), `GouldSimoncini.q`: the quadratic objective $q(x) = g^T x + \frac12 x^T H x$.
* Equation (1.1), `GouldSimoncini.IsTrustRegionSolution`: $x$ solves the trust-region
  subproblem.
* Equation (1.2), `GouldSimoncini.qR`: the regularized objective
  $q^R(x, \sigma, p) = q(x) + \frac{\sigma}{p} \|x\|^p$.
* Equation (1.2), `GouldSimoncini.IsRegularizationSolution`: $x$ solves the regularization
  subproblem.
* Equation (1.3), `GouldSimoncini.lagrangianGradient`: the gradient $g + H x + \mu x$ of the
  Lagrangian.
* Section 1, `GouldSimoncini.krylovSpace`: the Krylov space
  $\mathcal{K}_k = \mathcal{K}(H, g, k)$.
* Equation (1.4), `GouldSimoncini.IsKrylovTrustRegionIterate`: $x_k$ is a GLTR iterate.
* Equation (1.5), `GouldSimoncini.IsKrylovRegularizationIterate`: $x_k$ is a GLRT iterate.

## Main results

* Equations (1.1)–(1.2), `GouldSimoncini.q_eq_quadModel` and `GouldSimoncini.qR_eq_regModel`:
  the objectives are the backbone models of the operator $x \mapsto H x$.
* Section 1, `GouldSimoncini.lagrangianGradient_eq_gradient_qR`: for symmetric $H$ and $p > 1$,
  $\nabla_x q^R(x, \sigma, p) = g + H x + \mu x$ with $\mu = \sigma \|x\|^{p-2}$.
* Equations (1.4)–(1.5), `GouldSimoncini.exists_isKrylovTrustRegionIterate` and
  `GouldSimoncini.exists_isKrylovRegularizationIterate`: the Krylov iterates exist.

## Conventions

* Vectors are elements of `EuclideanSpace ℝ (Fin n)`, and $\|\cdot\|$ is the Euclidean norm. The
  inner product $\langle x, y \rangle$ is $x^T y$.
* The matrix $H$ acts on vectors through `Matrix.toEuclideanCLM`; the notation $\hat H$ below
  stands for this operator. For a symmetric matrix it is a symmetric operator
  (`GouldSimoncini.isSymmetric_toEuclideanCLM`).
* The definitions do not assume the standing hypotheses of the paper ($H$ symmetric,
  $\delta > 0$, $\sigma > 0$, $p > 2$); the theorems state the ones they use.

## Implementation notes

* The power $\|x\|^p$ is `Real.rpow`.
* A Krylov iterate is any minimizer over $\mathcal{K}_k$; the paper's "$\arg\min$" does not
  presuppose uniqueness, and the iterates are described by predicates.

## Deviations from the source

* **Section 1, the gradient of $q^R$** (generalization). The formula
  $\nabla_x q^R = g + H x + \sigma \|x\|^{p-2} x$ holds for every real $\sigma$ and every $p > 1$.
  See `GouldSimoncini.lagrangianGradient_eq_gradient_qR`.
-/

open Metric Set
open scoped RealInnerProductSpace Krylov

noncomputable section

namespace GouldSimoncini

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}

/-- The operator $\hat H : x \mapsto H x$ of a matrix $H$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥ" => (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- For a symmetric matrix $H \in \mathbb{R}^{n \times n}$, the operator $x \mapsto H x$ on
$\mathbb{R}^n$ is symmetric. -/
theorem isSymmetric_toEuclideanCLM (hH : H.IsHermitian) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hH

/-! ### The subproblems (1.1) and (1.2) -/

section Objectives

variable (g H)

/-- **Equation (1.1)** of [gould2020error], the objective. For $g \in \mathbb{R}^n$ and
$H \in \mathbb{R}^{n \times n}$, the **quadratic objective** is
$$q(x) = g^T x + \tfrac12 x^T H x.$$

The products are inner products of `EuclideanSpace ℝ (Fin n)`, and $H x$ is
`Matrix.toEuclideanCLM H x`. The definition is the backbone model `Subproblem.quadModel` of this
operator (`GouldSimoncini.q_eq_quadModel`). -/
def q (x : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪g, x⟫ + 1 / 2 * ⟪x, Ĥ x⟫

/-- **Equation (1.2)** of [gould2020error], the objective. For $g \in \mathbb{R}^n$,
$H \in \mathbb{R}^{n \times n}$ and real $\sigma$, $p$, the **regularized objective** is
$$q^R(x, \sigma, p) = q(x) + \frac{\sigma}{p} \|x\|^p.$$

The power is `Real.rpow`. The paper takes $\sigma > 0$ and $p > 2$; the definition does not
assume them. -/
def qR (σ p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := q g H x + σ / p * ‖x‖ ^ p

/-- **Equation (1.1)** of [gould2020error], identification with the backbone. The
objective $q$ is the quadratic model `Subproblem.quadModel` of $g$ and the operator
$\hat H : x \mapsto H x$. -/
theorem q_eq_quadModel (x : EuclideanSpace ℝ (Fin n)) : q g H x = Subproblem.quadModel g Ĥ x :=
  rfl

/-- **Equation (1.2)** of [gould2020error], identification with the backbone. The
regularized objective $q^R(\cdot, \sigma, p)$ is the regularized model
`Subproblem.regModel` of $g$ and the operator $\hat H : x \mapsto H x$. -/
theorem qR_eq_regModel (σ p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    qR g H σ p x = Subproblem.regModel g Ĥ σ p x :=
  rfl

/-- **Equation (1.1)** of [gould2020error], the solutions. For $\delta \in \mathbb{R}$, a vector
$x$ **solves the trust-region subproblem**
$$\min_{x \in \mathbb{R}^n} q(x) \quad \text{subject to} \quad \|x\| \le \delta$$
if $\|x\| \le \delta$ and $q(x) \le q(y)$ for every $y$ with $\|y\| \le \delta$. -/
structure IsTrustRegionSolution (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The vector is feasible: $\|x\| \le \delta$. -/
  norm_le : ‖x‖ ≤ δ
  /-- The vector minimizes $q$ over the feasible set. -/
  le : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ δ → q g H x ≤ q g H y

/-- **Equation (1.2)** of [gould2020error], the solutions. For real $\sigma$ and $p$, a vector $x$
**solves the regularization subproblem** if $q^R(x, \sigma, p) \le q^R(y, \sigma, p)$ for every
$y \in \mathbb{R}^n$. -/
def IsRegularizationSolution (σ p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n), qR g H σ p x ≤ qR g H σ p y

variable {g H}

/-- A vector solves the trust-region subproblem (1.1) if and only if it is feasible and minimizes
the backbone model `Subproblem.quadModel` of $\hat H$ over the closed ball of radius $\delta$. -/
theorem isTrustRegionSolution_iff {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsTrustRegionSolution g H δ x ↔
      ‖x‖ ≤ δ ∧ IsMinOn (Subproblem.quadModel g Ĥ) (closedBall 0 δ) x := by
  refine ⟨fun h => ⟨h.norm_le, fun y hy => h.le y (mem_closedBall_zero_iff.1 hy)⟩,
    fun h => ⟨h.1, fun y hy => h.2 (mem_closedBall_zero_iff.2 hy)⟩⟩

/-- A vector solves the regularization subproblem (1.2) if and only if it is a global minimizer of
the backbone model `Subproblem.regModel` of $\hat H$. -/
theorem isRegularizationSolution_iff {σ p : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsRegularizationSolution g H σ p x ↔ IsMinOn (Subproblem.regModel g Ĥ σ p) univ x :=
  ⟨fun h y _ => h y, fun h y => h (mem_univ y)⟩

end Objectives

/-! ### The gradient of the Lagrangian (1.3) -/

section Gradient

variable (g H)

/-- **Equation (1.3)** of [gould2020error], the residual. For a multiplier $\mu \in \mathbb{R}$,
the **gradient of the Lagrangian** at $x$ is
$$g + H x + \mu x.$$
The test (1.3) of the paper is $\|g + H x + \mu x\| \le \epsilon$. The same vector is the
residual (3.14), and for $\mu = \sigma \|x\|^{p-2}$ it is the gradient of $q^R(\cdot, \sigma, p)$
(`GouldSimoncini.lagrangianGradient_eq_gradient_qR`). -/
def lagrangianGradient (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  g + Ĥ x + μ • x

/-- The gradient of the Lagrangian is $g + H x + \mu x$, by definition. -/
theorem lagrangianGradient_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianGradient g H μ x = g + Ĥ x + μ • x :=
  rfl

variable {g H}

/-- The gradient of the Lagrangian vanishes if and only if $x$ solves the shifted system
$(H + \mu I) x = -g$ of the backbone. -/
theorem lagrangianGradient_eq_zero_iff {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    lagrangianGradient g H μ x = 0 ↔
      (Ĥ + μ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) x = -g := by
  rw [lagrangianGradient_def, add_apply, smul_apply, one_apply_eq_self, eq_neg_iff_add_eq_zero,
    show g + Ĥ x + μ • x = Ĥ x + μ • x + g by abel]

/-- **Section 1** of [gould2020error], the gradient of $q^R$. Let $H \in \mathbb{R}^{n \times n}$
be symmetric, let $\sigma \in \mathbb{R}$ and $p > 1$. Then at every $x \in \mathbb{R}^n$
$$\nabla_x q^R(x, \sigma, p) = g + H x + \mu x, \qquad \mu = \sigma \|x\|^{p-2}.$$

**Generalization.** The paper assumes $\sigma > 0$ and $p > 2$. The formula holds for every real
$\sigma$ and every $p > 1$; at $x = 0$ the term $\mu x$ is $0$.

The proof specializes `Subproblem.hasGradientAt_regModel`. -/
theorem lagrangianGradient_eq_gradient_qR (hH : H.IsHermitian) (σ : ℝ) {p : ℝ} (hp : 1 < p)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (qR g H σ p) (lagrangianGradient g H (σ * ‖x‖ ^ (p - 2)) x) x :=
  Subproblem.hasGradientAt_regModel (isSymmetric_toEuclideanCLM hH) σ hp x

end Gradient

/-! ### Krylov spaces and the Krylov iterates (1.4) and (1.5) -/

section Krylov

variable (g H)

/-- **Section 1** of [gould2020error], the Krylov spaces. For $k \in \mathbb{N}$, the **Krylov
space** is
$$\mathcal{K}_k = \mathcal{K}(H, g, k) = \operatorname{span}\{H^i g\}_{i=0}^{k-1}.$$
In particular $\mathcal{K}_0 = \{0\}$.

The definition is `Krylov.subspace` of the linear map $x \mapsto H x$ (`Matrix.toEuclideanLin H`,
written as the coercion of `Matrix.toEuclideanCLM H` so that the backbone lemmas apply
verbatim). -/
abbrev krylovSpace (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  𝒦[(Ĥ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)), g] k

/-- **Equation (1.4)** of [gould2020error]. For $\delta \in \mathbb{R}$ and $k \in \mathbb{N}$, a
vector $x_k$ is a **GLTR iterate**, that is,
$$x_k = \arg\min_{x \in \mathcal{K}_k} q(x) \quad \text{subject to} \quad \|x\| \le \delta,$$
if $x_k \in \mathcal{K}_k$, $\|x_k\| \le \delta$, and $q(x_k) \le q(x)$ for every
$x \in \mathcal{K}_k$ with $\|x\| \le \delta$. -/
structure IsKrylovTrustRegionIterate (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The iterate lies in the Krylov space $\mathcal{K}_k$. -/
  mem : x ∈ krylovSpace g H k
  /-- The iterate is feasible: $\|x_k\| \le \delta$. -/
  norm_le : ‖x‖ ≤ δ
  /-- The iterate minimizes $q$ over the feasible part of $\mathcal{K}_k$. -/
  le : ∀ y ∈ krylovSpace g H k, ‖y‖ ≤ δ → q g H x ≤ q g H y

/-- **Equation (1.5)** of [gould2020error]. For real $\sigma$, $p$ and $k \in \mathbb{N}$, a vector
$x_k$ is a **GLRT iterate**, that is,
$$x_k = \arg\min_{x \in \mathcal{K}_k} q^R(x, \sigma, p),$$
if $x_k \in \mathcal{K}_k$ and $q^R(x_k, \sigma, p) \le q^R(x, \sigma, p)$ for every
$x \in \mathcal{K}_k$. -/
structure IsKrylovRegularizationIterate (σ p : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Prop where
  /-- The iterate lies in the Krylov space $\mathcal{K}_k$. -/
  mem : x ∈ krylovSpace g H k
  /-- The iterate minimizes $q^R$ over $\mathcal{K}_k$. -/
  le : ∀ y ∈ krylovSpace g H k, qR g H σ p x ≤ qR g H σ p y

variable {g H}

/-- A vector is a GLTR iterate (1.4) if and only if it lies in $\mathcal{K}_k$, is feasible, and
minimizes `Subproblem.quadModel` of $\hat H$ over $\mathcal{K}_k \cap \{\|x\| \le \delta\}$. -/
theorem isKrylovTrustRegionIterate_iff_isMinOn {δ : ℝ} {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    IsKrylovTrustRegionIterate g H δ k x ↔ x ∈ krylovSpace g H k ∧ ‖x‖ ≤ δ ∧
      IsMinOn (Subproblem.quadModel g Ĥ) ((krylovSpace g H k : Set _) ∩ closedBall 0 δ) x := by
  refine ⟨fun h => ⟨h.mem, h.norm_le, fun y hy => h.le y hy.1 (mem_closedBall_zero_iff.1 hy.2)⟩,
    fun h => ⟨h.1, h.2.1, fun y hy hyδ => h.2.2 ⟨hy, mem_closedBall_zero_iff.2 hyδ⟩⟩⟩

/-- A vector is a GLRT iterate (1.5) if and only if it lies in $\mathcal{K}_k$ and minimizes
`Subproblem.regModel` of $\hat H$ over $\mathcal{K}_k$. -/
theorem isKrylovRegularizationIterate_iff_isMinOn {σ p : ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsKrylovRegularizationIterate g H σ p k x ↔ x ∈ krylovSpace g H k ∧
      IsMinOn (Subproblem.regModel g Ĥ σ p) (krylovSpace g H k : Set _) x :=
  ⟨fun h => ⟨h.mem, fun y hy => h.le y hy⟩, fun h => ⟨h.1, fun _ hy => h.2 hy⟩⟩

/-- **Equation (1.4)** of [gould2020error], existence. For every $\delta \ge 0$ and every
$k \in \mathbb{N}$ there is a GLTR iterate $x_k$.

The source assumes $H$ symmetric and $\delta > 0$ throughout; the existence holds for every
$H$ and every $\delta \ge 0$. The proof applies `Subproblem.exists_isMinOn_closedBall` to
the data compressed to $\mathcal{K}_k$ (`Subproblem.isMinOn_subspace_iff_compression`). -/
theorem exists_isKrylovTrustRegionIterate {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    ∃ x, IsKrylovTrustRegionIterate g H δ k x := by
  set K := krylovSpace g H k
  obtain ⟨y, hyδ, hy⟩ := Subproblem.exists_isMinOn_closedBall (K.orthogonalProjectionOnto g)
    (Subproblem.compressionL Ĥ K) hδ
  refine ⟨y, isKrylovTrustRegionIterate_iff_isMinOn.2 ⟨y.2, hyδ, ?_⟩⟩
  exact (Subproblem.isMinOn_subspace_iff_compression y.2).2 hy

/-- **Equation (1.5)** of [gould2020error], existence. For every $\sigma > 0$, $p > 2$ and
$k \in \mathbb{N}$ there is a GLRT iterate $x_k$.

The matrix $H$ need not be symmetric. The proof applies `Subproblem.exists_isMinOn_regModel` to the
data compressed to $\mathcal{K}_k$ (`Subproblem.isMinOn_regModel_subspace_iff_compression`). -/
theorem exists_isKrylovRegularizationIterate {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) (k : ℕ) :
    ∃ x, IsKrylovRegularizationIterate g H σ p k x := by
  set K := krylovSpace g H k
  obtain ⟨y, hy⟩ := Subproblem.exists_isMinOn_regModel (K.orthogonalProjectionOnto g)
    (Subproblem.compressionL Ĥ K) hσ hp
  refine ⟨y, isKrylovRegularizationIterate_iff_isMinOn.2 ⟨y.2, ?_⟩⟩
  exact (Subproblem.isMinOn_regModel_subspace_iff_compression y.2).2 hy

end Krylov

end GouldSimoncini
