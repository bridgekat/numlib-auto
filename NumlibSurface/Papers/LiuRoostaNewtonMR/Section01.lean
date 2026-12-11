/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.Subspace
import Numlib.Optimization.Optimality.Approximate

/-!
# Liu and Roosta, Section 1: Introduction

This module formalizes the definitions of Section 1 of [liu2023newton]. The paper minimizes a
function $f : \mathbb{R}^d \to \mathbb{R}$ (problem (1)) with gradient $\mathbf{g}(x)$ and Hessian
$\mathbf{H}(x)$. For a symmetric $\mathbf{H}$ and $\mathbf{g} \in \mathbb{R}^d$, the grade of
$\mathbf{g}$ with respect to $\mathbf{H}$ is the positive integer $\mathfrak g$ with
$\dim \mathcal{K}_t(\mathbf{H}, \mathbf{g}) = \min\{t, \mathfrak g\}$ (Definition 1); the library
uses the backbone grade `Krylov.grade` of `Numlib.NumericalLinearAlgebra.Krylov.Subspace` and
proves this characterization from `Krylov.finrank_subspace`. A nonpositive curvature (NPC)
direction is a vector $z \ne 0$ with $\langle z, \mathbf{H} z\rangle \le 0$ (Definition 2), and a
point is $(\varepsilon_g, \varepsilon_H)$-optimal if $\|\mathbf{g}(x)\| \le \varepsilon_g$ and
$\lambda_{\min}(\mathbf{H}(x)) \ge -\varepsilon_H$ (Definition 3), which is the backbone
`Optimization.IsApproxSecondOrder` of `Numlib.Optimization.Optimality.Approximate`.

## Main definitions

* Definition 2, `LiuRoostaNewtonMR.IsNPCDirection`: $z \ne 0$ and
  $\langle z, \mathbf{H} z\rangle \le 0$.
* Definition 3, `LiuRoostaNewtonMR.definition_3`: $\|\mathbf{g}(x)\| \le \varepsilon_g$ and
  $\lambda_{\min}(\mathbf{H}(x)) \ge -\varepsilon_H$.

## Main results

* Definition 1, `LiuRoostaNewtonMR.definition_1`: for $\mathbf{g} \ne 0$ the grade is positive, and
  it is the unique $n$ with $\dim \mathcal{K}_t(\mathbf{H}, \mathbf{g}) = \min\{t, n\}$ for all $t$.

## Conventions

* The space $\mathbb{R}^d$ is a finite-dimensional real inner product space $E$. A matrix
  $\mathbf{H}$ is an operator `H : E →L[ℝ] E`, and the Krylov subspace
  $\mathcal{K}_t(\mathbf{H}, \mathbf{g}) = \operatorname{span}\{\mathbf{g}, \mathbf{H}\mathbf{g},
  \dots, \mathbf{H}^{t-1}\mathbf{g}\}$ is `Krylov.subspace (H : E →ₗ[ℝ] E) g t`.

## Deviations from the source

* **Definition 1** (reading). The grade is also defined, as $0$, for $\mathbf{g} = 0$. See
  `LiuRoostaNewtonMR.definition_1`.
* **Definition 3** (reading). The restriction $(\varepsilon_g, \varepsilon_H) \in (0, 1)^2$ is not
  part of the definition. See `LiuRoostaNewtonMR.definition_3`.
-/

open scoped RealInnerProductSpace

namespace LiuRoostaNewtonMR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Definition 1** of [liu2023newton] (grade of $\mathbf{g}$ with respect to $\mathbf{H}$). Let
`H : E →L[ℝ] E` be an operator on a finite-dimensional real inner product space $E$, let
$\mathbf{g} \in E$ with $\mathbf{g} \ne 0$, and let $\mathfrak g$ be the grade of $\mathbf{g}$ with
respect to $\mathbf{H}$. Then $\mathfrak g$ is a positive integer, and for every $n \in \mathbb{N}$,
$$\dim \mathcal{K}_t(\mathbf{H}, \mathbf{g}) = \min\{t, n\} \text{ for all } t \in \mathbb{N}
  \quad\Longleftrightarrow\quad n = \mathfrak g.$$
In particular $\dim \mathcal{K}_t(\mathbf{H}, \mathbf{g}) = t$ for $t \le \mathfrak g$ and
$= \mathfrak g$ for $t > \mathfrak g$.

**Reading.** The source defines $\mathfrak g$ by this property, for $\mathbf{g} \ne 0$. The library
grade `Krylov.grade (H : E →ₗ[ℝ] E) g` is the dimension of the full Krylov space; it is also
defined for $\mathbf{g} = 0$, where it is $0$.

Symmetry of $\mathbf{H}$ is not needed. The proof specializes `Krylov.finrank_subspace` and
`Krylov.grade_pos_of_ne_zero`. -/
theorem definition_1 (H : E →L[ℝ] E) {g : E} (hg : g ≠ 0) :
    0 < Krylov.grade (H : E →ₗ[ℝ] E) g ∧
      ∀ n : ℕ, (∀ t : ℕ, Module.finrank ℝ (Krylov.subspace (H : E →ₗ[ℝ] E) g t) = min t n) ↔
        n = Krylov.grade (H : E →ₗ[ℝ] E) g := by
  refine ⟨Krylov.grade_pos_of_ne_zero _ _ hg, fun n => ⟨fun h => ?_, fun h t => ?_⟩⟩
  · have h1 := h (max n (Krylov.grade (H : E →ₗ[ℝ] E) g))
    rw [Krylov.finrank_subspace] at h1
    omega
  · rw [h, Krylov.finrank_subspace]

/-- **Definition 2** of [liu2023newton] (nonpositive curvature direction). Let `H : E →L[ℝ] E`. A
vector $\mathbf{z} \in E$ is a **nonpositive curvature (NPC) direction** of $\mathbf{H}$ if
$\mathbf{z} \ne 0$ and
$$\langle \mathbf{z}, \mathbf{H}\mathbf{z}\rangle \le 0.$$ -/
def IsNPCDirection (H : E →L[ℝ] E) (z : E) : Prop :=
  z ≠ 0 ∧ ⟪z, H z⟫ ≤ 0

omit [FiniteDimensional ℝ E] in
/-- A vector $\mathbf{z}$ is an NPC direction of $\mathbf{H}$ (Definition 2 of [liu2023newton]) if
and only if $\mathbf{z} \ne 0$ and $\langle \mathbf{z}, \mathbf{H}\mathbf{z}\rangle \le 0$. -/
theorem isNPCDirection_iff {H : E →L[ℝ] E} {z : E} :
    IsNPCDirection H z ↔ z ≠ 0 ∧ ⟪z, H z⟫ ≤ 0 :=
  Iff.rfl

/-- **Definition 3** of [liu2023newton] ($(\varepsilon_g, \varepsilon_H)$-optimality, (3)). Let
$f : E \to \mathbb{R}$, $x \in E$ and $\varepsilon_g, \varepsilon_H \in \mathbb{R}$. The point
$x$ is an **$(\varepsilon_g, \varepsilon_H)$-optimal solution** of (1) if
$$\|\mathbf{g}(x)\| \le \varepsilon_g, \qquad \lambda_{\min}(\mathbf{H}(x)) \ge
-\varepsilon_H. \tag{3}$$

**Reading.** The source restricts the definition to $(\varepsilon_g, \varepsilon_H) \in
(0, 1) \times (0, 1)$; here the restriction is a hypothesis of the results that use the
definition.

The definition is `Optimization.IsApproxSecondOrder f x εg εH`, which measures the gradient by the
norm of `fderiv ℝ f x`; this norm is $\|\nabla f(x)\|$ (`LiuRoostaNewtonMR.definition_3_iff`). The
least eigenvalue $\lambda_{\min}(\mathbf{H}(x)) = \inf_{\|d\| = 1} \nabla^2 f(x)[d, d]$ is
`minCurvature (iteratedFDeriv ℝ 2 f x)`. -/
def definition_3 (f : E → ℝ) (x : E) (εg εH : ℝ) : Prop :=
  Optimization.IsApproxSecondOrder f x εg εH

/-- The conditions (3) of [liu2023newton] in terms of the gradient: $x$ is
$(\varepsilon_g, \varepsilon_H)$-optimal if and only if $\|\nabla f(x)\| \le \varepsilon_g$ and
$\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H$. -/
theorem definition_3_iff {f : E → ℝ} {x : E} {εg εH : ℝ} :
    definition_3 f x εg εH ↔
      ‖gradient f x‖ ≤ εg ∧ -εH ≤ minCurvature (iteratedFDeriv ℝ 2 f x) := by
  rw [definition_3, Optimization.isApproxSecondOrder_iff, Optimization.norm_gradient_eq]

end LiuRoostaNewtonMR
