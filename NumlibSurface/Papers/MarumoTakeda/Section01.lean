/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Optimality.Approximate

/-!
# Marumo and Takeda, Section 1: Introduction

This module formalizes the setting of Section 1 of [marumo2024parameter]. The paper minimizes a
function $f : \mathbb{R}^d \to \mathbb{R}$ that is bounded below and satisfies Assumption 1.1: the
gradient $\nabla f$ is $L_f$-Lipschitz and the Hessian $\nabla^2 f$ is $M_f$-Lipschitz. A point
$x$ is $\varepsilon$-stationary if $\|\nabla f(x)\| \le \varepsilon$. The module fixes this
vocabulary for the later modules and connects $\varepsilon$-stationarity with the backbone notion
`Optimization.IsApproxFirstOrder` of `Numlib.Optimization.Optimality.Approximate`.

## Main definitions

* Assumption 1.1(a), `MarumoTakeda.Assumption_1_1_a`: $f$ is differentiable and $\nabla f$ is
  $L_f$-Lipschitz, with $L_f > 0$.
* Assumption 1.1(b), `MarumoTakeda.Assumption_1_1_b`: $f$ is twice differentiable and $\nabla^2 f$
  is $M_f$-Lipschitz in the operator norm, with $M_f > 0$.
* Assumption 1.1, `MarumoTakeda.Assumption_1_1`: both parts together.
* Section 1, `MarumoTakeda.IsEpsStationary`: $x$ is an $\varepsilon$-stationary point,
  $\|\nabla f(x)\| \le \varepsilon$.

## Main results

* Section 1, `MarumoTakeda.isEpsStationary_iff_isApproxFirstOrder`: $\varepsilon$-stationarity is
  the backbone notion of an $\varepsilon$-approximate first-order minimizer.

## Conventions

* The space $\mathbb{R}^d$ is `EuclideanSpace ℝ (Fin d)`, the gradient $\nabla f$ is
  `gradient f`, and the Hessian $\nabla^2 f(x)$ is `Optimization.hessianOperator f x`, which is
  `fderiv ℝ (gradient f) x`. Its operator norm is the largest singular value of the Hessian matrix,
  as in the Notation paragraph of the paper.
* Boundedness below of $f$ is `BddBelow (Set.range f)`, a hypothesis of the results that need it.

## Implementation notes

* The paper presupposes that $\nabla^2 f$ exists. Assumption 1.1(b) therefore includes the
  differentiability of $f$ and of $\nabla f$.
-/

namespace MarumoTakeda

variable {d : ℕ}

/-- **Assumption 1.1(a)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ and
$L_f \in \mathbb{R}$. The function $f$ satisfies Assumption 1.1(a) with the constant $L_f$ if
$L_f > 0$, $f$ is differentiable, and
$$\|\nabla f(x) - \nabla f(y)\| \le L_f \|x - y\| \quad \text{for all } x, y \in \mathbb{R}^d.$$

The paper presupposes the differentiability of $f$; here it is the field `differentiable`. -/
structure Assumption_1_1_a (f : EuclideanSpace ℝ (Fin d) → ℝ) (Lf : ℝ) : Prop where
  /-- The constant $L_f$ is positive. -/
  pos : 0 < Lf
  /-- The function $f$ is differentiable. -/
  differentiable : Differentiable ℝ f
  /-- The gradient $\nabla f$ is $L_f$-Lipschitz. -/
  lipschitz : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖

/-- **Assumption 1.1(b)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ and
$M_f \in \mathbb{R}$. The function $f$ satisfies Assumption 1.1(b) with the constant $M_f$ if
$M_f > 0$, $f$ and $\nabla f$ are differentiable, and
$$\|\nabla^2 f(x) - \nabla^2 f(y)\| \le M_f \|x - y\| \quad \text{for all } x, y \in \mathbb{R}^d,$$
where $\|\cdot\|$ is the operator norm.

The Hessian $\nabla^2 f(x)$ is `Optimization.hessianOperator f x`, the derivative of `gradient f`
at $x$. The paper presupposes that the Hessian exists; here this is the two differentiability
fields. With a Lipschitz Hessian they make $f$ twice continuously differentiable. -/
structure Assumption_1_1_b (f : EuclideanSpace ℝ (Fin d) → ℝ) (Mf : ℝ) : Prop where
  /-- The constant $M_f$ is positive. -/
  pos : 0 < Mf
  /-- The function $f$ is differentiable. -/
  differentiable : Differentiable ℝ f
  /-- The gradient $\nabla f$ is differentiable. -/
  differentiable_gradient : Differentiable ℝ (gradient f)
  /-- The Hessian $\nabla^2 f$ is $M_f$-Lipschitz in the operator norm. -/
  lipschitz : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
    Mf * ‖x - y‖

/-- **Assumption 1.1** of [marumo2024parameter]. A function $f : \mathbb{R}^d \to \mathbb{R}$
satisfies Assumption 1.1 with the constants $L_f$ and $M_f$ if it satisfies Assumption 1.1(a)
with $L_f$ and Assumption 1.1(b) with $M_f$: both constants are positive, $\nabla f$ is
$L_f$-Lipschitz and $\nabla^2 f$ is $M_f$-Lipschitz. -/
structure Assumption_1_1 (f : EuclideanSpace ℝ (Fin d) → ℝ) (Lf Mf : ℝ) : Prop where
  /-- Assumption 1.1(a) with the constant $L_f$. -/
  a : Assumption_1_1_a f Lf
  /-- Assumption 1.1(b) with the constant $M_f$. -/
  b : Assumption_1_1_b f Mf

/-- **Section 1** of [marumo2024parameter], definition of an $\varepsilon$-stationary point. Let
$f : \mathbb{R}^d \to \mathbb{R}$, $x \in \mathbb{R}^d$ and $\varepsilon \in \mathbb{R}$. The point
$x$ is **$\varepsilon$-stationary** for $f$ if $\|\nabla f(x)\| \le \varepsilon$. -/
def IsEpsStationary (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Prop :=
  ‖gradient f x‖ ≤ ε

/-- A point $x \in \mathbb{R}^d$ is $\varepsilon$-stationary for $f$ if and only if it is an
$\varepsilon$-approximate first-order minimizer of $f$ in the sense of
`Optimization.IsApproxFirstOrder`, that is, $\|Df(x)\| \le \varepsilon$. -/
theorem isEpsStationary_iff_isApproxFirstOrder {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    IsEpsStationary f x ε ↔ Optimization.IsApproxFirstOrder f x ε :=
  Optimization.isApproxFirstOrder_iff_norm_gradient.symm

end MarumoTakeda
