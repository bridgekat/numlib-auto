/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.NewtonMR.Basic

/-!
# Liu and Roosta, Section 1.2: Assumptions on the objective function

This module formalizes Section 1.2 of [liu2021convergence]: Assumptions 1–4 on the objective
$f : \mathbb{R}^d \to \mathbb{R}$, the classical smoothness conditions (1.4), the claim that (1.4)
implies Assumption 2, the equivalence of (1.6) and (1.7), and Lemma 1.1. Write
$g(x) = \nabla f(x)$ and $H(x)$ for the Hessian. The assumptions are: $f$ is twice differentiable
(Assumption 1); the product $H g$ is Lipschitz on the sublevel set of $\|g\|$ (moral smoothness,
Assumption 2, (1.5)); $\|H(x) p\| \ge \gamma \|p\|$ on $\operatorname{range} H(x)$
(pseudoinverse regularity, Assumption 3, (1.6)); and the gradient is not almost orthogonal to
$\operatorname{range} H(x)$ (the gradient–Hessian null-space property, Assumption 4, (1.8)). The
statements specialize `Numlib.Optimization.NewtonMR.Basic`.

## Main definitions

* Assumption 1, `LiuRoostaInexactNewtonMR.Assumption1`: $f$ and $\nabla f$ are differentiable.
* (1.4a), `LiuRoostaInexactNewtonMR.eq_1_4a`: $\nabla f$ is $L_g$-Lipschitz.
* (1.4b), `LiuRoostaInexactNewtonMR.eq_1_4b`: the Hessian is $L_H$-Lipschitz.
* Assumption 2, `LiuRoostaInexactNewtonMR.Assumption2`: moral smoothness (1.5) at every $x_0$.
* Assumption 3, `LiuRoostaInexactNewtonMR.Assumption3`: pseudoinverse regularity (1.6).
* Assumption 4, `LiuRoostaInexactNewtonMR.Assumption4`: the null-space property (1.8).

## Main results

* Assumption 1, `LiuRoostaInexactNewtonMR.Assumption1.isSymmetric`: the Hessian is symmetric.
* §1.2, `LiuRoostaInexactNewtonMR.assumption2_of_eq_1_4`: (1.4) implies Assumption 2.
* §3.3, `LiuRoostaInexactNewtonMR.assumption2_of_eq_1_4_const`: for $L_g > 0$, with the constant
  $L(x_0) = L_g^2 + L_H \|g(x_0)\|$.
* (1.7), `LiuRoostaInexactNewtonMR.eq_1_7`: (1.6) is equivalent to $\|H(x)^\dagger\| \le 1/\gamma$.
* Lemma 1.1, `LiuRoostaInexactNewtonMR.lemma_1_1`: $\|P g\|^2 \ge \nu \|g\|^2$ and
  $\|g - P g\|^2 \le (1 - \nu) \|g\|^2$.

## Conventions

* $\mathbb{R}^d$ is a finite-dimensional real inner product space $E$; $g$ is `gradient f` and $H$
  is `Optimization.hessianOperator f`.
* The orthonormal bases $U$, $U_\perp$ of $\operatorname{range} H(x)$ and its orthogonal
  complement in Assumption 4 are replaced by the orthogonal projection $P$ onto
  $\operatorname{range} H(x)$ (`NewtonMR.rangeProj`): $\|U^\top g\| = \|P g\|$ and
  $\|U_\perp^\top g\| = \|g - P g\|$.

## Deviations from the source

* Assumption 1 (reading). "Twice differentiable" is: $f$ and $\nabla f$ are differentiable
  everywhere. The second derivatives may be discontinuous, as in the source.
* §1.2, (1.4) implies Assumption 2 (generalization). No differentiability is needed.
* §3.3, the constant $L(x_0) = L_g^2 + L_H\|g(x_0)\|$ (reading). It is stated for $L_g > 0$, as
  in §3.3, where strong convexity gives $L_g > 0$; for $L_g = 0$ it can vanish.
-/

open scoped RealInnerProductSpace

namespace LiuRoostaInexactNewtonMR

open Optimization (hessianOperator)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ}

/-- **Assumption 1** of [liu2021convergence] (differentiability). The function
$f : E \to \mathbb{R}$ is twice differentiable: $f$ is differentiable and its gradient $\nabla f$
is differentiable at every point.

**Reading.** The source says "twice differentiable" without further qualification; it is read as
differentiability of $f$ and of $\nabla f$ everywhere. The second derivatives may be
discontinuous, as the source allows. -/
structure Assumption1 (f : E → ℝ) : Prop where
  /-- The function is differentiable. -/
  differentiable : Differentiable ℝ f
  /-- The gradient is differentiable. -/
  differentiable_gradient : Differentiable ℝ (gradient f)

/-- **Symmetry of the Hessian** (the remark after Assumption 1 of [liu2021convergence]): under
Assumption 1 the Hessian $H(x)$ is symmetric at every $x$, by the equality of crossed partials. -/
theorem Assumption1.isSymmetric (h : Assumption1 f) (x : E) :
    (hessianOperator f x : E →ₗ[ℝ] E).IsSymmetric :=
  Optimization.hessianOperator_isSymmetric_of_differentiable
    (Filter.Eventually.of_forall h.differentiable) (h.differentiable_gradient x)

/-- **(1.4a)** of [liu2021convergence]: the gradient is Lipschitz with constant $L_g \ge 0$,
$$\|g(x) - g(y)\| \le L_g \|x - y\| \qquad \text{for all } x, y .$$
-/
def eq_1_4a (f : E → ℝ) (Lg : ℝ) : Prop :=
  0 ≤ Lg ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖

/-- **(1.4b)** of [liu2021convergence]: the Hessian is Lipschitz with constant $L_H \ge 0$ in the
operator norm,
$$\|H(x) - H(y)\| \le L_H \|x - y\| \qquad \text{for all } x, y .$$
-/
def eq_1_4b (f : E → ℝ) (LH : ℝ) : Prop :=
  0 ≤ LH ∧ ∀ x y, ‖hessianOperator f x - hessianOperator f y‖ ≤ LH * ‖x - y‖

/-- **Assumption 2** of [liu2021convergence] (moral smoothness). For every $x_0$ the constant
$L(x_0)$ is positive and (1.5) holds:
$$\|H(y) g(y) - H(x) g(x)\| \le L(x_0) \|y - x\| \qquad
  \text{for all } x \in \mathcal{X}_0,\ y \in E,$$
where $\mathcal{X}_0 = \{x : \|g(x)\| \le \|g(x_0)\|\}$ (`NewtonMR.IsMorallySmooth`). The constant
is a function `L : E → ℝ` of the base point. -/
def Assumption2 (f : E → ℝ) (L : E → ℝ) : Prop :=
  ∀ x₀, 0 < L x₀ ∧ NewtonMR.IsMorallySmooth f x₀ (L x₀)

/-- **(1.4) implies Assumption 2** (§1.2 of [liu2021convergence]). If the gradient is
$L_g$-Lipschitz, (1.4a), and the Hessian is $L_H$-Lipschitz, (1.4b), then Assumption 2 holds for
some constant $L(x_0)$; for instance $L(x_0) = L_g^2 + L_H\|g(x_0)\| + 1$.

**Generalization.** The source assumes Assumption 1 as well; no differentiability is needed. -/
theorem assumption2_of_eq_1_4 {Lg LH : ℝ} (ha : eq_1_4a f Lg) (hb : eq_1_4b f LH) :
    ∃ L, Assumption2 f L :=
  ⟨fun x₀ => Lg ^ 2 + LH * ‖gradient f x₀‖ + 1, fun x₀ =>
    ⟨by have := hb.1; positivity,
      (NewtonMR.isMorallySmooth_of_lipschitz ha.1 ha.2 hb.2 x₀).mono (by linarith)⟩⟩

/-- **The constant of (1.4) in Assumption 2** (§3.3 of [liu2021convergence], quoting Lemma 1 of
[roosta2022newton]). If the gradient is $L_g$-Lipschitz with $L_g > 0$, (1.4a), and the Hessian
is $L_H$-Lipschitz, (1.4b), then Assumption 2 holds with
$$L(x_0) = L_g^2 + L_H \|g(x_0)\| .$$

**Reading.** The source quotes this constant in §3.3, where $f$ is strongly convex, so that
$L_g > 0$ (`LiuRoostaInexactNewtonMR.StronglyConvex.le_of_eq_1_4a`). The hypothesis $L_g > 0$
makes the constant positive, as Assumption 2 requires; for an affine $f$ with $L_g = L_H = 0$ it
vanishes.

**Generalization.** No differentiability is needed. -/
theorem assumption2_of_eq_1_4_const {Lg LH : ℝ} (ha : eq_1_4a f Lg) (hb : eq_1_4b f LH)
    (hLg : 0 < Lg) : Assumption2 f fun x₀ => Lg ^ 2 + LH * ‖gradient f x₀‖ :=
  fun x₀ => ⟨by have := hb.1; positivity,
    NewtonMR.isMorallySmooth_of_lipschitz ha.1 ha.2 hb.2 x₀⟩

/-- **Assumption 3** of [liu2021convergence] (pseudoinverse regularity). The constant $\gamma$ is
positive and (1.6) holds: for every $x$,
$$\|H(x) p\| \ge \gamma \|p\| \qquad \text{for all } p \in \operatorname{range} H(x)$$
(`NewtonMR.IsPseudoinverseRegular`). -/
def Assumption3 (f : E → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ NewtonMR.IsPseudoinverseRegular f γ

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **(1.7)** of [liu2021convergence]. Under Assumption 1, for $\gamma > 0$, Assumption 3 holds with
the constant $\gamma$ if and only if
$$\|H(x)^\dagger\| \le \frac{1}{\gamma} \qquad \text{for every } x .$$
The pseudoinverse is `LinearMap.pinv`, and its operator norm is that of
`LinearMap.toContinuousLinearMap`. -/
theorem eq_1_7 (hf : Assumption1 f) {γ : ℝ} (hγ : 0 < γ) :
    Assumption3 f γ ↔
      ∀ x, ‖LinearMap.toContinuousLinearMap (hessianOperator f x : E →ₗ[ℝ] E).pinv‖ ≤ 1 / γ := by
  rw [Assumption3, and_iff_right hγ]
  exact NewtonMR.isPseudoinverseRegular_iff_norm_pinv_le hγ hf.isSymmetric

/-- **Assumption 4** of [liu2021convergence] (gradient–Hessian null-space property). The constant
satisfies $0 < \nu \le 1$, and for every $x$, with $P$ the orthogonal projection onto
$\operatorname{range} H(x)$ (`NewtonMR.rangeProj`),
$$\|g(x) - P g(x)\|^2 \le \frac{1 - \nu}{\nu} \|P g(x)\|^2,$$
which is (1.8) with $\|U_\perp^\top g\| = \|g - P g\|$ and $\|U^\top g\| = \|P g\|$
(`NewtonMR.HasGradientHessianNullSpace`). -/
abbrev Assumption4 (f : E → ℝ) (ν : ℝ) : Prop :=
  NewtonMR.HasGradientHessianNullSpace f ν

/-- **Lemma 1.1** of [liu2021convergence] (Lemma 4 of [roosta2022newton]). Under Assumption 4, for
every $x$, with $P$ the orthogonal projection onto $\operatorname{range} H(x)$,
$$\|P g(x)\|^2 \ge \nu \|g(x)\|^2, \qquad \|g(x) - P g(x)\|^2 \le (1 - \nu) \|g(x)\|^2,$$
which are (1.9a) and (1.9b). -/
theorem lemma_1_1 {ν : ℝ} (h : Assumption4 f ν) (x : E) :
    ν * ‖gradient f x‖ ^ 2 ≤ ‖NewtonMR.rangeProj f x (gradient f x)‖ ^ 2 ∧
      ‖gradient f x - NewtonMR.rangeProj f x (gradient f x)‖ ^ 2 ≤
        (1 - ν) * ‖gradient f x‖ ^ 2 :=
  h.norm_sq_le x

end FiniteDimensional

end LiuRoostaInexactNewtonMR
