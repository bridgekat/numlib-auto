/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.CubicRegularization

/-!
# Cartis, Gould and Toint, Part II, Section 1: Introduction

This module formalizes the two displays of §1 of [cartis2011adaptiveII]. If the Hessian $H$ of
$f : \mathbb{R}^n \to \mathbb{R}$ is globally Lipschitz continuous with constant $L$, then
$$f(x + s) \le f(x) + s^T g(x) + \tfrac12 s^T H(x) s + \tfrac16 L\|s\|^3 \quad (1.1)$$
for all $x, s$, where $g = \nabla f$. The method ARC replaces $H(x)$ by an approximation $B$ and
$L/2$ by an adaptive weight $\sigma$, which gives the cubic model
$$m(s) = f(x) + s^T g(x) + \tfrac12 s^T B s + \tfrac13 \sigma \|s\|^3. \quad (1.2)$$
The bound (1.1) specializes the Taylor estimate
`Optimization.abs_sub_quadModel_le_of_hessian_lipschitzAnchored` of
`Numlib.Optimization.ModelBased.QuadraticModel`, and the model (1.2) is identified with the model
`Optimization.arcModel` of `Numlib.Optimization.ModelBased.CubicRegularization`, on which the
analysis of the later sections is built.

## Main definitions

* (1.2), `CartisGouldTointPartII.cubicModel`: the cubic model
  $m(s) = f(x) + s^T g(x) + \frac12 s^T B s + \frac13 \sigma \|s\|^3$.

## Main results

* (1.1), `CartisGouldTointPartII.eq_1_1`: under a globally Lipschitz Hessian, the cubic model with
  $B = H(x)$ and $\sigma = L/2$ overestimates $f(x + s)$.
* `CartisGouldTointPartII.cubicModel_eq_arcModel`: the cubic model is `Optimization.arcModel`.

## Conventions

* $\mathbb{R}^n$ is `EuclideanSpace ℝ (Fin n)`, $g(x)$ is `gradient f x`, and $H(x)$ is
  `Optimization.hessianOperator f x`. Norms of operators are operator norms, which are the
  $\ell_2$ matrix norms of the source.

## Implementation notes

* The cube in `CartisGouldTointPartII.cubicModel` is a natural power. The backbone model is
  $f(x)$ plus `Optimization.Subproblem.regModel` with the real exponent $3$;
  `CartisGouldTointPartII.cubicModel_eq_arcModel` and
  `CartisGouldTointPartII.cubicModel_eq_add_regModel` translate between the two.
-/

open scoped RealInnerProductSpace
open Optimization

namespace CartisGouldTointPartII

variable {n : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Equation (1.2)** of [cartis2011adaptiveII]. Let $f : \mathbb{R}^n \to \mathbb{R}$,
$x \in \mathbb{R}^n$, let $B$ be a linear operator on $\mathbb{R}^n$ and $\sigma \in \mathbb{R}$.
The **cubic model** of $f$ at $x$ is
$$m(s) = f(x) + s^T g(x) + \tfrac12 s^T B s + \tfrac13 \sigma \|s\|^3, \qquad g(x) = \nabla f(x).$$

The source writes $m_k$ for the model at the iterate $x_k$ with $B_k$ and $\sigma_k$. Here
$g(x)$ is `gradient f x`, which is $0$ where $f$ is not differentiable, and $s^T v$ is the inner
product. The model equals `Optimization.arcModel f B σ x`, see
`CartisGouldTointPartII.cubicModel_eq_arcModel`. -/
noncomputable def cubicModel (f : 𝔼 → ℝ) (x : 𝔼) (B : 𝔼 →L[ℝ] 𝔼) (σ : ℝ) (s : 𝔼) : ℝ :=
  f x + ⟪gradient f x, s⟫ + 1 / 2 * ⟪s, B s⟫ + σ / 3 * ‖s‖ ^ 3

/-- The cubic model (1.2) of [cartis2011adaptiveII] is the ARC model of the backbone:
$m(s)$ = `Optimization.arcModel f B σ x s` for all $f, x, B, \sigma, s$. -/
theorem cubicModel_eq_arcModel (f : 𝔼 → ℝ) (x : 𝔼) (B : 𝔼 →L[ℝ] 𝔼) (σ : ℝ) (s : 𝔼) :
    cubicModel f x B σ s = arcModel f B σ x s := by
  rw [cubicModel, arcModel_def]

/-- The cubic model (1.2) of [cartis2011adaptiveII] is $m(s) = f(x) + m^R(s)$, where $m^R$ is the
regularized model `Optimization.Subproblem.regModel (gradient f x) B σ 3` with exponent $3$. -/
theorem cubicModel_eq_add_regModel (f : 𝔼 → ℝ) (x : 𝔼) (B : 𝔼 →L[ℝ] 𝔼) (σ : ℝ) (s : 𝔼) :
    cubicModel f x B σ s = f x + Subproblem.regModel (gradient f x) B σ 3 s := by
  rw [cubicModel_eq_arcModel, arcModel_eq_regModel]

/-- **Equation (1.1)** of [cartis2011adaptiveII]. Let $f : \mathbb{R}^n \to \mathbb{R}$ be twice
continuously differentiable, and let $L \in \mathbb{R}$ be such that the Hessian $H$ of $f$
satisfies $\|H(x) - H(y)\| \le L\|x - y\|$ for all $x, y \in \mathbb{R}^n$. Then for all
$x, s \in \mathbb{R}^n$,
$$f(x + s) \le f(x) + s^T g(x) + \tfrac12 s^T H(x) s + \tfrac16 L \|s\|^3 = m^C(s).$$

The right-hand side $m^C(s)$ is the cubic model `CartisGouldTointPartII.cubicModel` with
$B = H(x)$ = `Optimization.hessianOperator f x` and $\sigma = L/2$. The proof specializes
`Optimization.abs_sub_quadModel_le_of_hessian_lipschitzAnchored`. -/
theorem eq_1_1 {f : 𝔼 → ℝ} {L : ℝ} (hf : ContDiff ℝ 2 f)
    (hL : ∀ x y, ‖hessianOperator f x - hessianOperator f y‖ ≤ L * ‖x - y‖) (x s : 𝔼) :
    f (x + s) ≤ cubicModel f x (hessianOperator f x) (L / 2) s := by
  have h := abs_sub_quadModel_le_of_hessian_lipschitzAnchored (f := f) (x := x) (s := s) (L := L)
    (fun y _ => hf.contDiffAt) (fun y _ => hL y x)
  rw [Subproblem.quadModel_def] at h
  have := (abs_le.1 h).2
  rw [cubicModel]
  linarith

end CartisGouldTointPartII
