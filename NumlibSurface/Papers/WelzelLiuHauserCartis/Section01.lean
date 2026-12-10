/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Welzel, Liu, Hauser and Cartis, Section 1: Introduction

This module formalizes the notion of uniform convexity that the introduction of [welzel2025local]
recalls from [doikov2022local]. A differentiable function $f \colon \mathbb{R}^n \to \mathbb{R}$
is uniformly convex of degree $q \ge 2$ if there is $\mu > 0$ with
$$f(y) \ge f(x) + \nabla f(x)^T (y - x) + \mu \|y - x\|^q \quad \text{for all } x, y.$$
The introduction states that such an $f$ is strictly convex and grows at least like
$\mu \|x - x_*\|^q$ around any stationary point $x_*$. The first-order inequality is
`UniformConvexFDerivOn` of `Numlib.Analysis.Convex.Strong`, which also supplies the growth bound.

## Main definitions

* §1, `WelzelLiuHauserCartis.IsUniformlyConvex`: $f$ is differentiable and uniformly convex of
  degree $q \ge 2$ with constant $\mu > 0$.

## Main results

* §1, `WelzelLiuHauserCartis.IsUniformlyConvex.strictConvexOn_and_growth`: a uniformly convex
  function is strictly convex and satisfies $f(x) - f(x_*) \ge \mu \|x - x_*\|^q$ at every
  stationary point $x_*$.

## Conventions

* $\mathbb{R}^n$ is a real inner product space $E$, and $\nabla f(x)^T v$ is
  `fderiv ℝ f x v`. The degree $q$ is real, and $\|y - x\|^q$ is the real power `Real.rpow`.

## Not formalized

* (1.1a), (1.1b): the local rates of the non-adaptive method of [doikov2022local] with a fixed
  weight $\sigma \ge p L_p / (p+1)!$ and exact global model minimizers, a cited result about a
  different algorithm. Theorem 3.13 recovers the asymptotic form.
* The comparisons of iteration counts with Newton's method and with Section 5.3 of
  [cartis2022evaluation]: informal discussion. The local iteration count of ARp is Theorem 3.7.
-/

open Set

namespace WelzelLiuHauserCartis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Section 1** of [welzel2025local], after [doikov2022local]. A function
$f \colon E \to \mathbb{R}$ is **uniformly convex of degree $q$ with constant $\mu$** if
$q \ge 2$, $\mu > 0$, $f$ is differentiable, and
$$f(y) \ge f(x) + \nabla f(x)^T (y - x) + \mu \|y - x\|^q \quad \text{for all } x, y \in E.$$

The inequality is `UniformConvexFDerivOn univ (fun r => μ * r ^ q) f`, with the real power
$r^q$. -/
structure IsUniformlyConvex (f : E → ℝ) (q μ : ℝ) : Prop where
  /-- The degree satisfies $q \ge 2$. -/
  two_le : 2 ≤ q
  /-- The constant satisfies $\mu > 0$. -/
  pos : 0 < μ
  /-- $f$ is differentiable. -/
  differentiable : Differentiable ℝ f
  /-- $f(y) \ge f(x) + \nabla f(x)^T (y - x) + \mu \|y - x\|^q$ for all $x, y$. -/
  uniformConvex : UniformConvexFDerivOn univ (fun r => μ * r ^ q) f

variable {f : E → ℝ} {q μ : ℝ}

/-- A function $f$ is uniformly convex of degree $q$ with constant $\mu$ if and only if $q \ge 2$,
$\mu > 0$, $f$ is differentiable and
$f(y) \ge f(x) + \nabla f(x)^T (y - x) + \mu \|y - x\|^q$ for all $x, y$. -/
theorem isUniformlyConvex_iff :
    IsUniformlyConvex f q μ ↔
      2 ≤ q ∧ 0 < μ ∧ Differentiable ℝ f ∧
        ∀ x y : E, f x + fderiv ℝ f x (y - x) + μ * ‖y - x‖ ^ q ≤ f y :=
  ⟨fun h => ⟨h.two_le, h.pos, h.differentiable, fun x y => h.uniformConvex (mem_univ x)
      (mem_univ y)⟩,
    fun ⟨hq, hμ, hd, h⟩ => ⟨hq, hμ, hd, fun x _ y _ => h x y⟩⟩

namespace IsUniformlyConvex

variable (h : IsUniformlyConvex f q μ)
include h

/-- If $f$ is uniformly convex of degree $q$ with constant $\mu$, then
$f(y) \ge f(x) + \nabla f(x)^T (y - x) + \mu \|y - x\|^q$ for all $x, y$. -/
theorem le (x y : E) : f x + fderiv ℝ f x (y - x) + μ * ‖y - x‖ ^ q ≤ f y :=
  h.uniformConvex (mem_univ x) (mem_univ y)

/-- A uniformly convex function is strictly convex. -/
theorem strictConvexOn : StrictConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  set z := (1 - b) • x + b • y
  have hx : x - z = b • (x - y) := by simp only [z]; module
  have hy : y - z = -((1 - b) • (x - y)) := by simp only [z]; module
  have hxy' : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h1 := h.le z x
  have h2 := h.le z y
  rw [hx, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hb.le] at h1
  rw [hy, map_neg, map_smul, smul_eq_mul, norm_neg, norm_smul, Real.norm_of_nonneg ha.le] at h2
  have hq : 0 < q := by linarith [h.two_le]
  have p1 : 0 < μ * (b * ‖x - y‖) ^ q :=
    mul_pos h.pos (Real.rpow_pos_of_pos (mul_pos hb hxy') q)
  have p2 : 0 < μ * ((1 - b) * ‖x - y‖) ^ q :=
    mul_pos h.pos (Real.rpow_pos_of_pos (mul_pos ha hxy') q)
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le,
    mul_pos ha p1, mul_pos hb p2]

/-- If $f$ is uniformly convex of degree $q$ with constant $\mu$ and $\nabla f(x_*) = 0$, then
$f(x) - f(x_*) \ge \mu \|x - x_*\|^q$ for every $x$. -/
theorem le_sub_of_fderiv_eq_zero {xs : E} (h0 : fderiv ℝ f xs = 0) (x : E) :
    μ * ‖x - xs‖ ^ q ≤ f x - f xs :=
  h.uniformConvex.le_sub_of_fderiv_eq_zero (mem_univ xs) (mem_univ x) h0

/-- **Section 1** of [welzel2025local]. Let $f \colon E \to \mathbb{R}$ be uniformly convex of
degree $q$ with constant $\mu$ (`WelzelLiuHauserCartis.IsUniformlyConvex`). Then $f$ is strictly
convex, and $f$ grows at least like $\mu \|x - x_*\|^q$ around every stationary point $x_*$: if
$\nabla f(x_*) = 0$, then
$$f(x) - f(x_*) \ge \mu \|x - x_*\|^q \quad \text{for all } x \in E.$$

The strict convexity is `StrictConvexOn ℝ univ f`. The growth bound specializes
`UniformConvexFDerivOn.le_sub_of_fderiv_eq_zero`. -/
theorem strictConvexOn_and_growth :
    StrictConvexOn ℝ univ f ∧
      ∀ xs : E, fderiv ℝ f xs = 0 → ∀ x : E, μ * ‖x - xs‖ ^ q ≤ f x - f xs :=
  ⟨h.strictConvexOn, fun _ h0 x => h.le_sub_of_fderiv_eq_zero h0 x⟩

end IsUniformlyConvex

end WelzelLiuHauserCartis
