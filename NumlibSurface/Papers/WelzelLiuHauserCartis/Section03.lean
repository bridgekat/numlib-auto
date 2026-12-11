/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section02

set_option linter.style.longLine false in
/-!
# Welzel, Liu, Hauser and Cartis, Section 3: Local convergence for locally uniformly convex functions

This module formalizes the opening of Section 3 of [welzel2025local]. A function $f$ is locally
uniformly convex of order $q \ge 2$ around a local minimizer $x_*$ (Definition 3.1) if for some
$\mu_q, r_q > 0$
$$(\nabla f(x) - \nabla f(y))^T(x - y) \ge \mu_q\|x - y\|^q
  \quad \text{for all } x, y \in B(x_*, r_q). \tag{3.1}$$
Then (3.2), the first-order lower bound with constant $\mu_q/q$, holds on the ball, and
conversely (3.2) gives (3.1) with a different constant. Lemma 3.2 deduces the growth bound (3.3),
the gradient lower bound (3.4) and the gradient domination (3.5), and for $C^2$ functions the
upper bounds (3.6) and (3.7). Subsections 3.1 and 3.2 are
`NumlibSurface.Papers.WelzelLiuHauserCartis.Section03.ArbitraryMinimizer` and
`NumlibSurface.Papers.WelzelLiuHauserCartis.Section03.RightMinimizer`.

The proofs specialize `Numlib.Analysis.Convex.Strong` (first-order uniform convexity) and the
first-order Taylor bound `norm_sub_sub_fderiv_le_of_lipschitz`.

## Main definitions

* Definition 3.1, `WelzelLiuHauserCartis.definition_3_1`: $f$ is locally uniformly convex of
  order $q$ around the local minimizer $x_*$ with the constants $\mu_q$ and $r_q$.
* Definition 3.1, `WelzelLiuHauserCartis.Mq`: the set $M^q(f)$ of such local minimizers.

## Main results

* (3.2), `WelzelLiuHauserCartis.eq_3_2`: (3.1) implies the lower bound
  $f(y) \ge f(x) + \nabla f(x)^T(y - x) + \frac{\mu_q}{q}\|y - x\|^q$ on the ball.
* (3.2), `WelzelLiuHauserCartis.eq_3_2_converse`: (3.2) with the constant $c/q$ implies (3.1)
  with the constant $2c/q$.
* Lemma 3.2, `WelzelLiuHauserCartis.lemma_3_2`: the bounds (3.3), (3.4) and (3.5) on the ball.
* Lemma 3.2, `WelzelLiuHauserCartis.lemma_3_2_smooth`: for $C^2$ functions in finite dimension,
  the bounds (3.6) and (3.7) with some $\nu > 0$.

## Conventions

* The order $q$ is real, as in the source, and $\|v\|^q$ is the real power `‖v‖ ^ q`.
* The ball $B(x_*, r_q)$ is closed (`Metric.closedBall`).

## Implementation notes

* `WelzelLiuHauserCartis.definition_3_1.isUniformConvexMinOn` restates Definition 3.1 as the
  backbone hypothesis `IsUniformConvexMinOn` on the ball, which records $\nabla f(x_*) = 0$
  instead of local minimality.

## Deviations from the source

* **(3.2), converse** (reading). "(3.2) implies (3.1) with a different constant" is stated with
  the constant $2c/q$ for (3.2) with the constant $c/q$.

## Not formalized

* **The remark after (3.2)** that local strong convexity is equivalent to (3.1) with $q = 2$: a
  standard fact that no result of the paper uses.
-/

open Set Metric Filter
open scoped Nat

namespace WelzelLiuHauserCartis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Definition 3.1** of [welzel2025local]. Let $f : E \to \mathbb{R}$, $q \in \mathbb{R}$,
$x_* \in E$ and $\mu_q, r_q \in \mathbb{R}$. The function $f$ is **locally uniformly convex of
order $q$ around the local minimizer $x_*$** with the parameters $\mu_q$ and $r_q$ if $q \ge 2$,
$x_*$ is a local minimizer of $f$, $\mu_q > 0$, $r_q > 0$, $f$ is differentiable at every point
of the closed ball $B(x_*, r_q)$, and
$$(\nabla f(x) - \nabla f(y))^T(x - y) \ge \mu_q\|x - y\|^q
  \quad \text{for all } x, y \in B(x_*, r_q). \tag{3.1}$$

The source leaves the differentiability of $f$ on the ball implicit in (3.1). The inequality
(3.1) is `UniformMonotoneFDerivOn` on the ball with the gauge $t \mapsto \mu_q t^q$. -/
structure definition_3_1 (f : E → ℝ) (q : ℝ) (xs : E) (μ r : ℝ) : Prop where
  /-- The order satisfies $q \ge 2$. -/
  two_le : 2 ≤ q
  /-- $x_*$ is a local minimizer of $f$. -/
  isLocalMin : IsLocalMin f xs
  /-- $\mu_q > 0$. -/
  pos : 0 < μ
  /-- $r_q > 0$. -/
  radius_pos : 0 < r
  /-- $f$ is differentiable on the closed ball $B(x_*, r_q)$. -/
  differentiableAt : ∀ x ∈ closedBall xs r, DifferentiableAt ℝ f x
  /-- (3.1). -/
  uniformMonotone : UniformMonotoneFDerivOn (closedBall xs r) (fun t => μ * t ^ q) f

variable {f : E → ℝ} {q μ r : ℝ} {xs : E}

/-- If $f$ is locally uniformly convex of order $q$ around $x_*$ with the parameters $\mu_q$ and
$r_q$ (Definition 3.1 of [welzel2025local]), then $f$ has the backbone property
`IsUniformConvexMinOn` on $B(x_*, r_q)$ with the degree $q$ and the constant $\mu_q$: in
particular $\nabla f(x_*) = 0$. -/
theorem definition_3_1.isUniformConvexMinOn (h : definition_3_1 f q xs μ r) :
    IsUniformConvexMinOn f (closedBall xs r) xs q μ where
  mem := mem_closedBall_self h.radius_pos.le
  one_lt := by linarith [h.two_le]
  pos := h.pos
  differentiableAt := h.differentiableAt
  fderiv_eq_zero := h.isLocalMin.fderiv_eq_zero
  uniformMonotone := h.uniformMonotone

/-- The order of Definition 3.1 of [welzel2025local] satisfies $q > 1$. -/
theorem definition_3_1.one_lt (h : definition_3_1 f q xs μ r) : 1 < q := by
  linarith [h.two_le]

/-- **Definition 3.1** of [welzel2025local], the set $M^q(f)$: the set of points $x_*$ around
which $f$ is locally uniformly convex of order $q$ (`WelzelLiuHauserCartis.definition_3_1`) for
some parameters $\mu_q$ and $r_q$. -/
def Mq (f : E → ℝ) (q : ℝ) : Set E :=
  {xs | ∃ μ r, definition_3_1 f q xs μ r}

/-- $x_* \in M^q(f)$ if and only if $f$ satisfies Definition 3.1 of [welzel2025local] around
$x_*$ for some $\mu_q$ and $r_q$. -/
theorem mem_Mq_iff : xs ∈ Mq f q ↔ ∃ μ r, definition_3_1 f q xs μ r := Iff.rfl

/-- **Equation (3.2)** of [welzel2025local] (Lemma 4.2.1 of [nesterov2018lectures]). If $f$ is
locally uniformly convex of order $q$ around $x_*$ with the parameters $\mu_q$ and $r_q$, then
$$f(y) \ge f(x) + \nabla f(x)^T(y - x) + \frac{\mu_q}{q}\|y - x\|^q
  \quad \text{for all } x, y \in B(x_*, r_q).$$

The proof specializes `UniformMonotoneFDerivOn.uniformConvexFDerivOn_rpow` on the convex
ball. -/
theorem eq_3_2 (h : definition_3_1 f q xs μ r) :
    ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r,
      f x + fderiv ℝ f x (y - x) + μ / q * ‖y - x‖ ^ q ≤ f y :=
  h.isUniformConvexMinOn.uniformConvexFDerivOn (convex_closedBall xs r)

/-- Equation (3.2) of [welzel2025local] as the backbone property `UniformConvexFDerivOn` on
$B(x_*, r_q)$ with the gauge $t \mapsto \frac{\mu_q}{q}t^q$. -/
theorem definition_3_1.uniformConvexFDerivOn (h : definition_3_1 f q xs μ r) :
    UniformConvexFDerivOn (closedBall xs r) (fun t => μ / q * t ^ q) f :=
  eq_3_2 h

/-- **Equation (3.2)** of [welzel2025local], converse. Let $f : E \to \mathbb{R}$, $x_* \in E$,
$r, q, c \in \mathbb{R}$, and suppose that
$f(y) \ge f(x) + \nabla f(x)^T(y - x) + \frac{c}{q}\|y - x\|^q$ for all $x, y \in B(x_*, r)$.
Then
$$(\nabla f(x) - \nabla f(y))^T(x - y) \ge \frac{2c}{q}\|x - y\|^q
  \quad \text{for all } x, y \in B(x_*, r),$$
which is (3.1) with the constant $\mu_q = 2c/q$.

**Reading.** The source says that (3.2) implies (3.1) "albeit with a different constant"; the
constant is $2c/q$.

The proof adds the two instances of (3.2) with $x$ and $y$ exchanged. -/
theorem eq_3_2_converse {c : ℝ}
    (h : ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r,
      f x + fderiv ℝ f x (y - x) + c / q * ‖y - x‖ ^ q ≤ f y) :
    ∀ x ∈ closedBall xs r, ∀ y ∈ closedBall xs r,
      2 * c / q * ‖x - y‖ ^ q ≤ (fderiv ℝ f x - fderiv ℝ f y) (x - y) := by
  intro x hx y hy
  have hc : UniformConvexFDerivOn (closedBall xs r) (fun t => c / q * t ^ q) f := h
  have := hc.uniformMonotoneFDerivOn hx hy
  simp only at this
  rwa [← mul_assoc, ← mul_div_assoc] at this

/-- **Lemma 3.2** of [welzel2025local], (3.3)–(3.5). Let $f$ be locally uniformly convex of order
$q$ around $x_*$ with the parameters $\mu_q$ and $r_q$. Then for every $x \in B(x_*, r_q)$:
$$f(x) - f(x_*) \ge \frac{\mu_q}{q}\|x - x_*\|^q, \tag{3.3}$$
$$\|\nabla f(x)\| \ge \mu_q\|x - x_*\|^{q-1}, \tag{3.4}$$
$$f(x) - f(x_*) \le \frac{q-1}{q}\Bigl(\frac{1}{\mu_q}\Bigr)^{\frac{1}{q-1}}
  \|\nabla f(x)\|^{\frac{q}{q-1}}. \tag{3.5}$$

The norm $\|\nabla f(x)\|$ is the operator norm of `fderiv ℝ f x`. The proof specializes
`IsUniformConvexMinOn.le_sub`, `IsUniformConvexMinOn.mul_rpow_le_norm_fderiv` and
`IsUniformConvexMinOn.sub_le_rpow_norm_fderiv` (the last one is
Lemma 4.2.2 of [nesterov2018lectures]). -/
theorem lemma_3_2 (h : definition_3_1 f q xs μ r) {x : E} (hx : x ∈ closedBall xs r) :
    μ / q * ‖x - xs‖ ^ q ≤ f x - f xs ∧ μ * ‖x - xs‖ ^ (q - 1) ≤ ‖fderiv ℝ f x‖ ∧
      f x - f xs ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * ‖fderiv ℝ f x‖ ^ (q / (q - 1)) :=
  ⟨h.isUniformConvexMinOn.le_sub (convex_closedBall xs r) hx,
    h.isUniformConvexMinOn.mul_rpow_le_norm_fderiv hx,
    h.isUniformConvexMinOn.sub_le_rpow_norm_fderiv (convex_closedBall xs r) hx⟩

/-- **Lemma 3.2** of [welzel2025local], (3.6)–(3.7). Let $E$ be finite-dimensional, let $f$ be
locally uniformly convex of order $q$ around $x_*$ with the parameters $\mu_q$ and $r_q$, and let
$f$ be twice continuously differentiable. Then there is $\nu > 0$ such that for every
$x \in B(x_*, r_q)$:
$$f(x) - f(x_*) \le \frac{\nu}{2}\|x - x_*\|^2, \tag{3.6}$$
$$\|\nabla f(x)\| \le \nu\|x - x_*\|. \tag{3.7}$$

As in the source, $\nabla f$ is Lipschitz continuous on the compact ball
(`ContDiffOn.exists_lipschitzOnWith`), and the first-order Taylor bound
`norm_sub_sub_fderiv_le_of_lipschitz` at $x_*$, where $\nabla f(x_*) = 0$, gives both bounds. -/
theorem lemma_3_2_smooth [FiniteDimensional ℝ E] (h : definition_3_1 f q xs μ r)
    (hf : ContDiff ℝ 2 f) :
    ∃ ν > 0, ∀ x ∈ closedBall xs r,
      f x - f xs ≤ ν / 2 * ‖x - xs‖ ^ 2 ∧ ‖fderiv ℝ f x‖ ≤ ν * ‖x - xs‖ := by
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨K, hK⟩ := (hf'.contDiffOn (s := closedBall xs r)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall xs r) (isCompact_closedBall xs r)
  set ν : ℝ := max K 1
  have hlip : ∀ y ∈ closedBall xs r, ∀ z ∈ closedBall xs r,
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ ν * ‖y - z‖ := by
    intro y hy z hz
    calc ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ K * ‖y - z‖ := by
          simpa [dist_eq_norm] using hK.dist_le_mul y hy z hz
      _ ≤ ν * ‖y - z‖ := by gcongr; exact le_max_left _ _
  have hxs : xs ∈ closedBall xs r := mem_closedBall_self h.radius_pos.le
  have h0 : fderiv ℝ f xs = 0 := h.isLocalMin.fderiv_eq_zero
  refine ⟨ν, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ⟨?_, ?_⟩⟩
  · have hT := norm_sub_sub_fderiv_le_of_lipschitz (convex_closedBall xs r)
      (fun y _ => hf.contDiffAt.of_le (by norm_num)) (iteratedFDerivLipschitzOn_one_iff.2 hlip)
      hxs (v := x - xs) (by simpa using hx)
    rw [h0, add_sub_cancel] at hT
    simp only [zero_apply, sub_zero] at hT
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hT)
  · simpa [h0] using hlip x hx xs hxs

end WelzelLiuHauserCartis
