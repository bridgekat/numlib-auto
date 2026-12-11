/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.NewtonMR.InexactHessian
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section03.Review

/-!
# Liu and Roosta, Section 3.2.1: Exact updates

This module formalizes Section 3.2.1 of [liu2021convergence]: Algorithm 3.1 with the exact
direction $p_k = -\tilde H_k^\dagger g_k$. Lemma 3.1 bounds this direction,
$\|\tilde H^\dagger g\| \le \|g\|/\tilde\gamma$, although $\|\tilde H^\dagger\|$ may grow like
$1/\varepsilon$. With the descent lemma (Lemma 3.3, (3.5)) it gives global linear convergence of
$\|g_k\|^2$ (Theorem 3.4) with the rate
$$\eta = \max\Bigl\{0, \frac{4\rho\tilde\nu\tilde\gamma^2}{L(x_0)}\Bigl((1 - \rho)\tilde\nu -
  \frac{\varepsilon}{\tilde\gamma}\Bigr)\Bigr\} ,$$
conditions for $\eta > 0$ (Corollaries 3.5 and 3.6), and with unit steps the recursion
$\|g_{k+1}\| \le c_1\|g_k\|^2 + c_2\|g_k\|$ (Theorem 3.8, Corollary 3.9, Remark 3.10). The proofs
specialize `Numlib.Conditioning.PseudoinverseSolution` and
`Numlib.Optimization.NewtonMR.InexactHessian`. The rate $\eta$ is the function
`NewtonMR.decreaseRate`.

## Main definitions

* Lemma 3.1, `LiuRoostaInexactNewtonMR.gammaTilde`: the constant $\tilde\gamma$.
* Theorem 3.4, `LiuRoostaInexactNewtonMR.StandingHypotheses`: the hypotheses of Theorems 3.4
  and 3.16 on a run of Algorithm 3.1.
* Corollary 3.5, `LiuRoostaInexactNewtonMR.corollary_3_5_a`,
  `LiuRoostaInexactNewtonMR.corollary_3_5_b` and `LiuRoostaInexactNewtonMR.corollary_3_5_delta`:
  the constants $a$, $b$ and $\delta(t)$.

## Main results

* Lemma 3.1, `LiuRoostaInexactNewtonMR.lemma_3_1`: $\|\tilde H^\dagger g\| \le \|g\|/\tilde\gamma$.
* Lemma 3.3, `LiuRoostaInexactNewtonMR.lemma_3_3`: the descent lemma.
* (3.5), `LiuRoostaInexactNewtonMR.eq_3_5`: the descent bound for $\|g\|^2$.
* Theorem 3.4, `LiuRoostaInexactNewtonMR.theorem_3_4`: $\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2$.
* Corollary 3.5, `LiuRoostaInexactNewtonMR.corollary_3_5`: $\eta > 0$ for general perturbations.
* Corollary 3.6, `LiuRoostaInexactNewtonMR.corollary_3_6_i` and
  `LiuRoostaInexactNewtonMR.corollary_3_6_ii`: $\eta > 0$ under inherent stability.
* Theorem 3.8, `LiuRoostaInexactNewtonMR.theorem_3_8`: the unit-step recursion.
* Corollary 3.9, `LiuRoostaInexactNewtonMR.corollary_3_9_i` and
  `LiuRoostaInexactNewtonMR.corollary_3_9_ii`: $c_2 < 1$ under inherent stability.
* Remark 3.10, `LiuRoostaInexactNewtonMR.remark_3_10`: the local linear rate.

## Conventions

* The standing hypotheses of Theorem 3.4 and its corollaries are bundled in
  `LiuRoostaInexactNewtonMR.StandingHypotheses`: Assumptions 1–4 with constants $L$, $\gamma$,
  $\nu$, a run of Algorithm 3.1, (2.1) and Assumption 5 at every iterate with the same
  $\varepsilon > 0$ and $C$, equal ranks at every iterate if the constants of the acute case are
  used, and $g(x_0) \ne 0$.
* The hypotheses of Lemma 2.4 are $\tilde\nu > 0$ (`LiuRoostaInexactNewtonMR.nuTilde_pos_iff`);
  they imply Condition 1 (`LiuRoostaInexactNewtonMR.condition1_of_nuTilde_pos`).
* Theorem 3.8 and Corollary 3.9 are stated for one step $x_{k+1} = x_k + p_k$,
  $p_k = -\tilde H_k^\dagger g_k$.

## Deviations from the source

* Lemma 3.3 (reading). Differentiability of $h$ on the segment is assumed; the source leaves it
  implicit in $\nabla h$.
* Lemma 3.3 (generalization). The condition $L \ge 0$ is not needed.
* Theorem 3.4, Corollaries 3.5–3.6 (reading). "$\tilde\nu$ as in Lemma 2.4" includes the
  hypotheses of Lemma 2.4, $\tilde\nu > 0$. Condition 1 alone allows $\nu = 1$, a non-acute
  perturbation and $\gamma/4 \le \varepsilon < \gamma/2$, where $\tilde\nu \le 0$ and the proof does
  not apply.
* Theorem 3.4, Corollaries 3.5–3.6 (reading). The claim $\eta \le 1$ uses
  $L(x_0) \ge \nu\gamma^2$, which needs $g(x_0) \ne 0$; the statements assume it, as Algorithm 3.1
  does when it performs an iteration. For $f \equiv 0$ and a small constant $L(x_0)$, $\eta > 1$.
* Theorem 3.4, Corollaries 3.5–3.6 (reading). The step $\alpha_k$ is the idealized largest
  admissible step of `NewtonMR.IsLineSearchStep`, not an arbitrary backtracking step.
* Corollary 3.5 (generalization). $\delta(t) < 1$ holds for every real $t$, not only for $t \ge 1$.
* Theorem 3.8, Corollary 3.9 (reading). (1.4b) is assumed with $f$ of class $C^2$; the proof uses
  a Taylor bound in place of the integral mean-value form.
* Remark 3.10 (generalization). The constant $c < 1$ is not needed.

## Not formalized

* Remarks 3.2 and 3.7: informal discussions (the growth of $\|\tilde H^\dagger g\|$ for non-acute
  perturbations, and the limit of the rate as $\varepsilon \downarrow 0$) without a precise
  statement.
-/

open Set
open scoped RealInnerProductSpace

namespace LiuRoostaInexactNewtonMR

open Optimization (hessianOperator)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Lemma 3.1 -/

/-- The constant $\tilde\gamma$ of Lemma 3.1 of [liu2021convergence]:
$$\tilde\gamma = \Bigl(\frac{1}{\gamma - \varepsilon} + C\Bigl(\frac{2}{\gamma} +
  \frac{\sqrt{1 - \nu}}{\varepsilon}\Bigr)\Bigr)^{-1}$$
for general perturbations (`acute = false`), and $\tilde\gamma = \gamma - \varepsilon$ for acute
perturbations (`acute = true`). -/
noncomputable def gammaTilde (acute : Bool) (γ ν ε C : ℝ) : ℝ :=
  if acute then γ - ε else (1 / (γ - ε) + C * (2 / γ + √(1 - ν) / ε))⁻¹

/-- The constant $\tilde\gamma$ for general perturbations. -/
@[simp]
theorem gammaTilde_false (γ ν ε C : ℝ) :
    gammaTilde false γ ν ε C = (1 / (γ - ε) + C * (2 / γ + √(1 - ν) / ε))⁻¹ := rfl

/-- The constant $\tilde\gamma$ for acute perturbations. -/
@[simp]
theorem gammaTilde_true (γ ν ε C : ℝ) : gammaTilde true γ ν ε C = γ - ε := rfl

/-- For $0 < \varepsilon < \gamma$ and $C \ge 0$, the constant $\tilde\gamma$ satisfies
$0 < \tilde\gamma \le \gamma - \varepsilon$. -/
theorem gammaTilde_pos_le (acute : Bool) {γ ν ε C : ℝ} (hε0 : 0 < ε) (hεγ : ε < γ)
    (hC : 0 ≤ C) : 0 < gammaTilde acute γ ν ε C ∧ gammaTilde acute γ ν ε C ≤ γ - ε := by
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  cases acute with
  | true => exact ⟨hγε, le_rfl⟩
  | false =>
    have hγ : 0 < γ := hε0.trans hεγ
    have hX : 0 ≤ C * (2 / γ + √(1 - ν) / ε) := by positivity
    have h1 : 0 < 1 / (γ - ε) := by positivity
    rw [gammaTilde_false]
    refine ⟨by positivity, ?_⟩
    rw [inv_le_comm₀ (by positivity) hγε, ← one_div]
    linarith

/-- **Lemma 3.1** of [liu2021convergence] (stability of the pseudoinverse of the perturbed
Hessian). Let $H, \tilde H$ be symmetric, $\gamma\|v\| \le \|Hv\|$ for
$v \in \operatorname{range} H$, $\|g - Pg\|^2 \le (1 - \nu)\|g\|^2$ with
$P = P_{\operatorname{range} H}$, (2.1) with $0 < \varepsilon < \gamma$, and Assumption 5. Then
$$\|\tilde H^\dagger g\| \le \frac{\|g\|}{\tilde\gamma}$$
with $\tilde\gamma$ = `gammaTilde acute γ ν ε C`, where the acute constant
$\tilde\gamma = \gamma - \varepsilon$ requires $\operatorname{rank}\tilde H =
\operatorname{rank} H$; and $0 < \tilde\gamma \le \gamma$.

The general case is `LinearMap.IsSymmetric.norm_pinv_apply_le_of_perturb` with
$\mu = \varepsilon / C$, the acute case `LinearMap.IsSymmetric.norm_pinv_apply_le_of_finrank_eq`.
The source bounds a norm $\sqrt{a^2 + b^2}$ by $a + b$; the sum bound is proved directly. -/
theorem lemma_3_1 (acute : Bool) {H H' : E →L[ℝ] E} {γ ν ε C : ℝ}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hγ : ∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) {g : E}
    (hν : ‖g - rangeProj H g‖ ^ 2 ≤ (1 - ν) * ‖g‖ ^ 2) (hε : eq_2_1 H H' ε) (hε0 : 0 < ε)
    (hεγ : ε < γ) (h5 : Assumption5 H' ε C) (hacute : acute = true → rank H' = rank H) :
    ‖(H' : E →ₗ[ℝ] E).pinv g‖ ≤ ‖g‖ / gammaTilde acute γ ν ε C ∧
      0 < gammaTilde acute γ ν ε C ∧ gammaTilde acute γ ν ε C ≤ γ := by
  have hC : 0 < C := lt_of_lt_of_le one_pos h5.1
  obtain ⟨hpos, hle⟩ := gammaTilde_pos_le acute (ν := ν) hε0 hεγ hC.le
  refine ⟨?_, hpos, by linarith⟩
  cases acute with
  | true =>
    exact hH.norm_pinv_apply_le_of_finrank_eq hH' hγ (eq_2_1.toLinearMap hε) hε0.le hεγ
      (hacute rfl) g
  | false =>
    have hγ0 : 0 < γ := hε0.trans hεγ
    have h := hH.norm_pinv_apply_le_of_perturb hH' hγ (eq_2_1.toLinearMap hε) hε0.le hεγ
      (μ := ε / C) (by positivity) (h5.mul_norm_le hH' hε0) g
    have hs := norm_le_sqrt_mul_of_sq_le hν
    refine h.trans ?_
    rw [gammaTilde_false, div_inv_eq_mul]
    have hγε : 0 < γ - ε := sub_pos.2 hεγ
    have key : (2 * ε / γ * ‖g‖ + ‖g - rangeProj H g‖) / (ε / C) ≤
        (2 * ε / γ * ‖g‖ + √(1 - ν) * ‖g‖) / (ε / C) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have heq : ‖g‖ / (γ - ε) + (2 * ε / γ * ‖g‖ + √(1 - ν) * ‖g‖) / (ε / C) =
        ‖g‖ * (1 / (γ - ε) + C * (2 / γ + √(1 - ν) / ε)) := by
      field_simp
    linarith

/-! ### The descent lemma -/

/-- **Lemma 3.3** of [liu2021convergence] (Lemma 10 of [roosta2022newton]). Let $x, z \in E$,
$L \in \mathbb{R}$, and let $h : E \to \mathbb{R}$ be differentiable on the segment $[x, z]$ with
$\|\nabla h(y) - \nabla h(x)\| \le L\|y - x\|$ for all $y \in [x, z]$. Then for all
$y \in [x, z]$,
$$h(y) \le h(x) + \langle\nabla h(x), y - x\rangle + \frac{L}{2}\|y - x\|^2 .$$

**Reading.** The source assumes nothing on $h$; differentiability on the segment is implicit in
$\nabla h$, and is assumed here.

**Generalization.** The source assumes $0 \le L$, which is not needed. -/
theorem lemma_3_3 {h : E → ℝ} {x z : E} {L : ℝ}
    (hh : ∀ y ∈ segment ℝ x z, DifferentiableAt ℝ h y)
    (hL : ∀ y ∈ segment ℝ x z, ‖gradient h y - gradient h x‖ ≤ L * ‖y - x‖) {y : E}
    (hy : y ∈ segment ℝ x z) :
    h y ≤ h x + ⟪gradient h x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  LineSearch.le_add_inner_add_of_norm_gradient_sub_le_segment hh hL hy

/-- **(3.5)** of [liu2021convergence]. Under Assumptions 1 and 2, if $\|g(x)\| \le \|g(x_0)\|$,
then for every $p \in E$ and $\alpha \in \mathbb{R}$,
$$\|g(x + \alpha p)\|^2 \le \|g(x)\|^2 + 2\alpha\langle p, H(x) g(x)\rangle +
  \alpha^2 L(x_0)\|p\|^2 .$$
This is Lemma 3.3 for $h = \frac12\|g\|^2$, whose gradient is $Hg$. -/
theorem eq_3_5 {f : E → ℝ} {L : E → ℝ} (h1 : Assumption1 f) (h2 : Assumption2 f L) {x x₀ : E}
    (hx : ‖gradient f x‖ ≤ ‖gradient f x₀‖) (p : E) (α : ℝ) :
    ‖gradient f (x + α • p)‖ ^ 2 ≤
      ‖gradient f x‖ ^ 2 + 2 * α * ⟪p, hessianOperator f x (gradient f x)⟫ +
        α ^ 2 * L x₀ * ‖p‖ ^ 2 :=
  NewtonMR.norm_gradient_sq_le_of_isMorallySmooth (h2 x₀).2 h1.differentiable
    h1.differentiable_gradient hx p α

/-! ### Theorem 3.4 -/

/-- The **standing hypotheses** of Theorems 3.4 and 3.16 of [liu2021convergence], for a run
$(x_k, p_k, \alpha_k, \tilde H_k)$ of Algorithm 3.1 with direction rule `dir`, line-search
parameter $\rho$ and the constants $L$, $\gamma$, $\nu$, $\varepsilon$, $C$:

* $f$ satisfies Assumptions 1–4 with the constants $L(\cdot)$, $\gamma$ and $\nu$;
* $(x_k, p_k, \alpha_k, \tilde H_k)$ is a run of Algorithm 3.1 with direction rule `dir`;
* at every iterate, (2.1) holds, $\|(\tilde H_k - H(x_k))v\| \le \varepsilon\|v\|$, with
  $\varepsilon > 0$, and $\tilde H_k$ satisfies Assumption 5 with the constant $C$;
* if `acute = true` (the constants of the acute case are used), every perturbation is acute,
  $\operatorname{rank}\tilde H_k = \operatorname{rank} H(x_k)$;
* $g(x_0) \ne 0$.

The source does not assume $g(x_0) \ne 0$, but the bound $\eta \le 1$ of Theorem 3.4 fails without
it: for $f \equiv 0$, any constant $L(x_0) = \ell > 0$ satisfies Assumption 2, and with
$\gamma = \nu = 1$, $\tilde H_k = 0$, $C = 1$ and small $\varepsilon > 0$ the rate
$\eta = 4\rho\tilde\nu\tilde\gamma^2((1 - \rho)\tilde\nu - \varepsilon/\tilde\gamma)/\ell$
exceeds $1$ once $\ell$ is small enough. -/
structure StandingHypotheses (acute : Bool) (dir : (E →L[ℝ] E) → E → E → Prop) (f : E → ℝ)
    (L : E → ℝ) (γ ν ε C ρ : ℝ) (xs ps : ℕ → E) (αs : ℕ → ℝ) (Hs : ℕ → E →L[ℝ] E) : Prop where
  /-- Assumption 1. -/
  assumption1 : Assumption1 f
  /-- Assumption 2. -/
  assumption2 : Assumption2 f L
  /-- Assumption 3. -/
  assumption3 : Assumption3 f γ
  /-- Assumption 4. -/
  assumption4 : Assumption4 f ν
  /-- The iterates are a run of Algorithm 3.1. -/
  run : algorithm_3_1 f dir ρ xs ps αs Hs
  /-- (2.1) at every iterate. -/
  eq_2_1 : ∀ k, eq_2_1 (hessianOperator f (xs k)) (Hs k) ε
  /-- The perturbation size is positive. -/
  eps_pos : 0 < ε
  /-- Assumption 5 at every iterate. -/
  assumption5 : ∀ k, Assumption5 (Hs k) ε C
  /-- The perturbations are acute if the constants of the acute case are used. -/
  rank_eq : acute = true → ∀ k, rank (Hs k) = rank (hessianOperator f (xs k))
  /-- The initial gradient is nonzero. -/
  gradient_ne_zero : gradient f (xs 0) ≠ 0

namespace StandingHypotheses

variable {acute : Bool} {dir : (E →L[ℝ] E) → E → E → Prop} {f : E → ℝ} {L : E → ℝ}
  {γ ν ε C ρ : ℝ} {xs ps : ℕ → E} {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E}
  (hs : StandingHypotheses acute dir f L γ ν ε C ρ xs ps αs Hs)
include hs

/-- Under the standing hypotheses and $\tilde\nu > 0$: $\varepsilon < \gamma$. -/
theorem eps_lt (hν : 0 < nuTilde acute γ ν ε) : ε < γ :=
  (lt_of_nuTilde_pos hν hs.assumption4.le_one hs.assumption3.1 hs.eps_pos.le).trans
    (half_lt_self hs.assumption3.1)

/-- Under the standing hypotheses and $\tilde\nu > 0$: $0 < \tilde\gamma \le \gamma$,
$0 < \tilde\nu \le \nu \le 1$, and $\tilde\nu\tilde\gamma^2 \le L(x_0)$. The last bound is
$\nu\gamma^2 \le L(x_0)$ (`NewtonMR.mul_sq_le_of_isMorallySmooth`, Remark 5 of
[roosta2022newton]), which uses $g(x_0) \ne 0$. -/
theorem constants (hν : 0 < nuTilde acute γ ν ε) :
    0 < gammaTilde acute γ ν ε C ∧ gammaTilde acute γ ν ε C ≤ γ ∧
      nuTilde acute γ ν ε ≤ ν ∧ ν ≤ 1 ∧
      nuTilde acute γ ν ε * gammaTilde acute γ ν ε C ^ 2 ≤ L (xs 0) := by
  have hγ := hs.assumption3.1
  have hεγ := hs.eps_lt hν
  have hC : 0 ≤ C := zero_le_one.trans (hs.assumption5 0).1
  obtain ⟨hgt, hgtle⟩ := gammaTilde_pos_le acute (ν := ν) hs.eps_pos hεγ hC
  have hgtγ : gammaTilde acute γ ν ε C ≤ γ := by linarith [hs.eps_pos]
  have hntν : nuTilde acute γ ν ε ≤ ν :=
    (nuTilde_le acute hs.assumption4.le_one (div_nonneg hs.eps_pos.le hγ.le)).trans
      (by have : 0 ≤ 2 * ε / γ := div_nonneg (by linarith [hs.eps_pos]) hγ.le; linarith)
  have hνγ : ν * γ ^ 2 ≤ L (xs 0) :=
    NewtonMR.mul_sq_le_of_isMorallySmooth (hs.assumption2 (xs 0)).2 hs.assumption3.2 hγ
      hs.assumption1.differentiable hs.assumption1.differentiable_gradient
      (lemma_1_1 hs.assumption4 (xs 0)).1 hs.gradient_ne_zero
  refine ⟨hgt, hgtγ, hntν, hs.assumption4.le_one, hνγ.trans' ?_⟩
  exact mul_le_mul hntν (pow_le_pow_left₀ hgt.le hgtγ 2) (sq_nonneg _) hs.assumption4.pos.le

/-- At every iterate, Lemma 2.4 holds with the constant $\tilde\nu$:
$\tilde\nu\|g_k\|^2 \le \|\tilde P_k g_k\|^2$ and
$\|g_k - \tilde P_k g_k\|^2 \le (1 - \tilde\nu)\|g_k\|^2$. -/
theorem lemma_2_4_at (hν : 0 < nuTilde acute γ ν ε) (k : ℕ) :
    nuTilde acute γ ν ε * ‖gradient f (xs k)‖ ^ 2 ≤ ‖rangeProj (Hs k) (gradient f (xs k))‖ ^ 2 ∧
      ‖gradient f (xs k) - rangeProj (Hs k) (gradient f (xs k))‖ ^ 2 ≤
        (1 - nuTilde acute γ ν ε) * ‖gradient f (xs k)‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := lemma_2_4 acute (hs.assumption1.isSymmetric (xs k))
    (hs.run.isSymmetric k) (hs.assumption3.2 (xs k)) (lemma_1_1 hs.assumption4 (xs k)).2
    hs.assumption4.le_one (hs.eq_2_1 k) hs.eps_pos.le (hs.eps_lt hν)
  exact ⟨h1, h2⟩

/-- At every iterate, Lemma 3.1 holds with the constant $\tilde\gamma$:
$\|\tilde H_k^\dagger g_k\| \le \|g_k\|/\tilde\gamma$. -/
theorem lemma_3_1_at (hν : 0 < nuTilde acute γ ν ε) (k : ℕ) :
    ‖(Hs k : E →ₗ[ℝ] E).pinv (gradient f (xs k))‖ ≤
      ‖gradient f (xs k)‖ / gammaTilde acute γ ν ε C :=
  (lemma_3_1 acute (hs.assumption1.isSymmetric (xs k)) (hs.run.isSymmetric k)
    (hs.assumption3.2 (xs k)) (lemma_1_1 hs.assumption4 (xs k)).2 (hs.eq_2_1 k) hs.eps_pos
    (hs.eps_lt hν) (hs.assumption5 k) fun h => hs.rank_eq h k).1

/-- **Linear convergence for directions with sufficient descent and bounded norm.** Under the
standing hypotheses, let $0 < a \le 1$ and $\gamma' > 0$ with $a\gamma'^2 \le L(x_0)$, and let
every direction satisfy $\langle p_k, \tilde H_k g_k\rangle \le -a\|g_k\|^2$ and
$\|p_k\| \le \|g_k\|/\gamma'$. Then for every $k$,
$\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2$ with $\eta$ = `NewtonMR.decreaseRate ρ a γ' (L x0) ε`, and
$0 \le \eta \le 1$. -/
theorem norm_gradient_sq_succ_le {a γ' : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hγ' : 0 < γ')
    (haL : a * γ' ^ 2 ≤ L (xs 0))
    (hdescent : ∀ k, ⟪ps k, Hs k (gradient f (xs k))⟫ ≤ -a * ‖gradient f (xs k)‖ ^ 2)
    (hnorm : ∀ k, ‖ps k‖ ≤ ‖gradient f (xs k)‖ / γ') (k : ℕ) :
    ‖gradient f (xs (k + 1))‖ ^ 2 ≤
        (1 - NewtonMR.decreaseRate ρ a γ' (L (xs 0)) ε) * ‖gradient f (xs k)‖ ^ 2 ∧
      NewtonMR.decreaseRate ρ a γ' (L (xs 0)) ε ∈ Icc 0 1 := by
  have hL := (hs.assumption2 (xs 0)).2
  have hf := hs.assumption1.differentiable
  have hg := hs.assumption1.differentiable_gradient
  have hk := (hs.run.norm_gradient_sq_le hL hf hg hs.eps_pos.le ha ha1 hγ' haL
    (fun k _ => hs.eq_2_1 k) (fun k _ => hdescent k) (fun k _ => hnorm k) k).2.2
  obtain ⟨h0, h1, h2⟩ := NewtonMR.decreaseRate_le_one (ε := ε) hs.run.rho_pos hs.run.rho_lt_one
    ha.le ha1 hγ' hs.eps_pos.le haL
  exact ⟨hs.run.norm_gradient_sq_succ_le hL hf hg hs.eps_pos.le ha hγ' haL hk (hs.eq_2_1 k)
    (hdescent k) (hnorm k), h0, h1.trans h2⟩

end StandingHypotheses

/-- **Theorem 3.4** of [liu2021convergence] (Algorithm 3.1 with exact updates). Under the standing
hypotheses (`LiuRoostaInexactNewtonMR.StandingHypotheses`) for a run with exact updates (3.2) and
the hypotheses of Lemma 2.4, $\tilde\nu > 0$: for every $k$,
$$\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2, \qquad
  \eta = \max\Bigl\{0, \frac{4\rho\tilde\nu\tilde\gamma^2}{L(x_0)}\Bigl((1 - \rho)\tilde\nu -
  \frac{\varepsilon}{\tilde\gamma}\Bigr)\Bigr\} \in [0, 1],$$
with $\tilde\nu$ = `nuTilde acute γ ν ε` (Lemma 2.4) and $\tilde\gamma$ =
`gammaTilde acute γ ν ε C` (Lemma 3.1).

**Reading.** "$\tilde\nu$ as in Lemma 2.4" is read as including the hypotheses of Lemma 2.4,
$\tilde\nu > 0$; Condition 1 of the source then holds
(`LiuRoostaInexactNewtonMR.condition1_of_nuTilde_pos`). Condition 1 alone allows $\nu = 1$, a
non-acute perturbation and $\gamma/4 \le \varepsilon < \gamma/2$, where $\tilde\nu \le 0$. The
hypothesis $g(x_0) \ne 0$ is assumed: without it $\eta \le 1$ can fail, for instance for
$f \equiv 0$ with a small constant $L$ (see `LiuRoostaInexactNewtonMR.StandingHypotheses`). The
step $\alpha_k$ is the idealized largest admissible step of `NewtonMR.IsLineSearchStep` (at least
every $\beta \le 1$ for which (3.4) holds on $[0, \beta]$), not an arbitrary backtracking step.

The rate $\eta$ is `NewtonMR.decreaseRate`. The proof is `NewtonMR.IsRun.norm_gradient_sq_le`
with sufficient-descent constant $a = \tilde\nu$: by (3.1) and Lemma 2.4,
$\langle p_k, \tilde H_k g_k\rangle = -\|\tilde P_k g_k\|^2 \le -\tilde\nu\|g_k\|^2$, and by
Lemma 3.1, $\|p_k\| \le \|g_k\|/\tilde\gamma$. The printed proof takes $\alpha_k \ge \hat\alpha$
although $\hat\alpha$ may exceed the cap $\alpha_k \le 1$; `NewtonMR.norm_gradient_sq_step_le`
closes this gap, and the statement holds as printed. -/
theorem theorem_3_4 {acute : Bool} {f : E → ℝ} {L : E → ℝ} {γ ν ε C ρ : ℝ} {xs ps : ℕ → E}
    {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E}
    (hs : StandingHypotheses acute ExactUpdate f L γ ν ε C ρ xs ps αs Hs)
    (hν : 0 < nuTilde acute γ ν ε) (k : ℕ) :
    ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - NewtonMR.decreaseRate ρ (nuTilde acute γ ν ε)
        (gammaTilde acute γ ν ε C) (L (xs 0)) ε) * ‖gradient f (xs k)‖ ^ 2 ∧
      NewtonMR.decreaseRate ρ (nuTilde acute γ ν ε) (gammaTilde acute γ ν ε C) (L (xs 0)) ε ∈
        Icc 0 1 := by
  obtain ⟨hgt, -, hntν, hν1, haL⟩ := hs.constants hν
  refine hs.norm_gradient_sq_succ_le hν (hntν.trans hν1) hgt haL (fun k => ?_) (fun k => ?_) k
  · have hp : ps k = NewtonMR.exactDirection (Hs k) (gradient f (xs k)) := hs.run.dir_spec k
    rw [hp, (eq_3_1 (hs.run.isSymmetric k) _).2.1]
    linarith [(hs.lemma_2_4_at hν k).1]
  · have hp : ps k = NewtonMR.exactDirection (Hs k) (gradient f (xs k)) := hs.run.dir_spec k
    rw [hp, NewtonMR.exactDirection_apply, norm_neg]
    exact hs.lemma_3_1_at hν k

/-! ### Corollaries 3.5 and 3.6 -/

/-- The constant $a = C + 2(1 - \rho)$ of Corollary 3.5 of [liu2021convergence]. -/
noncomputable def corollary_3_5_a (C ρ : ℝ) : ℝ := C + 2 * (1 - ρ)

/-- The constant $b = (1 - \rho)(2\nu - 1) - C\sqrt{1 - \nu}$ of Corollary 3.5 of
[liu2021convergence]. -/
noncomputable def corollary_3_5_b (C ρ ν : ℝ) : ℝ := (1 - ρ) * (2 * ν - 1) - C * √(1 - ν)

/-- The function $\delta$ of Corollary 3.5 of [liu2021convergence]:
$$\delta(t) = \frac{\sqrt{(t^2 + 4(1 - \rho)^2)^2 - 16(1 - \rho)^4} - (t^2 - 4(1 - \rho)^2)}
  {8(1 - \rho)^2} .$$
-/
noncomputable def corollary_3_5_delta (ρ t : ℝ) : ℝ :=
  (√((t ^ 2 + 4 * (1 - ρ) ^ 2) ^ 2 - 16 * (1 - ρ) ^ 4) - (t ^ 2 - 4 * (1 - ρ) ^ 2)) /
    (8 * (1 - ρ) ^ 2)

/-- $\delta(t) < 1$ for every real $t$ when $\rho < 1$ (Corollary 3.5 of [liu2021convergence]).

**Generalization.** The source states it for $t \ge 1$. -/
theorem corollary_3_5_delta_lt_one {ρ : ℝ} (hρ : ρ < 1) (t : ℝ) : corollary_3_5_delta ρ t < 1 := by
  have hc : 0 < (1 - ρ) ^ 2 := by have : 0 < 1 - ρ := by linarith
                                  positivity
  set X := (t ^ 2 + 4 * (1 - ρ) ^ 2) ^ 2 - 16 * (1 - ρ) ^ 4
  have hY : 0 < t ^ 2 + 4 * (1 - ρ) ^ 2 := by positivity
  have hs : √X < t ^ 2 + 4 * (1 - ρ) ^ 2 := by
    rw [Real.sqrt_lt' hY]
    have : 0 < 16 * (1 - ρ) ^ 4 := by positivity
    linarith
  rw [corollary_3_5_delta, div_lt_one (by positivity)]
  linarith

/-- If $\nu > \delta(C)$ with $0 \le \rho < 1$, $C \ge 1$ and $\nu \le 1$, then $b > 0$. -/
theorem corollary_3_5_b_pos {C ρ ν : ℝ} (hρ1 : ρ < 1) (hC : 1 ≤ C) (hν1 : ν ≤ 1)
    (hδ : corollary_3_5_delta ρ C < ν) : 0 < corollary_3_5_b C ρ ν := by
  set c := 1 - ρ with hc_def
  have hc : 0 < c := by linarith
  set X := (C ^ 2 + 4 * c ^ 2) ^ 2 - 16 * c ^ 4 with hX
  have hX' : X = C ^ 4 + 8 * C ^ 2 * c ^ 2 := by rw [hX]; ring
  have hX0 : 0 ≤ X := by rw [hX']; positivity
  set w := √X with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = X := Real.sq_sqrt hX0
  have hwC : C ^ 2 ≤ w := by
    have : (C ^ 2) ^ 2 ≤ w ^ 2 := by rw [hw2, hX']; nlinarith [sq_nonneg (C * c)]
    exact (pow_le_pow_iff_left₀ (by positivity) hw0 two_ne_zero).1 this
  set s := √(1 - ν) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - ν := Real.sq_sqrt (by linarith)
  set r := (w - C ^ 2) / (4 * c * C) with hr
  have hC0 : 0 < C := by linarith
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by positivity)
  have hr2 : r ^ 2 = (C ^ 2 + 4 * c ^ 2 - w) / (8 * c ^ 2) := by
    rw [hr, div_pow, div_eq_div_iff (by positivity) (by positivity)]
    nlinarith [hw2, hX']
  have hroot : 2 * c * r ^ 2 + C * r - c = 0 := by
    rw [hr2, hr]
    field_simp
    nlinarith [hw2, hX']
  have hδ' : corollary_3_5_delta ρ C = (w - C ^ 2 + 4 * c ^ 2) / (8 * c ^ 2) := by
    rw [corollary_3_5_delta]
    ring
  have hsr2 : s ^ 2 < r ^ 2 := by
    rw [hs2, hr2]
    rw [hδ', div_lt_iff₀ (by positivity)] at hδ
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hsr : s < r := (pow_lt_pow_iff_left₀ hs0 hr0 two_ne_zero).1 hsr2
  rw [corollary_3_5_b, ← hs_def, ← hc_def]
  have h2ν : 2 * ν - 1 = 1 - 2 * s ^ 2 := by rw [hs2]; ring
  rw [h2ν]
  nlinarith [mul_lt_mul_of_pos_left hsr hC0]

/-- **Corollary 3.5** of [liu2021convergence] (convergence of Algorithm 3.1 with exact updates under
general perturbations). Let $a$ = `corollary_3_5_a C ρ`, $b$ = `corollary_3_5_b C ρ ν` and
$\delta$ = `corollary_3_5_delta ρ`. Then $\delta(t) < 1$ for all $t$. Under the standing
hypotheses for a run with exact updates and the constants of general perturbations, if
$$\varepsilon < \frac{\gamma\bigl(2a + b + 1 - \sqrt{(2a + b + 1)^2 - 8ab}\bigr)}{4a}
  \qquad\text{and}\qquad \nu > \delta(C),$$
then $\tilde\nu > 0$ (so Theorem 3.4 applies), and the rate $\eta$ of Theorem 3.4 satisfies
$\eta \in (0, 1]$.

**Reading.** As in Theorem 3.4 (`LiuRoostaInexactNewtonMR.theorem_3_4`), the standing hypotheses
include $g(x_0) \ne 0$ and the idealized line-search step, and the hypotheses of Lemma 2.4 are
$\tilde\nu > 0$.

**Generalization.** The source states $\delta(t) < 1$ for $t \ge 1$; it holds for every real $t$.

The proof shows $b > 0$ from $\nu > \delta(C)$, and that the bound on $\varepsilon$ makes
$2a\varepsilon^2 - \gamma(2a + b + 1)\varepsilon + \gamma^2 b$ positive with $\varepsilon < \gamma$,
which is $(1 - \rho)\tilde\nu > \varepsilon/\tilde\gamma$. -/
theorem corollary_3_5 {f : E → ℝ} {L : E → ℝ} {γ ν ε C ρ : ℝ} {xs ps : ℕ → E}
    {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E}
    (hs : StandingHypotheses false ExactUpdate f L γ ν ε C ρ xs ps αs Hs)
    (hε : ε < γ * (2 * corollary_3_5_a C ρ + corollary_3_5_b C ρ ν + 1 -
      √((2 * corollary_3_5_a C ρ + corollary_3_5_b C ρ ν + 1) ^ 2 -
        8 * corollary_3_5_a C ρ * corollary_3_5_b C ρ ν)) / (4 * corollary_3_5_a C ρ))
    (hδ : corollary_3_5_delta ρ C < ν) :
    (∀ t, corollary_3_5_delta ρ t < 1) ∧ 0 < nuTilde false γ ν ε ∧
      0 < NewtonMR.decreaseRate ρ (nuTilde false γ ν ε) (gammaTilde false γ ν ε C) (L (xs 0)) ε ∧
      NewtonMR.decreaseRate ρ (nuTilde false γ ν ε) (gammaTilde false γ ν ε C) (L (xs 0)) ε ≤
        1 := by
  have hρ1 := hs.run.rho_lt_one
  have hγ := hs.assumption3.1
  have hε0 := hs.eps_pos
  have hν1 := hs.assumption4.le_one
  have hC : 1 ≤ C := (hs.assumption5 0).1
  have hb := corollary_3_5_b_pos hρ1 hC hν1 hδ
  set a := corollary_3_5_a C ρ with ha_def
  set b := corollary_3_5_b C ρ ν with hb_def
  have ha : 0 < a := by rw [ha_def, corollary_3_5_a]; linarith
  set B := 2 * a + b + 1 with hB
  set D := B ^ 2 - 8 * a * b with hD
  have hD0 : 0 ≤ D := by rw [hD, hB]; nlinarith [sq_nonneg (2 * a - b)]
  set sD := √D with hsD
  have hsD0 : 0 ≤ sD := Real.sqrt_nonneg _
  have hsD2 : sD ^ 2 = D := Real.sq_sqrt hD0
  set q := 2 * a * ε ^ 2 - γ * B * ε + γ ^ 2 * b with hq
  -- `q ε = 2a (ε - ε₋)(ε - ε₊)` and `q γ = -γ²`
  have hfac : ∀ e, 2 * a * e ^ 2 - γ * B * e + γ ^ 2 * b =
      2 * a * (e - γ * (B - sD) / (4 * a)) * (e - γ * (B + sD) / (4 * a)) := by
    intro e
    field_simp
    rw [hD] at hsD2
    nlinarith [hsD2]
  have hqγ : 2 * a * γ ^ 2 - γ * B * γ + γ ^ 2 * b = -γ ^ 2 := by rw [hB]; ring
  have hroots : γ * (B - sD) / (4 * a) ≤ γ * (B + sD) / (4 * a) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hεγ : ε < γ := by
    have h := hfac γ
    rw [hqγ] at h
    by_contra hge
    have h1 : γ - γ * (B - sD) / (4 * a) < 0 := by linarith
    have h2 : γ - γ * (B + sD) / (4 * a) < 0 := by linarith
    have := mul_pos_of_neg_of_neg h1 h2
    nlinarith [sq_nonneg γ]
  have hqpos : 0 < q := by
    rw [hq, hfac ε]
    have h1 : ε - γ * (B - sD) / (4 * a) < 0 := by linarith
    have h2 : ε - γ * (B + sD) / (4 * a) < 0 := by linarith
    have := mul_pos_of_neg_of_neg h1 h2
    nlinarith
  -- `(1 - ρ) ν̃ - ε / γ̃ = q / (γ (γ - ε))`
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  have hkey : (1 - ρ) * nuTilde false γ ν ε - ε / gammaTilde false γ ν ε C =
      q / (γ * (γ - ε)) := by
    rw [nuTilde_false, gammaTilde_false, div_inv_eq_mul, hq, hB, hb_def, ha_def,
      corollary_3_5_b, corollary_3_5_a]
    field_simp
    ring
  have hgap : ε / gammaTilde false γ ν ε C < (1 - ρ) * nuTilde false γ ν ε := by
    have : 0 < q / (γ * (γ - ε)) := by positivity
    linarith
  obtain ⟨hgt, hgtle⟩ := gammaTilde_pos_le false (ν := ν) (C := C) hε0 hεγ (by linarith)
  have hnt : 0 < nuTilde false γ ν ε := by
    have : 0 < ε / gammaTilde false γ ν ε C := by positivity
    have h1ρ : 0 < 1 - ρ := by linarith
    nlinarith
  obtain ⟨-, -, hntν, -, haL⟩ := hs.constants hnt
  obtain ⟨-, hη⟩ := theorem_3_4 hs hnt 0
  refine ⟨fun t => corollary_3_5_delta_lt_one hρ1 t, hnt, ?_, hη.2⟩
  rw [NewtonMR.decreaseRate_pos_iff hs.run.rho_pos hnt.le hgt haL]
  refine ⟨?_, hnt⟩
  rw [div_lt_iff₀ hgt] at hgap
  linarith

/-- A positive rate $\eta$ (`NewtonMR.decreaseRate`) is given by the formula inside the maximum. -/
theorem decreaseRate_eq_of_pos {ρ a γ L ε : ℝ} (h : 0 < NewtonMR.decreaseRate ρ a γ L ε) :
    NewtonMR.decreaseRate ρ a γ L ε = 4 * ρ * a * γ ^ 2 / L * ((1 - ρ) * a - ε / γ) := by
  rw [NewtonMR.decreaseRate] at h ⊢
  exact max_eq_right ((lt_max_iff.1 h).resolve_left (lt_irrefl 0)).le

/-- **Corollary 3.6(i)** of [liu2021convergence] (exact updates, acute perturbations). Under the
standing hypotheses for a run with exact updates and acute perturbations, if
$\varepsilon < \gamma\nu/2$ (Lemma 2.4) and
$\varepsilon < (1 - \rho)(\gamma - \varepsilon)(\nu\gamma - 2\varepsilon)/\gamma$, then the rate of
Theorem 3.4 is
$$\eta = \frac{4\rho(\nu\gamma - 2\varepsilon)(\gamma - \varepsilon)^2}{\gamma^2 L(x_0)}
  \Bigl((1 - \rho)(\nu\gamma - 2\varepsilon) - \frac{\gamma\varepsilon}{\gamma - \varepsilon}\Bigr)
  \in (0, 1],$$
the formula of Theorem 3.4 with $\tilde\nu = \nu - 2\varepsilon/\gamma$ and
$\tilde\gamma = \gamma - \varepsilon$, and $\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2$ for every $k$.

**Reading.** As in Theorem 3.4 (`LiuRoostaInexactNewtonMR.theorem_3_4`), the standing hypotheses
include $g(x_0) \ne 0$ and the idealized line-search step, and the hypotheses of Lemma 2.4 are
$\tilde\nu > 0$. -/
theorem corollary_3_6_i {f : E → ℝ} {L : E → ℝ} {γ ν ε C ρ : ℝ} {xs ps : ℕ → E}
    {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E}
    (hs : StandingHypotheses true ExactUpdate f L γ ν ε C ρ xs ps αs Hs)
    (hεν : ε < γ * ν / 2) (hε : ε < (1 - ρ) * (γ - ε) * (ν * γ - 2 * ε) / γ) :
    let η := 4 * ρ * (ν * γ - 2 * ε) * (γ - ε) ^ 2 / (γ ^ 2 * L (xs 0)) *
      ((1 - ρ) * (ν * γ - 2 * ε) - γ * ε / (γ - ε))
    NewtonMR.decreaseRate ρ (nuTilde true γ ν ε) (gammaTilde true γ ν ε C) (L (xs 0)) ε = η ∧
      0 < η ∧ η ≤ 1 ∧ ∀ k, ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - η) * ‖gradient f (xs k)‖ ^ 2 := by
  intro η
  have hγ := hs.assumption3.1
  have hnt : 0 < nuTilde true γ ν ε := ((nuTilde_pos_iff hγ).2.2 hεν)
  have hεγ := hs.eps_lt hnt
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  obtain ⟨hgt, -, -, -, haL⟩ := hs.constants hnt
  have hformula : 4 * ρ * nuTilde true γ ν ε * gammaTilde true γ ν ε C ^ 2 / L (xs 0) *
      ((1 - ρ) * nuTilde true γ ν ε - ε / gammaTilde true γ ν ε C) = η := by
    simp only [nuTilde_true, gammaTilde_true, η]
    field_simp
  have hpos : 0 < NewtonMR.decreaseRate ρ (nuTilde true γ ν ε) (gammaTilde true γ ν ε C)
      (L (xs 0)) ε := by
    rw [NewtonMR.decreaseRate_pos_iff hs.run.rho_pos hnt.le hgt haL]
    refine ⟨?_, hnt⟩
    simp only [nuTilde_true, gammaTilde_true]
    rw [lt_div_iff₀ hγ] at hε
    have : (1 - ρ) * (ν - 2 * ε / γ) * (γ - ε) * γ = (1 - ρ) * (γ - ε) * (ν * γ - 2 * ε) := by
      field_simp
    nlinarith
  have heq : NewtonMR.decreaseRate ρ (nuTilde true γ ν ε) (gammaTilde true γ ν ε C)
      (L (xs 0)) ε = η := (decreaseRate_eq_of_pos hpos).trans hformula
  obtain ⟨-, hη⟩ := theorem_3_4 hs hnt 0
  rw [heq] at hpos hη
  exact ⟨heq, hpos, hη.2, fun k => heq ▸ (theorem_3_4 hs hnt k).1⟩

/-- **Corollary 3.6(ii)** of [liu2021convergence] (exact updates, $\nu = 1$). Under the standing
hypotheses for a run with exact updates, general perturbations and $\nu = 1$, if
$\varepsilon < \gamma/4$ (Lemma 2.4) and
$\varepsilon < (1 - \rho)(\gamma - \varepsilon)(\gamma - 4\varepsilon)/((1 + 2C)\gamma -
2C\varepsilon)$, then the rate of Theorem 3.4 is
$$\eta = \frac{4\rho(\gamma - 4\varepsilon)(\gamma - \varepsilon)^2}
  {((1 + 2C)\gamma - 2C\varepsilon)^2 L(x_0)}\Bigl((1 - \rho)(\gamma - 4\varepsilon) -
  \frac{((1 + 2C)\gamma - 2C\varepsilon)\varepsilon}{\gamma - \varepsilon}\Bigr) \in (0, 1],$$
the formula of Theorem 3.4 with $\tilde\nu = 1 - 4\varepsilon/\gamma$ and
$\tilde\gamma = \gamma(\gamma - \varepsilon)/((1 + 2C)\gamma - 2C\varepsilon)$, and
$\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2$ for every $k$.

**Reading.** As in Theorem 3.4 (`LiuRoostaInexactNewtonMR.theorem_3_4`), the standing hypotheses
include $g(x_0) \ne 0$ and the idealized line-search step, and the hypotheses of Lemma 2.4 are
$\tilde\nu > 0$. -/
theorem corollary_3_6_ii {f : E → ℝ} {L : E → ℝ} {γ ε C ρ : ℝ} {xs ps : ℕ → E}
    {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E}
    (hs : StandingHypotheses false ExactUpdate f L γ 1 ε C ρ xs ps αs Hs)
    (hε4 : ε < γ / 4)
    (hε : ε < (1 - ρ) * (γ - ε) * (γ - 4 * ε) / ((1 + 2 * C) * γ - 2 * C * ε)) :
    let η := 4 * ρ * (γ - 4 * ε) * (γ - ε) ^ 2 / (((1 + 2 * C) * γ - 2 * C * ε) ^ 2 * L (xs 0)) *
      ((1 - ρ) * (γ - 4 * ε) - ((1 + 2 * C) * γ - 2 * C * ε) * ε / (γ - ε))
    NewtonMR.decreaseRate ρ (nuTilde false γ 1 ε) (gammaTilde false γ 1 ε C) (L (xs 0)) ε = η ∧
      0 < η ∧ η ≤ 1 ∧ ∀ k, ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - η) * ‖gradient f (xs k)‖ ^ 2 := by
  intro η
  have hγ := hs.assumption3.1
  have hC : 1 ≤ C := (hs.assumption5 0).1
  have hnt : 0 < nuTilde false γ 1 ε := (nuTilde_pos_iff hγ).1.2 (by linarith)
  have hεγ := hs.eps_lt hnt
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  have hD : 0 < (1 + 2 * C) * γ - 2 * C * ε := by nlinarith
  obtain ⟨hgt, -, -, -, haL⟩ := hs.constants hnt
  have hnt_eq : nuTilde false γ 1 ε = (γ - 4 * ε) / γ := by
    rw [nuTilde_false]; field_simp; ring
  have hgt_eq : gammaTilde false γ 1 ε C = γ * (γ - ε) / ((1 + 2 * C) * γ - 2 * C * ε) := by
    rw [gammaTilde_false, sub_self, Real.sqrt_zero, zero_div, add_zero]
    have h1 := hγε.ne'
    have h2 := hγ.ne'
    have e : 1 / (γ - ε) + C * (2 / γ) = ((1 + 2 * C) * γ - 2 * C * ε) / (γ * (γ - ε)) := by
      field_simp
      ring
    rw [e, inv_div]
  have hformula : 4 * ρ * nuTilde false γ 1 ε * gammaTilde false γ 1 ε C ^ 2 / L (xs 0) *
      ((1 - ρ) * nuTilde false γ 1 ε - ε / gammaTilde false γ 1 ε C) = η := by
    rw [hnt_eq, hgt_eq]
    simp only [η]
    field_simp
  have hpos : 0 < NewtonMR.decreaseRate ρ (nuTilde false γ 1 ε) (gammaTilde false γ 1 ε C)
      (L (xs 0)) ε := by
    rw [NewtonMR.decreaseRate_pos_iff hs.run.rho_pos hnt.le hgt haL]
    refine ⟨?_, hnt⟩
    convert hε using 1
    rw [hnt_eq, hgt_eq]
    field_simp
  have heq : NewtonMR.decreaseRate ρ (nuTilde false γ 1 ε) (gammaTilde false γ 1 ε C)
      (L (xs 0)) ε = η := (decreaseRate_eq_of_pos hpos).trans hformula
  obtain ⟨-, hη⟩ := theorem_3_4 hs hnt 0
  rw [heq] at hpos hη
  exact ⟨heq, hpos, hη.2, fun k => heq ▸ (theorem_3_4 hs hnt k).1⟩

/-! ### Theorem 3.8 -/

/-- **Theorem 3.8** of [liu2021convergence] (Algorithm 3.1 with $\alpha_k = 1$ and exact updates).
Let $f$ be of class $C^2$ with Assumptions 3 and 4 and a Lipschitz Hessian (1.4b) with constant
$L_H$, let $\tilde H$ be a symmetric approximation of $H(x)$ with (2.1), $\varepsilon > 0$, and
Assumption 5, with equal ranks if `acute = true`, and let $\tilde\nu > 0$ (Lemma 2.4). Then the
unit step along $p = -\tilde H^\dagger g(x)$ satisfies
$$\|g(x + p)\| \le c_1\|g(x)\|^2 + c_2\|g(x)\|, \qquad c_1 = \frac{L_H}{2\tilde\gamma^2}, \quad
  c_2 = \frac{\varepsilon}{\tilde\gamma} + \sqrt{1 - \tilde\nu} .$$

**Reading.** "Assumption 2 replaced with (1.4b)" is read as: $f$ is of class $C^2$ and (1.4b)
holds; the proof uses a Taylor bound in place of the integral mean-value form. The hypotheses of
Lemma 2.4 are $\tilde\nu > 0$.

The proof is `NewtonMR.norm_gradient_add_le` with $\|g + \tilde H p\| = \|g - \tilde P g\| \le
\sqrt{1 - \tilde\nu}\|g\|$ (Lemma 2.4) and $\|p\| \le \|g\|/\tilde\gamma$ (Lemma 3.1). -/
theorem theorem_3_8 (acute : Bool) {f : E → ℝ} {LH γ ν ε C : ℝ} (hf : ContDiff ℝ 2 f)
    (hLH : eq_1_4b f LH) (h3 : Assumption3 f γ) (h4 : Assumption4 f ν) {x : E}
    {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hε : eq_2_1 (hessianOperator f x) H' ε) (hε0 : 0 < ε) (h5 : Assumption5 H' ε C)
    (hacute : acute = true → rank H' = rank (hessianOperator f x))
    (hν : 0 < nuTilde acute γ ν ε) :
    ‖gradient f (x + NewtonMR.exactDirection H' (gradient f x))‖ ≤
      LH / (2 * gammaTilde acute γ ν ε C ^ 2) * ‖gradient f x‖ ^ 2 +
        (ε / gammaTilde acute γ ν ε C + √(1 - nuTilde acute γ ν ε)) * ‖gradient f x‖ := by
  have hεγ := (lt_of_nuTilde_pos hν h4.le_one h3.1 hε0.le).trans (half_lt_self h3.1)
  have hH := Optimization.hessianOperator_isSymmetric (hf.contDiffAt (x := x))
  obtain ⟨-, h2, -⟩ := lemma_2_4 acute hH hH' (h3.2 x) (lemma_1_1 h4 x).2 h4.le_one hε hε0.le hεγ
  obtain ⟨hp, hgt, -⟩ := lemma_3_1 acute hH hH' (h3.2 x) (lemma_1_1 h4 x).2 hε hε0 hεγ h5 hacute
  refine NewtonMR.norm_gradient_add_le (fun y _ => hf.contDiffAt)
    (fun y _ => hLH.2 y x) hLH.1 hε hε0.le hgt ?_ ?_
  · rw [NewtonMR.exactDirection_apply, norm_neg]; exact hp
  · rw [(NewtonMR.exactDirection_spec hH' _).2.2]
    exact norm_le_sqrt_mul_of_sq_le h2

/-- **Corollary 3.9(i)** of [liu2021convergence] (unit step, acute perturbations). Under the
hypotheses of Theorem 3.8 for an acute perturbation, if $\varepsilon < \gamma\nu/2$ and
$\varepsilon < (\gamma - \varepsilon)\bigl(1 - \sqrt{1 - (\nu - 2\varepsilon/\gamma)}\bigr)$, then
the recursion of Theorem 3.8 holds with
$$c_1 = \frac{L_H}{2(\gamma - \varepsilon)^2}, \qquad
  c_2 = \frac{\varepsilon}{\gamma - \varepsilon} + \sqrt{1 - \Bigl(\nu -
  \frac{2\varepsilon}{\gamma}\Bigr)} < 1 .$$

**Reading.** As in Theorem 3.8, $f$ is of class $C^2$ and (1.4b) holds. -/
theorem corollary_3_9_i {f : E → ℝ} {LH γ ν ε C : ℝ} (hf : ContDiff ℝ 2 f)
    (hLH : eq_1_4b f LH) (h3 : Assumption3 f γ) (h4 : Assumption4 f ν) {x : E}
    {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hε : eq_2_1 (hessianOperator f x) H' ε) (hε0 : 0 < ε) (h5 : Assumption5 H' ε C)
    (hacute : rank H' = rank (hessianOperator f x)) (hεν : ε < γ * ν / 2)
    (hε' : ε < (γ - ε) * (1 - √(1 - (ν - 2 * ε / γ)))) :
    ‖gradient f (x + NewtonMR.exactDirection H' (gradient f x))‖ ≤
        LH / (2 * (γ - ε) ^ 2) * ‖gradient f x‖ ^ 2 +
          (ε / (γ - ε) + √(1 - (ν - 2 * ε / γ))) * ‖gradient f x‖ ∧
      ε / (γ - ε) + √(1 - (ν - 2 * ε / γ)) < 1 := by
  have hnt : 0 < nuTilde true γ ν ε := (nuTilde_pos_iff h3.1).2.2 hεν
  have hεγ := (lt_of_nuTilde_pos hnt h4.le_one h3.1 hε0.le).trans (half_lt_self h3.1)
  have h := theorem_3_8 true hf hLH h3 h4 hH' hε hε0 h5 (fun _ => hacute) hnt
  simp only [gammaTilde_true, nuTilde_true] at h
  refine ⟨h, ?_⟩
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  have := (div_lt_iff₀' hγε).2 hε'
  linarith

/-- **Corollary 3.9(ii)** of [liu2021convergence] (unit step, $\nu = 1$). Under the hypotheses of
Theorem 3.8 for a general perturbation with $\nu = 1$, if $\varepsilon < \gamma/4$ and
$\varepsilon < (\gamma - \varepsilon)(1 - 2\sqrt{\varepsilon/\gamma})/(1 + 2C)$, then the
recursion of Theorem 3.8 holds with
$$c_1 = \frac{((1 + 2C)\gamma - 2C\varepsilon)^2 L_H}{2\gamma^2(\gamma - \varepsilon)^2}, \qquad
  c_2 = \frac{((1 + 2C)\gamma - 2C\varepsilon)\varepsilon}{\gamma(\gamma - \varepsilon)} +
  2\sqrt{\frac{\varepsilon}{\gamma}} < 1 .$$

**Reading.** As in Theorem 3.8, $f$ is of class $C^2$ and (1.4b) holds. -/
theorem corollary_3_9_ii {f : E → ℝ} {LH γ ε C : ℝ} (hf : ContDiff ℝ 2 f)
    (hLH : eq_1_4b f LH) (h3 : Assumption3 f γ) (h4 : Assumption4 f 1) {x : E}
    {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hε : eq_2_1 (hessianOperator f x) H' ε) (hε0 : 0 < ε) (h5 : Assumption5 H' ε C)
    (hε4 : ε < γ / 4) (hε' : ε < (γ - ε) * (1 - 2 * √(ε / γ)) / (1 + 2 * C)) :
    ‖gradient f (x + NewtonMR.exactDirection H' (gradient f x))‖ ≤
        ((1 + 2 * C) * γ - 2 * C * ε) ^ 2 * LH / (2 * γ ^ 2 * (γ - ε) ^ 2) *
            ‖gradient f x‖ ^ 2 +
          (((1 + 2 * C) * γ - 2 * C * ε) * ε / (γ * (γ - ε)) + 2 * √(ε / γ)) *
            ‖gradient f x‖ ∧
      ((1 + 2 * C) * γ - 2 * C * ε) * ε / (γ * (γ - ε)) + 2 * √(ε / γ) < 1 := by
  have hγ := h3.1
  have hC : 1 ≤ C := h5.1
  have hnt : 0 < nuTilde false γ 1 ε := (nuTilde_pos_iff hγ).1.2 (by linarith)
  have hεγ := (lt_of_nuTilde_pos hnt le_rfl hγ hε0.le).trans (half_lt_self hγ)
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  have hD : 0 < (1 + 2 * C) * γ - 2 * C * ε := by nlinarith
  have hgt_eq : gammaTilde false γ 1 ε C = γ * (γ - ε) / ((1 + 2 * C) * γ - 2 * C * ε) := by
    rw [gammaTilde_false, sub_self, Real.sqrt_zero, zero_div, add_zero]
    have h1 := hγε.ne'
    have h2 := hγ.ne'
    have e : 1 / (γ - ε) + C * (2 / γ) = ((1 + 2 * C) * γ - 2 * C * ε) / (γ * (γ - ε)) := by
      field_simp
      ring
    rw [e, inv_div]
  have hsq : √(1 - nuTilde false γ 1 ε) = 2 * √(ε / γ) := by
    rw [nuTilde_false, show 1 - (2 * 1 - 1 - 4 * ε / γ) = 2 ^ 2 * (ε / γ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h := theorem_3_8 false hf hLH h3 h4 hH' hε hε0 h5 (fun h => absurd h Bool.false_ne_true)
    hnt
  rw [hsq, hgt_eq] at h
  refine ⟨h.trans (le_of_eq ?_), ?_⟩
  · field_simp
  · have h1 : (1 + 2 * C) * ε / (γ - ε) < 1 - 2 * √(ε / γ) := by
      rw [div_lt_iff₀ hγε]
      rw [lt_div_iff₀ (by positivity)] at hε'
      linarith
    have h2 : ((1 + 2 * C) * γ - 2 * C * ε) * ε / (γ * (γ - ε)) ≤ (1 + 2 * C) * ε / (γ - ε) := by
      rw [div_le_div_iff₀ (by positivity) hγε]
      have : 0 ≤ 2 * C * ε * ε * (γ - ε) := by positivity
      have e : ((1 + 2 * C) * γ - 2 * C * ε) * ε * (γ - ε) =
          (1 + 2 * C) * ε * (γ * (γ - ε)) - 2 * C * ε * ε * (γ - ε) := by ring
      linarith
    linarith

/-- **Remark 3.10** of [liu2021convergence] (problem-independent local linear rate). Let
$c_2 < c$. Then there is $r > 0$ such that for all $s, t$ with $0 \le t \le r$,
$$s \le c_1 t^2 + c_2 t \implies s \le c\,t .$$
With $s = \|g_{k+1}\|$ and $t = \|g_k\|$, the recursion of Theorem 3.8 with $c_2 < c < 1$ gives
$\|g_{k+1}\| \le c\|g_k\|$ once $\|g_k\| \le r$.

**Generalization.** The source takes $c < 1$, which is not needed. -/
theorem remark_3_10 {c₁ c₂ c : ℝ} (hc : c₂ < c) :
    ∃ r > 0, ∀ t s : ℝ, 0 ≤ t → t ≤ r → s ≤ c₁ * t ^ 2 + c₂ * t → s ≤ c * t :=
  NewtonMR.le_mul_of_le_quadratic hc

end LiuRoostaInexactNewtonMR
