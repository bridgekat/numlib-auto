/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.QuadraticModel
import Numlib.Optimization.NewtonMR.Basic

/-!
# Convergence of Newton-MR with an inexact Hessian

Newton-MR (`Numlib.Optimization.NewtonMR.Basic`) run with an approximation $\tilde H_k$ of the
Hessian, $\|(\tilde H_k - H(x_k)) v\| \le \varepsilon \|v\|$, after Liu and Roosta
[liu2021convergence], Section 3.2. The exact-Hessian theory is the case $\varepsilon = 0$. The
results take the direction through two scalar properties only, so that the exact direction
$-\tilde H^\dagger g$, the MINRES-QLP iterates of (3.3) and any other solver are covered by one
statement: sufficient descent for the model, $\langle p, \tilde H g \rangle \le -a \|g\|^2$, and a
norm bound $\|p\| \le \|g\| / \tilde\gamma$. Theorem 3.4 of the source is the case $a = \tilde\nu$
(exact direction), Theorem 3.16 the case $a = 1 - \theta$ (inexact direction).

## Main definitions

* `NewtonMR.stepBound`: the step $\hat\alpha$ up to which the Armijo condition holds.
* `NewtonMR.decreaseRate`: the rate $\eta$ of Theorems 3.4 and 3.16.

## Main results

* `NewtonMR.decreaseRate_le_one`: $0 \le \eta \le 4\rho(1 - \rho) a \le 1$.
* `NewtonMR.isArmijo_of_le`: the Armijo condition (3.4) holds on $[0, \min\{1, \hat\alpha\}]$,
  (3.6).
* `NewtonMR.norm_gradient_sq_step_le`: Theorems 3.4 and 3.16, the one-step decrease
  $\|g(x_{k+1})\|^2 \le (1 - \eta) \|g(x_k)\|^2$.
* `NewtonMR.IsRun.norm_gradient_sq_le`: linear convergence of a run,
  $\|g(x_k)\|^2 \le (1 - \eta)^k \|g(x_0)\|^2$.
* `NewtonMR.norm_gradient_add_le`: Theorems 3.8 and 3.18, the unit-step recursion.
* `NewtonMR.le_mul_of_le_quadratic`: the local linear rate of Remark 3.10.

## Proof outline

With $\|(\tilde H - H) v\| \le \varepsilon \|v\|$ and the descent bound (3.5), the Armijo
condition holds on $[0, \hat\alpha]$ with
$$\hat\alpha = \frac{2 \tilde\gamma^2}{L}
  \Bigl((1 - \rho) a - \frac{\varepsilon}{\tilde\gamma}\Bigr),$$
and the decrease is
$$\|g(x_{k+1})\|^2 \le (1 - \eta) \|g(x_k)\|^2, \qquad
  \eta = \max\Bigl\{0, \frac{4 \rho a \tilde\gamma^2}{L} \Bigl((1 - \rho) a -
  \frac{\varepsilon}{\tilde\gamma}\Bigr)\Bigr\}.$$
The printed proof takes $\alpha_k \ge \hat\alpha$, but the line search returns $\alpha_k \le 1$
and $\hat\alpha$ may exceed $1$. The stated $\eta$ survives under the hypothesis
$a \tilde\gamma^2 \le L$, which holds in the source ($L \ge \nu \gamma^2$,
`NewtonMR.mul_sq_le_of_isMorallySmooth`, with $a \le \nu$ and $\tilde\gamma \le \gamma$). If
$\hat\alpha > 1$, the step is $\alpha_k = 1$, and (3.5) at $\alpha = 1$ gives a decrease of at
least $(2(a - e) - u) \|g\|^2$ with $u = L / \tilde\gamma^2$ and $e = \varepsilon / \tilde\gamma$.
With $c = (1 - \rho) a - e$ one has $\eta = 4 \rho a c / u$ and
$$u \bigl(2(a - e) - u\bigr) - 4 \rho a c = (2c - u)(u - 2 \rho a) \ge 0,$$
because $a \le u < 2c$ forces $2 \rho a < a \le u$.

With a Lipschitz Hessian (1.4b), the unit step $x_{k+1} = x_k + p_k$ satisfies
$$\|g(x_{k+1})\| \le \frac{L_H}{2 \tilde\gamma^2} \|g(x_k)\|^2
  + \Bigl(\frac{\varepsilon}{\tilde\gamma} + r\Bigr) \|g(x_k)\|$$
whenever $\|p_k\| \le \|g_k\| / \tilde\gamma$ and $\|g_k + \tilde H_k p_k\| \le r \|g_k\|$; the
proof uses the Taylor bound `Optimization.norm_gradient_sub_le_of_hessian_lipschitzAnchored` in
place of the integral form of the source.

## Implementation notes

* The hypotheses of the source that the proofs do not use are dropped: $\tilde H$ need not be
  symmetric in `NewtonMR.norm_gradient_sq_step_le`, and $a \le 1$ is needed only to have
  $\eta \le 1$ in `NewtonMR.IsRun.norm_gradient_sq_le`.
* The quantities $\tilde\nu$, $\tilde\gamma$ and $\theta$ of the source enter only through the
  constants $a$ and $\tilde\gamma$ of the two direction properties; their perturbation bounds
  (Lemmas 2.4 and 3.1 of [liu2021convergence]) are not part of this module.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace NewtonMR

open Optimization (hessianOperator)

/-! ### The rate and the step bound -/

/-- The **step bound** of the proof of Theorems 3.4 and 3.16 of [liu2021convergence]:
$$\hat\alpha = \frac{2 \tilde\gamma^2}{L}
  \Bigl((1 - \rho) a - \frac{\varepsilon}{\tilde\gamma}\Bigr).$$
The Armijo condition (3.4) holds for every step in $[0, \min\{1, \hat\alpha\}]$
(`NewtonMR.isArmijo_of_le`). -/
noncomputable def stepBound (ρ a γ L ε : ℝ) : ℝ := 2 * γ ^ 2 / L * ((1 - ρ) * a - ε / γ)

/-- The **rate** of Theorems 3.4 and 3.16 of [liu2021convergence]:
$$\eta(\rho, a, \tilde\gamma, L, \varepsilon) = \max\Bigl\{0, \frac{4 \rho a \tilde\gamma^2}{L}
  \Bigl((1 - \rho) a - \frac{\varepsilon}{\tilde\gamma}\Bigr)\Bigr\}.$$
Theorem 3.4 is the case $a = \tilde\nu$, Theorem 3.16 the case $a = 1 - \theta$. With Lean's
division, the value is $0$ for $L = 0$. -/
noncomputable def decreaseRate (ρ a γ L ε : ℝ) : ℝ :=
  max 0 (4 * ρ * a * γ ^ 2 / L * ((1 - ρ) * a - ε / γ))

/-- The rate is $\eta = \max\{0, 2 \rho a \hat\alpha\}$ with $\hat\alpha$ the step bound. -/
theorem decreaseRate_eq_max_stepBound (ρ a γ L ε : ℝ) :
    decreaseRate ρ a γ L ε = max 0 (2 * ρ * a * stepBound ρ a γ L ε) := by
  rw [decreaseRate, stepBound]
  ring_nf

/-- The rate is nonnegative. -/
theorem decreaseRate_nonneg (ρ a γ L ε : ℝ) : 0 ≤ decreaseRate ρ a γ L ε := le_max_left _ _

/-- **Bounds on the rate** of Theorems 3.4 and 3.16 of [liu2021convergence]. Let $0 < \rho < 1$,
$0 \le a \le 1$, $\tilde\gamma > 0$, $\varepsilon \ge 0$ and $a \tilde\gamma^2 \le L$. Then
$$0 \le \eta \le 4 \rho (1 - \rho) a \le 1 .$$
The condition for $\eta > 0$ is `NewtonMR.decreaseRate_pos_iff`. -/
theorem decreaseRate_le_one {ρ a γ L ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hγ : 0 < γ) (hε : 0 ≤ ε) (hL : a * γ ^ 2 ≤ L) :
    0 ≤ decreaseRate ρ a γ L ε ∧ decreaseRate ρ a γ L ε ≤ 4 * ρ * (1 - ρ) * a ∧
      4 * ρ * (1 - ρ) * a ≤ 1 := by
  have h4 : 0 ≤ 4 * ρ * (1 - ρ) * a := by
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  refine ⟨decreaseRate_nonneg _ _ _ _ _, ?_, ?_⟩
  · refine max_le h4 ?_
    have hc : (1 - ρ) * a - ε / γ ≤ (1 - ρ) * a := by
      have : 0 ≤ ε / γ := by positivity
      linarith
    rcases eq_or_lt_of_le ha0 with ha | ha
    · subst ha; simp
    have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
    have hcoef : 4 * ρ * a * γ ^ 2 / L ≤ 4 * ρ := by
      rw [div_le_iff₀ hLpos]; nlinarith
    have hcoef0 : 0 ≤ 4 * ρ * a * γ ^ 2 / L := by positivity
    have h1ρa : 0 ≤ (1 - ρ) * a := by nlinarith
    calc 4 * ρ * a * γ ^ 2 / L * ((1 - ρ) * a - ε / γ)
        ≤ 4 * ρ * a * γ ^ 2 / L * ((1 - ρ) * a) := mul_le_mul_of_nonneg_left hc hcoef0
      _ ≤ 4 * ρ * ((1 - ρ) * a) := mul_le_mul_of_nonneg_right hcoef h1ρa
      _ = 4 * ρ * (1 - ρ) * a := by ring
  · nlinarith [sq_nonneg (2 * ρ - 1)]

/-- Let $\rho > 0$, $a \ge 0$, $\tilde\gamma > 0$ and $a \tilde\gamma^2 \le L$. Then the rate is
positive if and only if $\varepsilon < (1 - \rho) a \tilde\gamma$ and $a > 0$. -/
theorem decreaseRate_pos_iff {ρ a γ L ε : ℝ} (hρ0 : 0 < ρ) (ha0 : 0 ≤ a)
    (hγ : 0 < γ) (hL : a * γ ^ 2 ≤ L) :
    0 < decreaseRate ρ a γ L ε ↔ ε < (1 - ρ) * a * γ ∧ 0 < a := by
  have hc : 0 < (1 - ρ) * a - ε / γ ↔ ε < (1 - ρ) * a * γ := by
    rw [sub_pos, div_lt_iff₀ hγ]
  rw [decreaseRate, lt_max_iff, lt_self_iff_false, false_or]
  rcases eq_or_lt_of_le ha0 with ha | ha
  · subst ha; simp
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hcoef : 0 < 4 * ρ * a * γ ^ 2 / L := by positivity
  rw [mul_pos_iff_of_pos_left hcoef, hc]
  exact ⟨fun h => ⟨h, ha⟩, fun h => h.1⟩

/-! ### The Armijo condition and the one-step decrease -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x x₀ p : E} {H' : E →L[ℝ] E} {L ρ a γ ε : ℝ}

omit [CompleteSpace E] in
/-- The model slope along $p$ for the true Hessian exceeds the one for $\tilde H$ by at most
$\varepsilon \|p\| \|g\|$: if $\|(\tilde H - H) v\| \le \varepsilon \|v\|$ for all $v$, then
$\langle p, H g \rangle \le \langle p, \tilde H g \rangle + \varepsilon \|p\| \|g\|$. -/
theorem inner_le_inner_add {H : E →L[ℝ] E} {g : E} (hε : ∀ v, ‖(H' - H) v‖ ≤ ε * ‖v‖) :
    ⟪p, H g⟫ ≤ ⟪p, H' g⟫ + ε * ‖p‖ * ‖g‖ := by
  have h1 : ⟪p, H' g⟫ - ⟪p, H g⟫ = ⟪p, (H' - H) g⟫ := by
    rw [sub_apply, inner_sub_right]
  have h2 : -⟪p, (H' - H) g⟫ ≤ ‖p‖ * ‖(H' - H) g‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have h3 : ‖p‖ * ‖(H' - H) g‖ ≤ ‖p‖ * (ε * ‖g‖) :=
    mul_le_mul_of_nonneg_left (hε g) (norm_nonneg _)
  linarith

/-- Two elementary bounds used with $\|p\| \le \|g\| / \tilde\gamma$: for $\tilde\gamma > 0$,
$\varepsilon, L, P, G \ge 0$ and $P \le G / \tilde\gamma$,
$\varepsilon P G \le (\varepsilon / \tilde\gamma) G^2$ and $L P^2 \le (L / \tilde\gamma^2) G^2$. -/
theorem mul_le_of_le_div {P G : ℝ} (hγ : 0 < γ) (hP : 0 ≤ P) (hG : 0 ≤ G) (hε0 : 0 ≤ ε)
    (hL : 0 ≤ L) (h : P ≤ G / γ) : ε * P * G ≤ ε / γ * G ^ 2 ∧ L * P ^ 2 ≤ L / γ ^ 2 * G ^ 2 := by
  have hPG : P * γ ≤ G := (le_div_iff₀ hγ).1 h
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    have := mul_le_mul_of_nonneg_left hPG (mul_nonneg hε0 hG)
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (P * γ) ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hPG 2
    nlinarith

/-- **Steps admissible for the Armijo condition**, (3.6) of [liu2021convergence]. Let
$L \ge 0$, $\tilde\gamma > 0$ and $\varepsilon \ge 0$, and suppose that at $x$ the descent bound
(3.5) holds along $p$ for every step in $[0, 1]$:
$$\|g(x + \alpha p)\|^2 \le \|g(x)\|^2 + 2 \alpha \langle p, H(x) g(x) \rangle
  + \alpha^2 L \|p\|^2 .$$
Let $\|(\tilde H - H(x)) v\| \le \varepsilon \|v\|$ for all $v$,
$\langle p, \tilde H g(x) \rangle \le -a \|g(x)\|^2$ and $\|p\| \le \|g(x)\| / \tilde\gamma$. Then
the Armijo condition (3.4) holds for every $\alpha \in [0, \min\{1, \hat\alpha\}]$, where
$\hat\alpha$ = `NewtonMR.stepBound ρ a γ L ε`. -/
theorem isArmijo_of_le (hρ : ρ ≤ 1) (hL : 0 ≤ L) (hγ : 0 < γ) (hε0 : 0 ≤ ε)
    (hdesc : ∀ α ∈ Icc (0 : ℝ) 1, ‖gradient f (x + α • p)‖ ^ 2 ≤
      ‖gradient f x‖ ^ 2 + 2 * α * ⟪p, hessianOperator f x (gradient f x)⟫ +
        α ^ 2 * L * ‖p‖ ^ 2)
    (hε : ∀ v, ‖(H' - hessianOperator f x) v‖ ≤ ε * ‖v‖)
    (hdescent : ⟪p, H' (gradient f x)⟫ ≤ -a * ‖gradient f x‖ ^ 2)
    (hnorm : ‖p‖ ≤ ‖gradient f x‖ / γ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hα : α ≤ stepBound ρ a γ L ε) : IsArmijo f H' ρ x p α := by
  rw [isArmijo_iff]
  set G := ‖gradient f x‖ with hG
  have hd := hdesc α ⟨hα0, hα1⟩
  have hin := inner_le_inner_add (p := p) (g := gradient f x) hε
  obtain ⟨he, hl⟩ := mul_le_of_le_div hγ (norm_nonneg p) (norm_nonneg _) hε0 hL hnorm
  -- `α L / γ² ≤ 2 ((1 - ρ) a - ε / γ)` unless `α = 0`
  have hkey : α * (α * (L / γ ^ 2)) ≤ α * (2 * ((1 - ρ) * a - ε / γ)) := by
    rcases eq_or_lt_of_le hL with hL0 | hLpos
    · subst hL0
      have : α = 0 := le_antisymm (by simpa [stepBound] using hα) hα0
      simp [this]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    have := hα
    rw [stepBound, div_mul_eq_mul_div, le_div_iff₀ hLpos] at this
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hαe : α * (ε * ‖p‖ * G) ≤ α * (ε / γ * G ^ 2) := mul_le_mul_of_nonneg_left he hα0
  have hαl : α ^ 2 * (L * ‖p‖ ^ 2) ≤ α ^ 2 * (L / γ ^ 2 * G ^ 2) :=
    mul_le_mul_of_nonneg_left hl (sq_nonneg α)
  have hαs : α * ((1 - ρ) * ⟪p, H' (gradient f x)⟫) ≤ α * ((1 - ρ) * (-a * G ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdescent (by linarith)) hα0
  have hαt := mul_le_mul_of_nonneg_left hin hα0
  have hkG := mul_le_mul_of_nonneg_right hkey (sq_nonneg G)
  linarith

/-- **The unit step when the step bound exceeds $1$.** Let $\rho > 0$, $a > 0$,
$\tilde\gamma > 0$, $\varepsilon \ge 0$ and $a \tilde\gamma^2 \le L$, and let the step bound of
`NewtonMR.stepBound` satisfy $\hat\alpha > 1$. Then
$$\eta \le 2 \Bigl(a - \frac{\varepsilon}{\tilde\gamma}\Bigr) - \frac{L}{\tilde\gamma^2},$$
so the decrease that the descent bound (3.5) gives for the step $\alpha = 1$ is at least
$\eta \|g\|^2$. With $u = L / \tilde\gamma^2$ and $c = (1 - \rho) a - \varepsilon / \tilde\gamma$
this is $u (2(a - \varepsilon/\tilde\gamma) - u) - 4 \rho a c = (2c - u)(u - 2 \rho a) \ge 0$,
where $a \le u < 2c$ forces $2 \rho a < a$. -/
theorem decreaseRate_le_of_one_lt_stepBound (hρ0 : 0 < ρ) (ha : 0 < a) (hγ : 0 < γ)
    (hε : 0 ≤ ε) (hL : a * γ ^ 2 ≤ L) (h1 : 1 < stepBound ρ a γ L ε) :
    decreaseRate ρ a γ L ε ≤ 2 * (a - ε / γ) - L / γ ^ 2 := by
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set u := L / γ ^ 2 with hu
  set e := ε / γ with he
  set c := (1 - ρ) * a - e with hc
  have hupos : 0 < u := by positivity
  have hau : a ≤ u := by rw [hu, le_div_iff₀ hγ2]; exact hL
  have hsb : stepBound ρ a γ L ε = 2 * c / u := by
    rw [stepBound, hu, hc, he]; field_simp
  have hη : 4 * ρ * a * γ ^ 2 / L * c = 4 * ρ * a * c / u := by
    rw [hu]; field_simp
  rw [hsb, lt_div_iff₀ hupos, one_mul] at h1
  have he0 : 0 ≤ e := by positivity
  have hρa : 2 * ρ * a < a := by nlinarith
  have hprod : 0 ≤ (2 * c - u) * (u - 2 * ρ * a) := mul_nonneg (by linarith) (by linarith)
  rw [decreaseRate, hη]
  refine max_le ?_ ?_
  · nlinarith
  · rw [div_le_iff₀ hupos]
    nlinarith

/-- **One-step decrease**: Theorems 3.4 and 3.16 of [liu2021convergence] in a common form. Let
$f : E \to \mathbb{R}$ and its gradient $g$ be differentiable everywhere, let $f$ be morally smooth
at $x_0$ with constant $L$, and let $\|g(x)\| \le \|g(x_0)\|$. Let $\tilde H$ satisfy
$\|(\tilde H - H(x)) v\| \le \varepsilon \|v\|$ for all $v$, with $\varepsilon \ge 0$. Let
$0 < \rho < 1$, $a > 0$, $\tilde\gamma > 0$ and $a \tilde\gamma^2 \le L$, and let the direction
$p$ satisfy
$$\langle p, \tilde H g(x) \rangle \le -a \|g(x)\|^2, \qquad
  \|p\| \le \frac{\|g(x)\|}{\tilde\gamma}.$$
If $\alpha$ is a line-search step for $(x, p)$ (`NewtonMR.IsLineSearchStep`), then
$$\|g(x + \alpha p)\|^2 \le (1 - \eta) \|g(x)\|^2,$$
with $\eta$ = `NewtonMR.decreaseRate ρ a γ L ε`.

Theorem 3.4 of the source is the exact direction with $a = \tilde\nu$, Theorem 3.16 the inexact
direction (3.3) with $a = 1 - \theta$; the source assumes $\tilde H$ symmetric and $a \le 1$, which
the proof does not use. The hypothesis $a \tilde\gamma^2 \le L$ holds in the source, where
$a \le \nu$, $\tilde\gamma \le \gamma$ and $\nu \gamma^2 \le L$
(`NewtonMR.mul_sq_le_of_isMorallySmooth`).

The proof distinguishes two cases. If the step bound $\hat\alpha$ of `NewtonMR.stepBound` is at
most $1$, then $\alpha \ge \hat\alpha$. Otherwise $\alpha = 1$, and the descent bound (3.5) at
$\alpha = 1$ gives the decrease $\eta \|g(x)\|^2$ by
`NewtonMR.decreaseRate_le_of_one_lt_stepBound`. -/
theorem norm_gradient_sq_step_le (hL : IsMorallySmooth f x₀ L) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f)) (hx : ‖gradient f x‖ ≤ ‖gradient f x₀‖)
    (hε : ∀ v, ‖(H' - hessianOperator f x) v‖ ≤ ε * ‖v‖) (hε0 : 0 ≤ ε) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (ha : 0 < a) (hγ : 0 < γ) (haL : a * γ ^ 2 ≤ L)
    (hdescent : ⟪p, H' (gradient f x)⟫ ≤ -a * ‖gradient f x‖ ^ 2)
    (hnorm : ‖p‖ ≤ ‖gradient f x‖ / γ) {α : ℝ} (hstep : IsLineSearchStep f H' ρ x p α) :
    ‖gradient f (x + α • p)‖ ^ 2 ≤ (1 - decreaseRate ρ a γ L ε) * ‖gradient f x‖ ^ 2 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) haL
  have hdesc := norm_gradient_sq_le_of_isMorallySmooth hL hf hg hx p
  set G := ‖gradient f x‖ with hG
  have hA := isArmijo_iff.1 hstep.isArmijo
  rw [← hG] at hA
  have hα0 := hstep.nonneg
  have haG : 0 ≤ a * G ^ 2 := by positivity
  have hαaG := mul_nonneg hα0 haG
  -- the Armijo decrease `2 ρ α ⟪p, H' g⟫ ≤ -2 ρ α a G²`
  have hsα : 2 * ρ * α * ⟪p, H' (gradient f x)⟫ ≤ 2 * ρ * α * (-a * G ^ 2) :=
    mul_le_mul_of_nonneg_left hdescent (by positivity)
  set sb := stepBound ρ a γ L ε with hsb
  rcases le_or_gt sb 0 with hsb0 | hsb0
  · have hη : decreaseRate ρ a γ L ε = 0 := by
      rw [decreaseRate_eq_max_stepBound, ← hsb]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsb0)
    rw [hη]
    nlinarith
  -- `min 1 sb` is admissible, hence at most the line-search step
  have hβ : min 1 sb ≤ α := hstep.le_of_forall (min 1 sb) ⟨le_min zero_le_one hsb0.le,
    min_le_left _ _⟩ fun α' hα' => isArmijo_of_le hρ1.le hLpos.le hγ hε0
      (fun β _ => hdesc β) hε hdescent hnorm hα'.1
      (hα'.2.trans (min_le_left _ _)) (hα'.2.trans (min_le_right _ _))
  rcases le_or_gt sb 1 with hsb1 | hsb1
  · have hη : decreaseRate ρ a γ L ε = 2 * ρ * a * sb := by
      rw [decreaseRate_eq_max_stepBound, ← hsb]
      exact max_eq_right (by positivity)
    rw [min_eq_right hsb1] at hβ
    have := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2 * ρ * (a * G ^ 2))
    rw [hη]
    nlinarith
  · -- the step is `1`, and the descent bound at `α = 1` gives the decrease
    rw [min_eq_left hsb1.le] at hβ
    have hα1 : α = 1 := le_antisymm hstep.le_one hβ
    have hη := decreaseRate_le_of_one_lt_stepBound hρ0 ha hγ hε0 haL hsb1
    have h1 := hdesc 1
    rw [hα1]
    have hin := inner_le_inner_add (p := p) (g := gradient f x) hε
    obtain ⟨he, hl⟩ := mul_le_of_le_div hγ (norm_nonneg p) (norm_nonneg _) hε0 hLpos.le hnorm
    have hηG := mul_le_mul_of_nonneg_right hη (sq_nonneg G)
    nlinarith

/-! ### Linear convergence of a run -/

/-- **One iteration of a run.** Under the hypotheses of `NewtonMR.norm_gradient_sq_step_le` at
the iterate $x_k$ of a run of Algorithm 3.1 of [liu2021convergence], with moral smoothness at
$x_0$ and $\|g(x_k)\| \le \|g(x_0)\|$,
$$\|g(x_{k+1})\|^2 \le (1 - \eta) \|g(x_k)\|^2 .$$
-/
theorem IsRun.norm_gradient_sq_succ_le {dir : (E →L[ℝ] E) → E → E → Prop} {xs ps : ℕ → E}
    {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E} (hrun : IsRun f dir ρ xs ps αs Hs)
    (hL : IsMorallySmooth f (xs 0) L) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f)) (hε0 : 0 ≤ ε) (ha : 0 < a) (hγ : 0 < γ)
    (haL : a * γ ^ 2 ≤ L) {k : ℕ} (hk : ‖gradient f (xs k)‖ ≤ ‖gradient f (xs 0)‖)
    (hε : ∀ v, ‖(Hs k - hessianOperator f (xs k)) v‖ ≤ ε * ‖v‖)
    (hdescent : ⟪ps k, Hs k (gradient f (xs k))⟫ ≤ -a * ‖gradient f (xs k)‖ ^ 2)
    (hnorm : ‖ps k‖ ≤ ‖gradient f (xs k)‖ / γ) :
    ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - decreaseRate ρ a γ L ε) * ‖gradient f (xs k)‖ ^ 2 := by
  rw [hrun.succ k]
  exact norm_gradient_sq_step_le hL hf hg hk hε hε0 hrun.rho_pos hrun.rho_lt_one ha hγ haL
    hdescent hnorm (hrun.isLineSearchStep k)

/-- **Linear convergence of a run** of Algorithm 3.1 of [liu2021convergence] (Theorems 3.4 and
3.16 applied at every iteration). Let $(x_k, p_k, \alpha_k, \tilde H_k)$ be a run
(`NewtonMR.IsRun`) with line-search parameter $\rho$, let $f$ and its gradient $g$ be
differentiable everywhere, and let $f$ be morally smooth at $x_0$ with constant $L$. Let
$\varepsilon \ge 0$, $0 < a \le 1$, $\tilde\gamma > 0$ and $a \tilde\gamma^2 \le L$, and suppose
that at every $k$ with $\|g(x_k)\| \le \|g(x_0)\|$:
$\|(\tilde H_k - H(x_k)) v\| \le \varepsilon \|v\|$ for all $v$,
$\langle p_k, \tilde H_k g(x_k) \rangle \le -a \|g(x_k)\|^2$ and
$\|p_k\| \le \|g(x_k)\| / \tilde\gamma$. Then for every $k$,
$$\|g(x_k)\|^2 \le (1 - \eta)^k \|g(x_0)\|^2, \qquad \|g(x_{k+1})\| \le \|g(x_k)\|, \qquad
  \|g(x_k)\| \le \|g(x_0)\|,$$
with $\eta$ = `NewtonMR.decreaseRate ρ a γ L ε` $\in [0, 1]$; in particular every $x_k$ lies in
the sublevel set $\mathcal{X}_0$. -/
theorem IsRun.norm_gradient_sq_le {dir : (E →L[ℝ] E) → E → E → Prop} {xs ps : ℕ → E}
    {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E} (hrun : IsRun f dir ρ xs ps αs Hs)
    (hL : IsMorallySmooth f (xs 0) L) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f)) (hε0 : 0 ≤ ε) (ha : 0 < a) (ha1 : a ≤ 1) (hγ : 0 < γ)
    (haL : a * γ ^ 2 ≤ L)
    (hε : ∀ k, ‖gradient f (xs k)‖ ≤ ‖gradient f (xs 0)‖ →
      ∀ v, ‖(Hs k - hessianOperator f (xs k)) v‖ ≤ ε * ‖v‖)
    (hdescent : ∀ k, ‖gradient f (xs k)‖ ≤ ‖gradient f (xs 0)‖ →
      ⟪ps k, Hs k (gradient f (xs k))⟫ ≤ -a * ‖gradient f (xs k)‖ ^ 2)
    (hnorm : ∀ k, ‖gradient f (xs k)‖ ≤ ‖gradient f (xs 0)‖ →
      ‖ps k‖ ≤ ‖gradient f (xs k)‖ / γ) (k : ℕ) :
    ‖gradient f (xs k)‖ ^ 2 ≤ (1 - decreaseRate ρ a γ L ε) ^ k * ‖gradient f (xs 0)‖ ^ 2 ∧
      ‖gradient f (xs (k + 1))‖ ≤ ‖gradient f (xs k)‖ ∧
      ‖gradient f (xs k)‖ ≤ ‖gradient f (xs 0)‖ := by
  obtain ⟨hη0, hη1, h41⟩ := decreaseRate_le_one (ε := ε) hrun.rho_pos hrun.rho_lt_one ha.le ha1
    hγ hε0 haL
  set η := decreaseRate ρ a γ L ε
  have hstep : ∀ k, ‖gradient f (xs k)‖ ≤ ‖gradient f (xs 0)‖ →
      ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - η) * ‖gradient f (xs k)‖ ^ 2 := fun k hk =>
    hrun.norm_gradient_sq_succ_le hL hf hg hε0 ha hγ haL hk (hε k hk) (hdescent k hk) (hnorm k hk)
  have hmono : ∀ k, ‖gradient f (xs k)‖ ≤ ‖gradient f (xs 0)‖ →
      ‖gradient f (xs (k + 1))‖ ≤ ‖gradient f (xs k)‖ := fun k hk => by
    have h := hstep k hk
    have : ‖gradient f (xs (k + 1))‖ ^ 2 ≤ ‖gradient f (xs k)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖gradient f (xs k)‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hmem : ∀ k, ‖gradient f (xs k)‖ ≤ ‖gradient f (xs 0)‖ ∧
      ‖gradient f (xs k)‖ ^ 2 ≤ (1 - η) ^ k * ‖gradient f (xs 0)‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨(hmono k ih.1).trans ih.1, ?_⟩
      calc ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - η) * ‖gradient f (xs k)‖ ^ 2 := hstep k ih.1
        _ ≤ (1 - η) * ((1 - η) ^ k * ‖gradient f (xs 0)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih.2 (by linarith)
        _ = (1 - η) ^ (k + 1) * ‖gradient f (xs 0)‖ ^ 2 := by ring
  exact ⟨(hmem k).2, hmono k (hmem k).1, (hmem k).1⟩

/-! ### The unit step -/

/-- **The unit step** (Theorems 3.8 and 3.18 of [liu2021convergence], general form). Let
$f : E \to \mathbb{R}$ be twice continuously differentiable at every point of the segment
$[x, x + p]$, with $\|H(y) - H(x)\| \le L_H \|y - x\|$ for all $y \in [x, x + p]$ and
$L_H \ge 0$. Let $\|(\tilde H - H(x)) v\| \le \varepsilon \|v\|$ for all $v$, with
$\varepsilon \ge 0$, let $\tilde\gamma > 0$, and let
$$\|p\| \le \frac{\|g(x)\|}{\tilde\gamma}, \qquad \|g(x) + \tilde H p\| \le r \|g(x)\| .$$
Then
$$\|g(x + p)\| \le \frac{L_H}{2 \tilde\gamma^2} \|g(x)\|^2
  + \Bigl(\frac{\varepsilon}{\tilde\gamma} + r\Bigr) \|g(x)\| .$$
Theorem 3.8 is the exact direction, where $g + \tilde H p = g - \tilde P g$ and
$r = \sqrt{1 - \tilde\nu}$; Theorem 3.18 is the inexact direction with $r = \sqrt{\theta}$, (3.8b).
The source assumes (1.4b) globally; only the segment is used. The proof uses the Taylor bound
`Optimization.norm_gradient_sub_le_of_hessian_lipschitzAnchored`,
$\|g(x + p) - g(x) - H(x) p\| \le \frac{L_H}{2} \|p\|^2$, in place of the integral form of the
source. -/
theorem norm_gradient_add_le {LH r : ℝ}
    (hf : ∀ y ∈ segment ℝ x (x + p), ContDiffAt ℝ 2 f y)
    (hH : ∀ y ∈ segment ℝ x (x + p),
      ‖hessianOperator f y - hessianOperator f x‖ ≤ LH * ‖y - x‖)
    (hLH : 0 ≤ LH) (hε : ∀ v, ‖(H' - hessianOperator f x) v‖ ≤ ε * ‖v‖) (hε0 : 0 ≤ ε)
    (hγ : 0 < γ) (hp : ‖p‖ ≤ ‖gradient f x‖ / γ) (hr : ‖gradient f x + H' p‖ ≤ r * ‖gradient f x‖) :
    ‖gradient f (x + p)‖ ≤
      LH / (2 * γ ^ 2) * ‖gradient f x‖ ^ 2 + (ε / γ + r) * ‖gradient f x‖ := by
  have hT := Optimization.norm_gradient_sub_le_of_hessian_lipschitzAnchored hf hH
  set G := ‖gradient f x‖
  have hsplit : gradient f (x + p) =
      (gradient f (x + p) - gradient f x - hessianOperator f x p) + (gradient f x + H' p) -
        (H' - hessianOperator f x) p := by
    rw [sub_apply]; abel
  obtain ⟨-, hl⟩ := mul_le_of_le_div hγ (norm_nonneg p) (norm_nonneg _) hε0 hLH hp
  have he : ε * ‖p‖ ≤ ε / γ * G := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hp hε0
  have h1 := norm_sub_le ((gradient f (x + p) - gradient f x - hessianOperator f x p) +
    (gradient f x + H' p)) ((H' - hessianOperator f x) p)
  have h2 := norm_add_le (gradient f (x + p) - gradient f x - hessianOperator f x p)
    (gradient f x + H' p)
  have h3 := hε p
  rw [← hsplit] at h1
  have h4 : LH / (2 * γ ^ 2) * G ^ 2 = LH / γ ^ 2 * G ^ 2 / 2 := by ring
  rw [h4]
  nlinarith

/-- If $0 \le t$, $s \le c_1 t^2 + c_2 t$ and $c_1 t \le c - c_2$, then $s \le c t$. -/
theorem le_mul_of_mul_le_sub {c₁ c₂ c t s : ℝ} (ht : 0 ≤ t) (hs : s ≤ c₁ * t ^ 2 + c₂ * t)
    (h : c₁ * t ≤ c - c₂) : s ≤ c * t := by
  nlinarith [mul_le_mul_of_nonneg_right h ht]

/-- **Local linear rate** (Remark 3.10 of [liu2021convergence]). Let $c_1, c_2, c \in \mathbb{R}$
with $c_2 < c$. Then there is $r > 0$ such that for all $s, t$ with $0 \le t \le r$,
$$s \le c_1 t^2 + c_2 t \implies s \le c\, t .$$
With $s = \|g(x_{k+1})\|$ and $t = \|g(x_k)\|$ and the constants of
`NewtonMR.norm_gradient_add_le`, every rate $c \in (c_2, 1)$ is attained once $\|g(x_k)\| \le r$.
One can take $r = (c - c_2) / (|c_1| + 1)$. -/
theorem le_mul_of_le_quadratic {c₁ c₂ c : ℝ} (hc : c₂ < c) :
    ∃ r > 0, ∀ t s : ℝ, 0 ≤ t → t ≤ r → s ≤ c₁ * t ^ 2 + c₂ * t → s ≤ c * t := by
  have hpos : 0 < |c₁| + 1 := by positivity
  refine ⟨(c - c₂) / (|c₁| + 1), div_pos (by linarith) hpos, fun t s ht htr hs => ?_⟩
  refine le_mul_of_mul_le_sub ht hs ?_
  rw [le_div_iff₀ hpos] at htr
  nlinarith [le_abs_self c₁, mul_le_mul_of_nonneg_right (le_abs_self c₁) ht]

end NewtonMR
