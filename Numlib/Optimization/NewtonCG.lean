/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.CappedCG
import Numlib.Optimization.LineSearch.CubicDecrease

/-!
# The damped Newton-CG method with negative curvature steps

The method of [royer2020newton] (Algorithm 3) minimizes a twice continuously differentiable
$f : E \to \mathbb{R}$ on a finite-dimensional real inner product space. At an iterate $x$ with
$g = \nabla f(x)$ and $H = \nabla^2 f(x)$: if $\|g\| > \varepsilon_g$, Capped CG
(`Numlib.NumericalLinearAlgebra.Krylov.CappedCG`) is applied to $(H + 2\varepsilon_H I) y = -g$
and returns either an inexact damped Newton step (SOL) or a negative curvature direction (NC),
which is rescaled. Otherwise a minimum eigenvalue oracle (Procedure 2) either certifies
$\lambda_{\min}(H) \ge -\varepsilon_H$, and the method stops, or returns a unit direction of
curvature at most $-\varepsilon_H/2$, which is rescaled. A backtracking line search with the cubic
decrease condition $f(x + \alpha d) < f(x) - \frac{\eta}{6}\alpha^3\|d\|^3$
(`Numlib.Optimization.LineSearch.CubicDecrease`) gives the next iterate.

This file defines the method: the search direction at a point (`NewtonCG.direction`) and the
iterates driven by a sequence of oracle seeds (`NewtonCG.run`). It contains the rescaling of
negative curvature directions, the bounds (3) on a compact level set, Lemma 3 of [royer2020newton]
for the directions of the method, a bound on the length of every search direction, and the two
decrease lemmas: a damped Newton step satisfying (13a)–(13c) decreases $f$ by
$c_{sol}\min\{\|\nabla f(x^+)\|^3\varepsilon^{-3}, \varepsilon^3\}$ (Lemma 4 of [royer2020newton]),
and a rescaled negative curvature direction of length at least $\gamma$ decreases $f$ by
$c_{nc}\gamma^3$ (Lemmas 5 and 6).

## Main definitions

* `NewtonCG.ncScale`: the rescaling $d \mapsto -\operatorname{sgn}(\langle d, g\rangle)
  \frac{|\langle H d, d\rangle|}{\|d\|^2}\frac{d}{\|d\|}$ of a negative curvature direction.
* `NewtonCG.Params`, `NewtonCG.Params.Valid`: the parameters of Algorithm 3.
* `NewtonCG.trialRadius`: the bound $\max\{1.1\,U_g/\varepsilon_H, U_H\}$ on the search
  directions.
* `NewtonCG.cSol`, `NewtonCG.cNc`: the decrease constants of Lemmas 4 and 5.
* `NewtonCG.direction`: the search direction of Algorithm 3 at $x$ with oracle seed $s$, or `none`
  when the method stops.
* `NewtonCG.run`, `NewtonCG.TerminatesAt`: the iterates $x_k$ of Algorithm 3 for a seed sequence
  $\omega$, and termination at iteration $k$.

## Main results

* `NewtonCG.ncScale_spec`: the rescaled direction $d_k$ has $\langle d_k, g\rangle \le 0$,
  $\langle H d_k, d_k\rangle = -\|d_k\|^3$ and $\|d_k\| \ge \gamma$ when
  $\langle H d, d\rangle \le -\gamma\|d\|^2$ ((15), (29)).
* `NewtonCG.exists_bounds_of_isCompact`: the bounds $f_{low}, U_g, U_H$ of (3) on a compact level
  set.
* `NewtonCG.direction_capped_spec`: Lemma 3, the direction from Capped CG satisfies (13a)–(13c) or
  is a rescaled negative curvature direction of length at least $\varepsilon_H$.
* `NewtonCG.norm_direction_le`: every search direction has length at most
  $\max\{1.1\,U_g/\varepsilon_H, U_H\}$.
* `NewtonCG.decrease_sol`: Lemma 4, the damped Newton step.
* `NewtonCG.decrease_nc`: Lemmas 5 and 6, the negative curvature step.

## Proof outline

For the damped Newton step, the cubic upper bound and (13a), (13c) show that a rejected step
$\alpha \in (0, 1]$ has $\alpha^2 \ge 3(1 - \zeta)\varepsilon/((L + \eta)\|d\|)$. If the unit step
is accepted, the gradient bound $\|\nabla f(x + d) - \nabla f(x) - \nabla^2 f(x) d\| \le
\frac{L}{2}\|d\|^2$ and (13c) give
$2\|\nabla f(x + d)\| \le L\|d\|^2 + (4 + \zeta)\varepsilon\|d\|$, hence a lower bound on
$\|d\|$. Otherwise the accepted step $\alpha$ has
$\alpha^2\|d\| \ge 3\theta^2(1 - \zeta)\varepsilon/(L + \eta)$ and the decrease
$\frac{\eta}{6}\alpha^3\|d\|^3 \ge \frac{\eta}{6}(\alpha^2\|d\|)^3$ is bounded below.

## Implementation notes

* The minimum eigenvalue oracle of Algorithm 3 is abstract: `meo : (E →L[ℝ] E) → S → Option E`
  with a seed space $S$, where `none` is the certificate and `some v` a direction
  (`NewtonCG.IsMinEigOracle` in `Numlib.Optimization.NewtonCG.MinEigOracle` states Procedure 2 and
  Assumption 3 of [royer2020newton]). The run of the method is deterministic given a seed sequence
  $\omega : \mathbb{N} \to S$, iteration $k$ using $\omega_k$; the complexity results are in
  `Numlib.Optimization.NewtonCG.Complexity`.
* The negative curvature rescaling takes $\operatorname{sgn}(0) = 1$: with
  $\operatorname{sgn}(0) = 0$, as `Real.sign` would give, the step would vanish when $d \perp g$
  and (15) would fail.
* Smoothness: `∀ y ∈ C, ContDiffAt ℝ 2 f y` and `IteratedFDerivLipschitzOn f 2 L C` for a convex
  set $C$ with $x, x + d \in C$. The gradient is `gradient f x` and the Hessian
  `Optimization.hessianOperator f x`. The complexity theorems apply the decrease lemmas with
  $C = \bar B(x_k, R)$ inside the smoothness set, where $R$ = `NewtonCG.trialRadius` bounds every
  search direction at a point of the level set. So no convexity of the smoothness set and no
  hypothesis on the trial points of a particular run is needed.
* The ceilings $\lceil \cdot \rceil_+$ in $j_{sol}$ and $j_{nc}$ are `Nat.ceil`.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace NewtonCG

section Scale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **negative curvature rescaling** of Algorithm 3 of [royer2020newton], (17). For a bounded
linear operator $H$ on $E$ and $g, d \in E$,
$$\mathrm{ncScale}(H, g, d) = -\sigma \frac{|\langle H d, d\rangle|}{\|d\|^2}\frac{d}{\|d\|},
\qquad \sigma = \begin{cases} 1 & \langle d, g\rangle \ge 0, \\ -1 & \langle d, g\rangle < 0.
\end{cases}$$
For a unit vector $v$ this is $-\sigma |\langle H v, v\rangle| v$, the rescaling of the oracle
output.

The sign $\sigma$ of $0$ is $1$. For $d = 0$ the value is $0$. -/
noncomputable def ncScale (H : E →L[ℝ] E) (g d : E) : E :=
  ((if 0 ≤ ⟪d, g⟫ then -1 else 1) * (|⟪H d, d⟫| / ‖d‖ ^ 2 / ‖d‖)) • d

variable {H : E →L[ℝ] E} {g d : E}

/-- The rescaled direction is $\mathrm{ncScale}(H, g, d) = c\,d$ with
$c = -\sigma |\langle H d, d\rangle| / \|d\|^3$. -/
theorem ncScale_def (H : E →L[ℝ] E) (g d : E) :
    ncScale H g d = ((if 0 ≤ ⟪d, g⟫ then -1 else 1) * (|⟪H d, d⟫| / ‖d‖ ^ 2 / ‖d‖)) • d :=
  rfl

/-- The rescaled direction is not an ascent direction: $\langle \mathrm{ncScale}(H, g, d), g\rangle
\le 0$. -/
theorem inner_ncScale_le (H : E →L[ℝ] E) (g d : E) : ⟪ncScale H g d, g⟫ ≤ 0 := by
  rw [ncScale_def, real_inner_smul_left]
  have hs : 0 ≤ |⟪H d, d⟫| / ‖d‖ ^ 2 / ‖d‖ := by positivity
  split_ifs with h
  · nlinarith
  · nlinarith

/-- The length of the rescaled direction: $\|\mathrm{ncScale}(H, g, d)\| =
|\langle H d, d\rangle| / \|d\|^2$ (both sides are $0$ for $d = 0$). -/
theorem norm_ncScale (H : E →L[ℝ] E) (g d : E) :
    ‖ncScale H g d‖ = |⟪H d, d⟫| / ‖d‖ ^ 2 := by
  rw [ncScale_def, norm_smul, norm_mul]
  have hσ : ‖(if 0 ≤ ⟪d, g⟫ then (-1 : ℝ) else 1)‖ = 1 := by split_ifs <;> simp
  rw [hσ, one_mul, Real.norm_of_nonneg (by positivity)]
  rcases (norm_nonneg d).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · field_simp

/-- The rescaled direction is at most as long as the operator norm: $\|\mathrm{ncScale}(H, g,
d)\| \le \|H\|$. -/
theorem norm_ncScale_le (H : E →L[ℝ] E) (g d : E) : ‖ncScale H g d‖ ≤ ‖H‖ := by
  rw [norm_ncScale]
  rcases (norm_nonneg d).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [div_le_iff₀ (by positivity)]
    calc |⟪H d, d⟫| ≤ ‖H d‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖H‖ * ‖d‖ * ‖d‖ := by gcongr; exact H.le_opNorm d
      _ = ‖H‖ * ‖d‖ ^ 2 := by ring

/-- If $\langle H d, d\rangle \le 0$, the rescaled direction $d_k = \mathrm{ncScale}(H, g, d)$
satisfies $\langle H d_k, d_k\rangle = -\|d_k\|^3$. -/
theorem inner_apply_ncScale (hHd : ⟪H d, d⟫ ≤ 0) :
    ⟪H (ncScale H g d), ncScale H g d⟫ = -‖ncScale H g d‖ ^ 3 := by
  rw [norm_ncScale, ncScale_def, map_smul, real_inner_smul_left, real_inner_smul_right,
    abs_of_nonpos hHd]
  have hσ : ∀ s : ℝ, (if 0 ≤ ⟪d, g⟫ then (-1 : ℝ) else 1) * s *
      ((if 0 ≤ ⟪d, g⟫ then (-1 : ℝ) else 1) * s) = s * s := by
    intro s; split_ifs <;> ring
  rw [← mul_assoc, hσ]
  rcases (norm_nonneg d).eq_or_lt with h0 | hpos
  · have hd : d = 0 := norm_eq_zero.1 h0.symm
    subst hd; simp
  · field_simp

/-- **Rescaled negative curvature directions.** Let $H$ be a bounded linear operator on a real inner
product space $E$, $g, d \in E$ with $d \ne 0$, and $\gamma > 0$ with $\langle H d, d\rangle
\le -\gamma\|d\|^2$. Then $d_k = \mathrm{ncScale}(H, g, d)$ satisfies $\langle d_k, g\rangle \le 0$,
$\langle H d_k, d_k\rangle = -\|d_k\|^3$, $\|d_k\| = |\langle H d, d\rangle|/\|d\|^2$, $\|d_k\| \ge
\gamma$, and $d_k = c\,d$ for some $c \ne 0$.

The rescaled direction is `NewtonCG.ncScale H g d`.

This is (15) and (29) of [royer2020newton], and the NC case of Lemma 3. -/
theorem ncScale_spec {γ : ℝ} (hγ : 0 < γ) (hd : d ≠ 0) (hHd : ⟪H d, d⟫ ≤ -γ * ‖d‖ ^ 2) :
    ⟪ncScale H g d, g⟫ ≤ 0 ∧ ⟪H (ncScale H g d), ncScale H g d⟫ = -‖ncScale H g d‖ ^ 3 ∧
      ‖ncScale H g d‖ = |⟪H d, d⟫| / ‖d‖ ^ 2 ∧ γ ≤ ‖ncScale H g d‖ ∧
      ∃ c : ℝ, c ≠ 0 ∧ ncScale H g d = c • d := by
  have ht : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hneg : ⟪H d, d⟫ ≤ 0 := hHd.trans (by nlinarith [sq_nonneg ‖d‖])
  have habs : γ * ‖d‖ ^ 2 ≤ |⟪H d, d⟫| := by
    rw [abs_of_nonpos hneg]; linarith
  have hγle : γ ≤ |⟪H d, d⟫| / ‖d‖ ^ 2 := by rwa [le_div_iff₀ (by positivity)]
  refine ⟨inner_ncScale_le H g d, inner_apply_ncScale hneg, norm_ncScale H g d,
    (norm_ncScale H g d).symm ▸ hγle, _, ?_, ncScale_def H g d⟩
  have hs : 0 < |⟪H d, d⟫| / ‖d‖ ^ 2 / ‖d‖ := div_pos (hγ.trans_le hγle) ht
  split_ifs <;> simp [hs.ne']

end Scale

/-! ### Parameters -/

/-- The **parameters of Algorithm 3** of [royer2020newton]: the tolerances $\varepsilon_g$ and
$\varepsilon_H$, the backtracking factor $\theta$, the accuracy $\zeta$, the decrease parameter
$\eta$ and the initial curvature bound $M_0$ passed to Capped CG ($0$ when not provided). The
conditions on them are `NewtonCG.Params.Valid`. -/
structure Params where
  /-- The first-order tolerance $\varepsilon_g$. -/
  εg : ℝ
  /-- The second-order tolerance $\varepsilon_H$. -/
  εH : ℝ
  /-- The backtracking factor $\theta$. -/
  θ : ℝ
  /-- The accuracy parameter $\zeta$ of Capped CG. -/
  ζ : ℝ
  /-- The sufficient decrease parameter $\eta$. -/
  η : ℝ
  /-- The initial upper bound $M_0$ on the Hessian norm passed to Capped CG. -/
  M₀ : ℝ

/-- The parameters of Algorithm 3 of [royer2020newton] are **valid** if $\varepsilon_g > 0$,
$\varepsilon_H > 0$, $\theta \in (0, 1)$, $\zeta \in (0, 1)$, $\eta > 0$ and $M_0 \ge 0$. -/
structure Params.Valid (P : Params) : Prop where
  /-- $\varepsilon_g > 0$. -/
  εg_pos : 0 < P.εg
  /-- $\varepsilon_H > 0$. -/
  εH_pos : 0 < P.εH
  /-- $\theta > 0$. -/
  θ_pos : 0 < P.θ
  /-- $\theta < 1$. -/
  θ_lt_one : P.θ < 1
  /-- $\zeta > 0$. -/
  ζ_pos : 0 < P.ζ
  /-- $\zeta < 1$. -/
  ζ_lt_one : P.ζ < 1
  /-- $\eta > 0$. -/
  η_pos : 0 < P.η
  /-- $M_0 \ge 0$. -/
  M₀_nonneg : 0 ≤ P.M₀

/-! ### Bounds on the level set -/

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Let $E$ be a real Hilbert space, $f : E \to \mathbb{R}$ and $x_0 \in E$, and suppose that the
level set $\mathcal{L} = \{x \mid f(x) \le f(x_0)\}$ is compact and $f$ is twice continuously
differentiable at every point of $\mathcal{L}$. Then there are $f_{low} \in \mathbb{R}$, $U_g > 0$
and $U_H > 0$ with
$$f(x) \ge f_{low}, \qquad \|\nabla f(x)\| \le U_g, \qquad \|\nabla^2 f(x)\| \le U_H
\qquad \text{for all } x \in \mathcal{L}.$$

The Hessian $\nabla^2 f(x)$ is `Optimization.hessianOperator f x`, with the operator norm.

These are the bounds (3) of [royer2020newton]. -/
theorem exists_bounds_of_isCompact {f : E → ℝ} {x₀ : E} (hL : IsCompact {x | f x ≤ f x₀})
    (hf : ∀ x ∈ {x | f x ≤ f x₀}, ContDiffAt ℝ 2 f x) :
    ∃ flow Ug UH : ℝ, 0 < Ug ∧ 0 < UH ∧ ∀ x, f x ≤ f x₀ →
      flow ≤ f x ∧ ‖gradient f x‖ ≤ Ug ∧ ‖Optimization.hessianOperator f x‖ ≤ UH := by
  obtain ⟨C₀, hC₀⟩ := hL.exists_bound_of_continuousOn (f := f)
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hL.exists_bound_of_continuousOn (f := fderiv ℝ f)
    fun x hx => ((hf x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := hL.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ 2 f)
    fun x hx => ((hf x hx).iteratedFDeriv_right (m := 0) (by norm_num)).continuousAt
      |>.continuousWithinAt
  refine ⟨-C₀, max C₁ 1, max C₂ 1, by positivity, by positivity, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have := hC₀ x hx
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (f x)]
  · rw [Optimization.norm_gradient_eq]
    exact (hC₁ x hx).trans (le_max_left _ _)
  · exact (Optimization.norm_hessianOperator_le (hf x hx)).trans
      ((hC₂ x hx).trans (le_max_left _ _))

end Bounds

/-! ### Constants -/

/-- The **trial radius** $R = \max\{1.1\,U_g/\varepsilon_H, U_H\}$: an upper bound on the length of
every search direction of Algorithm 3 of [royer2020newton] at a point where $\|\nabla f\| \le U_g$
and $\|\nabla^2 f\| \le U_H$. A damped Newton step has length at most
$1.1\,\varepsilon_H^{-1}\|\nabla f\|$ by (13b), and a rescaled negative curvature direction has
length at most $\|\nabla^2 f\|$. -/
noncomputable def trialRadius (Ug UH εH : ℝ) : ℝ := max (1.1 * Ug / εH) UH

/-- The trial radius is $\max\{1.1\,U_g/\varepsilon_H, U_H\}$, by definition. -/
theorem trialRadius_def (Ug UH εH : ℝ) : trialRadius Ug UH εH = max (1.1 * Ug / εH) UH := rfl

/-- $1.1\,U_g/\varepsilon_H \le R$. -/
theorem le_trialRadius_left (Ug UH εH : ℝ) : 1.1 * Ug / εH ≤ trialRadius Ug UH εH :=
  le_max_left _ _

/-- $U_H \le R$. -/
theorem le_trialRadius_right (Ug UH εH : ℝ) : UH ≤ trialRadius Ug UH εH :=
  le_max_right _ _

/-- The **decrease constant of damped Newton steps**, Lemma 4 of [royer2020newton]:
$$c_{sol} = \frac{\eta}{6}\min\Big\{\Big[\frac{4}{\sqrt{(4 + \zeta)^2 + 8L} + 4 + \zeta}\Big]^3,
\Big[\frac{3\theta^2(1 - \zeta)}{L + \eta}\Big]^3\Big\}.$$
-/
noncomputable def cSol (L θ ζ η : ℝ) : ℝ :=
  η / 6 * min ((4 / (Real.sqrt ((4 + ζ) ^ 2 + 8 * L) + 4 + ζ)) ^ 3)
    ((3 * θ ^ 2 * (1 - ζ) / (L + η)) ^ 3)

/-- The constant $c_{sol}$ of Lemma 4, by definition. -/
theorem cSol_def (L θ ζ η : ℝ) : cSol L θ ζ η = η / 6 *
    min ((4 / (Real.sqrt ((4 + ζ) ^ 2 + 8 * L) + 4 + ζ)) ^ 3)
      ((3 * θ ^ 2 * (1 - ζ) / (L + η)) ^ 3) := rfl

/-- The **decrease constant of negative curvature steps**, Lemma 5 of [royer2020newton]:
$$c_{nc} = \frac{\eta}{6}\min\Big\{1, \frac{27\theta^3}{(L + \eta)^3}\Big\}.$$
-/
noncomputable def cNc (L θ η : ℝ) : ℝ := η / 6 * min 1 (27 * θ ^ 3 / (L + η) ^ 3)

/-- The constant $c_{nc}$ of Lemma 5, by definition. -/
theorem cNc_def (L θ η : ℝ) : cNc L θ η = η / 6 * min 1 (27 * θ ^ 3 / (L + η) ^ 3) := rfl

/-- If $L \ge 0$, $\eta > 0$, $\theta > 0$ and $0 < \zeta < 1$, then $c_{sol} > 0$. -/
theorem cSol_pos {L θ ζ η : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hθ : 0 < θ) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) : 0 < cSol L θ ζ η := by
  have : 0 < 1 - ζ := by linarith
  have : 0 < L + η := by linarith
  rw [cSol_def]
  exact mul_pos (by positivity) (lt_min (by positivity) (by positivity))

/-- If $L \ge 0$, $\eta > 0$ and $\theta > 0$, then $c_{nc} > 0$. -/
theorem cNc_pos {L θ η : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hθ : 0 < θ) : 0 < cNc L θ η := by
  have : 0 < L + η := by linarith
  rw [cNc_def]
  exact mul_pos (by positivity) (lt_min one_pos (by positivity))

/-! ### Decrease lemmas -/

section Decrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {C : Set E} {L ε ζ η θ Ug : ℝ} {x d : E}

/-- The quadratic step-length bound behind Lemma 4 of [royer2020newton]. Let $L \ge 0$,
$\varepsilon > 0$, $\zeta \ge 0$, $t \ge 0$ and $G \ge 0$ with
$2G \le L t^2 + (4 + \zeta)\varepsilon t$. Then
$$t \ge \frac{4}{\sqrt{(4 + \zeta)^2 + 8L} + 4 + \zeta}\min\{G/\varepsilon, \varepsilon\}.$$
-/
theorem le_of_two_mul_le_sq_add {G t : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hζ : 0 ≤ ζ) (ht : 0 ≤ t)
    (hG : 0 ≤ G) (h : 2 * G ≤ L * t ^ 2 + (4 + ζ) * ε * t) :
    4 / (Real.sqrt ((4 + ζ) ^ 2 + 8 * L) + 4 + ζ) * min (G / ε) ε ≤ t := by
  set a := 4 + ζ with ha
  set s := Real.sqrt (a ^ 2 + 8 * L) with hs
  have ha0 : 0 < a := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = a ^ 2 + 8 * L := Real.sq_sqrt (by positivity)
  set c := 4 / (s + 4 + ζ) with hc
  have hc' : c = 4 / (s + a) := by rw [hc, ha, add_assoc]
  have hc0 : 0 < c := by rw [hc']; positivity
  have hcroot : L * c ^ 2 + a * c = 2 := by
    rw [hc']; field_simp; nlinarith [hss]
  set m := min (G / ε) ε with hm
  have hm0 : 0 ≤ m := le_min (by positivity) hε.le
  have hm1 : ε * m ≤ G := by
    have := min_le_left (G / ε) ε
    rw [← hm] at this
    calc ε * m ≤ ε * (G / ε) := by gcongr
      _ = G := by field_simp
  have hm2 : m ^ 2 ≤ G := by
    have h1 : m ≤ ε := min_le_right _ _
    nlinarith
  by_contra hlt
  push Not at hlt
  have hcm : 0 < c * m := lt_of_le_of_lt ht hlt
  have h1 : L * t ^ 2 ≤ L * (c * m) ^ 2 := by gcongr
  have h2 : a * ε * t < a * ε * (c * m) := by gcongr
  have h3 : L * (c * m) ^ 2 + a * ε * (c * m) ≤ 2 * G := by
    have e : L * (c * m) ^ 2 + a * ε * (c * m) = L * c ^ 2 * m ^ 2 + a * c * (ε * m) := by ring
    rw [e]
    have hLc : 0 ≤ L * c ^ 2 := by positivity
    have hac : 0 ≤ a * c := by positivity
    calc L * c ^ 2 * m ^ 2 + a * c * (ε * m) ≤ L * c ^ 2 * G + a * c * G := by gcongr
      _ = 2 * G := by rw [← add_mul, hcroot]
  linarith

/-- A rejected damped Newton step is long. Let $E$ be a real Hilbert space, $C \subseteq E$
convex, and $f : E \to \mathbb{R}$ twice continuously differentiable at every point of $C$ with
$\nabla^2 f$ Lipschitz on $C$ with constant $L \ge 0$. Let $\varepsilon > 0$,
$\zeta \in \mathbb{R}$, $\eta > 0$, $x, x + d \in C$ with $d \ne 0$, $g = \nabla f(x)$,
$H = \nabla^2 f(x)$, and let $d$ satisfy (13a)
$\langle (H + 2\varepsilon I) d, d\rangle \ge \varepsilon\|d\|^2$ and (13c)
$\|(H + 2\varepsilon I)d + g\| \le \frac12\varepsilon\zeta\|d\|$. If $\alpha \in (0, 1]$ fails the
cubic decrease condition (10), then
$$\alpha^2 \ge \frac{3(1 - \zeta)\varepsilon}{(L + \eta)\|d\|}.$$
-/
theorem le_sq_of_not_isCubicDecrease_sol (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y)
    (hL : IteratedFDerivLipschitzOn f 2 L C) (hL0 : 0 ≤ L) (hε : 0 < ε) (hη : 0 < η)
    (hx : x ∈ C) (hxd : x + d ∈ C) (hd : d ≠ 0)
    (h13a : ε * ‖d‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x d + (2 * ε) • d, d⟫)
    (h13c : ‖Optimization.hessianOperator f x d + (2 * ε) • d + gradient f x‖ ≤
      ε * ζ / 2 * ‖d‖)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hrej : ¬ LineSearch.IsCubicDecrease f η x d α) :
    3 * (1 - ζ) * ε / ((L + η) * ‖d‖) ≤ α ^ 2 := by
  set H := Optimization.hessianOperator f x
  set g := gradient f x
  set t := ‖d‖ with ht_def
  have ht : 0 < t := norm_pos_iff.2 hd
  have hup := LineSearch.le_add_smul_inner_add_hessian_add_cube hC hf hL hx hxd hα0.le hα1
  rw [LineSearch.isCubicDecrease_iff, not_lt] at hrej
  set q := ⟪H d + (2 * ε) • d, d⟫ with hq
  set R := ⟪H d + (2 * ε) • d + g, d⟫ with hR
  have hdd : ⟪d, d⟫ = t ^ 2 := real_inner_self_eq_norm_sq d
  have hqB : q = ⟪H d, d⟫ + 2 * ε * t ^ 2 := by
    rw [hq, inner_add_left, real_inner_smul_left, hdd]
  have hRA : R = q + ⟪g, d⟫ := by rw [hR, inner_add_left]
  have hRle : R ≤ ε * ζ / 2 * t ^ 2 := by
    calc R ≤ ‖H d + (2 * ε) • d + g‖ * t := real_inner_le_norm _ _
      _ ≤ ε * ζ / 2 * t * t := by gcongr
      _ = _ := by ring
  have hαq : α * (1 - α / 2) * (ε * t ^ 2) ≤ α * (1 - α / 2) * q := by
    apply mul_le_mul_of_nonneg_left h13a
    nlinarith
  have hαR : α * R ≤ α * (ε * ζ / 2 * t ^ 2) := mul_le_mul_of_nonneg_left hRle hα0.le
  have hα2 : 0 ≤ α ^ 2 * ε * t ^ 2 := by positivity
  -- the model decrease: α⟨g, d⟩ + α²/2 ⟨H d, d⟩ ≤ -α ε t² (1 - ζ)/2
  have hmodel : α * ⟪g, d⟫ + α ^ 2 / 2 * ⟪H d, d⟫ ≤ -(α * ε * t ^ 2 * (1 - ζ) / 2) := by
    have e1 : ⟪g, d⟫ = R - q := by linarith
    have e2 : ⟪H d, d⟫ = q - 2 * ε * t ^ 2 := by linarith
    rw [e1, e2]
    nlinarith
  have key : α * t ^ 2 * (3 * (1 - ζ) * ε) ≤ α * t ^ 2 * ((L + η) * α ^ 2 * t) := by
    nlinarith
  have hpos : 0 < α * t ^ 2 := by positivity
  have := le_of_mul_le_mul_left key hpos
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Damped Newton step.** Let $E$ be a real Hilbert space, $C \subseteq E$ convex, and $f : E \to
\mathbb{R}$ twice continuously differentiable at every point of $C$, with $\nabla^2 f$ Lipschitz on
$C$ with constant $L \ge 0$. Let $\varepsilon > 0$, $\zeta \in (0, 1)$, $\eta > 0$, $\theta \in (0,
1)$ and $x, x + d \in C$. Let $g = \nabla f(x) \ne 0$ with $\|g\| \le U_g$ and $H = \nabla^2 f(x)$,
and let $d$ satisfy (13a)–(13c):
$$\langle (H + 2\varepsilon I) d, d\rangle \ge \varepsilon\|d\|^2, \qquad
\|d\| \le 1.1\,\varepsilon^{-1}\|g\|, \qquad
\|(H + 2\varepsilon I)d + g\| \le \tfrac12\varepsilon\zeta\|d\|.$$
Then $j$ = `LineSearch.cubicBacktrackingIndex f η θ x d` satisfies $j \le j_{sol} + 1$ with
$$j_{sol} = \Big\lceil \frac12 \log_\theta\Big(\frac{3(1 - \zeta)}{L + \eta}
\frac{\varepsilon^2}{1.1\,U_g}\Big)\Big\rceil_+,$$
and with $x^+ = x + \theta^j d$,
$$f(x) - f(x^+) \ge c_{sol}\min\{\|\nabla f(x^+)\|^3 \varepsilon^{-3}, \varepsilon^3\}.$$

The constant $c_{sol}$ is `NewtonCG.cSol L θ ζ η`, and $(H + 2\varepsilon I) d$ is written
`Optimization.hessianOperator f x d + (2 * ε) • d`. The ceiling is `Nat.ceil`.

This is Lemma 4 of [royer2020newton] in general form. -/
theorem decrease_sol (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y)
    (hL : IteratedFDerivLipschitzOn f 2 L C) (hL0 : 0 ≤ L) (hε : 0 < ε) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) (hη : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : x ∈ C) (hxd : x + d ∈ C)
    (hg : gradient f x ≠ 0) (hgU : ‖gradient f x‖ ≤ Ug)
    (h13a : ε * ‖d‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x d + (2 * ε) • d, d⟫)
    (h13b : ‖d‖ ≤ 1.1 / ε * ‖gradient f x‖)
    (h13c : ‖Optimization.hessianOperator f x d + (2 * ε) • d + gradient f x‖ ≤
      ε * ζ / 2 * ‖d‖) :
    LineSearch.cubicBacktrackingIndex f η θ x d ≤
        ⌈Real.logb θ (3 * (1 - ζ) / (L + η) * (ε ^ 2 / (1.1 * Ug))) / 2⌉₊ + 1 ∧
      cSol L θ ζ η * min (‖gradient f (x + θ ^ LineSearch.cubicBacktrackingIndex f η θ x d • d)‖ ^ 3
        / ε ^ 3) (ε ^ 3) ≤ f x - f (x + θ ^ LineSearch.cubicBacktrackingIndex f η θ x d • d) := by
  set H := Optimization.hessianOperator f x
  set g := gradient f x
  have hd : d ≠ 0 := by
    rintro rfl
    simp only [map_zero, smul_zero, add_zero, zero_add, norm_zero, mul_zero] at h13c
    exact hg (norm_le_zero_iff.1 h13c)
  set t := ‖d‖ with ht_def
  have ht : 0 < t := norm_pos_iff.2 hd
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hUg : 0 < Ug := hgpos.trans_le hgU
  have hLη : 0 < L + η := by linarith
  have h1ζ : 0 < 1 - ζ := by linarith
  set X := 3 * (1 - ζ) * ε / ((L + η) * t) with hX
  set ρ := 3 * (1 - ζ) / (L + η) * (ε ^ 2 / (1.1 * Ug)) with hρ
  have hX0 : 0 < X := by positivity
  have hρ0 : 0 < ρ := by positivity
  have htU : t ≤ 1.1 * Ug / ε := by
    calc t ≤ 1.1 / ε * ‖g‖ := h13b
      _ ≤ 1.1 / ε * Ug := by gcongr
      _ = _ := by ring
  have hρX : ρ ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc ρ * ((L + η) * t) ≤ ρ * ((L + η) * (1.1 * Ug / ε)) := by gcongr
      _ = 3 * (1 - ζ) * ε := by rw [hρ]; field_simp
  have hrejX : ∀ j : ℕ, ¬ LineSearch.IsCubicDecrease f η x d (θ ^ j) → X ≤ (θ ^ j) ^ 2 :=
    fun j hj => le_sq_of_not_isCubicDecrease_sol hC hf hL hL0 hε hη hx hxd hd h13a h13c
      (by positivity) (pow_le_one₀ hθ0.le hθ1.le) hj
  obtain ⟨hdec, -, hlast⟩ :=
    LineSearch.cubicBacktrackingIndex_le_of_rejected two_pos hθ0 hθ1 hX0 hrejX
  obtain ⟨-, hle, -⟩ := LineSearch.cubicBacktrackingIndex_le_of_rejected two_pos hθ0 hθ1 hρ0
    fun j hj => hρX.trans (hrejX j hj)
  refine ⟨by exact_mod_cast hle, ?_⟩
  set j := LineSearch.cubicBacktrackingIndex f η θ x d
  set G := ‖gradient f (x + θ ^ j • d)‖ with hG
  rw [LineSearch.isCubicDecrease_iff] at hdec
  set c₁ := 4 / (Real.sqrt ((4 + ζ) ^ 2 + 8 * L) + 4 + ζ) with hc₁
  set κ := 3 * θ ^ 2 * (1 - ζ) / (L + η) with hκ
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hmin0 : 0 ≤ min (G ^ 3 / ε ^ 3) (ε ^ 3) := le_min (by positivity) (by positivity)
  have hcSol : cSol L θ ζ η = η / 6 * min (c₁ ^ 3) (κ ^ 3) := rfl
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · -- the unit step is accepted
    rw [h0, pow_zero, one_smul] at hdec hG ⊢
    have hgrad := LineSearch.norm_gradient_add_sub_sub_le hC hf hL hx hxd
    have hGle : 2 * G ≤ L * t ^ 2 + (4 + ζ) * ε * t := by
      have e : gradient f (x + d) = (gradient f (x + d) - g - H d) +
          ((H d + (2 * ε) • d + g) - (2 * ε) • d) := by abel
      have h2 : ‖(2 * ε) • d‖ = 2 * ε * t := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have : G ≤ L / 2 * t ^ 2 + (ε * ζ / 2 * t + 2 * ε * t) := by
        rw [hG, e]
        refine (norm_add_le _ _).trans (add_le_add hgrad ((norm_sub_le _ _).trans ?_))
        rw [h2]; linarith
      linarith
    have htc := le_of_two_mul_le_sq_add hL0 hε hζ0.le ht.le (norm_nonneg _) hGle
    set m := min (G / ε) ε with hm
    have hm0 : 0 ≤ m := le_min (by positivity) hε.le
    have hmin3 : min (G ^ 3 / ε ^ 3) (ε ^ 3) ≤ m ^ 3 := by
      rcases min_choice (G / ε) ε with h | h
      · rw [hm, h, div_pow]; exact min_le_left _ _
      · rw [hm, h]; exact min_le_right _ _
    have hcm : (c₁ * m) ^ 3 ≤ t ^ 3 := by gcongr
    calc cSol L θ ζ η * min (G ^ 3 / ε ^ 3) (ε ^ 3)
        ≤ η / 6 * c₁ ^ 3 * min (G ^ 3 / ε ^ 3) (ε ^ 3) := by
          rw [hcSol, mul_assoc, mul_assoc]; gcongr; exact min_le_left _ _
      _ ≤ η / 6 * c₁ ^ 3 * m ^ 3 := by gcongr
      _ = η / 6 * (c₁ * m) ^ 3 := by ring
      _ ≤ η / 6 * t ^ 3 := by gcongr
      _ ≤ f x - f (x + d) := by linarith
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hpos
    rw [zero_add] at hi
    have hXi := hlast i hi
    set α := θ ^ j with hα
    have hα0 : 0 < α := by positivity
    have hα1 : α ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    have hαi : α = θ ^ i * θ := by rw [hα, hi, pow_succ]
    have hκε : κ * ε ≤ α ^ 2 * t := by
      have e : κ * ε = θ ^ 2 * X * t := by
        rw [hκ, hX]; field_simp
      rw [e, hαi, mul_pow]
      have : θ ^ 2 * X ≤ θ ^ 2 * (θ ^ i) ^ 2 := by gcongr
      nlinarith
    have hα6 : α ^ 6 ≤ α ^ 3 := pow_le_pow_of_le_one hα0.le hα1 (by norm_num)
    have hκ3 : (κ * ε) ^ 3 ≤ α ^ 3 * t ^ 3 := by
      calc (κ * ε) ^ 3 ≤ (α ^ 2 * t) ^ 3 := by gcongr
        _ = α ^ 6 * t ^ 3 := by ring
        _ ≤ α ^ 3 * t ^ 3 := by gcongr
    calc cSol L θ ζ η * min (G ^ 3 / ε ^ 3) (ε ^ 3)
        ≤ η / 6 * κ ^ 3 * min (G ^ 3 / ε ^ 3) (ε ^ 3) := by
          rw [hcSol, mul_assoc, mul_assoc]; gcongr; exact min_le_right _ _
      _ ≤ η / 6 * κ ^ 3 * ε ^ 3 := by gcongr; exact min_le_right _ _
      _ = η / 6 * (κ * ε) ^ 3 := by ring
      _ ≤ η / 6 * (α ^ 3 * t ^ 3) := by gcongr
      _ ≤ f x - f (x + α • d) := by linarith

/-- **Negative curvature step.** Let $E$ be a real Hilbert space, $C \subseteq E$ convex, and $f : E
\to \mathbb{R}$ twice continuously differentiable at every point of $C$, with $\nabla^2 f$ Lipschitz
on $C$ with constant $L \ge 0$. Let $\eta > 0$, $\theta \in (0, 1)$, $\gamma > 0$ and $x, x + d \in
C$ with $\langle \nabla f(x), d\rangle \le 0$, $\langle \nabla^2 f(x) d, d\rangle = -\|d\|^3$ and
$\|d\| \ge \gamma$. Then $j$ = `LineSearch.cubicBacktrackingIndex f η θ x d` satisfies $j \le
j_{nc} + 1$ with $j_{nc} = \lceil \log_\theta(3/(L + \eta))\rceil_+$, and
$$f(x) - f(x + \theta^j d) \ge c_{nc}\gamma^3.$$

The constant $c_{nc}$ is `NewtonCG.cNc L θ η`. Lemma 5 is the case $\gamma = \varepsilon_H$ and
Lemma 6 the case $\gamma = \varepsilon_H/2$ (with $c_{nc}\gamma^3 = \frac{c_{nc}}{8}
\varepsilon_H^3$). The proof specializes `LineSearch.cubicBacktracking_negativeCurvature`.

This is Lemmas 5 and 6 of [royer2020newton] in general form. -/
theorem decrease_nc (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y)
    (hL : IteratedFDerivLipschitzOn f 2 L C) (hL0 : 0 ≤ L) (hη : 0 < η) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {γ : ℝ} (hγ : 0 < γ) (hx : x ∈ C) (hxd : x + d ∈ C)
    (hgd : ⟪gradient f x, d⟫ ≤ 0) (hHd : ⟪Optimization.hessianOperator f x d, d⟫ = -‖d‖ ^ 3)
    (hdγ : γ ≤ ‖d‖) :
    LineSearch.cubicBacktrackingIndex f η θ x d ≤ ⌈Real.logb θ (3 / (L + η))⌉₊ + 1 ∧
      cNc L θ η * γ ^ 3 ≤ f x - f (x + θ ^ LineSearch.cubicBacktrackingIndex f η θ x d • d) := by
  have hd : d ≠ 0 := norm_pos_iff.1 (hγ.trans_le hdγ)
  obtain ⟨hj, hdec⟩ := LineSearch.cubicBacktracking_negativeCurvature hC hf hL hL0 hη hθ0 hθ1 hx
    hxd hd hgd hHd
  refine ⟨hj, le_trans ?_ hdec⟩
  rw [← cNc_def]
  exact mul_le_mul_of_nonneg_left (by gcongr) (cNc_pos hL0 hη hθ0).le

/-- A damped Newton step is accepted by the backtracking line search. Under the hypotheses of
`NewtonCG.le_sq_of_not_isCubicDecrease_sol`, with $\zeta < 1$, $\theta \in (0, 1)$ and
$\nabla f(x) \ne 0$ in place of $d \ne 0$ and without the condition on $\alpha$, the step
$\theta^j$ at the index
$j$ = `LineSearch.cubicBacktrackingIndex f η θ x d` satisfies the cubic decrease condition (10),
$$f(x + \theta^j d) < f(x) - \frac{\eta}{6}\theta^{3j}\|d\|^3.$$
-/
theorem isCubicDecrease_sol (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y)
    (hL : IteratedFDerivLipschitzOn f 2 L C) (hL0 : 0 ≤ L) (hε : 0 < ε) (hζ1 : ζ < 1)
    (hη : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : x ∈ C) (hxd : x + d ∈ C)
    (hg : gradient f x ≠ 0)
    (h13a : ε * ‖d‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x d + (2 * ε) • d, d⟫)
    (h13c : ‖Optimization.hessianOperator f x d + (2 * ε) • d + gradient f x‖ ≤
      ε * ζ / 2 * ‖d‖) :
    LineSearch.IsCubicDecrease f η x d (θ ^ LineSearch.cubicBacktrackingIndex f η θ x d) := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp only [map_zero, smul_zero, add_zero, zero_add, norm_zero, mul_zero] at h13c
    exact hg (norm_le_zero_iff.1 h13c)
  have ht : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hLη : 0 < L + η := by linarith
  have h1ζ : 0 < 1 - ζ := by linarith
  exact (LineSearch.cubicBacktrackingIndex_le_of_rejected two_pos hθ0 hθ1
    (τ := 3 * (1 - ζ) * ε / ((L + η) * ‖d‖)) (by positivity)
    fun j hj => le_sq_of_not_isCubicDecrease_sol hC hf hL hL0 hε hη hx hxd hd h13a h13c
      (by positivity) (pow_le_one₀ hθ0.le hθ1.le) hj).1

/-- A negative curvature step is accepted by the backtracking line search. Under the hypotheses of
`NewtonCG.decrease_nc` with $d \ne 0$ in place of $\|d\| \ge \gamma$, the step $\theta^j$ at the
index $j$ = `LineSearch.cubicBacktrackingIndex f η θ x d` satisfies the cubic decrease
condition (10). -/
theorem isCubicDecrease_nc (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y)
    (hL : IteratedFDerivLipschitzOn f 2 L C) (hL0 : 0 ≤ L) (hη : 0 < η) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hx : x ∈ C) (hxd : x + d ∈ C) (hd : d ≠ 0)
    (hgd : ⟪gradient f x, d⟫ ≤ 0) (hHd : ⟪Optimization.hessianOperator f x d, d⟫ = -‖d‖ ^ 3) :
    LineSearch.IsCubicDecrease f η x d (θ ^ LineSearch.cubicBacktrackingIndex f η θ x d) := by
  have hLη : 0 < L + η := by linarith
  exact (LineSearch.cubicBacktrackingIndex_le_of_rejected one_pos hθ0 hθ1
    (τ := 3 / (L + η)) (by positivity) fun j hj => by
      rw [pow_one]
      exact LineSearch.le_of_not_isCubicDecrease_of_negativeCurvature hC hf hL hL0 hη hx hxd hd
        hgd hHd (by positivity) (pow_le_one₀ hθ0.le hθ1.le) hj).1

end Decrease

/-! ### The algorithm -/

section Algorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {S : Type*}
  (f : E → ℝ) (P : Params) (meo : (E →L[ℝ] E) → S → Option E)

/-- The search direction of Algorithm 3 of [royer2020newton] from Capped CG at $x$. With
$g = \nabla f(x)$, $H = \nabla^2 f(x)$ and $d$ = `CappedCG.direction H g ε_H ζ M₀` the output of
Algorithm 1, it is $d$ if the outcome of Algorithm 1 is SOL (`CappedCG.Outcome.sol`) and the
rescaled direction `NewtonCG.ncScale H g d` otherwise. -/
noncomputable def cappedDirection (x : E) : E :=
  if CappedCG.outcome (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀ = .sol then
    CappedCG.direction (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀
  else ncScale (Optimization.hessianOperator f x) (gradient f x)
    (CappedCG.direction (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀)

/-- The **search direction of Algorithm 3** of [royer2020newton] at $x$ with seed $s$, for a
minimum eigenvalue oracle `meo` (`none` means that the method stops). With $g = \nabla f(x)$ and
$H = \nabla^2 f(x)$:
* if $\|g\| > \varepsilon_g$, the direction is `some` of the Capped CG direction
  `NewtonCG.cappedDirection f P x`: the output $d$ of Algorithm 1 with $\varepsilon = \varepsilon_H$
  if its type is SOL, and `NewtonCG.ncScale H g d` if it is NC;
* if $\|g\| \le \varepsilon_g$, the direction is `none` if `meo H s = none` (the oracle certifies
  $\lambda_{\min}(H) \ge -\varepsilon_H$) and `some (NewtonCG.ncScale H g v)` if
  `meo H s = some v`.

The Hessian is `Optimization.hessianOperator f x`. -/
noncomputable def direction (x : E) (s : S) : Option E :=
  if P.εg < ‖gradient f x‖ then some (cappedDirection f P x)
  else (meo (Optimization.hessianOperator f x) s).map
    (ncScale (Optimization.hessianOperator f x) (gradient f x))

/-- The next iterate of Algorithm 3 of [royer2020newton] from $x$ along $d$:
$x + \theta^j d$ with $j$ = `LineSearch.cubicBacktrackingIndex f η θ x d`. -/
noncomputable def step (x d : E) : E :=
  x + P.θ ^ LineSearch.cubicBacktrackingIndex f P.η P.θ x d • d

/-- The **iterates of Algorithm 3** of [royer2020newton] from $x_0$, with seed $\omega_k$ for the
oracle call of iteration $k$. The value at $0$ is `some x₀`. The value at $k + 1$ is `none` if
the value at $k$ is `none`, or if the direction at $x_k$ with seed $\omega_k$
(`NewtonCG.direction`) is `none`; otherwise it is `some (x_k + θ ^ j • d_k)`, with $d_k$ the
direction and $j$ = `LineSearch.cubicBacktrackingIndex f η θ x_k d_k`. -/
noncomputable def run (x₀ : E) (ω : ℕ → S) : ℕ → Option E
  | 0 => some x₀
  | k + 1 => (run x₀ ω k).bind fun x => (direction f P meo x (ω k)).map (step f P x)

/-- Algorithm 3 of [royer2020newton] **terminates at iteration** $k$ at the point $x$:
the iterate $x_k$ is $x$ and the direction at $x$ with seed $\omega_k$ is `none`, i.e.
$\|\nabla f(x)\| \le \varepsilon_g$ and the oracle certifies
$\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H$. -/
def TerminatesAt (x₀ : E) (ω : ℕ → S) (k : ℕ) (x : E) : Prop :=
  run f P meo x₀ ω k = some x ∧ direction f P meo x (ω k) = none

variable {f P meo} {x x₀ : E} {s : S} {ω ω' : ℕ → S} {k : ℕ}

/-- The Capped CG direction for the outcome SOL is the output of Algorithm 1. -/
theorem cappedDirection_of_sol
    (h : CappedCG.outcome (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀ = .sol) :
    cappedDirection f P x =
      CappedCG.direction (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀ := by
  simp [cappedDirection, h]

/-- The Capped CG direction for an NC outcome is the rescaled output of Algorithm 1. -/
theorem cappedDirection_of_ne_sol
    (h : CappedCG.outcome (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀ ≠ .sol) :
    cappedDirection f P x = ncScale (Optimization.hessianOperator f x) (gradient f x)
      (CappedCG.direction (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀) := by
  simp [cappedDirection, h]

/-- If $\|\nabla f(x)\| > \varepsilon_g$, the direction is the Capped CG direction. -/
theorem direction_of_lt (h : P.εg < ‖gradient f x‖) :
    direction f P meo x s = some (cappedDirection f P x) := by
  simp [direction, h]

/-- If $\|\nabla f(x)\| \le \varepsilon_g$, the direction is the rescaled oracle output. -/
theorem direction_of_le (h : ‖gradient f x‖ ≤ P.εg) :
    direction f P meo x s = (meo (Optimization.hessianOperator f x) s).map
      (ncScale (Optimization.hessianOperator f x) (gradient f x)) := by
  simp [direction, not_lt.2 h]

/-- The direction is `none` if and only if $\|\nabla f(x)\| \le \varepsilon_g$ and the oracle
returns a certificate. -/
theorem direction_eq_none_iff :
    direction f P meo x s = none ↔
      ‖gradient f x‖ ≤ P.εg ∧ meo (Optimization.hessianOperator f x) s = none := by
  rcases lt_or_ge P.εg ‖gradient f x‖ with h | h
  · simp [direction_of_lt h, h]
  · simp [direction_of_le h, h]

omit [CompleteSpace E] in
/-- The next iterate is $x + \theta^j d$ with $j$ the cubic backtracking index. -/
theorem step_def (x d : E) :
    step f P x d = x + P.θ ^ LineSearch.cubicBacktrackingIndex f P.η P.θ x d • d := rfl

/-- The iterate $x_0$ is the starting point. -/
@[simp] theorem run_zero : run f P meo x₀ ω 0 = some x₀ := rfl

/-- The recursion of the iterates. -/
theorem run_succ (k : ℕ) : run f P meo x₀ ω (k + 1) =
    (run f P meo x₀ ω k).bind fun x => (direction f P meo x (ω k)).map (step f P x) := rfl

/-- If $x_k = x$, then $x_{k+1}$ is the step from $x$ along the direction at $x$, if any. -/
theorem run_succ_of_eq_some (h : run f P meo x₀ ω k = some x) :
    run f P meo x₀ ω (k + 1) = (direction f P meo x (ω k)).map (step f P x) := by
  rw [run_succ, h, Option.bind_some]

/-- The iterate $x_{k+1}$ is $y$ if and only if $x_k = x$ for some $x$ with direction $d$ at $x$
and $y = x + \theta^j d$. -/
theorem run_succ_eq_some_iff {y : E} :
    run f P meo x₀ ω (k + 1) = some y ↔ ∃ x d, run f P meo x₀ ω k = some x ∧
      direction f P meo x (ω k) = some d ∧ step f P x d = y := by
  rw [run_succ]
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨x, d, hx, hd, rfl⟩
  · rintro ⟨x, d, hx, hd, rfl⟩
    rw [hx, Option.bind_some, hd, Option.map_some]

/-- If $x_{k+1}$ is defined, so is $x_k$. -/
theorem run_isSome_of_succ (h : (run f P meo x₀ ω (k + 1)).isSome) :
    (run f P meo x₀ ω k).isSome := by
  rw [run_succ] at h
  cases hk : run f P meo x₀ ω k with
  | none => rw [hk] at h; simp at h
  | some x => rfl

/-- If $x_k$ is defined, so is $x_l$ for every $l \le k$. -/
theorem run_isSome_of_le {l : ℕ} (hl : l ≤ k) (h : (run f P meo x₀ ω k).isSome) :
    (run f P meo x₀ ω l).isSome := by
  induction k with
  | zero => obtain rfl := Nat.le_zero.1 hl; exact h
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hl with hl | rfl
    · exact ih (by omega) (run_isSome_of_succ h)
    · exact h

/-- The iterate $x_k$ depends only on the seeds $\omega_0, \dots, \omega_{k-1}$. -/
theorem run_congr (h : ∀ i < k, ω i = ω' i) : run f P meo x₀ ω k = run f P meo x₀ ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_succ, run_succ, ih fun i hi => h i (by omega), h k (by omega)]

/-- The method terminates at iteration $k$ at $x$ if and only if $x_k = x$,
$\|\nabla f(x)\| \le \varepsilon_g$, and the oracle returns a certificate. -/
theorem terminatesAt_iff {x : E} : TerminatesAt f P meo x₀ ω k x ↔
    run f P meo x₀ ω k = some x ∧ ‖gradient f x‖ ≤ P.εg ∧
      meo (Optimization.hessianOperator f x) (ω k) = none := by
  rw [TerminatesAt, direction_eq_none_iff]

/-- After termination at iteration $l$, no iterate is defined: $x_k$ is `none` for $k > l$. -/
theorem TerminatesAt.run_eq_none {l : ℕ} {y : E} (h : TerminatesAt f P meo x₀ ω l y)
    (hlk : l < k) : run f P meo x₀ ω k = none := by
  have h1 : run f P meo x₀ ω (l + 1) = none := by
    rw [run_succ_of_eq_some h.1, h.2, Option.map_none]
  by_contra hk
  have := run_isSome_of_le (k := k) hlk (Option.ne_none_iff_isSome.1 hk)
  rw [h1] at this
  exact Bool.false_ne_true this

/-- The method terminates at most once: if it terminates at iteration $k$, it does not terminate
at an earlier iteration. -/
theorem TerminatesAt.not_terminatesAt_of_lt {l : ℕ} {x y : E}
    (h : TerminatesAt f P meo x₀ ω k x) (hlk : l < k) : ¬ TerminatesAt f P meo x₀ ω l y :=
  fun hl => by have := h.1; rw [hl.run_eq_none hlk] at this; exact Option.some_ne_none _ this.symm

/-- If $x_k = x$ and the method does not terminate at iteration $k$, then $x_{k+1}$ is defined. -/
theorem exists_run_succ_of_not_terminatesAt (h : run f P meo x₀ ω k = some x)
    (hn : ¬ TerminatesAt f P meo x₀ ω k x) :
    ∃ d, direction f P meo x (ω k) = some d ∧ run f P meo x₀ ω (k + 1) = some (step f P x d) := by
  rw [TerminatesAt, not_and] at hn
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hn h)
  exact ⟨d, hd, by rw [run_succ_of_eq_some h, hd, Option.map_some]⟩

/-- The oracle direction of Algorithm 3 of [royer2020newton] ((29) and Lemma 6). Let
$\varepsilon_H > 0$, $\|\nabla f(x)\| \le \varepsilon_g$, and let the oracle return a unit vector
$v$ with $\langle H v, v\rangle \le -\varepsilon_H/2$, $H = \nabla^2 f(x)$. Then the direction of
Algorithm 3 at $x$ is some $d_k$ with
$$\langle \nabla f(x), d_k\rangle \le 0, \qquad \langle H d_k, d_k\rangle = -\|d_k\|^3, \qquad
\|d_k\| \ge \varepsilon_H/2.$$
-/
theorem direction_oracle_spec (hεH : 0 < P.εH) (hg : ‖gradient f x‖ ≤ P.εg) {v : E}
    (hv : meo (Optimization.hessianOperator f x) s = some v) (hv1 : ‖v‖ = 1)
    (hHv : ⟪Optimization.hessianOperator f x v, v⟫ ≤ -(P.εH / 2)) :
    ∃ d, direction f P meo x s = some d ∧ ⟪gradient f x, d⟫ ≤ 0 ∧
      ⟪Optimization.hessianOperator f x d, d⟫ = -‖d‖ ^ 3 ∧ P.εH / 2 ≤ ‖d‖ := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  obtain ⟨h1, h2, -, h3, -⟩ := ncScale_spec (g := gradient f x) (half_pos hεH) hv0
    (by rw [hv1, one_pow, mul_one]; exact hHv)
  refine ⟨_, by rw [direction_of_le hg, hv, Option.map_some], by rwa [real_inner_comm], h2, h3⟩

variable [FiniteDimensional ℝ E]

/-- **Lemma 3 of [royer2020newton]**, algorithm form. Let $E$ be a finite-dimensional real inner
product space, let the parameters be valid (`NewtonCG.Params.Valid`), let $f$ be twice continuously
differentiable at $x$ with $\|\nabla f(x)\| > \varepsilon_g$, and write $g = \nabla f(x)$,
$H = \nabla^2 f(x)$. Then for every oracle and seed the direction of Algorithm 3 at $x$ is some
$d_k$, and either the outcome of Capped CG is SOL and $d_k$ satisfies (13a)–(13c),
$$\langle (H + 2\varepsilon_H I) d_k, d_k\rangle \ge \varepsilon_H\|d_k\|^2, \qquad
\|d_k\| \le 1.1\,\varepsilon_H^{-1}\|g\|, \qquad
\|(H + 2\varepsilon_H I)d_k + g\| \le \tfrac12\varepsilon_H\zeta\|d_k\|,$$
or the outcome is NC and
$$\langle g, d_k\rangle \le 0, \qquad \langle H d_k, d_k\rangle = -\|d_k\|^3, \qquad
\|d_k\| \ge \varepsilon_H.$$

The Hessian is `Optimization.hessianOperator f x`, $(H + 2\varepsilon_H I) d$ is written
`Optimization.hessianOperator f x d + (2 * P.εH) • d`, and the outcome is `CappedCG.outcome`. The
proof combines `CappedCG.direction_sol_bounds`, `CappedCG.direction_nc` and
`NewtonCG.ncScale_spec`. -/
theorem direction_capped_spec (hP : P.Valid) (hf : ContDiffAt ℝ 2 f x)
    (hg : P.εg < ‖gradient f x‖) (meo : (E →L[ℝ] E) → S → Option E) (s : S) :
    ∃ d, direction f P meo x s = some d ∧
      ((CappedCG.outcome (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀ = .sol ∧
          P.εH * ‖d‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x d + (2 * P.εH) • d, d⟫ ∧
          ‖d‖ ≤ 1.1 / P.εH * ‖gradient f x‖ ∧
          ‖Optimization.hessianOperator f x d + (2 * P.εH) • d + gradient f x‖ ≤
            P.εH * P.ζ / 2 * ‖d‖) ∨
        (CappedCG.outcome (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀ ≠ .sol ∧
          ⟪gradient f x, d⟫ ≤ 0 ∧ ⟪Optimization.hessianOperator f x d, d⟫ = -‖d‖ ^ 3 ∧
          P.εH ≤ ‖d‖)) := by
  set H := Optimization.hessianOperator f x
  set g := gradient f x
  have hH := Optimization.hessianOperator_isSymmetric hf
  have hg0 : g ≠ 0 := norm_pos_iff.1 (hP.εg_pos.trans hg)
  refine ⟨cappedDirection f P x, direction_of_lt hg, ?_⟩
  by_cases ho : CappedCG.outcome H g P.εH P.ζ P.M₀ = .sol
  · left
    rw [cappedDirection_of_sol ho]
    obtain ⟨h1, h2, h3⟩ := CappedCG.direction_sol_bounds hH hg0 hP.εH_pos hP.ζ_pos.le
      hP.ζ_lt_one.le hP.M₀_nonneg ho
    simp only [CappedCG.damped_apply] at h1 h3
    refine ⟨ho, h1, ?_, ?_⟩
    · calc _ ≤ 11 / 10 * P.εH⁻¹ * ‖g‖ := h2
        _ = _ := by ring
    · calc _ ≤ 1 / 2 * P.εH * P.ζ * _ := h3
        _ = _ := by ring
  · right
    rw [cappedDirection_of_ne_sol ho]
    obtain ⟨-, h2, h3⟩ := CappedCG.direction_nc hH hP.εH_pos hP.M₀_nonneg ho
    obtain ⟨h4, h5, -, h6, -⟩ := ncScale_spec (g := g) hP.εH_pos h3 (by linarith)
    exact ⟨ho, by rwa [real_inner_comm], h5, h6⟩

/-- **Bound on the search directions.** Let $E$ be finite-dimensional, the parameters valid, $f$
twice continuously differentiable at $x$ with $\|\nabla f(x)\| \le U_g$ and $\|\nabla^2 f(x)\| \le
U_H$. For every oracle and seed, if the direction of Algorithm 3 at $x$ is $d$, then
$$\|d\| \le R = \max\{1.1\,U_g/\varepsilon_H, U_H\}.$$
A SOL direction satisfies $\|d\| \le 1.1\,\varepsilon_H^{-1}\|\nabla f(x)\|$ by (13b), and a
rescaled direction satisfies $\|d\| \le \|\nabla^2 f(x)\|$. Hence every trial point
$x + \theta^j d$ lies in the closed ball $\bar B(x, R)$.

The radius $R$ is `NewtonCG.trialRadius Ug UH P.εH`.

It concerns the trial points of Assumption 2 of [royer2020newton]. -/
theorem norm_direction_le (hP : P.Valid) (hf : ContDiffAt ℝ 2 f x) {Ug UH : ℝ}
    (hgU : ‖gradient f x‖ ≤ Ug) (hHU : ‖Optimization.hessianOperator f x‖ ≤ UH) {d : E}
    (h : direction f P meo x s = some d) : ‖d‖ ≤ trialRadius Ug UH P.εH := by
  have hsc : ∀ v : E, ‖ncScale (Optimization.hessianOperator f x) (gradient f x) v‖ ≤
      trialRadius Ug UH P.εH :=
    fun v => (norm_ncScale_le _ _ _).trans (hHU.trans (le_trialRadius_right _ _ _))
  rcases lt_or_ge P.εg ‖gradient f x‖ with hg | hg
  · obtain ⟨d', hd', hcase⟩ := direction_capped_spec hP hf hg meo s
    rw [hd'] at h
    obtain rfl := Option.some_injective _ h
    rcases hcase with ⟨ho, -, hb, -⟩ | ⟨ho, -⟩
    · refine hb.trans ((le_of_eq (by ring)).trans ((?_ : 1.1 * ‖gradient f x‖ / P.εH ≤ _).trans
        (le_trialRadius_left _ _ _)))
      gcongr
      exact hP.εH_pos.le
    · rw [direction_of_lt hg, cappedDirection_of_ne_sol ho] at hd'
      obtain rfl := Option.some_injective _ hd'
      exact hsc _
  · rw [direction_of_le hg] at h
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hsc v

end Algorithm

end NewtonCG
