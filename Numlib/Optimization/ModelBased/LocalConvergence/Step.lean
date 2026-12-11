/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Strong
import Numlib.Optimization.ModelBased.TaylorRegularizationRun

/-!
# One iteration of ARp with a first-order step near a uniformly convex minimizer

Let $E$ be a real inner product space, $f \colon E \to \mathbb{R}$, $p \ge 1$, and let
$$m(s) = T_p(s) + \frac{\sigma}{(p+1)!}\|s\|^{p+1}$$
be the regularized Taylor model of $f$ at the current point $x$, in step coordinates $s = y - x$,
with weight $\sigma \ge 0$ (`Optimization.regularizedModel`). A **first-order ARp step** with
constant $\theta$ is a step $s$ with
$$m(s) < m(0), \qquad \|\nabla m(s)\| \le \theta\|s\|^p.$$
These are the conditions (2.1) of [welzel2025local], and (4.1.10)–(4.1.11) of
[cartis2022evaluation]; nothing requires $s$ to be a local minimizer of $m$.

This file proves the estimates for one iteration that the local convergence analysis of
[welzel2025local] uses. Let $\nabla^p f$ be $L$-Lipschitz on a convex set containing $x$ and
$x + s$, and write
$$R = \frac{L}{p!} + \theta + \frac{\sigma}{p!}$$
(the constant $R_k = L_p/p! + \theta + (p+1)\sigma_k$ of the source). Then the ratio $\rho$ of
achieved to predicted decrease is at least $\eta$ as soon as $L \le (1 - \eta)\sigma$, and
$\|\nabla f(x + s)\| \le R\|s\|^p$. If moreover $f$ is uniformly convex of degree $q > 1$ with
constant $\mu > 0$ on a set $K$ containing $x$ and $x + s$, in the first-order form
$$f(y) \ge f(z) + \nabla f(z)(y - z) + \frac{\mu}{q}\|y - z\|^q \qquad (y, z \in K),$$
then the gradient and the function value at the trial point are bounded by powers of the
gradient and the function value at $x$ (Lemmas 3.3 and 3.4 of [welzel2025local]).

## Main definitions

* `Optimization.IsFirstOrderARpStep`: the first-order step conditions (2.1).

## Main results

* `Optimization.IsARpStep.isFirstOrderARpStep`: every step of ARp in the sense of
  [cartis2022evaluation] is a first-order step with $\theta = \theta_1$.
* `Optimization.IsFirstOrderARpStep.le_reductionRatio`: Lemma 2.2, first part, $\rho \ge \eta$ if
  $L \le (1 - \eta)\sigma$.
* `Optimization.IsFirstOrderARpStep.norm_fderiv_add_le`: $\|\nabla f(x + s)\| \le R\|s\|^p$.
* `Optimization.IsFirstOrderARpStep.norm_fderiv_add_le_rpow`: Lemma 3.3, (3.8),
  $\|\nabla f(x + s)\| \le R(q/\mu)^{p/(q-1)}\|\nabla f(x)\|^{p/(q-1)}$ if
  $f(x + s) \le f(x)$.
* `Optimization.IsFirstOrderARpStep.sub_le_rpow`: Lemma 3.4, (3.10), the bound on
  $f(x + s) - f(x_*)$ by $(f(x) - f(x_*))^{p/(q-1)}$ when $\|\nabla f(x + s)\|$ is small.

## Implementation notes

* The model is `Optimization.regularizedModel (ftaylorSeries ℝ f x) p σ`. Its weight is
  $(p+1)!$ times the weight of the source, which writes $\sigma\|y - x\|^{p+1}$; hence the
  constant $\sigma/p!$ in $R$ in place of $(p+1)\sigma_k$.
* The ratio is `Optimization.reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s)`,
  which is `Optimization.taylorRatio` along a run.
* Uniform convexity is `UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f` from
  `Numlib.Analysis.Convex.Strong`, on an arbitrary set $K$; in the applications $K$ is a closed
  ball around the minimizer. The weight $\sigma = 0$ is allowed.
* The constants $\theta$ and $L$ need no sign hypothesis: a first-order step is nonzero, so
  $\theta \ge 0$, and $L \ge 0$ as soon as $\nabla^p f$ is $L$-Lipschitz on a set containing
  $x \ne x + s$.
-/

open Set Metric
open scoped Nat

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Condition (2.1)** of [welzel2025local], in step coordinates. Let $f \colon E \to \mathbb{R}$,
$p \in \mathbb{N}$, $\theta \in \mathbb{R}$, $x \in E$ and $\sigma \in \mathbb{R}$, and let
$m(s) = T_p(s) + \frac{\sigma}{(p+1)!}\|s\|^{p+1}$ be the regularized Taylor model of $f$ at $x$.
A step $s \in E$ is a **first-order ARp step** if
$$m(s) < m(0) \qquad \text{and} \qquad \|\nabla m(s)\| \le \theta\|s\|^p.$$

These are the conditions (4.1.10)–(4.1.11) of [cartis2022evaluation] without the restrictions
on $\theta$ of `Optimization.ARpParams`. The source writes the step as $y_k - x_k$ and the model
weight as $\sigma_k$, which is $\sigma/(p+1)!$ here. The model is
`Optimization.regularizedModel (ftaylorSeries ℝ f x) p σ`. -/
structure IsFirstOrderARpStep (f : E → ℝ) (p : ℕ) (θ : ℝ) (x : E) (σ : ℝ) (s : E) : Prop where
  /-- The step decreases the model: $m(s) < m(0)$. -/
  decrease : regularizedModel (ftaylorSeries ℝ f x) p σ s <
    regularizedModel (ftaylorSeries ℝ f x) p σ 0
  /-- The model gradient is small: $\|\nabla m(s)\| \le \theta \|s\|^p$. -/
  gradient : ‖fderiv ℝ (regularizedModel (ftaylorSeries ℝ f x) p σ) s‖ ≤ θ * ‖s‖ ^ p

variable {f : E → ℝ} {p : ℕ} {θ σ L : ℝ} {x s : E}

/-- A step of ARp in the sense of `Optimization.IsARpStep`, of any order $q$, is a first-order
ARp step with the constant $\theta = \theta_1$. -/
theorem IsARpStep.isFirstOrderARpStep {P : ARpParams} {q : ℕ} (h : IsARpStep f p P q x σ s) :
    IsFirstOrderARpStep f p P.θ₁ x σ s :=
  ⟨h.decrease, h.gradient⟩

namespace IsFirstOrderARpStep

variable (h : IsFirstOrderARpStep f p θ x σ s)
include h

/-- A first-order ARp step is nonzero. -/
theorem ne_zero : s ≠ 0 :=
  ne_zero_of_regularizedModel_lt h.decrease

/-- The constant $\theta$ of a first-order ARp step is nonnegative. -/
theorem theta_nonneg : 0 ≤ θ := by
  have hs : 0 < ‖s‖ ^ p := pow_pos (norm_pos_iff.2 h.ne_zero) p
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h.gradient) hs

/-- Let $s$ be a first-order ARp step at $x$, and let $\nabla^p f$ be $L$-Lipschitz on a set $C$
that contains $x$ and $x + s$. Then $L \ge 0$. -/
theorem lipschitz_nonneg {C : Set E} (hL : IteratedFDerivLipschitzOn f p L C) (hx : x ∈ C)
    (hxs : x + s ∈ C) : 0 ≤ L := by
  have h1 := iteratedFDerivLipschitzOn_iff.1 hL _ hxs _ hx
  rw [add_sub_cancel_left] at h1
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (norm_pos_iff.2 h.ne_zero)

/-- Let $s$ be a first-order ARp step at $x$ with weight $\sigma \ge 0$, and let $\nabla^p f$ be
$L$-Lipschitz on a set $C$ that contains $x$ and $x + s$. Then the constant
$R = L/p! + \theta + \sigma/p!$ is nonnegative. -/
theorem coeff_nonneg {C : Set E} (hL : IteratedFDerivLipschitzOn f p L C) (hx : x ∈ C)
    (hxs : x + s ∈ C) (hσ : 0 ≤ σ) : 0 ≤ L / p ! + θ + σ / p ! := by
  have := h.lipschitz_nonneg hL hx hxs
  have := h.theta_nonneg
  positivity

/-- **Lemma 2.2** of [welzel2025local], first part; the mechanism of Lemma 4.1.2 of
[cartis2022evaluation]. Let $C \subseteq E$ be convex, let $f$ be $p$ times continuously
differentiable at every point of $C$ with $\nabla^p f$ $L$-Lipschitz on $C$, and let $s$ be a
first-order ARp step at $x$ with weight $\sigma > 0$, where $x, x + s \in C$. If
$\eta \in \mathbb{R}$ satisfies $L \le (1 - \eta)\sigma$, then
$$\eta \le \rho = \frac{f(x) - f(x + s)}{T_p(0) - T_p(s)}.$$

In the notation of the source the condition is $\sigma_k \ge \frac{1}{1-\eta}\frac{L_p}{(p+1)!}$.
The ratio $\rho$ is `Optimization.reductionRatio` with the predicted decrease
`(ftaylorSeries ℝ f x).taylorDecrement p s`. Only the decrease condition $m(s) < m(0)$ is used,
so the bound holds whatever trial point is chosen. -/
theorem le_reductionRatio {C : Set E} (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ p f y)
    (hL : IteratedFDerivLipschitzOn f p L C) (hx : x ∈ C) (hxs : x + s ∈ C) (hσ : 0 < σ)
    {η : ℝ} (hLσ : L ≤ (1 - η) * σ) :
    η ≤ reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s) := by
  have hfac : (0 : ℝ) < (p + 1)! := by positivity
  refine le_reductionRatio_of_lipschitz hC hf hL hx hxs h.ne_zero (c := 1 / ((p + 1)! : ℝ))
    (by positivity) hσ ?_ ?_
  · rw [one_div_mul_eq_div]
    exact (lt_taylorDecrement_of_regularizedModel_lt h.decrease).le
  · rw [mul_one_div_cancel hfac.ne', one_mul, mul_comm]
    exact hLσ

/-- **Equation (3.8)** of [welzel2025local], first inequality. Let $C \subseteq E$ be convex, let
$f$ be $p$ times continuously differentiable at every point of $C$ with $p \ge 1$ and
$\nabla^p f$ $L$-Lipschitz on $C$, and let $s$ be a first-order ARp step at $x$ with weight
$\sigma \ge 0$, where $x, x + s \in C$. Then
$$\|\nabla f(x + s)\| \le \Bigl(\frac{L}{p!} + \theta + \frac{\sigma}{p!}\Bigr)\|s\|^p.$$

The constant is $R_k = L_p/p! + \theta + (p+1)\sigma_k$ of the source after the rescaling of
the weight. The proof adds the model gradient condition to
`Optimization.norm_fderiv_le_of_regularizedModel`. -/
theorem norm_fderiv_add_le {C : Set E} (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ p f y)
    (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L C) (hx : x ∈ C) (hxs : x + s ∈ C)
    (hσ : 0 ≤ σ) :
    ‖fderiv ℝ f (x + s)‖ ≤ (L / p ! + θ + σ / p !) * ‖s‖ ^ p := by
  calc ‖fderiv ℝ f (x + s)‖
      ≤ (L + σ) / (p ! : ℝ) * ‖s‖ ^ p +
          ‖fderiv ℝ (regularizedModel (ftaylorSeries ℝ f x) p σ) s‖ :=
        norm_fderiv_le_of_regularizedModel hC hf hp hL hx hxs hσ
    _ ≤ (L + σ) / (p ! : ℝ) * ‖s‖ ^ p + θ * ‖s‖ ^ p := by gcongr; exact h.gradient
    _ = (L / p ! + θ + σ / p !) * ‖s‖ ^ p := by ring

/-- **Lemma 3.3** of [welzel2025local], (3.8). Let $C \subseteq E$ be convex, let $f$ be $p$ times
continuously differentiable at every point of $C$ with $p \ge 1$ and $\nabla^p f$ $L$-Lipschitz
on $C$, and let $s$ be a first-order ARp step at $x$ with weight $\sigma \ge 0$, where
$x, x + s \in C$. Let $K \subseteq E$ contain $x$ and $x + s$, let $\mu > 0$ and $q > 1$, and let
$f$ be uniformly convex on $K$:
$$f(y) \ge f(z) + \nabla f(z)(y - z) + \frac{\mu}{q}\|y - z\|^q \qquad (y, z \in K).$$
If $f(x + s) \le f(x)$, then with $R = L/p! + \theta + \sigma/p!$
$$\|\nabla f(x + s)\| \le R\Bigl(\frac{q}{\mu}\Bigr)^{\frac{p}{q-1}}
  \|\nabla f(x)\|^{\frac{p}{q-1}}.$$

The first inequality of (3.8) is `Optimization.IsFirstOrderARpStep.norm_fderiv_add_le`; the
second follows from $\frac{\mu}{q}\|s\|^{q-1} \le \|\nabla f(x)\|$
(`UniformConvexFDerivOn.mul_rpow_le_norm_fderiv_of_le`). -/
theorem norm_fderiv_add_le_rpow {C : Set E} (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ p f y) (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L C)
    (hx : x ∈ C) (hxs : x + s ∈ C) (hσ : 0 ≤ σ) {K : Set E} {μ q : ℝ}
    (hK : UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f) (hμ : 0 < μ) (hq : 1 < q)
    (hxK : x ∈ K) (hxsK : x + s ∈ K) (hdec : f (x + s) ≤ f x) :
    ‖fderiv ℝ f (x + s)‖ ≤
      (L / p ! + θ + σ / p !) * (q / μ) ^ ((p : ℝ) / (q - 1)) *
        ‖fderiv ℝ f x‖ ^ ((p : ℝ) / (q - 1)) := by
  have hR := h.coeff_nonneg hL hx hxs hσ
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have h2 := hK.mul_rpow_le_norm_fderiv_of_le hq hxK hxsK hdec
  rw [add_sub_cancel_left] at h2
  have h3 : ‖s‖ ^ (q - 1) ≤ q / μ * ‖fderiv ℝ f x‖ := by
    calc ‖s‖ ^ (q - 1) = q / μ * (μ / q * ‖s‖ ^ (q - 1)) := by
          field_simp
      _ ≤ q / μ * ‖fderiv ℝ f x‖ := by gcongr
  have h4 : ‖s‖ ^ p ≤ (q / μ) ^ ((p : ℝ) / (q - 1)) * ‖fderiv ℝ f x‖ ^ ((p : ℝ) / (q - 1)) := by
    calc ‖s‖ ^ p = (‖s‖ ^ (q - 1)) ^ ((p : ℝ) / (q - 1)) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq1.ne', Real.rpow_natCast]
      _ ≤ (q / μ * ‖fderiv ℝ f x‖) ^ ((p : ℝ) / (q - 1)) := by
          gcongr
      _ = _ := Real.mul_rpow (by positivity) (norm_nonneg _)
  calc ‖fderiv ℝ f (x + s)‖ ≤ (L / p ! + θ + σ / p !) * ‖s‖ ^ p :=
        h.norm_fderiv_add_le hC hf hp hL hx hxs hσ
    _ ≤ (L / p ! + θ + σ / p !) *
        ((q / μ) ^ ((p : ℝ) / (q - 1)) * ‖fderiv ℝ f x‖ ^ ((p : ℝ) / (q - 1))) := by gcongr
    _ = _ := by ring

/-- **Lemma 3.4** of [welzel2025local], (3.10), with the smallness condition (3.12) as a
hypothesis. Let $C \subseteq E$ be convex, let $f$ be $p$ times continuously differentiable at
every point of $C$ with $p \ge 1$ and $\nabla^p f$ $L$-Lipschitz on $C$, and let $s$ be a
first-order ARp step at $x$ with weight $\sigma \ge 0$, where $x, x + s \in C$. Let
$K \subseteq E$ contain $x$ and $x + s$, let $\mu > 0$ and $q > 1$, let $f$ be uniformly convex on
$K$ as in `Optimization.IsFirstOrderARpStep.norm_fderiv_add_le_rpow`, and let $x_* \in K$
minimize $f$ on $K$. Let $R = L/p! + \theta + \sigma/p!$, and assume
$$\|\nabla f(x + s)\|^{\frac{p - q + 1}{p}} \le \frac{\mu}{2q} R^{-\frac{q-1}{p}}.$$
Then
$$f(x + s) - f(x_*) \le \frac{q-1}{q}\Bigl(\frac{1}{\mu}\Bigr)^{\frac{1}{q-1}}
  \Bigl(\frac{2q}{\mu}\Bigr)^{\frac{p}{q-1}} R^{\frac{q}{q-1}}
  \bigl(f(x) - f(x_*)\bigr)^{\frac{p}{q-1}}.$$

The source also assumes $p > q - 1$ and $f(x + s) \le f(x)$, which the proof does not use, and
states (3.12) with $R_{\max} \ge R$, which implies the hypothesis here. Only for $p > q - 1$ does
a small gradient imply the hypothesis (see `Optimization.IsFirstOrderARpRun.exists_sub_succ_le`).

As in the source, uniform convexity at $(x + s, x)$ and the first inequality of (3.8) give
$f(x) - f(x + s) \ge \frac{\mu}{2q}(\|\nabla f(x + s)\|/R)^{q/p}$, and the gradient domination
`UniformConvexFDerivOn.sub_le_rpow_norm_fderiv` at $x + s$ concludes. The powers with real
exponents are `Real.rpow`. -/
theorem sub_le_rpow {C : Set E} (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ p f y)
    (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L C) (hx : x ∈ C) (hxs : x + s ∈ C)
    (hσ : 0 ≤ σ) {K : Set E} {μ q : ℝ}
    (hK : UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f) (hμ : 0 < μ) (hq : 1 < q)
    (hxK : x ∈ K) (hxsK : x + s ∈ K) {xs : E} (hxsK' : xs ∈ K)
    (hmin : IsMinOn f K xs)
    (hsmall : ‖fderiv ℝ f (x + s)‖ ^ (((p : ℝ) - q + 1) / p) ≤
      μ / (2 * q) * (L / p ! + θ + σ / p !) ^ (-(q - 1) / p)) :
    f (x + s) - f xs ≤
      (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * (2 * q / μ) ^ ((p : ℝ) / (q - 1)) *
        (L / p ! + θ + σ / p !) ^ (q / (q - 1)) * (f x - f xs) ^ ((p : ℝ) / (q - 1)) := by
  set R := L / p ! + θ + σ / p ! with hRdef
  set g := ‖fderiv ℝ f (x + s)‖ with hgdef
  set D := f x - f xs with hDdef
  have hR : 0 ≤ R := h.coeff_nonneg hL hx hxs hσ
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hq0 : 0 < q := one_pos.trans hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hD : 0 ≤ D := sub_nonneg.2 (hmin hxK)
  have hgrad := hK.sub_le_rpow_norm_fderiv hμ hq hxsK hxsK'
  -- It suffices to bound $g^{q/(q-1)}$.
  suffices hg : g ^ (q / (q - 1)) ≤
      (2 * q / μ) ^ ((p : ℝ) / (q - 1)) * R ^ (q / (q - 1)) * D ^ ((p : ℝ) / (q - 1)) by
    calc f (x + s) - f xs ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * g ^ (q / (q - 1)) := hgrad
      _ ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) *
          ((2 * q / μ) ^ ((p : ℝ) / (q - 1)) * R ^ (q / (q - 1)) *
            D ^ ((p : ℝ) / (q - 1))) := by gcongr
      _ = _ := by ring
  rcases (norm_nonneg (fderiv ℝ f (x + s))).eq_or_lt with hg0 | hg0
  · rw [← hgdef] at hg0
    rw [← hg0, Real.zero_rpow (div_pos hq0 hq1).ne']
    positivity
  rw [← hgdef] at hg0
  set r := ‖s‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 h.ne_zero
  have h38 : g ≤ R * r ^ p := h.norm_fderiv_add_le hC hf hp hL hx hxs hσ
  have hRpos : 0 < R := by
    by_contra hR0
    have : R * r ^ p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hR0) (by positivity)
    linarith
  -- The decrease from the uniform convexity inequality (3.2) at $(x + s, x)$.
  have hdecr : μ / q * r ^ q - g * r ≤ f x - f (x + s) := by
    have h32 := hK hxsK hxK
    rw [show x - (x + s) = -s by abel, norm_neg] at h32
    have hop : -(g * r) ≤ fderiv ℝ f (x + s) (-s) := by
      have := (fderiv ℝ f (x + s)).le_opNorm (-s)
      rw [norm_neg, Real.norm_eq_abs] at this
      exact (neg_le_neg this).trans (neg_abs_le _)
    linarith
  -- The auxiliary quantity $t = (g / R)^{1/p} \le \|s\|$.
  set t := (g / R) ^ (1 / (p : ℝ)) with htdef
  have hgR : 0 < g / R := div_pos hg0 hRpos
  have ht0 : 0 < t := Real.rpow_pos_of_pos hgR _
  have htp : t ^ p = g / R := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hgR.le, one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hgt : g = R * t ^ p := by rw [htp]; field_simp
  have htr : t ≤ r := by
    have : t ^ p ≤ r ^ p := by rw [htp, div_le_iff₀ hRpos]; linarith
    exact (pow_le_pow_iff_left₀ ht0.le hr.le (by omega)).1 this
  -- The smallness condition gives $g \le rac{\mu}{2q} t^{q-1}$.
  have hkey : g ≤ μ / (2 * q) * t ^ (q - 1) := by
    have ht1 : t ^ (q - 1) = g ^ ((q - 1) / p) * R ^ (-(q - 1) / p) := by
      rw [htdef, ← Real.rpow_mul hgR.le, Real.div_rpow hg0.le hRpos.le, neg_div,
        Real.rpow_neg hRpos.le, div_eq_mul_inv, one_div_mul_eq_div]
    have hsplit : g = g ^ (((p : ℝ) - q + 1) / p) * g ^ ((q - 1) / p) := by
      rw [← Real.rpow_add hg0, show ((p : ℝ) - q + 1) / p + (q - 1) / p = 1 by
        field_simp; ring, Real.rpow_one]
    rw [ht1]
    calc g = g ^ (((p : ℝ) - q + 1) / p) * g ^ ((q - 1) / p) := hsplit
      _ ≤ μ / (2 * q) * R ^ (-(q - 1) / p) * g ^ ((q - 1) / p) := by gcongr
      _ = _ := by ring
  have hrq : t ^ (q - 1) ≤ r ^ (q - 1) := Real.rpow_le_rpow ht0.le htr hq1.le
  have hrsplit : r ^ q = r * r ^ (q - 1) := by
    rw [Real.rpow_sub hr, Real.rpow_one]; field_simp
  have htsplit : t ^ q = t * t ^ (q - 1) := by
    rw [Real.rpow_sub ht0, Real.rpow_one]; field_simp
  have hmq : 0 < μ / (2 * q) := by positivity
  -- Hence $rac{\mu}{2q} t^q \le f(x) - f(x_*)$.
  have hDt : μ / (2 * q) * t ^ q ≤ D := by
    have h1 : μ / (2 * q) * t ^ (q - 1) ≤ μ / q * r ^ (q - 1) - g := by
      have : μ / (2 * q) * t ^ (q - 1) ≤ μ / (2 * q) * r ^ (q - 1) := by gcongr
      have h2 : μ / q * r ^ (q - 1) = 2 * (μ / (2 * q) * r ^ (q - 1)) := by field_simp
      have : 0 ≤ μ / (2 * q) * t ^ (q - 1) := by positivity
      linarith
    have h2 : t * (μ / (2 * q) * t ^ (q - 1)) ≤ r * (μ / q * r ^ (q - 1) - g) :=
      mul_le_mul htr h1 (by positivity) hr.le
    have h3 : f xs ≤ f (x + s) := hmin hxsK
    calc μ / (2 * q) * t ^ q = t * (μ / (2 * q) * t ^ (q - 1)) := by rw [htsplit]; ring
      _ ≤ r * (μ / q * r ^ (q - 1) - g) := h2
      _ = μ / q * r ^ q - g * r := by rw [hrsplit]; ring
      _ ≤ D := by rw [hDdef]; linarith
  have htq : t ^ q ≤ 2 * q / μ * D := by
    have := (le_div_iff₀' hmq).2 hDt
    calc t ^ q ≤ D / (μ / (2 * q)) := this
      _ = 2 * q / μ * D := by field_simp
  calc g ^ (q / (q - 1)) = R ^ (q / (q - 1)) * (t ^ q) ^ ((p : ℝ) / (q - 1)) := by
        rw [hgt, Real.mul_rpow hRpos.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
        congr 2
        field_simp
    _ ≤ R ^ (q / (q - 1)) * (2 * q / μ * D) ^ ((p : ℝ) / (q - 1)) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) hD]; ring

end IsFirstOrderARpStep

end Optimization
