/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.LocalConvergence

/-!
# Welzel, Liu, Hauser and Cartis, Section 2: The ARp algorithm

This module formalizes §2 of [welzel2025local]: the adaptive regularization method ARp (Algorithm
2.1), $p$th-order Lipschitz functions (Definition 2.1) with the Taylor bounds (2.3), the boundedness
of the regularization weights (Lemma 2.2 and the remark after it), and Example 2.3, which shows that
with global model minimizers only every second iteration need be successful. At an iterate $x_k$
with weight $\sigma_k$, ARp forms the Taylor expansion and the model
$$t_k(y) = f(x_k) + \sum_{j=1}^p \frac{1}{j!} \nabla^j f(x_k)[y - x_k]^j, \qquad
  m_k(y) = t_k(y) + \sigma_k \|y - x_k\|^{p+1},$$
computes a trial point $y_k$ with $m_k(y_k) < m_k(x_k)$ and
$\|\nabla m_k(y_k)\| \le \theta \|x_k - y_k\|^p$ (2.1), and accepts it or not according to the ratio
$\rho_k = (f(x_k) - f(y_k)) / (t_k(x_k) - t_k(y_k))$.

A run of Algorithm 2.1 is a run of the backbone method `Optimization.IsFirstOrderARpRun` of
`Numlib.Optimization.ModelBased.LocalConvergence.Run`, which supplies Lemma 2.2. The Taylor bounds
come from `Numlib.Analysis.Calculus.MultivariateTaylor.Remainder`, and the model is
`Optimization.regularizedModel` of `Numlib.Optimization.ModelBased.TaylorModel`.

## Main definitions

* Algorithm 2.1, `WelzelLiuHauserCartis.Parameters`: the constants $0 < \eta_1 \le \eta_2 < 1$,
  $0 < \gamma_1 \le 1 < \gamma_2$, $\theta > 0$.
* (2.2a), `WelzelLiuHauserCartis.taylorExpansion`: the Taylor expansion $t_x(y)$.
* (2.2b), `WelzelLiuHauserCartis.model`: the model $m_{x,\sigma}(y) = t_x(y) + \sigma\|y -
  x\|^{p+1}$.
* (2.1), `WelzelLiuHauserCartis.IsApproximateMinimizer`: $y$ is an approximate minimizer of
  $m_{x,\sigma}$.
* Algorithm 2.1, `WelzelLiuHauserCartis.algorithm_2_1`: a run of ARp, with $y_k$ a local minimizer
  of $m_k$ that satisfies (2.1).
* Algorithm 2.1, `WelzelLiuHauserCartis.algorithm_2_1_approx`: a run of ARp, with $y_k$ only
  satisfying (2.1).
* Definition 2.1, `WelzelLiuHauserCartis.definition_2_1`: $f$ is $p$th-order Lipschitz continuous
  with constant $L_p$.
* Example 2.3, `WelzelLiuHauserCartis.example_2_3_f`: $f(x) = 3x^4 - 4x^3$.

## Main results

* Algorithm 2.1, `WelzelLiuHauserCartis.algorithm_2_1_approx.isFirstOrderARpRun`: a run of Algorithm
  2.1 is a run of `Optimization.IsFirstOrderARpRun` with the weights $(p+1)!\,\sigma_k$.
* (2.3), `WelzelLiuHauserCartis.eq_2_3`: the errors of $t_x$ and of its first two derivatives are
  bounded by $\frac{L_p}{(p+1)!}\|x - y\|^{p+1}$, $\frac{L_p}{p!}\|x - y\|^p$ and
  $\frac{L_p}{(p-1)!}\|x - y\|^{p-1}$.
* §2, `WelzelLiuHauserCartis.model_ge_of_le`: $m_{x,\sigma} \ge f$ when $\sigma \ge L_p/(p+1)!$.
* Lemma 2.2, `WelzelLiuHauserCartis.lemma_2_2`: iteration $k$ is successful when $\sigma_k \ge
  \frac{1}{1-\eta}\frac{L_p}{(p+1)!}$, and $\sigma_k \le \max\{\sigma_0,
  \frac{\gamma_2}{1-\eta}\frac{L_p}{(p+1)!}\}$.
* Remark after Lemma 2.2, `WelzelLiuHauserCartis.remark_2_2`: if $\gamma_1 < 1$, then $\limsup_k
  \sigma_k \le \frac{\gamma_2}{1-\eta}\frac{L_p}{(p+1)!}$.
* Example 2.3, `WelzelLiuHauserCartis.example_2_3_properties`: the stationary points, the global
  minimizer and the derivatives of $f$, and $L_3 = 72$.
* Example 2.3, `WelzelLiuHauserCartis.example_2_3_model_eq`: $m^3_{x,\sigma}(y) = f(y) + (\sigma -
  3)(y - x)^4$.
* Example 2.3, `WelzelLiuHauserCartis.example_2_3_unsuccessful`: for $\sigma \le 2$ and
  $x \in [\frac45, \frac65]$ a global model minimizer gives $\rho < 0$.
* Example 2.3, `WelzelLiuHauserCartis.example_2_3_successful`: for $\sigma \ge 6$ every approximate
  minimizer gives $\rho \ge \frac12$.
* Example 2.3, `WelzelLiuHauserCartis.example_2_3`: along a run with global model minimizers,
  $\sigma_k$ alternates between $6$ and $2$, exactly the even iterations are successful, and
  $x_k \to 1$.
* Example 2.3, `WelzelLiuHauserCartis.example_2_3_exists`: such a run exists for every $x_0 \ne 1$
  with $f(x_0) \le -0.9$.

## Conventions

* The weight $\sigma$ of the paper is the weight of the backbone divided by $(p+1)!$:
  `WelzelLiuHauserCartis.model_eq_regularizedModel` identifies $m_{x,\sigma}(y)$ with
  `Optimization.regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) (y - x)`.
* A run is a triple of sequences $(x_k, y_k, \sigma_k)$. It is infinite, with $\nabla f(x_k) \ne 0$
  for all $k$: the standing assumption of §2 that Algorithm 2.1 never terminates.
* In Example 2.3 the derivatives of $f \colon \mathbb{R} \to \mathbb{R}$ are `deriv` and
  `iteratedDeriv`.

## Implementation notes

* The ratio $\rho_k$ is `WelzelLiuHauserCartis.ratio`. It is $0$ when the predicted decrease is $0$,
  which never happens along a run.
* In (2.3) the gradient is the Fréchet derivative `fderiv` and the Hessian is `iteratedFDeriv ℝ 2`.
* The one-dimensional lemmas `WelzelLiuHauserCartis.taylorPolynomial_real`,
  `WelzelLiuHauserCartis.norm_iteratedFDeriv_sub_real` and
  `WelzelLiuHauserCartis.fderiv_eq_zero_iff_deriv_real` express Taylor polynomials and derivatives
  of a function $\mathbb{R} \to \mathbb{R}$ through `iteratedDeriv`.

## Deviations from the source

* **Algorithm 2.1** (reading). Line 6 asks for a local minimizer $y_k$ of $m_k$ that satisfies
  (2.1), but the text calls any point satisfying (2.1) an approximate minimizer and the analysis
  uses only (2.1). Both are formalized: `WelzelLiuHauserCartis.algorithm_2_1` and
  `WelzelLiuHauserCartis.algorithm_2_1_approx`.
* **Lemma 2.2** (generalization). The convention $\eta_1 = \eta_2 = \eta$ is dropped and $\eta$ is
  $\eta_2$; a large weight then gives a very successful iteration. See
  `WelzelLiuHauserCartis.lemma_2_2`.
* **Remark after Lemma 2.2** (generalization). Stated for $\eta_1 \le \eta_2$ with $\eta = \eta_2$.
  See `WelzelLiuHauserCartis.remark_2_2`.
* **Example 2.3** (reading). "$x_0$ close enough to $x_*$" is $f(x_0) \le -0.9$, as in the
  conclusion of the example, and $y_k$ is a global minimizer of $m_k$. The convergence $x_k \to 1$,
  which the source states without proof, is proved, and runs exist exactly for $x_0 \ne 1$. See
  `WelzelLiuHauserCartis.example_2_3` and `WelzelLiuHauserCartis.example_2_3_exists`.
-/

open Set Metric Filter Topology
open scoped Nat

namespace WelzelLiuHauserCartis

/-- **Algorithm 2.1** of [welzel2025local], parameters. The constants of ARp are thresholds
$0 < \eta_1 \le \eta_2 < 1$, factors $0 < \gamma_1 \le 1 < \gamma_2$ and the constant
$\theta > 0$ of the approximate minimizer condition (2.1).

The initial weight $\sigma_0$ is not part of the structure: it is an argument of
`WelzelLiuHauserCartis.algorithm_2_1`. -/
structure Parameters where
  /-- The success threshold $\eta_1$. -/
  η₁ : ℝ
  /-- The very-success threshold $\eta_2$. -/
  η₂ : ℝ
  /-- The decrease factor $\gamma_1$. -/
  γ₁ : ℝ
  /-- The increase factor $\gamma_2$. -/
  γ₂ : ℝ
  /-- The constant $\theta$ of the approximate minimizer condition (2.1). -/
  θ : ℝ
  /-- $\eta_1 > 0$. -/
  η₁_pos : 0 < η₁
  /-- $\eta_1 \le \eta_2$. -/
  η₁_le_η₂ : η₁ ≤ η₂
  /-- $\eta_2 < 1$. -/
  η₂_lt_one : η₂ < 1
  /-- $\gamma_1 > 0$. -/
  γ₁_pos : 0 < γ₁
  /-- $\gamma_1 \le 1$. -/
  γ₁_le_one : γ₁ ≤ 1
  /-- $\gamma_2 > 1$. -/
  one_lt_γ₂ : 1 < γ₂
  /-- $\theta > 0$. -/
  θ_pos : 0 < θ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Equation (2.2a)** of [welzel2025local]. The **Taylor expansion** of order $p$ of
$f \colon E \to \mathbb{R}$ at $x$ is
$$t^p_x(y) = f(x) + \sum_{j=1}^p \frac{1}{j!} \nabla^j f(x)[y - x]^j.$$

It is the Taylor polynomial `taylorPolynomial f p x` evaluated at the step $y - x$, with the
derivatives `iteratedFDeriv`. -/
noncomputable def taylorExpansion (f : E → ℝ) (p : ℕ) (x y : E) : ℝ :=
  taylorPolynomial f p x (y - x)

/-- **Equation (2.2b)** of [welzel2025local]. The **regularized model** of $f$ at $x$ with weight
$\sigma$ is
$$m^p_{x,\sigma}(y) = t^p_x(y) + \sigma \|y - x\|^{p+1},$$
where $t^p_x$ is the Taylor expansion `WelzelLiuHauserCartis.taylorExpansion`. -/
noncomputable def model (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (y : E) : ℝ :=
  taylorExpansion f p x y + σ * ‖y - x‖ ^ (p + 1)

/-- The ratio of Algorithm 2.1 of [welzel2025local] of the actual to the predicted decrease,
$$\rho = \frac{f(x) - f(y)}{t^p_x(x) - t^p_x(y)},$$
for the iterate $x$ and the trial point $y$. It is $0$ when the denominator is $0$. -/
noncomputable def ratio (f : E → ℝ) (p : ℕ) (x y : E) : ℝ :=
  (f x - f y) / (taylorExpansion f p x x - taylorExpansion f p x y)

/-- **Equation (2.1)** of [welzel2025local]. A point $y$ is an **approximate minimizer** of the
model $m = m^p_{x,\sigma}$ if
$$m(y) < m(x) \quad \text{and} \quad \|\nabla m(y)\| \le \theta \|x - y\|^p.$$

The gradient is the Fréchet derivative `fderiv`. In step coordinates this is
`Optimization.IsFirstOrderARpStep` (`WelzelLiuHauserCartis.isApproximateMinimizer_iff`). -/
def IsApproximateMinimizer (f : E → ℝ) (p : ℕ) (θ : ℝ) (x : E) (σ : ℝ) (y : E) : Prop :=
  model f p x σ y < model f p x σ x ∧ ‖fderiv ℝ (model f p x σ) y‖ ≤ θ * ‖x - y‖ ^ p

/-- **Definition 2.1** of [welzel2025local]. A function $f \colon E \to \mathbb{R}$ is **$p$th-order
Lipschitz continuous** with constant $L_p = L$, written $f \in C^p_{\mathrm{Lip}}$, if
$p \ge 2$, $f$ is $p$ times continuously differentiable, $L > 0$, and
$$\|\nabla^p f(x) - \nabla^p f(y)\| \le L \|x - y\| \quad \text{for all } x, y \in E.$$

The derivative $\nabla^p f$ is `iteratedFDeriv ℝ p f` with the operator norm, and the Lipschitz
condition is `IteratedFDerivLipschitzOn f p L univ`. -/
structure definition_2_1 (p : ℕ) (L : ℝ) (f : E → ℝ) : Prop where
  /-- The order satisfies $p \ge 2$. -/
  two_le : 2 ≤ p
  /-- $f$ is $p$ times continuously differentiable. -/
  contDiff : ContDiff ℝ p f
  /-- The Lipschitz constant is positive. -/
  pos : 0 < L
  /-- $\nabla^p f$ is Lipschitz continuous with constant $L$. -/
  lipschitz : IteratedFDerivLipschitzOn f p L univ

variable {f : E → ℝ} {p : ℕ} {θ σ : ℝ} {x y : E}

/-- The Taylor expansion is the Taylor polynomial at the step $y - x$. -/
theorem taylorExpansion_def : taylorExpansion f p x y = taylorPolynomial f p x (y - x) := rfl

/-- The Taylor expansion at its own base point is the value: $t^p_x(x) = f(x)$. -/
@[simp]
theorem taylorExpansion_self : taylorExpansion f p x x = f x := by
  simp [taylorExpansion_def]

/-- The model is $m^p_{x,\sigma}(y) = t^p_x(y) + \sigma \|y - x\|^{p+1}$. -/
theorem model_def : model f p x σ y = taylorExpansion f p x y + σ * ‖y - x‖ ^ (p + 1) := rfl

/-- The model at its own base point is the value: $m^p_{x,\sigma}(x) = f(x)$. -/
@[simp]
theorem model_self : model f p x σ x = f x := by
  simp [model_def, pow_succ]

/-- The ratio is $\rho = (f(x) - f(y)) / (t^p_x(x) - t^p_x(y))$. -/
theorem ratio_def :
    ratio f p x y = (f x - f y) / (taylorExpansion f p x x - taylorExpansion f p x y) := rfl

/-- The model of [welzel2025local] is the regularized Taylor model of the backbone with the weight
scaled by $(p+1)!$:
$$m^p_{x,\sigma}(y) = T_p(y - x) + \frac{(p+1)!\,\sigma}{(p+1)!} \|y - x\|^{p+1},$$
where $T_p$ is the Taylor sum of the jet `ftaylorSeries ℝ f x`.

The right side is `Optimization.regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) (y -
x)`. -/
theorem model_eq_regularizedModel :
    model f p x σ y =
      Optimization.regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) (y - x) := by
  rw [model_def, taylorExpansion_def, Optimization.regularizedModel_def,
    taylorPolynomial_eq_taylorSum, mul_div_cancel_left₀ _ (by positivity)]

/-- The model as a function of $y$ is the backbone model composed with the translation
$y \mapsto y - x$. -/
theorem model_eq_comp :
    model f p x σ = fun y =>
      Optimization.regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) (y - x) :=
  funext fun _ => model_eq_regularizedModel

/-- The ratio of Algorithm 2.1 is the backbone reduction ratio at $x$ with the step $y - x$ and the
predicted decrease $T_p(0) - T_p(y - x)$, `Optimization.reductionRatio`. -/
theorem ratio_eq_reductionRatio :
    ratio f p x y =
      Optimization.reductionRatio f x (y - x)
        ((ftaylorSeries ℝ f x).taylorDecrement p (y - x)) := by
  rw [ratio_def, Optimization.reductionRatio, add_sub_cancel,
    FormalMultilinearSeries.taylorDecrement_def, ← taylorPolynomial_eq_taylorSum,
    taylorExpansion_def, taylorExpansion_def, sub_self]

/-- A point $y$ is an approximate minimizer (2.1) of $m^p_{x,\sigma}$ if and only if the step
$y - x$ is a first-order ARp step for the backbone weight $(p+1)!\,\sigma$,
`Optimization.IsFirstOrderARpStep`. -/
theorem isApproximateMinimizer_iff :
    IsApproximateMinimizer f p θ x σ y ↔
      Optimization.IsFirstOrderARpStep f p θ x ((p + 1)! * σ) (y - x) := by
  have hm : model f p x σ x =
      Optimization.regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) 0 := by
    rw [model_eq_regularizedModel, sub_self]
  rw [IsApproximateMinimizer, model_eq_comp, fderiv_comp_sub, ← model_eq_comp,
    model_eq_regularizedModel, hm, norm_sub_rev x y]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- **Algorithm 2.1** of [welzel2025local] (ARp), as printed. Let $P$ be parameters
(`WelzelLiuHauserCartis.Parameters`) and $\sigma_0 > 0$. Sequences $(x_k)$, $(y_k)$ and
$(\sigma_k)$ form a run if $\sigma$ starts at $\sigma_0$ and for every $k$:

* $\nabla f(x_k) \ne 0$, so that the algorithm never stops;
* $y_k$ is a local minimizer of $m_k = m^p_{x_k,\sigma_k}$ and satisfies (2.1);
* with $\rho_k = (f(x_k) - f(y_k)) / (t_k(x_k) - t_k(y_k))$: if $\rho_k \ge \eta_2$, then
  $x_{k+1} = y_k$ and $\sigma_{k+1} = \gamma_1 \sigma_k$; if $\eta_1 \le \rho_k < \eta_2$, then
  $x_{k+1} = y_k$ and $\sigma_{k+1} = \sigma_k$; if $\rho_k < \eta_1$, then $x_{k+1} = x_k$ and
  $\sigma_{k+1} = \gamma_2 \sigma_k$.

**Reading.** The source stops at the first $k$ with $\nabla f(x_k) = 0$. As §2 assumes, the run
here is infinite. The analysis of §§3–4 uses only (2.1); it is stated for
`WelzelLiuHauserCartis.algorithm_2_1_approx`, which every run of this structure satisfies
(`WelzelLiuHauserCartis.algorithm_2_1.approx`). -/
structure algorithm_2_1 (f : E → ℝ) (p : ℕ) (P : Parameters) (σ₀ : ℝ) (x y : ℕ → E)
    (σ : ℕ → ℝ) : Prop where
  /-- The initial weight is positive. -/
  σ₀_pos : 0 < σ₀
  /-- The first weight is $\sigma_0$. -/
  sigma_zero : σ 0 = σ₀
  /-- The algorithm never terminates: $\nabla f(x_k) \ne 0$. -/
  fderiv_ne_zero : ∀ k, fderiv ℝ f (x k) ≠ 0
  /-- Line 6: $y_k$ is a local minimizer of $m_k$. -/
  isLocalMin : ∀ k, IsLocalMin (model f p (x k) (σ k)) (y k)
  /-- Line 6: $y_k$ satisfies (2.1). -/
  isApproximateMinimizer : ∀ k, IsApproximateMinimizer f p P.θ (x k) (σ k) (y k)
  /-- Line 9: a very successful iteration. -/
  very_successful : ∀ k, P.η₂ ≤ ratio f p (x k) (y k) →
    x (k + 1) = y k ∧ σ (k + 1) = P.γ₁ * σ k
  /-- Line 11: a successful iteration. -/
  successful : ∀ k, P.η₁ ≤ ratio f p (x k) (y k) → ratio f p (x k) (y k) < P.η₂ →
    x (k + 1) = y k ∧ σ (k + 1) = σ k
  /-- Line 13: an unsuccessful iteration. -/
  unsuccessful : ∀ k, ratio f p (x k) (y k) < P.η₁ →
    x (k + 1) = x k ∧ σ (k + 1) = P.γ₂ * σ k

/-- **Algorithm 2.1** of [welzel2025local] with approximate minimizers. This is
`WelzelLiuHauserCartis.algorithm_2_1` without the condition that $y_k$ is a local minimizer of
$m_k$: the trial point $y_k$ only satisfies (2.1). The other conditions are the same: $\sigma$
starts at $\sigma_0 > 0$, $\nabla f(x_k) \ne 0$ for all $k$, and the iterate and the weight are
updated by the ratio $\rho_k$ as in lines 8–13 of the algorithm.

**Reading.** The text after Algorithm 2.1 calls any point satisfying (2.1) an approximate
minimizer, and the analysis (Lemma 3.11, Example 4.1) uses only (2.1); the trial points of
Example 4.1 are not local minimizers. The results of §§3–4 are stated for this structure. -/
structure algorithm_2_1_approx (f : E → ℝ) (p : ℕ) (P : Parameters) (σ₀ : ℝ) (x y : ℕ → E)
    (σ : ℕ → ℝ) : Prop where
  /-- The initial weight is positive. -/
  σ₀_pos : 0 < σ₀
  /-- The first weight is $\sigma_0$. -/
  sigma_zero : σ 0 = σ₀
  /-- The algorithm never terminates: $\nabla f(x_k) \ne 0$. -/
  fderiv_ne_zero : ∀ k, fderiv ℝ f (x k) ≠ 0
  /-- $y_k$ satisfies (2.1). -/
  isApproximateMinimizer : ∀ k, IsApproximateMinimizer f p P.θ (x k) (σ k) (y k)
  /-- Line 9: a very successful iteration. -/
  very_successful : ∀ k, P.η₂ ≤ ratio f p (x k) (y k) →
    x (k + 1) = y k ∧ σ (k + 1) = P.γ₁ * σ k
  /-- Line 11: a successful iteration. -/
  successful : ∀ k, P.η₁ ≤ ratio f p (x k) (y k) → ratio f p (x k) (y k) < P.η₂ →
    x (k + 1) = y k ∧ σ (k + 1) = σ k
  /-- Line 13: an unsuccessful iteration. -/
  unsuccessful : ∀ k, ratio f p (x k) (y k) < P.η₁ →
    x (k + 1) = x k ∧ σ (k + 1) = P.γ₂ * σ k

/-- The constants of the backbone method `Optimization.ARParams` for a run of Algorithm 2.1 with
parameters $P$ and initial weight $\sigma_0$: the initial weight $(p+1)!\,\sigma_0$, the lower
bound $\sigma_{\min} = 0$, the thresholds and factors of $P$, and $\gamma_3 = \gamma_2$. -/
def Parameters.toARParams (P : Parameters) (p : ℕ) (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    Optimization.ARParams where
  σ₀ := (p + 1)! * σ₀
  σmin := 0
  η₁ := P.η₁
  η₂ := P.η₂
  γ₁ := P.γ₁
  γ₂ := P.γ₂
  γ₃ := P.γ₂
  σ₀_pos := by positivity
  σmin_nonneg := le_rfl
  σmin_le_σ₀ := by positivity
  η₁_pos := P.η₁_pos
  η₁_le_η₂ := P.η₁_le_η₂
  η₂_lt_one := P.η₂_lt_one
  γ₁_pos := P.γ₁_pos
  γ₁_le_one := P.γ₁_le_one
  one_lt_γ₂ := P.one_lt_γ₂
  γ₂_le_γ₃ := le_rfl

variable {P : Parameters} {σ₀ : ℝ} {xs ys : ℕ → E} {σs : ℕ → ℝ}

/-- **Algorithm 2.1** of [welzel2025local]. Every run of the algorithm as printed
(`WelzelLiuHauserCartis.algorithm_2_1`) is a run with approximate minimizers
(`WelzelLiuHauserCartis.algorithm_2_1_approx`) with the same parameters and initial weight. -/
theorem algorithm_2_1.approx (h : algorithm_2_1 f p P σ₀ xs ys σs) :
    algorithm_2_1_approx f p P σ₀ xs ys σs :=
  ⟨h.σ₀_pos, h.sigma_zero, h.fderiv_ne_zero, h.isApproximateMinimizer, h.very_successful,
    h.successful, h.unsuccessful⟩

/-- The backbone Taylor ratio of the steps $y_k - x_k$ is the ratio $\rho_k$ of Algorithm 2.1. -/
theorem taylorRatio_eq_ratio (k : ℕ) :
    Optimization.taylorRatio f p xs (fun k => ys k - xs k) k = ratio f p (xs k) (ys k) := by
  rw [Optimization.taylorRatio_def, ratio_eq_reductionRatio]

namespace algorithm_2_1_approx

variable (h : algorithm_2_1_approx f p P σ₀ xs ys σs)
include h

/-- The weights of a run of Algorithm 2.1 are positive: $\sigma_k > 0$ for all $k$. -/
theorem sigma_pos (k : ℕ) : 0 < σs k := by
  induction k with
  | zero => rw [h.sigma_zero]; exact h.σ₀_pos
  | succ k ih =>
    rcases le_or_gt P.η₂ (ratio f p (xs k) (ys k)) with h2 | h2
    · rw [(h.very_successful k h2).2]; exact mul_pos P.γ₁_pos ih
    rcases le_or_gt P.η₁ (ratio f p (xs k) (ys k)) with h1 | h1
    · rw [(h.successful k h1 h2).2]; exact ih
    · rw [(h.unsuccessful k h1).2]; exact mul_pos (one_pos.trans P.one_lt_γ₂) ih

/-- **Algorithm 2.1** of [welzel2025local] in backbone form. Let $(x_k, y_k, \sigma_k)$ be a run of
Algorithm 2.1 with approximate minimizers for the parameters $P$ and the initial weight
$\sigma_0$. Then $(x_k)$, the steps $s_k = y_k - x_k$ and the weights $(p+1)!\,\sigma_k$ form a
run of the backbone method `Optimization.IsFirstOrderARpRun` with the constant $\theta$ of $P$
and the constants `WelzelLiuHauserCartis.Parameters.toARParams` ($\sigma_{\min} = 0$,
$\gamma_3 = \gamma_2$).

The backbone ratio is the ratio $\rho_k$ (`WelzelLiuHauserCartis.taylorRatio_eq_ratio`). The
update of Algorithm 2.1 takes the left end of each interval of the backbone update rule
`Optimization.ARUpdate`. -/
theorem isFirstOrderARpRun :
    Optimization.IsFirstOrderARpRun f p P.θ (P.toARParams p σ₀ h.σ₀_pos) xs
      (fun k => ys k - xs k) (fun k => (p + 1)! * σs k) := by
  refine ⟨by simp [h.sigma_zero, Parameters.toARParams],
    fun k _ _ => isApproximateMinimizer_iff.1 (h.isApproximateMinimizer k),
    Optimization.untilHit_iff.2 fun k _ => ?_⟩
  have hσ := (h.sigma_pos k).le
  have hfac : (0 : ℝ) < (p + 1)! := by positivity
  simp only [taylorRatio_eq_ratio, Optimization.ARAcceptance, Parameters.toARParams]
  refine ⟨?_, ⟨fun h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩⟩
  · split_ifs with h1
    · rw [add_sub_cancel]
      rcases le_or_gt P.η₂ (ratio f p (xs k) (ys k)) with h2 | h2
      · exact (h.very_successful k h2).1
      · exact (h.successful k h1 h2).1
    · exact (h.unsuccessful k (not_le.1 h1)).1
  · rw [(h.very_successful k h2).2]
    refine ⟨max_le (mul_nonneg hfac.le (mul_nonneg P.γ₁_pos.le hσ)) (by ring_nf; rfl), ?_⟩
    nlinarith [P.γ₁_le_one, mul_nonneg hfac.le hσ]
  · rw [(h.successful k h1 h2).2]
    exact ⟨le_rfl, le_mul_of_one_le_left (by positivity) P.one_lt_γ₂.le⟩
  · rw [(h.unsuccessful k h1).2]
    constructor <;> nlinarith

end algorithm_2_1_approx

/-! ### Taylor bounds for $p$th-order Lipschitz functions -/

variable {L : ℝ}

/-- The Taylor expansion as a function of $y$ is the Taylor polynomial composed with the translation
$y \mapsto y - x$. -/
theorem taylorExpansion_eq_comp :
    taylorExpansion f p x = fun y => taylorPolynomial f p x (y - x) := rfl

/-- A $p$th-order Lipschitz function is $p$ times continuously differentiable at every point. -/
theorem definition_2_1.contDiffAt (hf : definition_2_1 p L f) :
    ∀ y ∈ (univ : Set E), ContDiffAt ℝ p f y :=
  fun _ _ => hf.contDiff.contDiffAt

/-- **Equation (2.3a)** of [welzel2025local]. If $f \in C^p_{\mathrm{Lip}}$ with constant $L$, then
for all $x, y \in E$,
$$|f(y) - t^p_x(y)| \le \frac{L}{(p+1)!} \|x - y\|^{p+1}.$$

This specializes `abs_sub_taylorPolynomial_le_of_lipschitz`. -/
theorem eq_2_3a (hf : definition_2_1 p L f) (x y : E) :
    |f y - taylorExpansion f p x y| ≤ L / (p + 1)! * ‖x - y‖ ^ (p + 1) := by
  have h := abs_sub_taylorPolynomial_le_of_lipschitz convex_univ hf.contDiffAt hf.lipschitz
    (mem_univ x) (mem_univ (x + (y - x)))
  rwa [add_sub_cancel, norm_sub_rev] at h

/-- **Equation (2.3b)** of [welzel2025local]. If $f \in C^p_{\mathrm{Lip}}$ with constant $L$, then
for all $x, y \in E$,
$$\|\nabla f(y) - \nabla t^p_x(y)\| \le \frac{L}{p!} \|x - y\|^p.$$

The gradients are Fréchet derivatives `fderiv`. This specializes
`norm_iteratedFDeriv_sub_taylorPolynomial_le_of_lipschitz` with $j = 1$. -/
theorem eq_2_3b (hf : definition_2_1 p L f) (x y : E) :
    ‖fderiv ℝ f y - fderiv ℝ (taylorExpansion f p x) y‖ ≤ L / p ! * ‖x - y‖ ^ p := by
  have h := norm_iteratedFDeriv_sub_taylorPolynomial_le_of_lipschitz convex_univ hf.contDiffAt
    hf.lipschitz (mem_univ x) (mem_univ (x + (y - x))) (j := 1) (by linarith [hf.two_le])
  rw [norm_iteratedFDeriv_one_sub, add_sub_cancel, Nat.sub_add_cancel (by linarith [hf.two_le])]
    at h
  rwa [taylorExpansion_eq_comp, fderiv_comp_sub, norm_sub_rev x y]

/-- **Equation (2.3c)** of [welzel2025local]. If $f \in C^p_{\mathrm{Lip}}$ with constant $L$, then
for all $x, y \in E$,
$$\|\nabla^2 f(y) - \nabla^2 t^p_x(y)\| \le \frac{L}{(p-1)!} \|x - y\|^{p-1}.$$

The Hessians are `iteratedFDeriv ℝ 2` with the operator norm. This specializes
`norm_iteratedFDeriv_sub_taylorPolynomial_le_of_lipschitz` with $j = 2$. -/
theorem eq_2_3c (hf : definition_2_1 p L f) (x y : E) :
    ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 (taylorExpansion f p x) y‖ ≤
      L / (p - 1)! * ‖x - y‖ ^ (p - 1) := by
  have h := norm_iteratedFDeriv_sub_taylorPolynomial_le_of_lipschitz convex_univ hf.contDiffAt
    hf.lipschitz (mem_univ x) (mem_univ (x + (y - x))) (j := 2) hf.two_le
  rw [add_sub_cancel, show p - 2 + 1 = p - 1 by have := hf.two_le; omega] at h
  rwa [taylorExpansion_eq_comp, iteratedFDeriv_comp_sub, norm_sub_rev x y]

/-- **Equation (2.3)** of [welzel2025local], Corollary A.8.4 of [cartis2022evaluation]. Let
$f \in C^p_{\mathrm{Lip}}$ with constant $L$ (`WelzelLiuHauserCartis.definition_2_1`). Then for
all $x, y \in E$,
$$\begin{aligned}
|f(y) - t^p_x(y)| &\le \frac{L}{(p+1)!} \|x - y\|^{p+1}, \\
\|\nabla f(y) - \nabla t^p_x(y)\| &\le \frac{L}{p!} \|x - y\|^p, \\
\|\nabla^2 f(y) - \nabla^2 t^p_x(y)\| &\le \frac{L}{(p-1)!} \|x - y\|^{p-1}.
\end{aligned}$$

The three bounds are `WelzelLiuHauserCartis.eq_2_3a`, `WelzelLiuHauserCartis.eq_2_3b` and
`WelzelLiuHauserCartis.eq_2_3c`. The gradient is `fderiv` and the Hessian is
`iteratedFDeriv ℝ 2`. -/
theorem eq_2_3 (hf : definition_2_1 p L f) (x y : E) :
    |f y - taylorExpansion f p x y| ≤ L / (p + 1)! * ‖x - y‖ ^ (p + 1) ∧
      ‖fderiv ℝ f y - fderiv ℝ (taylorExpansion f p x) y‖ ≤ L / p ! * ‖x - y‖ ^ p ∧
      ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 (taylorExpansion f p x) y‖ ≤
        L / (p - 1)! * ‖x - y‖ ^ (p - 1) :=
  ⟨eq_2_3a hf x y, eq_2_3b hf x y, eq_2_3c hf x y⟩

/-- **Section 2** of [welzel2025local], the claim after (2.3). Let $f \in C^p_{\mathrm{Lip}}$ with
constant $L$ and let $\sigma \ge L/(p+1)!$. Then the model majorizes $f$:
$$m^p_{x,\sigma}(y) \ge f(y) \quad \text{for all } x, y \in E.$$

This specializes `le_taylorPolynomial_add_of_lipschitz` with the backbone weight
$(p+1)!\,\sigma \ge L$. -/
theorem model_ge_of_le (hf : definition_2_1 p L f) (hσ : L / (p + 1)! ≤ σ) (x y : E) :
    f y ≤ model f p x σ y := by
  have hfac : (0 : ℝ) < (p + 1)! := by positivity
  have h := le_taylorPolynomial_add_of_lipschitz convex_univ hf.contDiffAt hf.lipschitz
    (mem_univ x) (mem_univ (x + (y - x))) (σ := (p + 1)! * σ)
    (by rwa [div_le_iff₀' hfac] at hσ)
  rwa [add_sub_cancel, mul_div_cancel_left₀ _ hfac.ne'] at h

/-- The ratio estimate of the proof of Lemma 2.2 of [welzel2025local]. Let
$f \in C^p_{\mathrm{Lip}}$ with constant $L$, let $y$ be an approximate minimizer (2.1) of
$m^p_{x,\sigma}$, and let $\eta < 1$ with $\sigma \ge \frac{1}{1-\eta}\frac{L}{(p+1)!}$. Then
$\rho \ge \eta$ for the ratio $\rho$ of $x$ and $y$.

This specializes `Optimization.IsFirstOrderARpStep.le_reductionRatio`. -/
theorem IsApproximateMinimizer.le_ratio (hf : definition_2_1 p L f)
    (h : IsApproximateMinimizer f p θ x σ y) {η : ℝ} (hη : η < 1)
    (hσ : 1 / (1 - η) * (L / (p + 1)!) ≤ σ) : η ≤ ratio f p x y := by
  have hfac : (0 : ℝ) < (p + 1)! := by positivity
  have h1 : 0 < 1 - η := sub_pos.2 hη
  rw [one_div, inv_mul_eq_div, div_le_iff₀ h1] at hσ
  have hL : 0 < L / (p + 1)! := div_pos hf.pos hfac
  have hσ' : L ≤ (1 - η) * ((p + 1)! * σ) := by
    rw [div_le_iff₀ hfac] at hσ
    linarith
  have hσpos : 0 < (p + 1)! * σ := mul_pos hfac (by nlinarith)
  rw [ratio_eq_reductionRatio]
  exact (isApproximateMinimizer_iff.1 h).le_reductionRatio convex_univ hf.contDiffAt
    hf.lipschitz (mem_univ x) (mem_univ _) hσpos hσ'

/-- Let $E$ be finite-dimensional, $p \ge 1$ and $\sigma > 0$. Then the model $m^p_{x,\sigma}$ has a
global minimizer. This specializes `Optimization.exists_isMinOn_regularizedModel`. -/
theorem exists_isMinOn_model [FiniteDimensional ℝ E] (hp : 1 ≤ p) (hσ : 0 < σ) :
    ∃ y, IsMinOn (model f p x σ) univ y := by
  obtain ⟨s, hs, -⟩ := Optimization.exists_isMinOn_regularizedModel
    (D := ftaylorSeries ℝ f x) (p := p) (σ := (p + 1)! * σ) (by positivity) hp
  refine ⟨x + s, fun z _ => ?_⟩
  change model f p x σ (x + s) ≤ model f p x σ z
  rw [model_eq_regularizedModel, model_eq_regularizedModel, add_sub_cancel_left]
  exact hs (mem_univ _)

/-! ### Lemma 2.2 -/

/-- **Lemma 2.2** of [welzel2025local] (Lemma 2.2 of [birgin2017worst], Lemma 3.2 of
[cartis2020sharp]). Let $f \in C^p_{\mathrm{Lip}}$ with constant $L_p = L$
(`WelzelLiuHauserCartis.definition_2_1`), and let $(x_k, y_k, \sigma_k)$ be a run of Algorithm
2.1 with approximate minimizers (`WelzelLiuHauserCartis.algorithm_2_1_approx`) for the
parameters $P$ and the initial weight $\sigma_0$. Write $\eta = \eta_2$. Then:

* iteration $k$ is (very) successful, $\rho_k \ge \eta$, whenever
  $\sigma_k \ge \frac{1}{1-\eta}\frac{L}{(p+1)!}$;
* the weights stay bounded: for all $k$,
  $$\sigma_k \le \sigma_{\max} = \max\Big\{\sigma_0,
    \frac{\gamma_2}{1-\eta}\frac{L}{(p+1)!}\Big\}.$$

**Generalization.** The source assumes $\eta_1 = \eta_2 = \eta$. The statement here holds for
all $\eta_1 \le \eta_2$ with $\eta = \eta_2$, and reduces to the source when $\eta_1 = \eta_2$.

The first part is `WelzelLiuHauserCartis.IsApproximateMinimizer.le_ratio`. The second
specializes `Optimization.IsFirstOrderARpRun.sigma_le` through
`WelzelLiuHauserCartis.algorithm_2_1_approx.isFirstOrderARpRun`. -/
theorem lemma_2_2 (hf : definition_2_1 p L f) (h : algorithm_2_1_approx f p P σ₀ xs ys σs) :
    (∀ k, 1 / (1 - P.η₂) * (L / (p + 1)!) ≤ σs k → P.η₂ ≤ ratio f p (xs k) (ys k)) ∧
      ∀ k, σs k ≤ max σ₀ (P.γ₂ / (1 - P.η₂) * (L / (p + 1)!)) := by
  refine ⟨fun k hk => (h.isApproximateMinimizer k).le_ratio hf P.η₂_lt_one hk, fun k => ?_⟩
  have hfac : (0 : ℝ) < (p + 1)! := by positivity
  have h1 : 0 < 1 - P.η₂ := sub_pos.2 P.η₂_lt_one
  have hk := (h.isFirstOrderARpRun.sigma_le hf.contDiff hf.lipschitz k).2
  simp only [Optimization.arSigmaMax, Parameters.toARParams] at hk
  have he : (p + 1)! * (P.γ₂ / (1 - P.η₂) * (L / (p + 1)!)) = P.γ₂ * L / (1 - P.η₂) := by
    field_simp
  rw [← he, ← mul_max_of_nonneg _ _ hfac.le] at hk
  exact le_of_mul_le_mul_left hk hfac

/-- **Section 2** of [welzel2025local], the remark after Lemma 2.2. Let $f \in C^p_{\mathrm{Lip}}$
with constant $L$, let $(x_k, y_k, \sigma_k)$ be a run of Algorithm 2.1 with approximate
minimizers, write $\eta = \eta_2$, and let $\gamma_1 < 1$. Then eventually $\sigma_k \le
\frac{\gamma_2}{1-\eta}\frac{L}{(p+1)!}$, and hence, independently of $\sigma_0$,
$$\limsup_{k \to \infty} \sigma_k \le \frac{\gamma_2}{1-\eta}\frac{L}{(p+1)!}.$$

**Generalization.** The source assumes $\eta_1 = \eta_2 = \eta$; here $\eta_1 \le \eta_2$ and
$\eta = \eta_2$.

This specializes `Optimization.IsFirstOrderARpRun.eventually_sigma_le`, whose hypothesis on the
decrease of the weight holds because Algorithm 2.1 sets $\sigma_{k+1} = \gamma_1 \sigma_k$ at
very successful iterations. The limit superior is `Filter.limsup` in $\mathbb{R}$; the weights
are bounded below by $0$. -/
theorem remark_2_2 (hf : definition_2_1 p L f) (h : algorithm_2_1_approx f p P σ₀ xs ys σs)
    (hγ : P.γ₁ < 1) :
    (∀ᶠ k in atTop, σs k ≤ P.γ₂ / (1 - P.η₂) * (L / (p + 1)!)) ∧
      limsup σs atTop ≤ P.γ₂ / (1 - P.η₂) * (L / (p + 1)!) := by
  have hfac : (0 : ℝ) < (p + 1)! := by positivity
  have h1 : 0 < 1 - P.η₂ := sub_pos.2 P.η₂_lt_one
  have hev : ∀ᶠ k in atTop, σs k ≤ P.γ₂ / (1 - P.η₂) * (L / (p + 1)!) := by
    have hk := h.isFirstOrderARpRun.eventually_sigma_le hf.contDiff hf.lipschitz hf.pos hγ
      (fun k hk => by
        simp only [Parameters.toARParams, taylorRatio_eq_ratio] at hk ⊢
        rw [(h.very_successful k hk).2]
        exact le_max_of_le_left (by ring_nf; rfl))
    simp only [Parameters.toARParams] at hk
    have hpos : 0 < P.γ₂ * L / (1 - P.η₂) :=
      div_pos (mul_pos (one_pos.trans P.one_lt_γ₂) hf.pos) h1
    rw [max_eq_right hpos.le] at hk
    filter_upwards [hk] with k hk
    have he : (p + 1)! * (P.γ₂ / (1 - P.η₂) * (L / (p + 1)!)) = P.γ₂ * L / (1 - P.η₂) := by
      field_simp
    rw [← he] at hk
    exact le_of_mul_le_mul_left hk hfac
  exact ⟨hev, limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun k => (h.sigma_pos k).le) hev⟩

/-! ### Example 2.3 -/

section Example

/-- The Taylor polynomial of $g \colon \mathbb{R} \to \mathbb{R}$ in terms of the derivatives
`iteratedDeriv`:
$$T_{g,p}(x, s) = \sum_{i=0}^p \frac{g^{(i)}(x)}{i!} s^i.$$
-/
theorem taylorPolynomial_real (g : ℝ → ℝ) (p : ℕ) (x s : ℝ) :
    taylorPolynomial g p x s = ∑ i ∈ Finset.range (p + 1), iteratedDeriv i g x / i ! * s ^ i := by
  rw [taylorPolynomial_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  ring

/-- For $g \colon \mathbb{R} \to \mathbb{R}$, the distance of two $n$th Fréchet derivatives is the
distance of the $n$th derivatives: $\|\nabla^n g(x) - \nabla^n g(y)\| = |g^{(n)}(x) -
g^{(n)}(y)|$. -/
theorem norm_iteratedFDeriv_sub_real (g : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g y‖ =
      |iteratedDeriv n g x - iteratedDeriv n g y| := by
  rw [iteratedFDeriv_eq_equiv_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

/-- For $g \colon \mathbb{R} \to \mathbb{R}$, the Fréchet derivative vanishes at $x$ if and only if
$g'(x) = 0$. -/
theorem fderiv_eq_zero_iff_deriv_real {g : ℝ → ℝ} {x : ℝ} : fderiv ℝ g x = 0 ↔ deriv g x = 0 := by
  rw [← norm_eq_zero, ← norm_deriv_eq_norm_fderiv, norm_eq_zero]

/-- **Example 2.3** of [welzel2025local]. The function $f \colon \mathbb{R} \to \mathbb{R}$,
$$f(x) = 3x^4 - 4x^3.$$
-/
def example_2_3_f (x : ℝ) : ℝ := 3 * x ^ 4 - 4 * x ^ 3

local notation "f₀" => example_2_3_f

/-- The function of Example 2.3 is $f(x) = 3x^4 - 4x^3$. -/
theorem example_2_3_f_def (x : ℝ) : f₀ x = 3 * x ^ 4 - 4 * x ^ 3 := rfl

/-- The function of Example 2.3 has the derivative $f'(x) = 12x^3 - 12x^2$. -/
theorem hasDerivAt_example_2_3_f (x : ℝ) : HasDerivAt f₀ (12 * x ^ 3 - 12 * x ^ 2) x := by
  exact (((hasDerivAt_pow 4 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 4)).congr_deriv
    (by push_cast; ring)

/-- The derivative of the function of Example 2.3 is $f'(x) = 12x^3 - 12x^2$. -/
theorem deriv_example_2_3_f : deriv f₀ = fun x => 12 * x ^ 3 - 12 * x ^ 2 :=
  funext fun x => (hasDerivAt_example_2_3_f x).deriv

/-- The second derivative of the function of Example 2.3 is $f''(x) = 36x^2 - 24x$. -/
theorem iteratedDeriv_two_example_2_3_f : iteratedDeriv 2 f₀ = fun x => 36 * x ^ 2 - 24 * x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_example_2_3_f]
  funext x
  have : HasDerivAt (fun x : ℝ => 12 * x ^ 3 - 12 * x ^ 2) (36 * x ^ 2 - 24 * x) x :=
    (((hasDerivAt_pow 3 x).const_mul 12).sub ((hasDerivAt_pow 2 x).const_mul 12)).congr_deriv
      (by push_cast; ring)
  exact this.deriv

/-- The third derivative of the function of Example 2.3 is $f'''(x) = 72x - 24$. -/
theorem iteratedDeriv_three_example_2_3_f : iteratedDeriv 3 f₀ = fun x => 72 * x - 24 := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_example_2_3_f]
  funext x
  have : HasDerivAt (fun x : ℝ => 36 * x ^ 2 - 24 * x) (72 * x - 24) x :=
    (((hasDerivAt_pow 2 x).const_mul 36).sub ((hasDerivAt_id x).const_mul 24)).congr_deriv
      (by push_cast; ring)
  exact this.deriv

/-- The third-order Taylor expansion of the function of Example 2.3 is
$t^3_x(y) = f(y) - 3(y - x)^4$. -/
theorem taylorExpansion_example_2_3_f (x y : ℝ) :
    taylorExpansion f₀ 3 x y = f₀ y - 3 * (y - x) ^ 4 := by
  rw [taylorExpansion_def, taylorPolynomial_real]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one,
    deriv_example_2_3_f, iteratedDeriv_two_example_2_3_f, iteratedDeriv_three_example_2_3_f,
    example_2_3_f_def]
  norm_num [Nat.factorial]
  ring

/-- **Example 2.3** of [welzel2025local], the model. For the function $f(x) = 3x^4 - 4x^3$ and all
$x, \sigma, y \in \mathbb{R}$,
$$m^3_{x,\sigma}(y) = f(y) + (\sigma - 3)(y - x)^4.$$

In particular $m^3_{x,3} = f$ (`WelzelLiuHauserCartis.example_2_3_model_three`). The proof
computes the Taylor expansion from the derivatives of $f$. -/
theorem example_2_3_model_eq (x σ y : ℝ) :
    model f₀ 3 x σ y = f₀ y + (σ - 3) * (y - x) ^ 4 := by
  rw [model_def, taylorExpansion_example_2_3_f, Real.norm_eq_abs,
    (by norm_num : (3 : ℕ) + 1 = 4), Even.pow_abs (by decide)]
  ring

/-- The function of Example 2.3 is third-order Lipschitz continuous with $L_3 = 4! \cdot 3 = 72$:
its third derivative $72x - 24$ is $72$-Lipschitz. -/
theorem example_2_3_definition_2_1 : definition_2_1 3 72 f₀ := by
  refine ⟨le_refl _ |>.trans' (by norm_num), ?_, by norm_num, ?_⟩
  · unfold example_2_3_f; fun_prop
  · rw [iteratedFDerivLipschitzOn_iff]
    intro x _ y _
    rw [norm_iteratedFDeriv_sub_real, iteratedDeriv_three_example_2_3_f, Real.norm_eq_abs]
    rw [show 72 * x - 24 - (72 * y - 24) = 72 * (x - y) by ring, abs_mul]
    norm_num

/-- In Example 2.3 the model with $\sigma = 3$ is exact: $m^3_{x,3} = f$. -/
theorem example_2_3_model_three (x : ℝ) : model f₀ 3 x 3 = f₀ := by
  funext y; rw [example_2_3_model_eq]; ring

/-- In Example 2.3 the model is the function $y \mapsto f(y) + (\sigma - 3)(y - x)^4$. -/
theorem example_2_3_model_eq_fun (x σ : ℝ) :
    model f₀ 3 x σ = fun y => f₀ y + (σ - 3) * (y - x) ^ 4 :=
  funext fun y => example_2_3_model_eq x σ y

/-- In Example 2.3 the model has the derivative $(m^3_{x,\sigma})'(y) = 12y^3 - 12y^2 + 4(\sigma -
3)(y - x)^3$. -/
theorem hasDerivAt_example_2_3_model (x σ y : ℝ) :
    HasDerivAt (model f₀ 3 x σ) (12 * y ^ 3 - 12 * y ^ 2 + 4 * (σ - 3) * (y - x) ^ 3) y := by
  rw [example_2_3_model_eq_fun]
  have h := ((hasDerivAt_id y).sub_const x).pow 4 |>.const_mul (σ - 3)
  exact ((hasDerivAt_example_2_3_f y).add h).congr_deriv (by simp; ring)

/-- The stationary points of the function of Example 2.3 are $0$ and $1$. -/
theorem deriv_example_2_3_f_eq_zero_iff (x : ℝ) : deriv f₀ x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [deriv_example_2_3_f]
  constructor
  · intro h
    have : 12 * x ^ 2 * (x - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · left; simpa using h
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- The function of Example 2.3 is negative on $(0, \frac43)$. -/
theorem example_2_3_f_lt_zero {x : ℝ} (h0 : 0 < x) (h1 : x < 4 / 3) : f₀ x < 0 := by
  rw [example_2_3_f_def]; nlinarith [pow_pos h0 3]

/-- The function of Example 2.3 is positive outside $[0, \frac43]$. -/
theorem example_2_3_f_pos {y : ℝ} (hy : y ∉ Icc (0 : ℝ) (4 / 3)) : 0 < f₀ y := by
  rw [example_2_3_f_def]
  rcases lt_or_ge y 0 with h | h
  · nlinarith [pow_pos (neg_pos.2 h) 3]
  · have : 4 / 3 < y := by by_contra h'; exact hy ⟨h, not_lt.1 h'⟩
    nlinarith [pow_pos (by linarith : (0 : ℝ) < y) 3]

/-- The function of Example 2.3 is bounded below by $-1$. -/
theorem example_2_3_neg_one_le (x : ℝ) : -1 ≤ f₀ x := by
  rw [example_2_3_f_def]; nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1/3), sq_nonneg x]

/-- The sublevel set $\{x \mid f(x) \le -0.9\}$ of the function of Example 2.3 lies in
$[\frac45, \frac65]$. -/
theorem example_2_3_mem_Icc {x : ℝ} (hx : f₀ x ≤ -9 / 10) : x ∈ Icc (4 / 5 : ℝ) (6 / 5) := by
  rw [example_2_3_f_def] at hx
  constructor
  · by_contra h
    push Not at h
    rcases le_or_gt x 0 with h0 | h0
    · nlinarith [pow_two_nonneg x, mul_nonneg (pow_two_nonneg x) (neg_nonneg.2 h0)]
    have hq : 3 * x ^ 3 - 8 / 5 * x ^ 2 - 32 / 25 * x - 128 / 125 < 0 := by
      nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) (sub_pos.2 h)]
    have he : 3 * x ^ 4 - 4 * x ^ 3 =
        (x - 4 / 5) * (3 * x ^ 3 - 8 / 5 * x ^ 2 - 32 / 25 * x - 128 / 125) - 256 / 625 * 2 := by
      ring
    nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 hq)]
  · by_contra h
    push Not at h
    nlinarith [sq_nonneg x, sq_nonneg (x - 6/5), mul_pos (sub_pos.2 h) (sub_pos.2 h)]

/-- The saddle point $0$ of the function of Example 2.3 is not a local minimizer. -/
theorem example_2_3_not_isLocalMin_zero : ¬ IsLocalMin f₀ 0 := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  set y := min (ε / 2) (1 / 2)
  have hy0 : 0 < y := lt_min (half_pos hε) (by norm_num)
  have hy1 : y ≤ 1 / 2 := min_le_right _ _
  have hyε : dist y 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have := hball hyε
  have hneg := example_2_3_f_lt_zero hy0 (by linarith)
  have h0 : f₀ 0 = 0 := by norm_num [example_2_3_f_def]
  linarith

/-- The saddle point $0$ of the function of Example 2.3 is not a local maximizer. -/
theorem example_2_3_not_isLocalMax_zero : ¬ IsLocalMax f₀ 0 := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  set y := min (ε / 2) (1 / 2)
  have hy0 : 0 < y := lt_min (half_pos hε) (by norm_num)
  have hyε : dist (-y) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hy0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have := hball hyε
  have hpos := example_2_3_f_pos (y := -y) (fun h => by linarith [h.1])
  have h0 : f₀ 0 = 0 := by norm_num [example_2_3_f_def]
  linarith

/-- The function of Example 2.3 has the value $f(1) = -1$. -/
theorem example_2_3_f_one : f₀ 1 = -1 := by norm_num [example_2_3_f_def]

/-- The point $1$ is a global minimizer of the function of Example 2.3. -/
theorem example_2_3_isMinOn : IsMinOn f₀ univ 1 := fun x _ => by
  change f₀ 1 ≤ f₀ x
  rw [example_2_3_f_one]; exact example_2_3_neg_one_le x

/-- The third-order Taylor expansion at $1$ of the function of Example 2.3 is
$t^3_1(y) = -1 + 6(y - 1)^2 + 8(y - 1)^3$. -/
theorem example_2_3_taylorExpansion_one (y : ℝ) :
    taylorExpansion f₀ 3 1 y = -1 + 6 * (y - 1) ^ 2 + 8 * (y - 1) ^ 3 := by
  rw [taylorExpansion_example_2_3_f, example_2_3_f_def]; ring

/-- The third-order Taylor expansion at $1$ of the function of Example 2.3 is not convex. -/
theorem example_2_3_not_convexOn : ¬ ConvexOn ℝ univ (taylorExpansion f₀ 3 1) := by
  intro h
  have := h.2 (mem_univ (-1)) (mem_univ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, example_2_3_taylorExpansion_one] at this
  norm_num at this

/-- The third-order Taylor expansion at $1$ of the function of Example 2.3 is not bounded below. -/
theorem example_2_3_not_bddBelow : ¬ BddBelow (range (taylorExpansion f₀ 3 1)) := by
  rintro ⟨b, hb⟩
  set u := |b| + 1
  have hu : 1 ≤ u := by simp [u]
  have := hb ⟨1 - u, rfl⟩
  rw [example_2_3_taylorExpansion_one] at this
  nlinarith [le_abs_self b, neg_abs_le b, mul_le_mul hu hu zero_le_one (by linarith),
    pow_le_pow_left₀ zero_le_one hu 3]

/-- **Example 2.3** of [welzel2025local], first paragraph. The function $f(x) = 3x^4 - 4x^3$ has the
following properties:

* its stationary points are $0$ and $1$: $f'(x) = 0$ if and only if $x = 0$ or $x = 1$;
* $0$ is neither a local minimizer nor a local maximizer;
* $x_* = 1$ is a global minimizer, with $f(x_*) = -1$, $f''(x_*) = 12$ and $f'''(x_*) = 48$;
* the third-order Taylor expansion $t^3_{x_*}$ is neither convex nor bounded below;
* $f \in C^3_{\mathrm{Lip}}$ with $L_3 = 4! \cdot 3 = 72$.

The derivatives are `deriv` and `iteratedDeriv`, and $f'(1) = 0$ is part of the first item. -/
theorem example_2_3_properties :
    (∀ x, deriv f₀ x = 0 ↔ x = 0 ∨ x = 1) ∧ ¬ IsLocalMin f₀ 0 ∧ ¬ IsLocalMax f₀ 0 ∧
      IsMinOn f₀ univ 1 ∧ f₀ 1 = -1 ∧ iteratedDeriv 2 f₀ 1 = 12 ∧ iteratedDeriv 3 f₀ 1 = 48 ∧
      ¬ ConvexOn ℝ univ (taylorExpansion f₀ 3 1) ∧
      ¬ BddBelow (range (taylorExpansion f₀ 3 1)) ∧ definition_2_1 3 72 f₀ := by
  refine ⟨deriv_example_2_3_f_eq_zero_iff, example_2_3_not_isLocalMin_zero,
    example_2_3_not_isLocalMax_zero, example_2_3_isMinOn, example_2_3_f_one, ?_, ?_,
    example_2_3_not_convexOn, example_2_3_not_bddBelow, example_2_3_definition_2_1⟩
  · rw [iteratedDeriv_two_example_2_3_f]; norm_num
  · rw [iteratedDeriv_three_example_2_3_f]; norm_num

/-- **Example 2.3** of [welzel2025local], unsuccessful iterations. Let $f(x) = 3x^4 - 4x^3$,
$0 < \sigma \le 2$ and $x \in [\frac45, \frac65]$, and let $y$ be a global minimizer of
$m^3_{x,\sigma}$. Then $y \notin [0, \frac43]$, $f(y) > 0 > f(x)$, and the ratio
$\rho = (f(x) - f(y)) / (t_x(x) - t_x(y))$ is negative, so the iteration is unsuccessful.

The proof compares $\min_{y \in [0, 4/3]} m^3_{x,\sigma}(y) \ge -1 + (\sigma - 3)(\frac65)^4$
with $m^3_{x,\sigma}(-1) \le 7 + (\sigma - 3)(\frac95)^4$, as in the source. -/
theorem example_2_3_unsuccessful {σ x y : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 2)
    (hx : x ∈ Icc (4 / 5 : ℝ) (6 / 5)) (hy : IsMinOn (model f₀ 3 x σ) univ y) :
    y ∉ Icc (0 : ℝ) (4 / 3) ∧ f₀ x < 0 ∧ 0 < f₀ y ∧ ratio f₀ 3 x y < 0 := by
  obtain ⟨hx1, hx2⟩ := hx
  have hm : ∀ z, model f₀ 3 x σ z = f₀ z + (σ - 3) * (z - x) ^ 4 := example_2_3_model_eq x σ
  -- the model is smaller at `-1` than anywhere on `[0, 4/3]`
  have hlt : ∀ z ∈ Icc (0 : ℝ) (4 / 3), model f₀ 3 x σ (-1) < model f₀ 3 x σ z := by
    rintro z ⟨hz1, hz2⟩
    rw [hm, hm]
    have h1 : (z - x) ^ 2 ≤ 36 / 25 := by nlinarith
    have h1' : (z - x) ^ 4 ≤ (36 / 25) ^ 2 := by
      rw [show (z - x) ^ 4 = ((z - x) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h2 : 81 / 25 ≤ (-1 - x) ^ 2 := by nlinarith
    have h2' : (81 / 25) ^ 2 ≤ (-1 - x) ^ 4 := by
      rw [show (-1 - x) ^ 4 = ((-1 - x) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by norm_num) h2 2
    have hf := example_2_3_neg_one_le z
    have hf1 : f₀ (-1) = 7 := by norm_num [example_2_3_f_def]
    rw [hf1]
    nlinarith [mul_le_mul_of_nonneg_left h1' (by linarith : (0 : ℝ) ≤ 3 - σ),
      mul_le_mul_of_nonneg_left h2' (by linarith : (0 : ℝ) ≤ 3 - σ)]
  have hyI : y ∉ Icc (0 : ℝ) (4 / 3) := fun h => (hlt y h).not_ge (hy (mem_univ _))
  have hfx : f₀ x < 0 := example_2_3_f_lt_zero (by linarith) (by linarith)
  refine ⟨hyI, hfx, example_2_3_f_pos hyI, ?_⟩
  have hmy : model f₀ 3 x σ y < f₀ x := by
    have := hlt x ⟨by linarith, by linarith⟩
    rw [model_self] at this
    exact (hy (mem_univ _)).trans_lt this
  have hty : taylorExpansion f₀ 3 x y < taylorExpansion f₀ 3 x x := by
    rw [taylorExpansion_self]
    rw [model_def] at hmy
    nlinarith [mul_nonneg hσ0.le (pow_nonneg (norm_nonneg (y - x)) (3 + 1))]
  rw [ratio_def]
  exact div_neg_of_neg_of_pos (by linarith [example_2_3_f_pos hyI]) (sub_pos.2 hty)

/-- **Example 2.3** of [welzel2025local], successful iterations. Let $f(x) = 3x^4 - 4x^3$ and
$\sigma \ge 6$. If $y$ is an approximate minimizer (2.1) of $m^3_{x,\sigma}$, then
$\rho \ge \frac12$.

This is `WelzelLiuHauserCartis.IsApproximateMinimizer.le_ratio` with $L_3 = 72$ and
$\eta = \frac12$, the argument of Lemma 2.2. -/
theorem example_2_3_successful {θ σ x y : ℝ} (hσ : 6 ≤ σ)
    (h : IsApproximateMinimizer f₀ 3 θ x σ y) : 1 / 2 ≤ ratio f₀ 3 x y :=
  h.le_ratio example_2_3_definition_2_1 (by norm_num) (by norm_num [Nat.factorial]; linarith)

/-- In Example 2.3, let $x \ne 0, 1$ and $\theta \ge 0$. Then every global minimizer of
$m^3_{x,\sigma}$ is an approximate minimizer (2.1). -/
theorem example_2_3_isApproximateMinimizer {θ σ x y : ℝ} (hθ : 0 ≤ θ) (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) (hy : IsMinOn (model f₀ 3 x σ) univ y) :
    IsApproximateMinimizer f₀ 3 θ x σ y := by
  refine ⟨lt_of_le_of_ne (hy (mem_univ x)) fun heq => ?_, ?_⟩
  · have hmin : IsLocalMin (model f₀ 3 x σ) x :=
      IsMinOn.isLocalMin (fun z _ => heq ▸ hy (mem_univ z)) univ_mem
    have := hmin.hasDerivAt_eq_zero (hasDerivAt_example_2_3_model x σ x)
    have h' : deriv f₀ x = 0 := by rw [deriv_example_2_3_f]; simpa using this
    rcases (deriv_example_2_3_f_eq_zero_iff x).1 h' with h | h
    · exact hx0 h
    · exact hx1 h
  · rw [(hy.isLocalMin univ_mem).fderiv_eq_zero, norm_zero]
    positivity

/-- In Example 2.3, let $f(x) \le -0.9$, $x \ne 1$, and let $y$ be a global minimizer of
$m^3_{x,6}$. Then $\rho \ge \frac12$, $f(y) + 3(y - x)^4 \le f(x)$, $f'(y) = -12(y - x)^3$ and
$y \ne 1$. -/
theorem example_2_3_step_six {x y : ℝ} (hx : f₀ x ≤ -9 / 10) (hx1 : x ≠ 1)
    (hy : IsMinOn (model f₀ 3 x 6) univ y) :
    1 / 2 ≤ ratio f₀ 3 x y ∧ f₀ y + 3 * (y - x) ^ 4 ≤ f₀ x ∧
      deriv f₀ y = -(12 * (y - x) ^ 3) ∧ y ≠ 1 := by
  have hxI := example_2_3_mem_Icc hx
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hxI
  have happ := example_2_3_isApproximateMinimizer (θ := 1) zero_le_one hx0 hx1 hy
  have hdec : f₀ y + 3 * (y - x) ^ 4 ≤ f₀ x := by
    have : model f₀ 3 x 6 y ≤ model f₀ 3 x 6 x := hy (mem_univ x)
    rw [model_self, example_2_3_model_eq] at this
    norm_num at this ⊢; linarith
  have hd := (hy.isLocalMin univ_mem).hasDerivAt_eq_zero (hasDerivAt_example_2_3_model x 6 y)
  have hd' : deriv f₀ y = -(12 * (y - x) ^ 3) := by
    rw [deriv_example_2_3_f]; linear_combination hd
  refine ⟨example_2_3_successful le_rfl happ, hdec, hd', fun h1 => hx1 ?_⟩
  rw [h1, (deriv_example_2_3_f_eq_zero_iff 1).2 (Or.inr rfl)] at hd'
  have : (1 - x) ^ 3 = 0 := by linarith
  linarith [pow_eq_zero_iff (n := 3) (by norm_num) |>.1 this]

/-- The parameters of Example 2.3 of [welzel2025local]: $\eta_1 = \eta_2 = \frac12$,
$\gamma_1 = \frac13$, $\gamma_2 = 3$, and any $\theta > 0$. -/
noncomputable def example_2_3_parameters (θ : ℝ) (hθ : 0 < θ) : Parameters where
  η₁ := 1 / 2
  η₂ := 1 / 2
  γ₁ := 1 / 3
  γ₂ := 3
  θ := θ
  η₁_pos := by norm_num
  η₁_le_η₂ := le_rfl
  η₂_lt_one := by norm_num
  γ₁_pos := by norm_num
  γ₁_le_one := by norm_num
  one_lt_γ₂ := by norm_num
  θ_pos := hθ

/-- The conditions on a run $(x_k, y_k, \sigma_k)$ of Algorithm 2.1 for Example 2.3 of
[welzel2025local] that the analysis uses: $\sigma_0 = 6$, $f(x_0) \le -0.9$, $x_0 \ne 1$, each
$y_k$ is a global minimizer of $m^3_{x_k,\sigma_k}$, and the update rules of Algorithm 2.1 with
the parameters `WelzelLiuHauserCartis.example_2_3_parameters`. -/
structure Example23Run (xs ys σs : ℕ → ℝ) : Prop where
  /-- $\sigma_0 = 6$. -/
  sigma_zero : σs 0 = 6
  /-- $f(x_0) \le -0.9$. -/
  le_zero : f₀ (xs 0) ≤ -9 / 10
  /-- $x_0 \ne 1$. -/
  ne_one_zero : xs 0 ≠ 1
  /-- $y_k$ is a global minimizer of $m^3_{x_k,\sigma_k}$. -/
  isMinOn : ∀ k, IsMinOn (model f₀ 3 (xs k) (σs k)) univ (ys k)
  /-- If $\rho_k \ge \frac12$, then $x_{k+1} = y_k$ and $\sigma_{k+1} = \sigma_k / 3$. -/
  very_successful : ∀ k, 1 / 2 ≤ ratio f₀ 3 (xs k) (ys k) →
    xs (k + 1) = ys k ∧ σs (k + 1) = 1 / 3 * σs k
  /-- If $\rho_k < \frac12$, then $x_{k+1} = x_k$ and $\sigma_{k+1} = 3\sigma_k$. -/
  unsuccessful : ∀ k, ratio f₀ 3 (xs k) (ys k) < 1 / 2 → xs (k + 1) = xs k ∧ σs (k + 1) = 3 * σs k

namespace Example23Run

variable {xs ys σs : ℕ → ℝ} (h : Example23Run xs ys σs)
include h

/-- Along a run of Example 2.3, $f(x_k) \le -0.9$, $x_k \ne 1$, and $\sigma_k$ is $6$ for even $k$
and $2$ for odd $k$. -/
theorem invariant (k : ℕ) :
    f₀ (xs k) ≤ -9 / 10 ∧ xs k ≠ 1 ∧ σs k = if Even k then 6 else 2 := by
  induction k with
  | zero => simp [h.sigma_zero, h.le_zero, h.ne_one_zero]
  | succ k ih =>
    obtain ⟨hfx, hx1, hσ⟩ := ih
    rcases Nat.even_or_odd k with hk | hk
    · rw [ite_eq_left hk] at hσ
      have hy := h.isMinOn k
      rw [hσ] at hy
      obtain ⟨hρ, hdec, -, hy1⟩ := example_2_3_step_six hfx hx1 hy
      obtain ⟨hxs, hσs⟩ := h.very_successful k hρ
      refine ⟨?_, hxs ▸ hy1, ?_⟩
      · rw [hxs]; nlinarith [pow_two_nonneg ((ys k - xs k) ^ 2)]
      · rw [ite_eq_right (Nat.not_even_iff_odd.2 hk.add_one), hσs, hσ]; norm_num
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 hk)] at hσ
      have hy := h.isMinOn k
      rw [hσ] at hy
      have hρ := (example_2_3_unsuccessful (by norm_num) le_rfl (example_2_3_mem_Icc hfx) hy).2.2.2
      obtain ⟨hxs, hσs⟩ := h.unsuccessful k (by linarith)
      refine ⟨hxs ▸ hfx, hxs ▸ hx1, ?_⟩
      rw [ite_eq_left hk.add_one, hσs, hσ]; norm_num

/-- Along a run of Example 2.3, $y_{2k}$ is a global minimizer of $m^3_{x_{2k},6}$. -/
theorem isMinOn_even (k : ℕ) : IsMinOn (model f₀ 3 (xs (2 * k)) 6) univ (ys (2 * k)) := by
  have := h.isMinOn (2 * k)
  rwa [(h.invariant (2 * k)).2.2, ite_eq_left (even_two_mul k)] at this

/-- Along a run of Example 2.3, $y_{2k+1}$ is a global minimizer of $m^3_{x_{2k+1},2}$. -/
theorem isMinOn_odd (k : ℕ) :
    IsMinOn (model f₀ 3 (xs (2 * k + 1)) 2) univ (ys (2 * k + 1)) := by
  have := h.isMinOn (2 * k + 1)
  rwa [(h.invariant (2 * k + 1)).2.2,
    ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))] at this

/-- Along a run of Example 2.3, the even iterations are successful, decrease $f(x) + 3(y - x)^4$,
and satisfy $f'(y_{2k}) = -12(y_{2k} - x_{2k})^3$. -/
theorem step_even (k : ℕ) :
    1 / 2 ≤ ratio f₀ 3 (xs (2 * k)) (ys (2 * k)) ∧
      f₀ (ys (2 * k)) + 3 * (ys (2 * k) - xs (2 * k)) ^ 4 ≤ f₀ (xs (2 * k)) ∧
      deriv f₀ (ys (2 * k)) = -(12 * (ys (2 * k) - xs (2 * k)) ^ 3) :=
  let ⟨h1, h2, h3, _⟩ := example_2_3_step_six (h.invariant (2 * k)).1 (h.invariant (2 * k)).2.1
    (h.isMinOn_even k)
  ⟨h1, h2, h3⟩

/-- Along a run of Example 2.3, the odd iterations have a negative ratio. -/
theorem ratio_odd (k : ℕ) : ratio f₀ 3 (xs (2 * k + 1)) (ys (2 * k + 1)) < 0 :=
  (example_2_3_unsuccessful (by norm_num) le_rfl
    (example_2_3_mem_Icc (h.invariant (2 * k + 1)).1) (h.isMinOn_odd k)).2.2.2

/-- Along a run of Example 2.3, iteration $k$ is successful ($\rho_k \ge \frac12$) if and only if
$k$ is even. -/
theorem le_ratio_iff (k : ℕ) : 1 / 2 ≤ ratio f₀ 3 (xs k) (ys k) ↔ Even k := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact iff_of_true (h.step_even j).1 (even_two_mul j)
  · exact iff_of_false (not_le.2 ((h.ratio_odd j).trans (by norm_num)))
      (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j))

/-- Along a run of Example 2.3, $x_{2k+1} = y_{2k}$. -/
theorem eq_odd (k : ℕ) : xs (2 * k + 1) = ys (2 * k) :=
  (h.very_successful _ (h.step_even k).1).1

/-- Along a run of Example 2.3, $x_{2k+2} = x_{2k+1}$. -/
theorem eq_even_succ (k : ℕ) : xs (2 * (k + 1)) = xs (2 * k + 1) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  exact (h.unsuccessful (2 * k + 1) (by linarith [h.ratio_odd k])).1

/-- Along a run of Example 2.3, $x_k = x_{2\lceil k/2 \rceil}$. -/
theorem eq_div_two (k : ℕ) : xs k = xs (2 * ((k + 1) / 2)) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · congr 1; omega
  · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, h.eq_even_succ]

end Example23Run

/-- Let $(z_k)$ be real numbers with $f(z_k) \le -0.9$, where $f(x) = 3x^4 - 4x^3$, such that
$f(z_{k+1}) + 3(z_{k+1} - z_k)^4 \le f(z_k)$ and $f'(z_{k+1}) = -12(z_{k+1} - z_k)^3$. Then
$z_k \to 1$.

The values $f(z_k)$ decrease and are bounded below, so the steps $z_{k+1} - z_k$ tend to $0$;
then $f'(z_{k+1}) \to 0$, and $|f'(z)| \ge \frac{192}{25}|z - 1|$ on $[\frac45, \frac65]$. -/
theorem example_2_3_tendsto_of {z : ℕ → ℝ} (hz : ∀ k, f₀ (z k) ≤ -9 / 10)
    (hdec : ∀ k, f₀ (z (k + 1)) + 3 * (z (k + 1) - z k) ^ 4 ≤ f₀ (z k))
    (hd : ∀ k, deriv f₀ (z (k + 1)) = -(12 * (z (k + 1) - z k) ^ 3)) :
    Tendsto z atTop (𝓝 1) := by
  have h4 : ∀ k, 0 ≤ (z (k + 1) - z k) ^ 4 := fun k => by positivity
  have hanti : Antitone (f₀ ∘ z) :=
    antitone_nat_of_succ_le fun k => by simp only [Function.comp]; linarith [hdec k, h4 k]
  have hbdd : BddBelow (range (f₀ ∘ z)) :=
    ⟨-1, by rintro _ ⟨k, rfl⟩; exact example_2_3_neg_one_le _⟩
  have hl := tendsto_atTop_ciInf hanti hbdd
  have hdiff : Tendsto (fun k => (f₀ (z k) - f₀ (z (k + 1))) / 3) atTop (𝓝 0) := by
    have := (hl.sub (hl.comp (tendsto_add_atTop_nat 1))).div_const 3
    simpa using this
  have hd4 : Tendsto (fun k => (z (k + 1) - z k) ^ 4) atTop (𝓝 0) :=
    squeeze_zero h4 (fun k => by linarith [hdec k]) hdiff
  have hd0 : Tendsto (fun k => z (k + 1) - z k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have := hd4.sqrt.sqrt
    simp only [Real.sqrt_zero] at this
    refine this.congr fun k => ?_
    rw [show (z (k + 1) - z k) ^ 4 = ((z (k + 1) - z k) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rfl
  have hf' : Tendsto (fun k => deriv f₀ (z (k + 1))) atTop (𝓝 0) := by
    simp_rw [hd]
    simpa using ((hd0.pow 3).const_mul 12).neg
  have hz1 : Tendsto (fun k => z (k + 1)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      ((hf'.norm.const_mul (25 / 192)).trans_eq (by simp))
    obtain ⟨h1, -⟩ := example_2_3_mem_Icc (hz (k + 1))
    rw [deriv_example_2_3_f, Real.norm_eq_abs, Real.norm_eq_abs]
    beta_reduce
    rw [show 12 * z (k + 1) ^ 3 - 12 * z (k + 1) ^ 2 = 12 * z (k + 1) ^ 2 * (z (k + 1) - 1) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12 * z (k + 1) ^ 2)]
    have hz2 : 16 / 25 ≤ z (k + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hz2 (abs_nonneg (z (k + 1) - 1))]
  exact (tendsto_add_atTop_iff_nat 1).1 hz1

/-- Along a run of Example 2.3, $x_k \to 1$. -/
theorem Example23Run.tendsto {xs ys σs : ℕ → ℝ} (h : Example23Run xs ys σs) :
    Tendsto xs atTop (𝓝 1) := by
  have hz : Tendsto (fun k => xs (2 * k)) atTop (𝓝 1) := by
    refine example_2_3_tendsto_of (fun k => (h.invariant _).1) (fun k => ?_) (fun k => ?_)
    · rw [h.eq_even_succ, h.eq_odd]; exact (h.step_even k).2.1
    · rw [h.eq_even_succ, h.eq_odd]; exact (h.step_even k).2.2
  have hk : Tendsto (fun k : ℕ => (k + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun k hk => by omega⟩
  exact (hz.comp hk).congr fun k => (h.eq_div_two k).symm

/-- A run of Example 2.3 is a run of Algorithm 2.1 with the parameters
`WelzelLiuHauserCartis.example_2_3_parameters` and $\sigma_0 = 6$. -/
theorem Example23Run.algorithm_2_1 {xs ys σs : ℕ → ℝ} (h : Example23Run xs ys σs) {θ : ℝ}
    (hθ : 0 < θ) : algorithm_2_1 f₀ 3 (example_2_3_parameters θ hθ) 6 xs ys σs where
  σ₀_pos := by norm_num
  sigma_zero := h.sigma_zero
  fderiv_ne_zero k := by
    obtain ⟨hfx, hx1, -⟩ := h.invariant k
    have hxI := example_2_3_mem_Icc hfx
    rw [Ne, fderiv_eq_zero_iff_deriv_real, deriv_example_2_3_f_eq_zero_iff]
    rintro (h0 | h1)
    · rw [h0] at hxI; norm_num at hxI
    · exact hx1 h1
  isLocalMin k := (h.isMinOn k).isLocalMin univ_mem
  isApproximateMinimizer k := by
    obtain ⟨hfx, hx1, -⟩ := h.invariant k
    have hxI := example_2_3_mem_Icc hfx
    exact example_2_3_isApproximateMinimizer hθ.le (by rintro h0; rw [h0] at hxI; norm_num at hxI)
      hx1 (h.isMinOn k)
  very_successful k hk := h.very_successful k hk
  successful _ h1 h2 := absurd h1 (not_le.2 h2)
  unsuccessful k hk := h.unsuccessful k hk

/-- A run of Algorithm 2.1 for Example 2.3 with global model minimizers and $f(x_0) \le -0.9$
satisfies the conditions `WelzelLiuHauserCartis.Example23Run`. -/
theorem example_2_3_run {θ : ℝ} (hθ : 0 < θ) {xs ys σs : ℕ → ℝ}
    (h : algorithm_2_1 f₀ 3 (example_2_3_parameters θ hθ) 6 xs ys σs)
    (hglob : ∀ k, IsMinOn (model f₀ 3 (xs k) (σs k)) univ (ys k))
    (hx0 : f₀ (xs 0) ≤ -9 / 10) : Example23Run xs ys σs where
  sigma_zero := h.sigma_zero
  le_zero := hx0
  ne_one_zero h1 := h.fderiv_ne_zero 0 (by
    rw [fderiv_eq_zero_iff_deriv_real, h1, deriv_example_2_3_f_eq_zero_iff]; exact Or.inr rfl)
  isMinOn := hglob
  very_successful k hk := h.very_successful k hk
  unsuccessful k hk := h.unsuccessful k hk

/-- **Example 2.3** of [welzel2025local], conclusion. Let $f(x) = 3x^4 - 4x^3$, and take the
parameters $\eta_1 = \eta_2 = \frac12$, $\gamma_1 = \frac13$, $\gamma_2 = 3$, any $\theta > 0$,
and $\sigma_0 = 6$. Let $(x_k, y_k, \sigma_k)$ be a run of Algorithm 2.1 in which every $y_k$ is
a global minimizer of $m_k$, and let $f(x_0) \le -0.9$. Then

* $x_k \in [\frac45, \frac65]$ for all $k$;
* $\sigma_k = 6$ for even $k$ and $\sigma_k = 2$ for odd $k$;
* iteration $k$ is successful ($\rho_k \ge \frac12$) if and only if $k$ is even;
* $x_k \to x_* = 1$.

**Reading.** "$x_0$ close enough to $x_*$" is read as $f(x_0) \le -0.9$, the condition of the
conclusion of the example. The source states $x_k \to x_*$ without proof. Here it is proved: at
a successful iteration the global minimizer $x_{k+1}$ of $f(y) + 3(y - x_k)^4$ satisfies
$f(x_{k+1}) + 3(x_{k+1} - x_k)^4 \le f(x_k)$, so the steps tend to $0$, and the stationarity
condition $f'(x_{k+1}) = -12(x_{k+1} - x_k)^3$ forces $x_{k+1} \to 1$. Such runs exist for every
$x_0 \ne 1$ with $f(x_0) \le -0.9$ (`WelzelLiuHauserCartis.example_2_3_exists`).

The parameters are `WelzelLiuHauserCartis.example_2_3_parameters`. -/
theorem example_2_3 {θ : ℝ} (hθ : 0 < θ) {xs ys σs : ℕ → ℝ}
    (h : algorithm_2_1 f₀ 3 (example_2_3_parameters θ hθ) 6 xs ys σs)
    (hglob : ∀ k, IsMinOn (model f₀ 3 (xs k) (σs k)) univ (ys k))
    (hx0 : f₀ (xs 0) ≤ -9 / 10) :
    (∀ k, xs k ∈ Icc (4 / 5 : ℝ) (6 / 5)) ∧ (∀ k, σs k = if Even k then 6 else 2) ∧
      (∀ k, 1 / 2 ≤ ratio f₀ 3 (xs k) (ys k) ↔ Even k) ∧ Tendsto xs atTop (𝓝 1) := by
  have hr := example_2_3_run hθ h hglob hx0
  exact ⟨fun k => example_2_3_mem_Icc (hr.invariant k).1, fun k => (hr.invariant k).2.2,
    hr.le_ratio_iff, hr.tendsto⟩

/-- A global minimizer of the model of Example 2.3 for $\sigma > 0$, and $x$ otherwise. -/
private noncomputable def example23Argmin (x σ : ℝ) : ℝ :=
  if h : 0 < σ then (exists_isMinOn_model (f := f₀) (x := x) (p := 3) (by norm_num) h).choose else x

private theorem example23Argmin_isMinOn {x σ : ℝ} (hσ : 0 < σ) :
    IsMinOn (model f₀ 3 x σ) univ (example23Argmin x σ) := by
  rw [example23Argmin, dite_eq_left hσ]
  exact (exists_isMinOn_model (f := f₀) (x := x) (p := 3) (by norm_num) hσ).choose_spec

/-- The run of Example 2.3 from $x_0$ that takes global model minimizers: the pairs
$(x_k, \sigma_k)$. -/
private noncomputable def example23State (x₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, 6)
  | k + 1 =>
    if 1 / 2 ≤ ratio f₀ 3 (example23State x₀ k).1
        (example23Argmin (example23State x₀ k).1 (example23State x₀ k).2) then
      (example23Argmin (example23State x₀ k).1 (example23State x₀ k).2,
        1 / 3 * (example23State x₀ k).2)
    else ((example23State x₀ k).1, 3 * (example23State x₀ k).2)

private theorem example23State_pos (x₀ : ℝ) (k : ℕ) : 0 < (example23State x₀ k).2 := by
  induction k with
  | zero => simp [example23State]
  | succ k ih =>
    rw [example23State]
    split_ifs <;> simp only <;> positivity

private theorem example23State_run {x₀ : ℝ} (hx0 : f₀ x₀ ≤ -9 / 10) (hx1 : x₀ ≠ 1) :
    Example23Run (fun k => (example23State x₀ k).1)
      (fun k => example23Argmin (example23State x₀ k).1 (example23State x₀ k).2)
      (fun k => (example23State x₀ k).2) where
  sigma_zero := rfl
  le_zero := hx0
  ne_one_zero := hx1
  isMinOn k := example23Argmin_isMinOn (example23State_pos x₀ k)
  very_successful k hk := by simp only [example23State, ite_eq_left hk, and_self]
  unsuccessful k hk := by simp only [example23State, ite_eq_right (not_le.2 hk), and_self]

/-- **Example 2.3** of [welzel2025local], existence of runs. Let $f(x) = 3x^4 - 4x^3$, $\theta > 0$,
and let $x_0 \ne 1$ with $f(x_0) \le -0.9$. Then there is a run $(x_k, y_k, \sigma_k)$ of
Algorithm 2.1 from $x_0$ with the parameters of Example 2.3 and $\sigma_0 = 6$ in which every
$y_k$ is a global minimizer of $m_k$.

**Reading.** At $x_0 = 1 = x_*$ the gradient vanishes and Algorithm 2.1 stops at once, so no
infinite run exists. Along the run $x_k \ne 1$: at an iteration with $\sigma_k = 6$,
$m_k'(1) = 12(1 - x_k)^3 \ne 0$. Global minimizers exist because the model is a quartic with
leading coefficient $\sigma_k > 0$ (`WelzelLiuHauserCartis.exists_isMinOn_model`). -/
theorem example_2_3_exists {θ : ℝ} (hθ : 0 < θ) {x₀ : ℝ} (hx0 : f₀ x₀ ≤ -9 / 10)
    (hx1 : x₀ ≠ 1) :
    ∃ xs ys σs : ℕ → ℝ, xs 0 = x₀ ∧
      algorithm_2_1 f₀ 3 (example_2_3_parameters θ hθ) 6 xs ys σs ∧
      ∀ k, IsMinOn (model f₀ 3 (xs k) (σs k)) univ (ys k) :=
  ⟨_, _, _, rfl, (example23State_run hx0 hx1).algorithm_2_1 hθ,
    (example23State_run hx0 hx1).isMinOn⟩

end Example

end WelzelLiuHauserCartis
