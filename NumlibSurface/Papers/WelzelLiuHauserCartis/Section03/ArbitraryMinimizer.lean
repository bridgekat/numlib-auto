/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section03

set_option linter.style.longLine false in
/-!
# Welzel, Liu, Hauser and Cartis, Section 3.1: Convergence without assumptions on the model minimizer

This module formalizes §3.1 of [welzel2025local]: local convergence of the adaptive
regularization method ARp (Algorithm 2.1) near a minimizer $x_*$ around which $f$ is locally
uniformly convex of order $q$, when the trial points $y_k$ only satisfy the approximate minimizer
condition (2.1). With $R_k = L_p/p! + \theta + (p+1)\sigma_k$ and
$R_{\max} = L_p/p! + \theta + (p+1)\sigma_{\max}$, Lemma 3.3 bounds
$\|\nabla f(y_k)\| \le R_k(q/\mu_q)^{p/(q-1)}\|\nabla f(x_k)\|^{p/(q-1)}$ and Lemma 3.4 the
function gap with the same exponent. Theorem 3.5 deduces Q-order $p/(q-1)$ along the successful
iterations, Theorem 3.6 R-order $(p/(q-1))^{1/(\alpha+1)}$ along all iterations when
$\gamma_1 = \gamma_2^{-\alpha}$, Theorem 3.7 an $O(\log\log\varepsilon^{-1})$ iteration count for
the variant with a lower bound $\sigma_{\min}$ on the weights, and Theorem 3.8 that the iterates
leave $B(x_*, r_q)$ only by passing below $f(x_*)$.

Each result specializes `Numlib.Optimization.ModelBased.LocalConvergence.Step`,
`Numlib.Optimization.ModelBased.LocalConvergence.Run`,
`Numlib.Optimization.ModelBased.LocalConvergence.Rates` or
`Numlib.Optimization.ModelBased.LocalConvergence.Basin` through
`WelzelLiuHauserCartis.algorithm_2_1_approx.isFirstOrderARpRun`.

## Main definitions

* Lemma 2.2, `WelzelLiuHauserCartis.sigmaMax`: the bound
  $\sigma_{\max} = \max\{\sigma_0, \frac{\gamma_2}{1-\eta_2}\frac{L_p}{(p+1)!}\}$.
* Lemma 3.3, `WelzelLiuHauserCartis.rCoeff`: the coefficient $L_p/p! + \theta + (p+1)\sigma$,
  which is $R_k$ for $\sigma = \sigma_k$ and $R_{\max}$ for $\sigma = \sigma_{\max}$.
* Theorem 3.7, `WelzelLiuHauserCartis.algorithm_3_7`: Algorithm 2.1 with the update
  $\sigma_{k+1} = \max\{\gamma_1\sigma_k, \sigma_{\min}\}$ at very successful iterations.
* Theorem 3.7, `WelzelLiuHauserCartis.gBar`, `WelzelLiuHauserCartis.successCountN` and
  `WelzelLiuHauserCartis.successCountM`: the threshold $\bar g$ and the counts $N$ and
  $M(\varepsilon)$.

## Main results

* Lemma 3.3, `WelzelLiuHauserCartis.lemma_3_3`: the gradient bound (3.8) for one approximate
  minimizer.
* Lemma 3.3, `WelzelLiuHauserCartis.lemma_3_3_succ`: the gradient bound (3.9) at successful
  iterations.
* Lemma 3.4, `WelzelLiuHauserCartis.lemma_3_4`: the function-gap bound (3.10) when
  $\|\nabla f(x_k)\|$ is at most a threshold $g_0$.
* Lemma 3.4, `WelzelLiuHauserCartis.lemma_3_4_succ`: the bound (3.11) at all large successful
  iterations when $\|\nabla f(x_k)\| \to 0$.
* Theorem 3.5, `WelzelLiuHauserCartis.theorem_3_5`: Q-order $p/(q-1)$ of the gradient norms and
  function values, and R-order $p/(q-1)$ of the iterates, along the successful iterations.
* (3.13), `WelzelLiuHauserCartis.eq_3_13`: $\sigma_k = \sigma_0\gamma_1^{s_k}\gamma_2^{u_k}
  \le \sigma_{\max}$.
* (3.14), `WelzelLiuHauserCartis.eq_3_14`: the lower bound on the number $s_k$ of successful
  iterations.
* Theorem 3.6, `WelzelLiuHauserCartis.theorem_3_6`: R-order $(p/(q-1))^{1/(\alpha+1)}$ along all
  iterations.
* Theorem 3.7, `WelzelLiuHauserCartis.theorem_3_7`: the iteration count for
  $\|\nabla f(x_k)\| \le \varepsilon$; `WelzelLiuHauserCartis.theorem_3_7_sub` and
  `WelzelLiuHauserCartis.theorem_3_7_norm_sub` for the function values and the iterates.
* Theorem 3.8, `WelzelLiuHauserCartis.theorem_3_8`: the first iterate outside $B(x_*, r_q)$, if
  any, has $f(x_k) < f(x_*)$.

## Conventions

* The standing hypotheses of §3: $E$ is a real inner product space (finite-dimensional where the
  rates are concerned), `WelzelLiuHauserCartis.definition_2_1 p L f`,
  `WelzelLiuHauserCartis.definition_3_1 f q xs μ r` and $q - 1 < p$. A run is a run of
  `WelzelLiuHauserCartis.algorithm_2_1_approx` with parameters $P$ and initial weight $\sigma_0$.
* Iteration $k$ is successful if $\rho_k \ge \eta_1$. The successful iterations
  $k_0 < k_1 < \dots$ are `Nat.nth (fun k => P.η₁ ≤ ratio f p (x k) (y k))`, indexed from $0$.
* "$x_0$ close enough to $x_*$" is an explicit $\delta > 0$, which depends on the data and on
  $\sigma_0$: the conclusion holds for every run with $\|x_0 - x_*\| \le \delta$.

## Implementation notes

* The backbone run has the weights $(p+1)!\,\sigma_k$ and the steps $y_k - x_k$, so the backbone
  coefficient $L_p/p! + \theta + (p+1)!\,\sigma/p!$ is $R$ of the source
  (`WelzelLiuHauserCartis.add_factorial_mul_div`), and the backbone bound
  `Optimization.arSigmaMax` is $(p+1)!\,\sigma_{\max}$
  (`WelzelLiuHauserCartis.arSigmaMax_toARParams`).

## Deviations from the source

* **Standing hypotheses of §3** (generalization). The source takes $\eta_1 = \eta_2 = \eta$. Only
  (3.13) assumes it; elsewhere "successful" means $\rho_k \ge \eta_1$ and $\sigma_{\max}$ uses
  $\eta_2$.
* **Lemma 3.3** (generalization). (3.8) holds for every approximate minimizer $y$ of
  $m_{x,\sigma}$ with $\sigma \ge 0$ and $\theta \ge 0$, not only for the iterates of a run.
* **Lemma 3.4** (reading). "The norm of the gradient at $x_k$ is small enough" is
  $\|\nabla f(x_k)\| \le g_0$ for a threshold $g_0 > 0$ that depends only on the data and
  $\sigma_0$.
* **Theorems 3.5, 3.6 and 3.8** (reading). "$x_0$ close enough to $x_*$" is
  $\|x_0 - x_*\| \le \delta$ for some $\delta > 0$ that depends on the data and $\sigma_0$.
* **Theorem 3.7** (reading). The lower bound $\sigma_{\min}$ satisfies
  $0 < \sigma_{\min} \le \sigma_0$, which the source leaves implicit.
* **Theorem 3.7** (correction). The two success counts are rounded up: the bound is
  $\frac{\log(\sigma_{\max}/\sigma_0)}{\log\gamma_2} + (\alpha + 1)(\lceil N\rceil +
  \lceil M(\varepsilon)\rceil)$.
* **Theorem 3.7** (correction). The tolerance
  $\varepsilon = \mu_q^{1/q}(\frac{q}{q-1}\varepsilon_f)^{(q-1)/q}$ gives
  $f(x_k) - f(x_*) \le \varepsilon_f$, not $< \varepsilon_f$.

## Not formalized

* **The variant of [birgin2020use] after Theorem 3.7** (trial steps from the unregularized
  Taylor expansion after each success) and its $\sqrt[\alpha+2]{p/(q-1)}$ rates: a remark without
  proof about another algorithm.
-/

open Set Metric Filter Optimization
open scoped Nat

namespace WelzelLiuHauserCartis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The constants $\sigma_{\max}$, $R_k$ and $R_{\max}$ -/

/-- The bound $\sigma_{\max} = \max\{\sigma_0, \frac{\gamma_2}{1 - \eta_2}\frac{L}{(p+1)!}\}$ of
Lemma 2.2 of [welzel2025local] on the weights of a run of Algorithm 2.1. -/
noncomputable def sigmaMax (P : Parameters) (p : ℕ) (L σ₀ : ℝ) : ℝ :=
  max σ₀ (P.γ₂ / (1 - P.η₂) * (L / (p + 1)!))

/-- The coefficient $R = L/p! + \theta + (p+1)\sigma$ of Lemma 3.3 of [welzel2025local]:
$R_k$ for $\sigma = \sigma_k$ and $R_{\max}$ for $\sigma = \sigma_{\max}$. -/
noncomputable def rCoeff (p : ℕ) (L θ σ : ℝ) : ℝ :=
  L / p ! + θ + (p + 1) * σ

variable {f : E → ℝ} {p : ℕ} {L q μ r θ : ℝ} {xs : E} {P : Parameters} {σ₀ : ℝ}
  {x y : ℕ → E} {σ : ℕ → ℝ}

/-- The coefficient of Lemma 3.3 is $R = L/p! + \theta + (p+1)\sigma$. -/
theorem rCoeff_def (p : ℕ) (L θ σ : ℝ) : rCoeff p L θ σ = L / p ! + θ + (p + 1) * σ := rfl

/-- The backbone coefficient $L/p! + \theta + \sigma'/p!$ at the backbone weight
$\sigma' = (p+1)!\,\sigma$ is $R = L/p! + \theta + (p+1)\sigma$. -/
theorem add_factorial_mul_div (p : ℕ) (L θ s : ℝ) :
    L / p ! + θ + ((p + 1)! : ℝ) * s / p ! = rCoeff p L θ s := by
  rw [rCoeff_def, Nat.factorial_succ]
  push_cast
  field_simp

/-- If $L > 0$, $\theta > 0$ and $\sigma \ge 0$, then $R = L/p! + \theta + (p+1)\sigma > 0$. -/
theorem rCoeff_pos (hL : 0 < L) (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s) : 0 < rCoeff p L θ s := by
  rw [rCoeff_def]
  positivity

/-- The coefficient $R = L/p! + \theta + (p+1)\sigma$ is monotone in $\sigma$. -/
theorem rCoeff_mono {s t : ℝ} (hst : s ≤ t) : rCoeff p L θ s ≤ rCoeff p L θ t := by
  rw [rCoeff_def, rCoeff_def]
  gcongr

/-- The bound $\sigma_{\max}$ of Lemma 2.2 is at least $\sigma_0$. -/
theorem le_sigmaMax (P : Parameters) (p : ℕ) (L σ₀ : ℝ) : σ₀ ≤ sigmaMax P p L σ₀ :=
  le_max_left _ _

/-- For the backbone constants `WelzelLiuHauserCartis.Parameters.toARParams` of a run of
Algorithm 2.1, the backbone bound `Optimization.arSigmaMax` is $(p+1)!\,\sigma_{\max}$. -/
theorem arSigmaMax_toARParams (hσ₀ : 0 < σ₀) :
    arSigmaMax (P.toARParams p σ₀ hσ₀) L = (p + 1)! * sigmaMax P p L σ₀ := by
  rw [arSigmaMax_def, sigmaMax, mul_max_of_nonneg _ _ (by positivity)]
  simp only [Parameters.toARParams]
  congr 1
  field_simp

/-! ### Runs of Algorithm 2.1 as backbone runs -/

/-- The ratio `Optimization.taylorRatio` of the steps $y_k - x_k$ is the ratio $\rho_k$ of
Algorithm 2.1. -/
theorem taylorRatio_sub_eq_ratio (k : ℕ) :
    taylorRatio f p x (fun k => y k - x k) k = ratio f p (x k) (y k) := by
  rw [taylorRatio_def, ratio_eq_reductionRatio]

/-- The predicate "$\eta \le \rho_k$" of the backbone run is that of Algorithm 2.1. -/
theorem setOf_taylorRatio_sub_eq (η : ℝ) :
    (fun k => η ≤ taylorRatio f p x (fun k => y k - x k) k) =
      fun k => η ≤ ratio f p (x k) (y k) := by
  funext k
  rw [taylorRatio_sub_eq_ratio]

namespace algorithm_2_1_approx

variable (h : algorithm_2_1_approx f p P σ₀ x y σ)
include h

/-- Lemma 2.2 of [welzel2025local], the bound: if `WelzelLiuHauserCartis.definition_2_1 p L f`,
the weights of a run of Algorithm 2.1 satisfy $\sigma_k \le \sigma_{\max}$. -/
theorem sigma_le_sigmaMax (hf : definition_2_1 p L f) (k : ℕ) : σ k ≤ sigmaMax P p L σ₀ := by
  have := (h.isFirstOrderARpRun.sigma_le hf.contDiff hf.lipschitz k).2
  rw [arSigmaMax_toARParams] at this
  exact le_of_mul_le_mul_left this (by positivity)

end algorithm_2_1_approx

/-- The order of Definition 2.1 of [welzel2025local] satisfies $p \ge 1$. -/
theorem definition_2_1.one_le {f : E → ℝ} (hf : definition_2_1 p L f) : 1 ≤ p :=
  le_trans (by norm_num) hf.two_le

/-! ### Lemmas 3.3 and 3.4 -/

/-- If $\frac{\mu}{q}a^{q-1} \le g$ with $\mu > 0$, $q > 1$ and $a, g \ge 0$, then
$a^p \le (q/\mu)^{p/(q-1)}g^{p/(q-1)}$. -/
private theorem rpow_le_of_mul_rpow_le {a g : ℝ} (hμ : 0 < μ) (hq : 1 < q) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (h : μ / q * a ^ (q - 1) ≤ g) :
    a ^ (p : ℝ) ≤ (q / μ) ^ ((p : ℝ) / (q - 1)) * g ^ ((p : ℝ) / (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have h1 : a ^ (q - 1) ≤ q / μ * g := by
    calc a ^ (q - 1) = q / μ * (μ / q * a ^ (q - 1)) := by field_simp
      _ ≤ q / μ * g := by gcongr
  have hq1 : q - 1 ≠ 0 := by linarith
  calc a ^ (p : ℝ) = (a ^ (q - 1)) ^ ((p : ℝ) / (q - 1)) := by
        rw [← Real.rpow_mul ha]; congr 1; field_simp
    _ ≤ (q / μ * g) ^ ((p : ℝ) / (q - 1)) :=
        Real.rpow_le_rpow (by positivity) h1 (div_nonneg (by positivity) (by linarith))
    _ = _ := Real.mul_rpow (by positivity) hg

/-- **Lemma 3.3** of [welzel2025local], (3.8). Let `WelzelLiuHauserCartis.definition_2_1 p L f`
and let $f$ be locally uniformly convex of order $q$ around $x_*$ with the parameters $\mu_q$ and
$r_q$. Let $\theta \ge 0$, $\sigma \ge 0$, and let $y$ be an approximate minimizer (2.1) of
$m_{x,\sigma}$ with the constant $\theta$, with $x, y \in B(x_*, r_q)$ and $f(y) \le f(x)$. Then,
with $R = L_p/p! + \theta + (p+1)\sigma$,
$$\|\nabla f(y)\| \le R\|y - x\|^p \le R\Bigl(\frac{q}{\mu_q}\Bigr)^{\frac{p}{q-1}}
  \|\nabla f(x)\|^{\frac{p}{q-1}}. \tag{3.8}$$

**Generalization.** The source states (3.8) for the iterates $x_k, y_k$ of a run with
$R = R_k$; it holds for every approximate minimizer.

The first inequality is `Optimization.IsFirstOrderARpStep.norm_fderiv_add_le`; the second uses
$\frac{\mu_q}{q}\|y - x\|^{q-1} \le \|\nabla f(x)\|$ from (3.2). -/
theorem lemma_3_3 (hf : definition_2_1 p L f) (hq : definition_3_1 f q xs μ r) {x y : E}
    {σ : ℝ} (hθ : 0 ≤ θ) (hσ : 0 ≤ σ) (hy : IsApproximateMinimizer f p θ x σ y)
    (hx : x ∈ closedBall xs r) (hyr : y ∈ closedBall xs r) (hdec : f y ≤ f x) :
    ‖fderiv ℝ f y‖ ≤ rCoeff p L θ σ * ‖y - x‖ ^ p ∧
      rCoeff p L θ σ * ‖y - x‖ ^ p ≤
        rCoeff p L θ σ * (q / μ) ^ ((p : ℝ) / (q - 1)) *
          ‖fderiv ℝ f x‖ ^ ((p : ℝ) / (q - 1)) := by
  have hs := isApproximateMinimizer_iff.1 hy
  have h1 := hs.norm_fderiv_add_le convex_univ (fun z _ => hf.contDiff.contDiffAt) hf.one_le
    hf.lipschitz (mem_univ _) (mem_univ _) (by positivity)
  rw [add_sub_cancel, add_factorial_mul_div] at h1
  refine ⟨h1, ?_⟩
  have hR : 0 ≤ rCoeff p L θ σ := by
    rw [rCoeff_def]; have := hf.pos; positivity
  have h2 := hq.uniformConvexFDerivOn.mul_rpow_le_norm_fderiv_of_le hq.one_lt hx hyr hdec
  have h3 := rpow_le_of_mul_rpow_le (p := p) hq.pos hq.one_lt (norm_nonneg _) (norm_nonneg _) h2
  rw [Real.rpow_natCast] at h3
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hR

/-- **Lemma 3.3** of [welzel2025local], (3.9). Under the standing hypotheses, let
$(x_k, y_k, \sigma_k)$ be a run of Algorithm 2.1 with all iterates in $B(x_*, r_q)$. Then at
every successful iteration $k$ ($\rho_k \ge \eta_1$)
$$\|\nabla f(x_{k+1})\| \le R_{\max}\Bigl(\frac{q}{\mu_q}\Bigr)^{\frac{p}{q-1}}
  \|\nabla f(x_k)\|^{\frac{p}{q-1}}, \tag{3.9}$$
where $R_{\max} = L_p/p! + \theta + (p+1)\sigma_{\max}$.

The proof specializes `Optimization.IsFirstOrderARpRun.norm_fderiv_succ_le`. -/
theorem lemma_3_3_succ (hf : definition_2_1 p L f) (hq : definition_3_1 f q xs μ r)
    (h : algorithm_2_1_approx f p P σ₀ x y σ) (hx : ∀ k, x k ∈ closedBall xs r) {k : ℕ}
    (hk : P.η₁ ≤ ratio f p (x k) (y k)) :
    ‖fderiv ℝ f (x (k + 1))‖ ≤
      rCoeff p L P.θ (sigmaMax P p L σ₀) * (q / μ) ^ ((p : ℝ) / (q - 1)) *
        ‖fderiv ℝ f (x k)‖ ^ ((p : ℝ) / (q - 1)) := by
  have := h.isFirstOrderARpRun.norm_fderiv_succ_le hf.contDiff hf.one_le hf.lipschitz
    hq.uniformConvexFDerivOn hq.pos hq.one_lt (hx k) (hx (k + 1))
    (by rw [taylorRatio_sub_eq_ratio]; exact hk)
  rwa [arSigmaMax_toARParams, add_factorial_mul_div] at this

/-- For $R, c, a, b, \kappa > 0$ there is $g_0 > 0$ with $R(c g_0^b)^a = \kappa$. -/
private theorem exists_threshold {R c a b κ : ℝ} (hR : 0 < R) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hκ : 0 < κ) : ∃ g₀ > 0, R * (c * g₀ ^ b) ^ a = κ := by
  refine ⟨((κ / R) ^ a⁻¹ / c) ^ b⁻¹, by positivity, ?_⟩
  rw [Real.rpow_inv_rpow (by positivity) hb.ne', mul_div_cancel₀ _ hc.ne',
    Real.rpow_inv_rpow (by positivity) ha.ne', mul_div_cancel₀ _ hR.ne']

/-- Lemma 3.4 of [welzel2025local] for one approximate minimizer with weight at most
$\bar\sigma$. Under the standing hypotheses, let $\theta > 0$ and $\bar\sigma \ge 0$. There is
$g_0 > 0$ such that for all $x, y \in B(x_*, r_q)$ and $0 \le \sigma \le \bar\sigma$, if $y$ is
an approximate minimizer (2.1) of $m_{x,\sigma}$ with the constant $\theta$, $f(y) \le f(x)$ and
$\|\nabla f(x)\| \le g_0$, then (3.10) holds with $R = L_p/p! + \theta + (p+1)\sigma$:
$$f(y) - f(x_*) \le \frac{q-1}{q}\Bigl(\frac{1}{\mu_q}\Bigr)^{\frac{1}{q-1}}
  \Bigl(\frac{2q}{\mu_q}\Bigr)^{\frac{p}{q-1}} R^{\frac{q}{q-1}}
  (f(x) - f(x_*))^{\frac{p}{q-1}}.$$

The threshold $g_0$ makes (3.8) imply (3.12) with $R$ bounded by its value at $\bar\sigma$; the
proof then specializes `Optimization.IsFirstOrderARpStep.sub_le_rpow`. -/
theorem lemma_3_4_of_le (hf : definition_2_1 p L f) (hq : definition_3_1 f q xs μ r)
    (hqp : q - 1 < p) (hθ : 0 < θ) {σbar : ℝ} (hσbar : 0 ≤ σbar) :
    ∃ g₀ > 0, ∀ (x y : E) (σ : ℝ), 0 ≤ σ → σ ≤ σbar → IsApproximateMinimizer f p θ x σ y →
      x ∈ closedBall xs r → y ∈ closedBall xs r → f y ≤ f x → ‖fderiv ℝ f x‖ ≤ g₀ →
      f y - f xs ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * (2 * q / μ) ^ ((p : ℝ) / (q - 1)) *
        rCoeff p L θ σ ^ (q / (q - 1)) * (f x - f xs) ^ ((p : ℝ) / (q - 1)) := by
  have hμ := hq.pos
  have hq1 := hq.one_lt
  have hp : (0 : ℝ) < p := by have := hf.one_le; exact_mod_cast this
  have hL := hf.pos
  set a : ℝ := ((p : ℝ) - q + 1) / p with ha_def
  set b : ℝ := (p : ℝ) / (q - 1) with hb_def
  have ha : 0 < a := div_pos (by linarith) hp
  have hb : 0 < b := div_pos hp (by linarith)
  set Rbar := rCoeff p L θ σbar
  have hRbar : 0 < Rbar := rCoeff_pos hL hθ hσbar
  obtain ⟨g₀, hg₀, hkey⟩ := exists_threshold (c := (q / μ) ^ b) hRbar (by positivity) ha hb
    (show 0 < μ / (2 * q) by positivity)
  refine ⟨g₀, hg₀, fun x y σ hσ hσle hy hx hyr hdec hgx => ?_⟩
  set R := rCoeff p L θ σ with hR_def
  have hR : 0 < R := rCoeff_pos hL hθ hσ
  have hRle : R ≤ Rbar := rCoeff_mono hσle
  have h33 := lemma_3_3 hf hq hθ.le hσ hy hx hyr hdec
  have hG : ‖fderiv ℝ f y‖ ≤ R * ((q / μ) ^ b * g₀ ^ b) := by
    refine h33.1.trans (h33.2.trans ?_)
    rw [mul_assoc]
    gcongr
  have hs := isApproximateMinimizer_iff.1 hy
  have hxs : xs ∈ closedBall xs r := mem_closedBall_self hq.radius_pos.le
  have hsmall : ‖fderiv ℝ f (x + (y - x))‖ ^ (((p : ℝ) - q + 1) / p) ≤
      μ / (2 * q) * (L / p ! + θ + ((p + 1)! : ℝ) * σ / p !) ^ (-(q - 1) / p) := by
    rw [add_sub_cancel, add_factorial_mul_div, ← ha_def, ← hR_def]
    have ha' : 1 + -(q - 1) / p = a := by rw [ha_def]; field_simp; ring
    have hsplit : R ^ a = R * R ^ (-(q - 1) / p) := by
      rw [← ha', Real.rpow_one_add' hR.le (by rw [ha']; exact ha.ne')]
    calc ‖fderiv ℝ f y‖ ^ a ≤ (R * ((q / μ) ^ b * g₀ ^ b)) ^ a :=
          Real.rpow_le_rpow (norm_nonneg _) hG ha.le
      _ = R ^ (-(q - 1) / p) * (R * ((q / μ) ^ b * g₀ ^ b) ^ a) := by
          rw [Real.mul_rpow hR.le (by positivity), hsplit]; ring
      _ ≤ R ^ (-(q - 1) / p) * (Rbar * ((q / μ) ^ b * g₀ ^ b) ^ a) := by gcongr
      _ = μ / (2 * q) * R ^ (-(q - 1) / p) := by rw [hkey]; ring
  have := hs.sub_le_rpow convex_univ (fun z _ => hf.contDiff.contDiffAt) hf.one_le hf.lipschitz
    (mem_univ _) (mem_univ _) (by positivity) hq.uniformConvexFDerivOn hμ hq1 hx
    (by rwa [add_sub_cancel]) hxs (hq.isUniformConvexMinOn.isMinOn (convex_closedBall xs r)) hsmall
  rwa [add_sub_cancel, add_factorial_mul_div] at this

/-- **Lemma 3.4** of [welzel2025local], (3.10). Under the standing hypotheses, there is
$g_0 > 0$, depending only on $f, p, L_p, q, \mu_q, r_q$, the parameters $P$ and $\sigma_0$, such
that for every run $(x_k, y_k, \sigma_k)$ of Algorithm 2.1 and every $k$: if
$x_k, y_k \in B(x_*, r_q)$, $f(y_k) \le f(x_k)$ and $\|\nabla f(x_k)\| \le g_0$, then
$$f(y_k) - f(x_*) \le \frac{q-1}{q}\Bigl(\frac{1}{\mu_q}\Bigr)^{\frac{1}{q-1}}
  \Bigl(\frac{2q}{\mu_q}\Bigr)^{\frac{p}{q-1}} R_k^{\frac{q}{q-1}}
  (f(x_k) - f(x_*))^{\frac{p}{q-1}}, \tag{3.10}$$
where $R_k = L_p/p! + \theta + (p+1)\sigma_k$.

**Reading.** "The norm of the gradient at $x_k$ is small enough" is the explicit threshold
$\|\nabla f(x_k)\| \le g_0$.

The proof applies `WelzelLiuHauserCartis.lemma_3_4_of_le` with $\bar\sigma = \sigma_{\max}$. -/
theorem lemma_3_4 (hf : definition_2_1 p L f) (hq : definition_3_1 f q xs μ r)
    (hqp : q - 1 < p) (P : Parameters) (σ₀ : ℝ) :
    ∃ g₀ > 0, ∀ (x y : ℕ → E) (σ : ℕ → ℝ), algorithm_2_1_approx f p P σ₀ x y σ → ∀ k,
      x k ∈ closedBall xs r → y k ∈ closedBall xs r → f (y k) ≤ f (x k) →
      ‖fderiv ℝ f (x k)‖ ≤ g₀ →
      f (y k) - f xs ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * (2 * q / μ) ^ ((p : ℝ) / (q - 1)) *
        rCoeff p L P.θ (σ k) ^ (q / (q - 1)) * (f (x k) - f xs) ^ ((p : ℝ) / (q - 1)) := by
  obtain ⟨g₀, hg₀, H⟩ := lemma_3_4_of_le hf hq hqp P.θ_pos
    (le_max_of_le_right (by have := hf.pos; have := P.one_lt_γ₂; have := P.η₂_lt_one; positivity) :
      0 ≤ sigmaMax P p L σ₀)
  exact ⟨g₀, hg₀, fun x y σ h k hx hy hdec hg =>
    H _ _ _ (h.sigma_pos k).le (h.sigma_le_sigmaMax hf k) (h.isApproximateMinimizer k) hx hy
      hdec hg⟩

/-- **Lemma 3.4** of [welzel2025local], (3.11). Under the standing hypotheses, let
$(x_k, y_k, \sigma_k)$ be a run of Algorithm 2.1 with all iterates in $B(x_*, r_q)$ and
$\|\nabla f(x_k)\| \to 0$. Then for all sufficiently large $k$, if iteration $k$ is successful
($\rho_k \ge \eta_1$),
$$f(x_{k+1}) - f(x_*) \le \frac{q-1}{q}\Bigl(\frac{1}{\mu_q}\Bigr)^{\frac{1}{q-1}}
  \Bigl(\frac{2q}{\mu_q}\Bigr)^{\frac{p}{q-1}} R_{\max}^{\frac{q}{q-1}}
  (f(x_k) - f(x_*))^{\frac{p}{q-1}}. \tag{3.11}$$

The proof specializes `Optimization.IsFirstOrderARpRun.exists_sub_succ_le`. -/
theorem lemma_3_4_succ (hf : definition_2_1 p L f) (hq : definition_3_1 f q xs μ r)
    (hqp : q - 1 < p) (h : algorithm_2_1_approx f p P σ₀ x y σ)
    (hx : ∀ k, x k ∈ closedBall xs r)
    (hg : Tendsto (fun k => ‖fderiv ℝ f (x k)‖) atTop (nhds 0)) :
    ∀ᶠ k in atTop, P.η₁ ≤ ratio f p (x k) (y k) →
      f (x (k + 1)) - f xs ≤
        (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * (2 * q / μ) ^ ((p : ℝ) / (q - 1)) *
          rCoeff p L P.θ (sigmaMax P p L σ₀) ^ (q / (q - 1)) *
          (f (x k) - f xs) ^ ((p : ℝ) / (q - 1)) := by
  obtain ⟨g₀, hg₀, H⟩ := h.isFirstOrderARpRun.exists_sub_succ_le hf.contDiff hf.one_le
    hf.lipschitz hq.uniformConvexFDerivOn hq.pos hq.one_lt hqp
    (mem_closedBall_self hq.radius_pos.le)
    (hq.isUniformConvexMinOn.isMinOn (convex_closedBall xs r))
  filter_upwards [(tendsto_order.1 hg).2 g₀ hg₀] with k hk hsucc
  have := H k (hx k) (hx (k + 1)) (by rw [taylorRatio_sub_eq_ratio]; exact hsucc) hk.le
  rwa [arSigmaMax_toARParams, add_factorial_mul_div] at this

/-! ### Theorems 3.5 and 3.6 -/

/-- **Theorem 3.5** of [welzel2025local]. Let $E$ be finite-dimensional, let
`WelzelLiuHauserCartis.definition_2_1 p L f`, let $f$ be locally uniformly convex of order $q$
around $x_*$ with the parameters $\mu_q$ and $r_q$, let $q - 1 < p$, let $P$ be parameters of
Algorithm 2.1 and $\sigma_0 > 0$. There is $\delta > 0$ such that every run of Algorithm 2.1 with
initial weight $\sigma_0$, $\|x_0 - x_*\| \le \delta$ and all iterates in $B(x_*, r_q)$
satisfies, along its successful iterations $k_0 < k_1 < \dots$:
$\|\nabla f(x_{k_i})\| \to 0$ and $f(x_{k_i}) \to f(x_*)$ with Q-order $\frac{p}{q-1}$, and
$x_{k_i} \to x_*$ with R-order $\frac{p}{q-1}$.

**Reading.** "$x_0$ close enough to $x_*$" is $\|x_0 - x_*\| \le \delta$, with $\delta$
depending on the data and $\sigma_0$.

The successful iterations are enumerated by `Nat.nth`; Q-order is `ConvergesWithOrder` and
R-order is `ConvergesWithROrder`. The proof specializes
`Optimization.IsFirstOrderARpRun.success_rates`. -/
theorem theorem_3_5 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) (P : Parameters) (hσ₀ : 0 < σ₀) :
    ∃ δ > 0, ∀ (x y : ℕ → E) (σ : ℕ → ℝ), algorithm_2_1_approx f p P σ₀ x y σ →
      ‖x 0 - xs‖ ≤ δ → (∀ k, x k ∈ closedBall xs r) →
      ConvergesWithOrder
          (fun i => ‖fderiv ℝ f (x (Nat.nth (fun k => P.η₁ ≤ ratio f p (x k) (y k)) i))‖) 0
          ((p : ℝ) / (q - 1)) ∧
        ConvergesWithOrder (fun i => f (x (Nat.nth (fun k => P.η₁ ≤ ratio f p (x k) (y k)) i)))
          (f xs) ((p : ℝ) / (q - 1)) ∧
        ConvergesWithROrder (fun i => x (Nat.nth (fun k => P.η₁ ≤ ratio f p (x k) (y k)) i)) xs
          ((p : ℝ) / (q - 1)) := by
  obtain ⟨δ, hδ, H⟩ := IsFirstOrderARpRun.success_rates hf.contDiff hf.one_le hf.lipschitz
    hq.isUniformConvexMinOn hqp (P.toARParams p σ₀ hσ₀) P.θ
  refine ⟨δ, hδ, fun x y σ h h0 hx => ?_⟩
  have := H x _ _ h.isFirstOrderARpRun h0 hx
  rwa [setOf_taylorRatio_sub_eq] at this

/-- **Theorem 3.6** of [welzel2025local]. Under the hypotheses of
`WelzelLiuHauserCartis.theorem_3_5`, let $\gamma_1 = \gamma_2^{-\alpha}$. There is $\delta > 0$
such that every run of Algorithm 2.1 with initial weight $\sigma_0$, $\|x_0 - x_*\| \le \delta$
and all iterates in $B(x_*, r_q)$ satisfies $\|\nabla f(x_k)\| \to 0$, $f(x_k) \to f(x_*)$ and
$x_k \to x_*$ with R-order $\sqrt[\alpha+1]{p/(q-1)}$.

**Reading.** "$x_0$ close enough to $x_*$" is $\|x_0 - x_*\| \le \delta$, with $\delta$
depending on the data and $\sigma_0$.

The proof specializes `Optimization.IsFirstOrderARpRun.rOrder_rates`. The bounds (3.13) and
(3.14) of its proof are `WelzelLiuHauserCartis.eq_3_13` and `WelzelLiuHauserCartis.eq_3_14`. -/
theorem theorem_3_6 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) (P : Parameters) (hσ₀ : 0 < σ₀)
    {α : ℝ} (hα : P.γ₁ = P.γ₂ ^ (-α)) :
    ∃ δ > 0, ∀ (x y : ℕ → E) (σ : ℕ → ℝ), algorithm_2_1_approx f p P σ₀ x y σ →
      ‖x 0 - xs‖ ≤ δ → (∀ k, x k ∈ closedBall xs r) →
      ConvergesWithROrder (fun k => ‖fderiv ℝ f (x k)‖) 0 (((p : ℝ) / (q - 1)) ^ (1 / (α + 1))) ∧
        ConvergesWithROrder (fun k => f (x k)) (f xs) (((p : ℝ) / (q - 1)) ^ (1 / (α + 1))) ∧
        ConvergesWithROrder x xs (((p : ℝ) / (q - 1)) ^ (1 / (α + 1))) := by
  obtain ⟨δ, hδ, H⟩ := IsFirstOrderARpRun.rOrder_rates hf.contDiff hf.one_le hf.lipschitz
    hq.isUniformConvexMinOn hqp (P.toARParams p σ₀ hσ₀) P.θ hα
  exact ⟨δ, hδ, fun x y σ h h0 hx => H x _ _ h.isFirstOrderARpRun h0 hx⟩

/-- **Equation (3.13)** of [welzel2025local]. Let `WelzelLiuHauserCartis.definition_2_1 p L f`
and let $(x_k, y_k, \sigma_k)$ be a run of Algorithm 2.1 with $\eta_1 = \eta_2$. Let $s_k$ be the
number of successful iterations among $0, \dots, k-1$ and $u_k = k - s_k$. Then
$$\sigma_0\gamma_1^{s_k}\gamma_2^{u_k} = \sigma_k \le \sigma_{\max}. \tag{3.13}$$

The number $s_k$ is `Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k`. -/
theorem eq_3_13 (hf : definition_2_1 p L f) (h : algorithm_2_1_approx f p P σ₀ x y σ)
    (hη : P.η₁ = P.η₂) (k : ℕ) :
    σ₀ * P.γ₁ ^ Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k *
        P.γ₂ ^ (k - Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k) = σ k ∧
      σ k ≤ sigmaMax P p L σ₀ := by
  refine ⟨?_, h.sigma_le_sigmaMax hf k⟩
  induction k with
  | zero => simp [h.sigma_zero]
  | succ k ih =>
    rw [Nat.count_succ]
    have hc : Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k ≤ k := Nat.count_le _
    by_cases hk : P.η₁ ≤ ratio f p (x k) (y k)
    · rw [ite_eq_left hk, (h.very_successful k (hη ▸ hk)).2, ← ih,
        show k + 1 - (Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k + 1) =
          k - Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k by omega]
      ring
    · rw [ite_eq_right hk, (h.unsuccessful k (not_le.1 hk)).2, ← ih, add_zero,
        show k + 1 - Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k =
          k - Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k + 1 by omega]
      ring

/-- **Equation (3.14)** of [welzel2025local]. Let `WelzelLiuHauserCartis.definition_2_1 p L f`,
let $(x_k, y_k, \sigma_k)$ be a run of Algorithm 2.1 and let $\gamma_1 = \gamma_2^{-\alpha}$.
Then the number $s_k$ of successful iterations among $0, \dots, k-1$ satisfies
$$s_k \ge \frac{k}{\alpha+1} - \frac{\log(\sigma_{\max}/\sigma_0)}{(\alpha+1)\log\gamma_2}.
  \tag{3.14}$$

The proof specializes `Optimization.IsFirstOrderARpRun.le_card_success`; $\alpha \ge 0$ follows
from $\gamma_1 \le 1 < \gamma_2$. -/
theorem eq_3_14 (hf : definition_2_1 p L f) (h : algorithm_2_1_approx f p P σ₀ x y σ)
    {α : ℝ} (hα : P.γ₁ = P.γ₂ ^ (-α)) (k : ℕ) :
    (k : ℝ) / (α + 1) - Real.log (sigmaMax P p L σ₀ / σ₀) / ((α + 1) * Real.log P.γ₂) ≤
      Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k := by
  have hR := h.isFirstOrderARpRun
  have hb := hR.le_card_success (σmax := arSigmaMax (P.toARParams p σ₀ h.σ₀_pos) L)
    (hR.sigma_le hf.contDiff hf.lipschitz k).2
  simp only [taylorRatio_sub_eq_ratio] at hb
  have hlg : 0 < Real.log P.γ₂ := Real.log_pos P.one_lt_γ₂
  have hlog1 : Real.log P.γ₁ = -α * Real.log P.γ₂ := by
    rw [hα, Real.log_rpow (by linarith [P.one_lt_γ₂])]
  have hα0 : 0 ≤ α := by
    have : Real.log P.γ₁ ≤ 0 := Real.log_nonpos P.γ₁_pos.le P.γ₁_le_one
    nlinarith
  have habs : |Real.log P.γ₁| / Real.log P.γ₂ = α := by
    rw [hlog1, abs_of_nonpos (by nlinarith), neg_mul, neg_neg, mul_div_assoc,
      div_self hlg.ne', mul_one]
  have hσ : arSigmaMax (P.toARParams p σ₀ h.σ₀_pos) L / (P.toARParams p σ₀ h.σ₀_pos).σ₀ =
      sigmaMax P p L σ₀ / σ₀ := by
    rw [arSigmaMax_toARParams]
    exact mul_div_mul_left _ _ (by positivity)
  change (k : ℝ) ≤ (1 + |Real.log P.γ₁| / Real.log P.γ₂) * _ +
    Real.log (arSigmaMax (P.toARParams p σ₀ h.σ₀_pos) L /
      (P.toARParams p σ₀ h.σ₀_pos).σ₀) / Real.log P.γ₂ at hb
  rw [habs, hσ] at hb
  have hα1 : 0 < α + 1 := by linarith
  have key : (k : ℝ) / (α + 1) - Real.log (sigmaMax P p L σ₀ / σ₀) / ((α + 1) * Real.log P.γ₂) =
      ((k : ℝ) - Real.log (sigmaMax P p L σ₀ / σ₀) / Real.log P.γ₂) / (α + 1) := by
    field_simp
  rw [key, div_le_iff₀ hα1]
  change (k : ℝ) ≤ (1 + α) * (Nat.count (fun j => P.η₁ ≤ ratio f p (x j) (y j)) k : ℝ) + _ at hb
  linarith

/-! ### Theorem 3.7 -/

/-- **Theorem 3.7** of [welzel2025local], the modified algorithm. Let $f : E \to \mathbb{R}$,
$p \in \mathbb{N}$, let $P$ be parameters of Algorithm 2.1, and let $\sigma_0, \sigma_{\min} \in
\mathbb{R}$. Sequences $(x_k)$, $(y_k)$, $(\sigma_k)$ form a **run of the modified Algorithm 2.1
with the lower bound $\sigma_{\min}$** if $0 < \sigma_{\min} \le \sigma_0$, $\sigma_0$ is the
first weight, $\nabla f(x_k) \ne 0$ for all $k$, every $y_k$ is an approximate minimizer (2.1)
of $m_k = m_{x_k,\sigma_k}$, and with $\rho_k = (f(x_k) - f(y_k))/(t_k(x_k) - t_k(y_k))$:
$x_{k+1} = y_k$ and $\sigma_{k+1} = \max\{\gamma_1\sigma_k, \sigma_{\min}\}$ if
$\rho_k \ge \eta_2$; $x_{k+1} = y_k$ and $\sigma_{k+1} = \sigma_k$ if
$\eta_1 \le \rho_k < \eta_2$; $x_{k+1} = x_k$ and $\sigma_{k+1} = \gamma_2\sigma_k$ if
$\rho_k < \eta_1$.

**Reading.** The source changes line 8 of Algorithm 2.1 to
$\sigma_{k+1} = \max\{\gamma_1\sigma_k, \sigma_{\min}\}$ and leaves $\sigma_{\min} \le \sigma_0$
implicit. As for `WelzelLiuHauserCartis.algorithm_2_1_approx`, only (2.1) is required of $y_k$. -/
structure algorithm_3_7 (f : E → ℝ) (p : ℕ) (P : Parameters) (σ₀ σmin : ℝ) (x y : ℕ → E)
    (σ : ℕ → ℝ) : Prop where
  /-- The lower bound is positive: $\sigma_{\min} > 0$. -/
  σmin_pos : 0 < σmin
  /-- The lower bound is at most the initial weight: $\sigma_{\min} \le \sigma_0$. -/
  σmin_le : σmin ≤ σ₀
  /-- The first weight is $\sigma_0$. -/
  sigma_zero : σ 0 = σ₀
  /-- The algorithm never terminates: $\nabla f(x_k) \ne 0$. -/
  fderiv_ne_zero : ∀ k, fderiv ℝ f (x k) ≠ 0
  /-- $y_k$ satisfies (2.1). -/
  isApproximateMinimizer : ∀ k, IsApproximateMinimizer f p P.θ (x k) (σ k) (y k)
  /-- The modified line 9: a very successful iteration with
  $\sigma_{k+1} = \max\{\gamma_1\sigma_k, \sigma_{\min}\}$. -/
  very_successful : ∀ k, P.η₂ ≤ ratio f p (x k) (y k) →
    x (k + 1) = y k ∧ σ (k + 1) = max (P.γ₁ * σ k) σmin
  /-- Line 11: a successful iteration. -/
  successful : ∀ k, P.η₁ ≤ ratio f p (x k) (y k) → ratio f p (x k) (y k) < P.η₂ →
    x (k + 1) = y k ∧ σ (k + 1) = σ k
  /-- Line 13: an unsuccessful iteration. -/
  unsuccessful : ∀ k, ratio f p (x k) (y k) < P.η₁ →
    x (k + 1) = x k ∧ σ (k + 1) = P.γ₂ * σ k

/-- The backbone constants `Optimization.ARParams` of a run of
`WelzelLiuHauserCartis.algorithm_3_7`: the initial weight $(p+1)!\,\sigma_0$, the lower bound
$(p+1)!\,\sigma_{\min}$, the thresholds $\eta_1, \eta_2$, and the factors $\gamma_1, \gamma_2$
and $\gamma_3 = \gamma_2$. -/
def Parameters.toARParamsMin (P : Parameters) (p : ℕ) (σ₀ σmin : ℝ) (h₀ : 0 < σmin)
    (h₁ : σmin ≤ σ₀) : ARParams where
  σ₀ := (p + 1)! * σ₀
  σmin := (p + 1)! * σmin
  η₁ := P.η₁
  η₂ := P.η₂
  γ₁ := P.γ₁
  γ₂ := P.γ₂
  γ₃ := P.γ₂
  σ₀_pos := by have := h₀.trans_le h₁; positivity
  σmin_nonneg := by positivity
  σmin_le_σ₀ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  η₁_pos := P.η₁_pos
  η₁_le_η₂ := P.η₁_le_η₂
  η₂_lt_one := P.η₂_lt_one
  γ₁_pos := P.γ₁_pos
  γ₁_le_one := P.γ₁_le_one
  one_lt_γ₂ := P.one_lt_γ₂
  γ₂_le_γ₃ := le_rfl

variable {σmin : ℝ}

/-- For the constants `WelzelLiuHauserCartis.Parameters.toARParamsMin`, the backbone bound
`Optimization.arSigmaMax` is $(p+1)!\,\sigma_{\max}$. -/
theorem arSigmaMax_toARParamsMin (h₀ : 0 < σmin) (h₁ : σmin ≤ σ₀) :
    arSigmaMax (P.toARParamsMin p σ₀ σmin h₀ h₁) L = (p + 1)! * sigmaMax P p L σ₀ := by
  rw [arSigmaMax_def, sigmaMax, mul_max_of_nonneg _ _ (by positivity)]
  simp only [Parameters.toARParamsMin]
  congr 1
  field_simp

namespace algorithm_3_7

variable (h : algorithm_3_7 f p P σ₀ σmin x y σ)
include h

/-- The initial weight of a run of `WelzelLiuHauserCartis.algorithm_3_7` is positive. -/
theorem σ₀_pos : 0 < σ₀ := h.σmin_pos.trans_le h.σmin_le

/-- The weights of a run of `WelzelLiuHauserCartis.algorithm_3_7` are at least $\sigma_{\min}$. -/
theorem sigmaMin_le (k : ℕ) : σmin ≤ σ k := by
  induction k with
  | zero => rw [h.sigma_zero]; exact h.σmin_le
  | succ k ih =>
    by_cases h2 : P.η₂ ≤ ratio f p (x k) (y k)
    · rw [(h.very_successful k h2).2]; exact le_max_right _ _
    by_cases h1 : P.η₁ ≤ ratio f p (x k) (y k)
    · rw [(h.successful k h1 (not_le.1 h2)).2]; exact ih
    · rw [(h.unsuccessful k (not_le.1 h1)).2]
      nlinarith [P.one_lt_γ₂, h.σmin_pos]

/-- A run of `WelzelLiuHauserCartis.algorithm_3_7` is a first-order ARp run
(`Optimization.IsFirstOrderARpRun`) with the steps $y_k - x_k$, the weights
$(p+1)!\,\sigma_k$ and the constants `WelzelLiuHauserCartis.Parameters.toARParamsMin`, whose
lower bound is $(p+1)!\,\sigma_{\min}$. -/
theorem isFirstOrderARpRun :
    IsFirstOrderARpRun f p P.θ (P.toARParamsMin p σ₀ σmin h.σmin_pos h.σmin_le) x
      (fun k => y k - x k) (fun k => (p + 1)! * σ k) := by
  refine ⟨by simp [h.sigma_zero, Parameters.toARParamsMin],
    fun k _ _ => isApproximateMinimizer_iff.1 (h.isApproximateMinimizer k),
    UntilHit.of_forall fun k => ?_⟩
  rw [arAcceptance_iff, taylorRatio_sub_eq_ratio]
  simp only [Parameters.toARParamsMin]
  have hσ := h.sigmaMin_le k
  have hσ0 : 0 ≤ σ k := h.σmin_pos.le.trans hσ
  have hfac : (0 : ℝ) < (p + 1)! := by positivity
  have hγ := P.γ₁_le_one
  by_cases h2 : P.η₂ ≤ ratio f p (x k) (y k)
  · have h1 := P.η₁_le_η₂.trans h2
    obtain ⟨hx, hs⟩ := h.very_successful k h2
    refine ⟨by simp [h1, hx], fun _ => ⟨?_, ?_⟩,
      fun _ h2' => absurd h2 (not_le.2 h2'), fun h1' => absurd h1 (not_le.2 h1')⟩
    · rw [hs, mul_max_of_nonneg _ _ hfac.le, max_comm]
      exact max_le_max (le_of_eq (by ring)) le_rfl
    · rw [hs]
      exact mul_le_mul_of_nonneg_left (max_le (mul_le_of_le_one_left hσ0 hγ) hσ) hfac.le
  by_cases h1 : P.η₁ ≤ ratio f p (x k) (y k)
  · obtain ⟨hx, hs⟩ := h.successful k h1 (not_le.1 h2)
    refine ⟨by simp [h1, hx], fun h2' => absurd h2' h2,
      fun _ _ => ⟨by rw [hs], ?_⟩, fun h1' => absurd h1 (not_le.2 h1')⟩
    rw [hs]
    exact le_mul_of_one_le_left (by positivity) P.one_lt_γ₂.le
  · obtain ⟨hx, hs⟩ := h.unsuccessful k (not_le.1 h1)
    refine ⟨by simp [h1, hx], fun h2' => absurd (P.η₁_le_η₂.trans h2') h1,
      fun h1' => absurd h1' h1, fun _ => ⟨by rw [hs]; ring_nf; rfl, by rw [hs]; ring_nf; rfl⟩⟩

/-- If `WelzelLiuHauserCartis.definition_2_1 p L f`, the weights of a run of
`WelzelLiuHauserCartis.algorithm_3_7` satisfy $\sigma_k \le \sigma_{\max}$. -/
theorem sigma_le_sigmaMax (hf : definition_2_1 p L f) (k : ℕ) : σ k ≤ sigmaMax P p L σ₀ := by
  have := (h.isFirstOrderARpRun.sigma_le hf.contDiff hf.lipschitz k).2
  rw [arSigmaMax_toARParamsMin] at this
  exact le_of_mul_le_mul_left this (by positivity)

end algorithm_3_7

/-- The threshold $\bar g = R_{\max}^{-\frac{q-1}{p-(q-1)}}(q/\mu)^{-\frac{p}{p-(q-1)}}$ of
Theorem 3.7 of [welzel2025local]. -/
noncomputable def gBar (P : Parameters) (p : ℕ) (L σ₀ q μ : ℝ) : ℝ :=
  rCoeff p L P.θ (sigmaMax P p L σ₀) ^ (-(q - 1) / (p - q + 1)) *
    (q / μ) ^ (-(p : ℝ) / (p - q + 1))

/-- The bound $N = \frac{R_{\max}^{(p+1)/p}}{\eta\sigma_{\min}}\Delta_0(\bar g/2)^{-(p+1)/p}$ of
Theorem 3.7 of [welzel2025local] on the number of successful iterations before
$\|\nabla f(x_k)\| \le \bar g/2$, where $\Delta_0 = f(x_0) - f(x_*)$. -/
noncomputable def successCountN (P : Parameters) (p : ℕ) (L σ₀ σmin q μ Δ₀ : ℝ) : ℝ :=
  rCoeff p L P.θ (sigmaMax P p L σ₀) ^ (((p : ℝ) + 1) / p) / (P.η₁ * σmin) * Δ₀ *
    (gBar P p L σ₀ q μ / 2) ^ (-(((p : ℝ) + 1) / p))

/-- The bound $M(\varepsilon) = \log\bigl(\frac{\log(\bar g/\varepsilon)}{\log 2}\bigr) /
\log\frac{p}{q-1}$ of Theorem 3.7 of [welzel2025local] on the number of further successful
iterations. -/
noncomputable def successCountM (P : Parameters) (p : ℕ) (L σ₀ q μ ε : ℝ) : ℝ :=
  Real.log (Real.log (gBar P p L σ₀ q μ / ε) / Real.log 2) / Real.log (p / (q - 1))

/-- **Theorem 3.7** of [welzel2025local]. Let $E$ be finite-dimensional, let
`WelzelLiuHauserCartis.definition_2_1 p L f`, let $f$ be locally uniformly convex of order $q$
around $x_*$ with the parameters $\mu_q$ and $r_q$, and let $q - 1 < p$. Let
$(x_k, y_k, \sigma_k)$ be a run of the modified Algorithm 2.1 with the lower bound
$\sigma_{\min}$ (`WelzelLiuHauserCartis.algorithm_3_7`) whose iterates all lie in
$B(x_*, r_q)$, and let $\gamma_1 = \gamma_2^{-\alpha}$. Then for every
$\varepsilon \in (0, \bar g/2]$ there is $k$ with $\|\nabla f(x_k)\| \le \varepsilon$ and
$$k \le \frac{\log(\sigma_{\max}/\sigma_0)}{\log\gamma_2} +
  (\alpha + 1)\bigl(\lceil N\rceil + \lceil M(\varepsilon)\rceil\bigr),$$
where $\bar g = R_{\max}^{-\frac{q-1}{p-(q-1)}}(q/\mu_q)^{-\frac{p}{p-(q-1)}}$,
$N = \frac{R_{\max}^{(p+1)/p}}{\eta_1\sigma_{\min}}(f(x_0) - f(x_*))(\bar g/2)^{-\frac{p+1}{p}}$
and $M(\varepsilon) = \log\bigl(\frac{\log(\bar g/\varepsilon)}{\log 2}\bigr) /
\log\frac{p}{q-1}$.

**Correction.** The source prints the bound with $N + M(\varepsilon)$. Its proof bounds integer
numbers of successful iterations by $N$ and by $M(\varepsilon)$, which gives $\lceil N\rceil$ and
$\lceil M(\varepsilon)\rceil$; whether the bound without rounding holds is open.

The rounding up is `Nat.ceil`. The constants are `WelzelLiuHauserCartis.gBar`,
`WelzelLiuHauserCartis.successCountN` and `WelzelLiuHauserCartis.successCountM`. The proof
specializes `Optimization.IsFirstOrderARpRun.exists_norm_fderiv_le`, which combines the global
complexity bound of Theorem 2.5 of [birgin2017worst], the contraction (3.15) and (3.14). -/
theorem theorem_3_7 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) (h : algorithm_3_7 f p P σ₀ σmin x y σ)
    (hx : ∀ k, x k ∈ closedBall xs r) {α : ℝ} (hα : P.γ₁ = P.γ₂ ^ (-α)) {ε : ℝ} (hε : 0 < ε)
    (hεg : ε ≤ gBar P p L σ₀ q μ / 2) :
    ∃ k, ‖fderiv ℝ f (x k)‖ ≤ ε ∧
      (k : ℝ) ≤ Real.log (sigmaMax P p L σ₀ / σ₀) / Real.log P.γ₂ +
        (α + 1) * (⌈successCountN P p L σ₀ σmin q μ (f (x 0) - f xs)⌉₊ +
          ⌈successCountM P p L σ₀ q μ ε⌉₊) := by
  have hR := h.isFirstOrderARpRun
  have hc : arRMax (P.toARParamsMin p σ₀ σmin h.σmin_pos h.σmin_le) p L P.θ =
      rCoeff p L P.θ (sigmaMax P p L σ₀) := by
    rw [arRMax_def, arSigmaMax_toARParamsMin, add_factorial_mul_div]
  obtain ⟨k, hk, hkle⟩ := hR.exists_norm_fderiv_le hf.contDiff hf.one_le hf.lipschitz
    hq.isUniformConvexMinOn hqp (mul_pos (by positivity) h.σmin_pos) hx hα hε
    (by rw [hc]; exact hεg)
  refine ⟨k, hk, ?_⟩
  rw [hc] at hkle
  have hlog : arSigmaMax (P.toARParamsMin p σ₀ σmin h.σmin_pos h.σmin_le) L /
      (P.toARParamsMin p σ₀ σmin h.σmin_pos h.σmin_le).σ₀ = sigmaMax P p L σ₀ / σ₀ := by
    rw [arSigmaMax_toARParamsMin]
    exact mul_div_mul_left _ _ (by positivity)
  have hN : ((p + 1)! : ℝ) * rCoeff p L P.θ (sigmaMax P p L σ₀) ^ (((p : ℝ) + 1) / p) /
      ((P.toARParamsMin p σ₀ σmin h.σmin_pos h.σmin_le).η₁ *
        (P.toARParamsMin p σ₀ σmin h.σmin_pos h.σmin_le).σmin) =
      rCoeff p L P.θ (sigmaMax P p L σ₀) ^ (((p : ℝ) + 1) / p) / (P.η₁ * σmin) := by
    simp only [Parameters.toARParamsMin]
    have : ((p + 1)! : ℝ) ≠ 0 := by positivity
    field_simp
  rw [arFirstPhaseCount_def, hN] at hkle
  rw [hlog] at hkle
  exact hkle

/-- **Theorem 3.7** of [welzel2025local], function values. Under the hypotheses of
`WelzelLiuHauserCartis.theorem_3_7`, let $\varepsilon_f > 0$ and
$\varepsilon = \mu_q^{1/q}(\frac{q}{q-1}\varepsilon_f)^{\frac{q-1}{q}} \le \bar g/2$. Then
there is $k$ with $f(x_k) - f(x_*) \le \varepsilon_f$ and
$k \le \frac{\log(\sigma_{\max}/\sigma_0)}{\log\gamma_2} +
(\alpha + 1)(\lceil N\rceil + \lceil M(\varepsilon)\rceil)$.

**Correction.** The source claims $f(x_k) - f(x_*) < \varepsilon_f$. The gradient domination
(3.5) at $\|\nabla f(x_k)\| \le \varepsilon$ gives only $\le \varepsilon_f$. The counts are
rounded up as in `WelzelLiuHauserCartis.theorem_3_7`. -/
theorem theorem_3_7_sub [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) (h : algorithm_3_7 f p P σ₀ σmin x y σ)
    (hx : ∀ k, x k ∈ closedBall xs r) {α : ℝ} (hα : P.γ₁ = P.γ₂ ^ (-α)) {εf : ℝ}
    (hεf : 0 < εf)
    (hεg : μ ^ (1 / q) * (q / (q - 1) * εf) ^ ((q - 1) / q) ≤ gBar P p L σ₀ q μ / 2) :
    ∃ k, f (x k) - f xs ≤ εf ∧
      (k : ℝ) ≤ Real.log (sigmaMax P p L σ₀ / σ₀) / Real.log P.γ₂ +
        (α + 1) * (⌈successCountN P p L σ₀ σmin q μ (f (x 0) - f xs)⌉₊ +
          ⌈successCountM P p L σ₀ q μ (μ ^ (1 / q) * (q / (q - 1) * εf) ^ ((q - 1) / q))⌉₊) := by
  have hμ := hq.pos
  have hq1 := hq.one_lt
  have hq0 : 0 < q := by linarith
  obtain ⟨k, hk, hkle⟩ := theorem_3_7 hf hq hqp h hx hα (by positivity) hεg
  refine ⟨k, ?_, hkle⟩
  refine ((lemma_3_2 hq (hx k)).2.2).trans ?_
  have he : 0 ≤ q / (q - 1) := div_nonneg hq0.le (by linarith)
  calc (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * ‖fderiv ℝ f (x k)‖ ^ (q / (q - 1))
      ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) *
          (μ ^ (1 / q) * (q / (q - 1) * εf) ^ ((q - 1) / q)) ^ (q / (q - 1)) := by
        gcongr
    _ = εf := by
        have hq1' : q - 1 ≠ 0 := by linarith
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hμ.le,
          ← Real.rpow_mul (by positivity), Real.div_rpow zero_le_one hμ.le, Real.one_rpow]
        rw [show 1 / q * (q / (q - 1)) = 1 / (q - 1) by field_simp,
          show (q - 1) / q * (q / (q - 1)) = 1 by field_simp, Real.rpow_one]
        have : 0 < μ ^ (1 / (q - 1)) := by positivity
        field_simp

/-- **Theorem 3.7** of [welzel2025local], iterates. Under the hypotheses of
`WelzelLiuHauserCartis.theorem_3_7`, let $\varepsilon_x > 0$ and
$\varepsilon = \mu_q\varepsilon_x^{q-1} \le \bar g/2$. Then there is $k$ with
$\|x_k - x_*\| \le \varepsilon_x$ and
$k \le \frac{\log(\sigma_{\max}/\sigma_0)}{\log\gamma_2} +
(\alpha + 1)(\lceil N\rceil + \lceil M(\varepsilon)\rceil)$.

The counts are rounded up as in `WelzelLiuHauserCartis.theorem_3_7`; the proof uses (3.4). -/
theorem theorem_3_7_norm_sub [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) (h : algorithm_3_7 f p P σ₀ σmin x y σ)
    (hx : ∀ k, x k ∈ closedBall xs r) {α : ℝ} (hα : P.γ₁ = P.γ₂ ^ (-α)) {εx : ℝ}
    (hεx : 0 < εx) (hεg : μ * εx ^ (q - 1) ≤ gBar P p L σ₀ q μ / 2) :
    ∃ k, ‖x k - xs‖ ≤ εx ∧
      (k : ℝ) ≤ Real.log (sigmaMax P p L σ₀ / σ₀) / Real.log P.γ₂ +
        (α + 1) * (⌈successCountN P p L σ₀ σmin q μ (f (x 0) - f xs)⌉₊ +
          ⌈successCountM P p L σ₀ q μ (μ * εx ^ (q - 1))⌉₊) := by
  have hμ := hq.pos
  have hq1 := hq.one_lt
  obtain ⟨k, hk, hkle⟩ := theorem_3_7 hf hq hqp h hx hα (by positivity) hεg
  refine ⟨k, ?_, hkle⟩
  have h1 := ((lemma_3_2 hq (hx k)).2.1).trans hk
  have h2 : ‖x k - xs‖ ^ (q - 1) ≤ εx ^ (q - 1) := le_of_mul_le_mul_left h1 hμ
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) hεx.le (by linarith)).1 h2

/-! ### Theorem 3.8 -/

/-- **Theorem 3.8** of [welzel2025local]. Let $E$ be finite-dimensional, let
`WelzelLiuHauserCartis.definition_2_1 p L f`, let $f$ be locally uniformly convex of order $q$
around $x_*$ with the parameters $\mu_q$ and $r_q$, let $q - 1 < p$, let $P$ be parameters of
Algorithm 2.1 and $\sigma_0 > 0$. There is $\delta > 0$ such that every run of Algorithm 2.1 with
initial weight $\sigma_0$ and $\|x_0 - x_*\| \le \delta$ either has all iterates in
$B(x_*, r_q)$, or has an iterate $x_k \notin B(x_*, r_q)$ with $f(x_k) < f(x_*)$ and
$x_j \in B(x_*, r_q)$ for all $j < k$.

**Reading.** "$x_0$ close enough to $x_*$ (depending on $\sigma_0$)" is
$\|x_0 - x_*\| \le \delta$.

The proof specializes `Optimization.IsFirstOrderARpRun.mem_closedBall_or_lt`. -/
theorem theorem_3_8 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) (P : Parameters) (hσ₀ : 0 < σ₀) :
    ∃ δ > 0, ∀ (x y : ℕ → E) (σ : ℕ → ℝ), algorithm_2_1_approx f p P σ₀ x y σ →
      ‖x 0 - xs‖ ≤ δ →
      (∀ k, x k ∈ closedBall xs r) ∨
        ∃ k, x k ∉ closedBall xs r ∧ f (x k) < f xs ∧ ∀ j < k, x j ∈ closedBall xs r := by
  obtain ⟨δ, hδ, H⟩ := IsFirstOrderARpRun.mem_closedBall_or_lt hf.contDiff hf.one_le
    hf.lipschitz hq.isUniformConvexMinOn hq.radius_pos hqp (P.toARParams p σ₀ hσ₀) P.θ
  exact ⟨δ, hδ, fun x y σ h h0 => H x _ _ h.isFirstOrderARpRun h0⟩

end WelzelLiuHauserCartis
