/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section03.ArbitraryMinimizer

/-!
# Welzel, Liu, Hauser and Cartis, Section 6: Discussion and conclusion

This module formalizes the two mathematical claims of the comparison in §6 of [welzel2025local]
with §5.3 of [cartis2022evaluation]. With the lower bound $\sigma_{\min}$ of Theorem 3.7, the
decrease at a successful iteration is bounded below by a power of the next gradient norm,
$$f(x_k) - f(x_{k+1}) \ge \eta\sigma_{\min}R_{\max}^{-\frac{p+1}{p}}
  \|\nabla f(x_{k+1})\|^{\frac{p+1}{p}},$$
with the exponent $\nu = \frac{p+1}{p}$; uniformly convex functions of order $q$ are gradient
dominated of level $\mu = \frac{q}{q-1}$ by (3.5). The order $\frac{\mu}{\nu} =
\frac{pq}{(p+1)(q-1)}$ that these two exponents give is smaller than the order $\frac{p}{q-1}$ of
Theorem 3.5.

The decrease bound specializes `Optimization.IsFirstOrderARpRun.sub_ge_rpow_norm_fderiv_of_success`
through `WelzelLiuHauserCartis.algorithm_3_7.isFirstOrderARpRun`.

## Main results

* §6, `WelzelLiuHauserCartis.decrease_6`: the decrease bound at the successful iterations of a run
  of `WelzelLiuHauserCartis.algorithm_3_7`.
* §6, `WelzelLiuHauserCartis.order_comparison_6`: $\frac{\mu}{\nu} = \frac{pq}{(p+1)(q-1)}$,
  $\nu < \mu$ if and only if $p > q - 1$, and then $\frac{\mu}{\nu} < \frac{p}{q-1}$.

## Deviations from the source

* **The decrease bound** (reading). It is stated for the variant with $\sigma_{\min}$ of
  Theorem 3.7, `WelzelLiuHauserCartis.algorithm_3_7`, with $\eta = \eta_1$.

## Not formalized

* **The specialization to the setting of [doikov2022local]** ($\sigma_0 \ge pL_p/(p+1)!$,
  $\gamma_1 = 1$, $\theta = 0$, $\eta = \frac12$): it needs the convexity of the model for large
  $\sigma$ under global convexity of $f$, a cited result that the paper does not prove.
* **The orders read off the proof of Theorem 5.3.3 of [cartis2022evaluation]** and the
  R-order $\sqrt[1+\alpha]{pq/((p+1)(q-1))}$: informal comparisons.
* **The relation between persistent model minimizers and the right minimizers of §3.2**: stated
  as a conjecture.
* **The remark that adding $\sigma_{\min}$ to Algorithm 2.1 leaves §3 unchanged** and needs only
  $\sigma_{\min} < \gamma_1\sigma_*$ in Theorem 4.4: stated without proof.
-/

open Set Metric Filter Optimization
open scoped Nat

namespace WelzelLiuHauserCartis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {p : ℕ} {L : ℝ} {P : Parameters} {σ₀ σmin : ℝ} {x y : ℕ → E} {σ : ℕ → ℝ}

/-- **Section 6** of [welzel2025local], the decrease bound. Let
`WelzelLiuHauserCartis.definition_2_1 p L f` and let $(x_k, y_k, \sigma_k)$ be a run of the
modified Algorithm 2.1 with the lower bound $\sigma_{\min}$
(`WelzelLiuHauserCartis.algorithm_3_7`). At every successful iteration $k$
($\rho_k \ge \eta_1$),
$$f(x_k) - f(x_{k+1}) \ge \eta_1\sigma_{\min}R_{\max}^{-\frac{p+1}{p}}
  \|\nabla f(x_{k+1})\|^{\frac{p+1}{p}},$$
where $R_{\max} = L_p/p! + \theta + (p+1)\sigma_{\max}$.

**Reading.** The source states the bound for Algorithm 4.1.1 of [cartis2022evaluation]; it is
stated here for the variant of Theorem 3.7, with $\eta = \eta_1$.

The proof specializes `Optimization.IsFirstOrderARpRun.sub_ge_rpow_norm_fderiv_of_success`. -/
theorem decrease_6 (hf : definition_2_1 p L f) (h : algorithm_3_7 f p P σ₀ σmin x y σ) {k : ℕ}
    (hk : P.η₁ ≤ ratio f p (x k) (y k)) :
    P.η₁ * σmin * rCoeff p L P.θ (sigmaMax P p L σ₀) ^ (-(((p : ℝ) + 1) / p)) *
        ‖fderiv ℝ f (x (k + 1))‖ ^ (((p : ℝ) + 1) / p) ≤
      f (x k) - f (x (k + 1)) := by
  have := h.isFirstOrderARpRun.sub_ge_rpow_norm_fderiv_of_success hf.contDiff hf.one_le
    hf.lipschitz (by rw [taylorRatio_sub_eq_ratio]; exact hk)
  rw [arSigmaMax_toARParamsMin, add_factorial_mul_div] at this
  have hσ : (P.toARParamsMin p σ₀ σmin h.σmin_pos h.σmin_le).σmin / ((p + 1)! : ℝ) = σmin := by
    simp only [Parameters.toARParamsMin]
    field_simp
  rwa [hσ] at this

/-- **Section 6** of [welzel2025local], the comparison of orders. Let $p \ge 1$ be an integer,
$q > 1$, $\mu = \frac{q}{q-1}$ and $\nu = \frac{p+1}{p}$. Then
$\frac{\mu}{\nu} = \frac{pq}{(p+1)(q-1)}$, $\nu < \mu$ if and only if $q - 1 < p$, and if
$q - 1 < p$ then $\frac{\mu}{\nu} < \frac{p}{q-1}$.

The last inequality is equivalent to $q < p + 1$. -/
theorem order_comparison_6 {q : ℝ} (hp : 1 ≤ p) (hq : 1 < q) :
    q / (q - 1) / (((p : ℝ) + 1) / p) = p * q / ((p + 1) * (q - 1)) ∧
      (((p : ℝ) + 1) / p < q / (q - 1) ↔ q - 1 < p) ∧
      (q - 1 < p → q / (q - 1) / (((p : ℝ) + 1) / p) < p / (q - 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq1 : 0 < q - 1 := by linarith
  refine ⟨by field_simp, ?_, fun hqp => ?_⟩
  · rw [div_lt_div_iff₀ hp0 hq1]
    constructor <;> intro h <;> nlinarith
  · rw [div_div, div_lt_div_iff₀ (by positivity) hq1]
    field_simp
    nlinarith

end WelzelLiuHauserCartis
