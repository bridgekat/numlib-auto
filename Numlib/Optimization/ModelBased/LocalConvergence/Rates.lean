/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Nth
import Numlib.Nonlinear.Order.RConvergence
import Numlib.Optimization.ModelBased.LocalConvergence.Run

/-!
# Local rates of ARp runs along the successful iterations and along all iterations

Let $E$ be a finite-dimensional real inner product space, $p \ge 1$, and $f \colon E \to \mathbb{R}$
a $C^p$ function whose $p$-th derivative is $L$-Lipschitz. Let $x_*$ be a critical point at which
$f$ is uniformly convex of degree $q > 1$ with constant $\mu > 0$ on the closed ball
$\bar B(x_*, r_q)$ (`IsUniformConvexMinOn`), and let $q - 1 < p$, so that
$\rho = p/(q-1) > 1$. This module proves the local rates of Theorems 3.5–3.7 of [welzel2025local]
for a first-order ARp run $(x_k, s_k, \sigma_k)$ (`Optimization.IsFirstOrderARpRun`) whose
iterates stay in $\bar B(x_*, r_q)$.

Let $k_0 < k_1 < \cdots$ be the successful iterations, those with $\rho_k \ge \eta_1$, and let
$s_k$ be the number of successful iterations before $k$. With
$R_{\max} = L/p! + \theta + \sigma_{\max}/p!$, the per-success estimate (3.9) of
[welzel2025local] reads $\|\nabla f(x_{k_{i+1}})\| \le C \|\nabla f(x_{k_i})\|^\rho$ with
$C = R_{\max}(q/\mu)^\rho$. If $x_0$ is close enough to $x_*$, this recurrence contracts, and the
gradient norms and the function values along the successful iterations converge with Q-order
$\rho$, and the iterates with R-order $\rho$ (Theorem 3.5). Since $x_k = x_{k_{s_k}}$ and
$s_k \ge k/(\alpha + 1) - c$ when $\gamma_1 = \gamma_2^{-\alpha}$, all three sequences converge
along all iterations with R-order $\rho^{1/(\alpha+1)}$ (Theorem 3.6). If $\sigma_{\min} > 0$,
the gradient norm falls below $\bar g/2$ with $\bar g = C^{-1/(\rho-1)}$ after a bounded number of
successful iterations, and then below $\varepsilon$ after $O(\log\log(1/\varepsilon))$ more
(Theorem 3.7).

## Main definitions

* `Optimization.arRMax`: the constant $R_{\max} = L/p! + \theta + \sigma_{\max}/p!$.
* `Optimization.arGradThreshold`: the threshold $\bar g$ of fast local convergence.
* `Optimization.arFirstPhaseCount`: the bound $N$ on the number of successful iterations before
  $\|\nabla f\| \le \bar g/2$.
* `Optimization.arSecondPhaseCount`: the bound $M(\varepsilon)$ on the number of further
  successful iterations before $\|\nabla f\| \le \varepsilon$.

## Main results

* `Optimization.IsFirstOrderARpRun.success_rates`: Theorem 3.5, the rates along the successful
  iterations.
* `Optimization.IsFirstOrderARpRun.rOrder_rates`: Theorem 3.6, R-order $\rho^{1/(\alpha+1)}$ along
  all iterations.
* `Optimization.IsFirstOrderARpRun.exists_norm_fderiv_le`: Theorem 3.7, the local iteration count.
* `Optimization.IsFirstOrderARpRun.le_mul_count_add`: the counting bound (3.14),
  $k \le (\alpha + 1)s_k + \log(\sigma_{\max}/\sigma_0)/\log\gamma_2$.

## Implementation notes

* The successful iterations are enumerated by `Nat.nth` of the predicate
  $\eta_1 \le \rho_k$, indexed from $0$, and $s_k$ is `Nat.count` of the same predicate. A
  first-order run has infinitely many successful iterations
  (`Optimization.IsFirstOrderARpRun.infinite_success`), so `Nat.nth` is strictly increasing.
* "$x_0$ close enough to $x_*$" is an existential $\delta > 0$ that depends on the data $f$, $p$,
  $L$, $x_*$, $r_q$, $q$, $\mu$, the constants `Optimization.ARParams` and $\theta$, but not on
  the run.
* The constants of Theorem 3.7 are written in the backbone scaling of the regularization weight:
  the paper's $\sigma$ is the backbone weight divided by $(p+1)!$, which explains the factor
  $(p+1)!$ in `Optimization.arFirstPhaseCount`. The ceilings of $N$ and $M(\varepsilon)$, which
  the source leaves implicit, appear in the statement.
-/

open Set Metric Filter Topology
open scoped Nat

/-! ### Auxiliary facts on real sequences -/

/-- Let $(e_i)$ be a nonnegative real sequence that converges to $0$ with Q-order $r$, and let
$c, \gamma > 0$. Then $(c\, e_i^\gamma)$ converges to $0$ with Q-order $r$. -/
theorem ConvergesWithOrder.const_mul_rpow {e : ℕ → ℝ} {r : ℝ} (h : ConvergesWithOrder e 0 r)
    (he : ∀ i, 0 ≤ e i) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ConvergesWithOrder (fun i => c * e i ^ γ) 0 r := by
  obtain ⟨hlim, C, hC, hev⟩ := h
  refine ⟨?_, c * C ^ γ / c ^ r, by positivity, hev.mono fun i hi => ?_⟩
  · simpa [Real.zero_rpow hγ.ne'] using (hlim.rpow_const (Or.inr hγ.le)).const_mul c
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (he _)] at hi
  have h1 : 0 ≤ c * e (i + 1) ^ γ := by have := he (i + 1); positivity
  have h2 : 0 ≤ c * e i ^ γ := by have := he i; positivity
  rw [sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2,
    Real.mul_rpow hc.le (Real.rpow_nonneg (he i) _), ← Real.rpow_mul (he i)]
  calc c * e (i + 1) ^ γ ≤ c * (C * e i ^ r) ^ γ := by
        gcongr
        exact he _
    _ = c * C ^ γ / c ^ r * (c ^ r * e i ^ (γ * r)) := by
        rw [Real.mul_rpow hC.le (Real.rpow_nonneg (he i) _), ← Real.rpow_mul (he i), mul_comm r γ]
        field_simp

/-- Counting the first phase of Theorem 3.7 of [welzel2025local]. Let $c, t, a > 0$, $m \in
\mathbb{R}$, and let $(u_i)$, $(e_i)$ be real sequences with $c\, e_{i+1}^a \le u_i - u_{i+1}$
and $m \le u_i$ for all $i$, and such that $e_0 > t$ implies $u_0 > m$. Then $e_I \le t$ for some
$I \le \lceil (u_0 - m)/(c\, t^a) \rceil$. -/
private theorem exists_le_ceil_of_sub_ge {u e : ℕ → ℝ} {c t a m : ℝ} (hc : 0 < c) (ht : 0 < t)
    (ha : 0 < a) (hdec : ∀ i, c * e (i + 1) ^ a ≤ u i - u (i + 1)) (hlow : ∀ i, m ≤ u i)
    (h0 : t < e 0 → m < u 0) :
    ∃ I ≤ ⌈(u 0 - m) / (c * t ^ a)⌉₊, e I ≤ t := by
  by_contra H
  push Not at H
  have hb : 0 < c * t ^ a := by positivity
  have hu0 : m < u 0 := h0 (H 0 (Nat.zero_le _))
  have hn : ⌈(u 0 - m) / (c * t ^ a)⌉₊ ≠ 0 :=
    (Nat.ceil_pos.2 (div_pos (sub_pos.2 hu0) hb)).ne'
  have hstep : ∀ j, j + 1 ≤ ⌈(u 0 - m) / (c * t ^ a)⌉₊ → c * t ^ a < u j - u (j + 1) :=
    fun j hj => (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.le (H _ hj) ha) hc).trans_le
      (hdec j)
  have tele : ∀ j, j + 1 ≤ ⌈(u 0 - m) / (c * t ^ a)⌉₊ →
      ((j + 1 : ℕ) : ℝ) * (c * t ^ a) < u 0 - u (j + 1) := by
    intro j
    induction j with
    | zero => intro hj; simpa using hstep 0 hj
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep (j + 1) hj
      push_cast at h1 ⊢
      linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have h1 := tele j hj.ge
  have h2 := (div_le_iff₀ hb).1 (Nat.le_ceil ((u 0 - m) / (c * t ^ a)))
  rw [hj] at h2
  have h3 := hlow (j + 1)
  linarith

/-- Counting the second phase of Theorem 3.7 of [welzel2025local]. Let $\varepsilon > 0$ with
$\varepsilon \le g/2$, let $r > 1$, and let $n \in \mathbb{N}$ with
$n \ge \log(\log(g/\varepsilon)/\log 2)/\log r$. Then $g\,(1/2)^{r^n} \le \varepsilon$. -/
private theorem mul_half_rpow_pow_le {g ε r : ℝ} (hε : 0 < ε) (hεg : ε ≤ g / 2) (hr : 1 < r)
    {n : ℕ} (hn : Real.log (Real.log (g / ε) / Real.log 2) / Real.log r ≤ n) :
    g * (1 / 2) ^ (r ^ n) ≤ ε := by
  have hg : 0 < g := by linarith
  have h2 : 2 ≤ g / ε := by rw [le_div_iff₀ hε]; linarith
  have hlog2 := Real.log_pos one_lt_two
  have hT : 1 ≤ Real.log (g / ε) / Real.log 2 := by
    rw [le_div_iff₀ hlog2, one_mul]; exact Real.log_le_log two_pos h2
  have hTr : Real.log (g / ε) / Real.log 2 ≤ r ^ n := by
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow]
    rwa [div_le_iff₀ (Real.log_pos hr)] at hn
  calc g * (1 / 2) ^ (r ^ n) ≤ g * (1 / 2) ^ (Real.log (g / ε) / Real.log 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hTr) hg.le
    _ = ε := by
        rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv,
          show -Real.log 2 * (Real.log (g / ε) / Real.log 2) = -Real.log (g / ε) by
            field_simp, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

namespace Optimization

/-- If the AR constants satisfy $\gamma_1 = \gamma_2^{-\alpha}$, then $\alpha \ge 0$, because
$\gamma_1 \le 1 < \gamma_2$. -/
theorem ARParams.nonneg_of_γ₁_eq_rpow (P : ARParams) {α : ℝ} (hα : P.γ₁ = P.γ₂ ^ (-α)) :
    0 ≤ α := by
  by_contra hneg
  have := Real.one_lt_rpow P.one_lt_γ₂ (neg_pos.2 (not_le.1 hneg))
  linarith [P.γ₁_le_one]

/-! ### The constants of Theorem 3.7 -/

/-- The constant $R_{\max} = L/p! + \theta + \sigma_{\max}/p!$ of [welzel2025local] in the backbone
scaling, where $\sigma_{\max}$ is `Optimization.arSigmaMax P L`. It bounds the factor
$L/p! + \theta + \sigma_k/p!$ of the gradient estimate at the trial point. -/
noncomputable def arRMax (P : ARParams) (p : ℕ) (L θ : ℝ) : ℝ :=
  L / p ! + θ + arSigmaMax P L / p !

/-- $R_{\max} = L/p! + \theta + \sigma_{\max}/p!$. -/
theorem arRMax_def (P : ARParams) (p : ℕ) (L θ : ℝ) :
    arRMax P p L θ = L / p ! + θ + arSigmaMax P L / p ! :=
  rfl

/-- The threshold $\bar g = R^{-(q-1)/(p-q+1)}(q/\mu)^{-p/(p-q+1)}$ of Theorem 3.7 of
[welzel2025local], for a constant $R$ (in the theorem, $R = R_{\max}$). Below $\bar g$ the
recurrence (3.9) contracts superlinearly. -/
noncomputable def arGradThreshold (R : ℝ) (p : ℕ) (q μ : ℝ) : ℝ :=
  R ^ (-(q - 1) / (p - q + 1)) * (q / μ) ^ (-(p : ℝ) / (p - q + 1))

/-- $\bar g = R^{-(q-1)/(p-q+1)}(q/\mu)^{-p/(p-q+1)}$. -/
theorem arGradThreshold_def (R : ℝ) (p : ℕ) (q μ : ℝ) :
    arGradThreshold R p q μ = R ^ (-(q - 1) / (p - q + 1)) * (q / μ) ^ (-(p : ℝ) / (p - q + 1)) :=
  rfl

/-- For $R \ge 0$, $\mu > 0$ and $1 < q < p + 1$, the threshold is $\bar g = C^{-1/(\rho-1)}$ with
$\rho = p/(q-1)$ and $C = R(q/\mu)^\rho$ the constant of (3.9) of [welzel2025local]. -/
theorem arGradThreshold_eq {R q μ : ℝ} {p : ℕ} (hR : 0 ≤ R) (hμ : 0 < μ) (hq : 1 < q)
    (hqp : q - 1 < p) :
    arGradThreshold R p q μ =
      (R * (q / μ) ^ ((p : ℝ) / (q - 1))) ^ (-1 / ((p : ℝ) / (q - 1) - 1)) := by
  have h1 : q - 1 ≠ 0 := (sub_pos.2 hq).ne'
  have h2 : (p : ℝ) - (q - 1) ≠ 0 := (sub_pos.2 hqp).ne'
  have h3 : (p : ℝ) - q + 1 ≠ 0 := fun h => h2 (by linarith)
  rw [arGradThreshold, Real.mul_rpow hR (Real.rpow_nonneg (div_pos (by linarith) hμ).le _),
    ← Real.rpow_mul (div_pos (by linarith) hμ).le]
  congr 2
  · field_simp
    ring
  · field_simp
    ring

/-- The bound
$$N = \frac{(p+1)!\, R^{(p+1)/p}}{\eta_1 \sigma_{\min}}\, \Delta\, (g/2)^{-(p+1)/p}$$
of Theorem 3.7 of [welzel2025local] on the number of successful iterations of the first phase,
for constants $R$ ($= R_{\max}$), $g$ ($= \bar g$) and the initial gap $\Delta = f(x_0) - f(x_*)$;
$\eta_1$ and $\sigma_{\min}$ are those of `P`. -/
noncomputable def arFirstPhaseCount (P : ARParams) (p : ℕ) (R g Δ : ℝ) : ℝ :=
  ((p + 1)! : ℝ) * R ^ (((p : ℝ) + 1) / p) / (P.η₁ * P.σmin) * Δ *
    (g / 2) ^ (-(((p : ℝ) + 1) / p))

/-- $N = (p+1)!\, R^{(p+1)/p}\, \Delta\, (g/2)^{-(p+1)/p} / (\eta_1 \sigma_{\min})$. -/
theorem arFirstPhaseCount_def (P : ARParams) (p : ℕ) (R g Δ : ℝ) :
    arFirstPhaseCount P p R g Δ = ((p + 1)! : ℝ) * R ^ (((p : ℝ) + 1) / p) / (P.η₁ * P.σmin) *
      Δ * (g / 2) ^ (-(((p : ℝ) + 1) / p)) :=
  rfl

/-- The bound
$$M(\varepsilon) = \frac{\log\bigl(\log(g/\varepsilon)/\log 2\bigr)}{\log(p/(q-1))}$$
of Theorem 3.7 of [welzel2025local] on the number of successful iterations of the second phase,
for a constant $g$ ($= \bar g$) and a tolerance $\varepsilon$. -/
noncomputable def arSecondPhaseCount (p : ℕ) (q g ε : ℝ) : ℝ :=
  Real.log (Real.log (g / ε) / Real.log 2) / Real.log (p / (q - 1))

/-- $M(\varepsilon) = \log(\log(g/\varepsilon)/\log 2)/\log(p/(q-1))$. -/
theorem arSecondPhaseCount_def (p : ℕ) (q g ε : ℝ) :
    arSecondPhaseCount p q g ε =
      Real.log (Real.log (g / ε) / Real.log 2) / Real.log (p / (q - 1)) :=
  rfl

namespace IsFirstOrderARpRun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {p : ℕ} {θ L : ℝ} {P : ARParams} {x s : ℕ → E} {σ : ℕ → ℝ}

/-! ### Successful iterations of a run -/

section Run

variable (h : IsFirstOrderARpRun f p θ P x s σ)
include h

/-- If $f$ is $C^p$ with $L$-Lipschitz $p$-th derivative, then a first-order run has infinitely
many successful iterations. -/
theorem infinite_success (hf : ContDiff ℝ p f) (hL : IteratedFDerivLipschitzOn f p L univ) :
    {k | P.η₁ ≤ taylorRatio f p x s k}.Infinite :=
  Nat.frequently_atTop_iff_infinite.1 (h.frequently_success hf hL)

/-- The counting bound (3.14) of [welzel2025local]. If $f$ is $C^p$ with $L$-Lipschitz $p$-th
derivative and $\gamma_1 = \gamma_2^{-\alpha}$, then for every $k$
$$k \le (\alpha + 1)\, s_k + \frac{\log(\sigma_{\max}/\sigma_0)}{\log\gamma_2},$$
where $s_k$ is the number of successful iterations before $k$ and $\sigma_{\max}$ is
`Optimization.arSigmaMax P L`. -/
theorem le_mul_count_add (hf : ContDiff ℝ p f) (hL : IteratedFDerivLipschitzOn f p L univ)
    {α : ℝ} (hα : P.γ₁ = P.γ₂ ^ (-α)) (k : ℕ) :
    (k : ℝ) ≤ (α + 1) * Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k +
      Real.log (arSigmaMax P L / P.σ₀) / Real.log P.γ₂ := by
  have hγ₂ := Real.log_pos P.one_lt_γ₂
  have hlog : |Real.log P.γ₁| / Real.log P.γ₂ = α := by
    rw [hα, Real.log_rpow P.γ₂_pos, abs_mul, abs_neg, abs_of_nonneg (P.nonneg_of_γ₁_eq_rpow hα),
      abs_of_pos hγ₂, mul_div_cancel_right₀ _ hγ₂.ne']
  have := h.le_card_success (h.sigma_le hf hL k).2
  rwa [hlog, add_comm 1 α] at this

/-- If $f$ is $C^p$ with $p \ge 1$ and $L$-Lipschitz $p$-th derivative, then
$R_{\max} = L/p! + \theta + \sigma_{\max}/p! \ge 0$ for every first-order run: the gradient
estimate at the first trial point, $\|\nabla f(x_0 + s_0)\| \le (L/p! + \theta + \sigma_0/p!)
\|s_0\|^p$ with $s_0 \ne 0$, forces $L/p! + \theta + \sigma_0/p! \ge 0$. -/
theorem arRMax_nonneg (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ) : 0 ≤ arRMax P p L θ := by
  have hs := h.step 0
  have hb := (norm_nonneg _).trans (hs.norm_fderiv_add_le convex_univ (fun y _ => hf.contDiffAt)
    hp hL (mem_univ _) (mem_univ _) (h.sigma_pos 0).le)
  have h0 : 0 ≤ L / p ! + θ + σ 0 / p ! :=
    le_of_mul_le_mul_right (by simpa using hb) (pow_pos (norm_pos_iff.2 hs.ne_zero) p)
  have : σ 0 / p ! ≤ arSigmaMax P L / p ! := by
    gcongr
    exact (h.sigma_le hf hL 0).2
  rw [arRMax]
  linarith

end Run

/-! ### Theorems 3.5–3.7 -/

variable {q μ rq : ℝ} {xs : E}

/-- **Theorem 3.5** of [welzel2025local]. Let $E$ be a finite-dimensional real inner product
space, $p \ge 1$, and $f \colon E \to \mathbb{R}$ a $C^p$ function whose $p$-th derivative is
$L$-Lipschitz on $E$. Let $f$ be uniformly convex of degree $q$ with constant $\mu$ around the
critical point $x_*$ on $\bar B(x_*, r_q)$, with $q - 1 < p$. Then for all AR constants $P$ and
every $\theta$ there is $\delta > 0$ such that every first-order ARp run $(x_k, s_k, \sigma_k)$
with constants $P$ and $\theta$, $\|x_0 - x_*\| \le \delta$ and $x_k \in \bar B(x_*, r_q)$ for all
$k$ satisfies, with $k_0 < k_1 < \cdots$ the successful iterations:
* $\|\nabla f(x_{k_i})\| \to 0$ with Q-order $p/(q-1)$;
* $f(x_{k_i}) \to f(x_*)$ with Q-order $p/(q-1)$;
* $x_{k_i} \to x_*$ with R-order $p/(q-1)$.

The sequence $k_i$ is `Nat.nth` of the successful iterations, Q-order is `ConvergesWithOrder` and
R-order is `ConvergesWithROrder`. The radius $\delta$ is chosen so that
$C\|\nabla f(x_0)\|^{\rho - 1} < 1$ for the constant $C$ of (3.9); then (3.9) gives the rate of the
gradients, (3.11) that of the function values, and (3.4) bounds $\|x_{k_i} - x_*\|$ by a multiple
of $\|\nabla f(x_{k_i})\|^{1/(q-1)}$. -/
theorem success_rates (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hqp : q - 1 < p) (P : ARParams)
    (θ : ℝ) :
    ∃ δ > 0, ∀ (x s : ℕ → E) (σ : ℕ → ℝ), IsFirstOrderARpRun f p θ P x s σ →
      ‖x 0 - xs‖ ≤ δ → (∀ k, x k ∈ closedBall xs rq) →
      ConvergesWithOrder
          (fun i => ‖fderiv ℝ f (x (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i))‖) 0
          (p / (q - 1)) ∧
        ConvergesWithOrder
          (fun i => f (x (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i))) (f xs)
          (p / (q - 1)) ∧
        ConvergesWithROrder (fun i => x (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i)) xs
          (p / (q - 1)) := by
  have hq : 0 < q - 1 := sub_pos.2 hxs.one_lt
  have hρ : 1 < (p : ℝ) / (q - 1) := by rw [one_lt_div hq]; exact hqp
  have hK := hxs.uniformConvexFDerivOn (convex_closedBall xs rq)
  set C : ℝ := max ((L / p ! + θ + arSigmaMax P L / p !) * (q / μ) ^ ((p : ℝ) / (q - 1))) 1
  have hC : 0 < C := one_pos.trans_le (le_max_right _ _)
  have hcont : Continuous fun y => C * ‖fderiv ℝ f y‖ ^ ((p : ℝ) / (q - 1) - 1) :=
    continuous_const.mul ((hf.continuous_fderiv
      (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hp)).norm.rpow_const
        fun _ => Or.inr (sub_pos.2 hρ).le)
  have hnhds : ∀ᶠ y in 𝓝 xs, C * ‖fderiv ℝ f y‖ ^ ((p : ℝ) / (q - 1) - 1) < 1 := by
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    beta_reduce
    rw [hxs.fderiv_eq_zero, norm_zero, Real.zero_rpow (sub_pos.2 hρ).ne', mul_zero]
    exact one_pos
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hnhds
  refine ⟨δ / 2, half_pos hδ, fun x s σ h hx0 hx => ?_⟩
  have hinf := h.infinite_success hf hL
  set k := Nat.nth (fun j => P.η₁ ≤ taylorRatio f p x s j)
  have hsucc : ∀ i, P.η₁ ≤ taylorRatio f p x s (k i) := Nat.nth_mem_of_infinite hinf
  have hrec : ∀ i, ‖fderiv ℝ f (x (k (i + 1)))‖ ≤
      C * ‖fderiv ℝ f (x (k i))‖ ^ ((p : ℝ) / (q - 1)) := by
    intro i
    rw [h.nth_succ_eq (h.frequently_success hf hL)]
    exact (h.norm_fderiv_succ_le hf hp hL hK hxs.pos hxs.one_lt (hx _) (hx _) (hsucc i)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have he0 : C * ‖fderiv ℝ f (x (k 0))‖ ^ ((p : ℝ) / (q - 1) - 1) < 1 := by
    rw [h.eq_nth_zero (h.frequently_success hf hL)]
    exact hδ' ((dist_eq_norm _ _).trans_le hx0 |>.trans_lt (half_lt_self hδ))
  have hg : ConvergesWithOrder (fun i => ‖fderiv ℝ f (x (k i))‖) 0 ((p : ℝ) / (q - 1)) :=
    convergesWithOrder_of_le_mul_rpow hC hρ (fun _ => norm_nonneg _) hrec he0
  have hxR : ConvergesWithROrder (fun i => x (k i)) xs ((p : ℝ) / (q - 1)) :=
    ⟨_, hg.const_mul_rpow (fun _ => norm_nonneg _) (Real.rpow_pos_of_pos (inv_pos.2 hxs.pos) _)
      (inv_pos.2 hq), Eventually.of_forall fun i =>
        hxs.norm_sub_le_inv_rpow_mul_rpow_norm_fderiv (hx _)⟩
  refine ⟨hg, ?_, hxR⟩
  obtain ⟨g₀, hg₀, hsub⟩ := h.exists_sub_succ_le hf hp hL hK hxs.pos hxs.one_lt hqp hxs.mem
    (hxs.isMinOn (convex_closedBall xs rq))
  have hmin : ∀ j, 0 ≤ f (x j) - f xs := fun j =>
    sub_nonneg.2 (hxs.isMinOn (convex_closedBall xs rq) (hx j))
  refine ⟨(hf.continuous.tendsto xs).comp hxR.tendsto, _, one_pos.trans_le (le_max_right
    ((q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * (2 * q / μ) ^ ((p : ℝ) / (q - 1)) *
      (L / p ! + θ + arSigmaMax P L / p !) ^ (q / (q - 1))) 1), ?_⟩
  filter_upwards [hg.1.eventually (Iic_mem_nhds hg₀)] with i hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hmin _), abs_of_nonneg (hmin _),
    h.nth_succ_eq (h.frequently_success hf hL)]
  exact (hsub _ (hx _) (hx _) (hsucc i) hi).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hmin _) _))

/-- **Theorem 3.6** of [welzel2025local]. Under the hypotheses of
`Optimization.IsFirstOrderARpRun.success_rates`, let $\alpha$ satisfy
$\gamma_1 = \gamma_2^{-\alpha}$. Then there is $\delta > 0$ such that every first-order ARp run
with constants $P$ and $\theta$, $\|x_0 - x_*\| \le \delta$ and $x_k \in \bar B(x_*, r_q)$ for all
$k$ satisfies: $\|\nabla f(x_k)\| \to 0$, $f(x_k) \to f(x_*)$ and $x_k \to x_*$ with R-order
$(p/(q-1))^{1/(\alpha+1)}$ (`ConvergesWithROrder`).

The proof writes $x_k = x_{k_{s_k}}$ with $s_k$ the number of successful iterations before $k$,
bounds $s_k \ge k/(\alpha + 1) - c$ by (3.14), and applies `ConvergesWithROrder.comp_of_le` to
the rates of Theorem 3.5. -/
theorem rOrder_rates (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hqp : q - 1 < p) (P : ARParams)
    (θ : ℝ) {α : ℝ} (hα : P.γ₁ = P.γ₂ ^ (-α)) :
    ∃ δ > 0, ∀ (x s : ℕ → E) (σ : ℕ → ℝ), IsFirstOrderARpRun f p θ P x s σ →
      ‖x 0 - xs‖ ≤ δ → (∀ k, x k ∈ closedBall xs rq) →
      ConvergesWithROrder (fun k => ‖fderiv ℝ f (x k)‖) 0 ((p / (q - 1)) ^ (1 / (α + 1))) ∧
        ConvergesWithROrder (fun k => f (x k)) (f xs) ((p / (q - 1)) ^ (1 / (α + 1))) ∧
        ConvergesWithROrder x xs ((p / (q - 1)) ^ (1 / (α + 1))) := by
  obtain ⟨δ, hδ, H⟩ := success_rates hf hp hL hxs hqp P θ
  refine ⟨δ, hδ, fun x s σ h hx0 hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H x s σ h hx0 hx
  have hinf := h.infinite_success hf hL
  have hρ : 1 < (p : ℝ) / (q - 1) := by rw [one_lt_div (sub_pos.2 hxs.one_lt)]; exact hqp
  have hα1 : 0 < α + 1 := by linarith [P.nonneg_of_γ₁_eq_rpow hα]
  have hn : ∀ᶠ k : ℕ in atTop, 1 / (α + 1) * (k : ℝ) -
      Real.log (arSigmaMax P L / P.σ₀) / Real.log P.γ₂ / (α + 1) ≤
        Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k := by
    refine Eventually.of_forall fun k => ?_
    have := h.le_mul_count_add hf hL hα k
    rw [one_div_mul_eq_div, ← sub_div, div_le_iff₀ hα1]
    linarith
  have hx' : ∀ k, x (Nat.nth (fun j => P.η₁ ≤ taylorRatio f p x s j)
      (Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k)) = x k :=
    fun k => (h.eq_nth_count (h.frequently_success hf hL) k).symm
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.comp_def, hx'] using
      h1.convergesWithROrder.comp_of_le hρ (one_div_pos.2 hα1) hn
  · simpa only [Function.comp_def, hx'] using
      h2.convergesWithROrder.comp_of_le hρ (one_div_pos.2 hα1) hn
  · simpa only [Function.comp_def, hx'] using h3.comp_of_le hρ (one_div_pos.2 hα1) hn

/-- **Theorem 3.7** of [welzel2025local] (local iteration count). Let $E$, $f$, $p$, $L$, $x_*$,
$r_q$, $q$ and $\mu$ be as in `Optimization.IsFirstOrderARpRun.success_rates`. Let
$(x_k, s_k, \sigma_k)$ be a first-order ARp run with AR constants $P$ with $\sigma_{\min} > 0$ and
step constant $\theta$, with $x_k \in \bar B(x_*, r_q)$ for all $k$, and let
$\gamma_1 = \gamma_2^{-\alpha}$. Let $R_{\max} = L/p! + \theta + \sigma_{\max}/p!$
(`Optimization.arRMax`), $\bar g = R_{\max}^{-(q-1)/(p-q+1)}(q/\mu)^{-p/(p-q+1)}$
(`Optimization.arGradThreshold`),
$$N = \frac{(p+1)!\, R_{\max}^{(p+1)/p}}{\eta_1 \sigma_{\min}}\,(f(x_0) - f(x_*))\,
  (\bar g/2)^{-(p+1)/p}$$
(`Optimization.arFirstPhaseCount`) and
$M(\varepsilon) = \log(\log(\bar g/\varepsilon)/\log 2)/\log(p/(q-1))$
(`Optimization.arSecondPhaseCount`). Then for every $\varepsilon$ with
$0 < \varepsilon \le \bar g/2$ there is $k$ with $\|\nabla f(x_k)\| \le \varepsilon$ and
$$k \le \frac{\log(\sigma_{\max}/\sigma_0)}{\log\gamma_2}
  + (\alpha + 1)\bigl(\lceil N\rceil + \lceil M(\varepsilon)\rceil\bigr).$$

The constants are in the backbone scaling of the weight $\sigma$ (the paper's $\sigma$ is the
backbone weight divided by $(p+1)!$), and $\sigma_{\max}$ is `Optimization.arSigmaMax P L`. The
source leaves the rounding of the two success counts implicit; here they are the ceilings
`⌈N⌉₊` and `⌈M(ε)⌉₊`. The theorem covers the modified update
$\sigma_{k+1} = \max\{\gamma_1\sigma_k, \sigma_{\min}\}$ of the source, since every update of
`Optimization.ARUpdate` keeps $\sigma_k \ge \sigma_{\min}$. In the first phase each successful
iteration decreases $f$ by at least a constant multiple of $(\bar g/2)^{(p+1)/p}$ while
$\|\nabla f\| > \bar g/2$; in the second phase (3.9) gives
$\|\nabla f(x_{k_{I+m}})\| \le \bar g\, 2^{-\rho^m}$; finally (3.14) bounds $k$ by the number of
successful iterations. -/
theorem exists_norm_fderiv_le (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hqp : q - 1 < p) {P : ARParams}
    (hσmin : 0 < P.σmin) {θ : ℝ} {x s : ℕ → E} {σ : ℕ → ℝ}
    (h : IsFirstOrderARpRun f p θ P x s σ) (hx : ∀ k, x k ∈ closedBall xs rq) {α : ℝ}
    (hα : P.γ₁ = P.γ₂ ^ (-α)) {ε : ℝ} (hε : 0 < ε)
    (hεg : ε ≤ arGradThreshold (arRMax P p L θ) p q μ / 2) :
    ∃ k, ‖fderiv ℝ f (x k)‖ ≤ ε ∧
      (k : ℝ) ≤ Real.log (arSigmaMax P L / P.σ₀) / Real.log P.γ₂ +
        (α + 1) * (⌈arFirstPhaseCount P p (arRMax P p L θ)
            (arGradThreshold (arRMax P p L θ) p q μ) (f (x 0) - f xs)⌉₊ +
          ⌈arSecondPhaseCount p q (arGradThreshold (arRMax P p L θ) p q μ) ε⌉₊) := by
  have hq : 0 < q - 1 := sub_pos.2 hxs.one_lt
  have hρ : 1 < (p : ℝ) / (q - 1) := by rw [one_lt_div hq]; exact hqp
  have hqμ : 0 < q / μ := div_pos (by linarith) hxs.pos
  have hK := hxs.uniformConvexFDerivOn (convex_closedBall xs rq)
  have hinf := h.infinite_success hf hL
  set R := arRMax P p L θ with hR_def
  set g := arGradThreshold R p q μ with hg_def
  have hR : 0 < R := by
    refine (h.arRMax_nonneg hf hp hL).lt_of_ne fun hR0 => ?_
    have : g = 0 := by
      rw [hg_def, arGradThreshold, hR_def, ← hR0, Real.zero_rpow (div_ne_zero (neg_ne_zero.2 hq.ne')
        (by linarith : (0 : ℝ) < p - q + 1).ne'), zero_mul]
    linarith
  set C := R * (q / μ) ^ ((p : ℝ) / (q - 1))
  have hC : 0 < C := mul_pos hR (Real.rpow_pos_of_pos hqμ _)
  have hgC : g = C ^ (-1 / ((p : ℝ) / (q - 1) - 1)) :=
    arGradThreshold_eq hR.le hxs.pos hxs.one_lt hqp
  have hg : 0 < g := hgC ▸ Real.rpow_pos_of_pos hC _
  set k := Nat.nth (fun j => P.η₁ ≤ taylorRatio f p x s j) with hk_def
  have hsucc : ∀ i, P.η₁ ≤ taylorRatio f p x s (k i) := Nat.nth_mem_of_infinite hinf
  have hrec : ∀ i, ‖fderiv ℝ f (x (k (i + 1)))‖ ≤
      C * ‖fderiv ℝ f (x (k i))‖ ^ ((p : ℝ) / (q - 1)) := by
    intro i
    rw [h.nth_succ_eq (h.frequently_success hf hL)]
    exact h.norm_fderiv_succ_le hf hp hL hK hxs.pos hxs.one_lt (hx _) (hx _) (hsucc i)
  -- First phase: at most `⌈N⌉₊` successful iterations until `‖∇f‖ ≤ ḡ / 2`.
  have ha : 0 < ((p : ℝ) + 1) / p := div_pos (by positivity) (Nat.cast_pos.2 hp)
  have hc : 0 < P.η₁ * (P.σmin / ((p + 1)! : ℝ)) * R ^ (-(((p : ℝ) + 1) / p)) :=
    mul_pos (mul_pos P.η₁_pos (div_pos hσmin (by positivity))) (Real.rpow_pos_of_pos hR _)
  obtain ⟨I, hI, heI⟩ := exists_le_ceil_of_sub_ge (u := fun i => f (x (k i)))
    (e := fun i => ‖fderiv ℝ f (x (k i))‖) (m := f xs) hc (half_pos hg) ha
    (fun i => by
      rw [h.nth_succ_eq (h.frequently_success hf hL)]
      exact h.sub_ge_rpow_norm_fderiv_of_success hf hp hL (hsucc i))
    (fun i => hxs.isMinOn (convex_closedBall xs rq) (hx (k i)))
    (fun ht => by
      have hne : x (k 0) ≠ xs := fun heq => by
        simp only [heq, hxs.fderiv_eq_zero, norm_zero] at ht
        linarith
      have h33 := hxs.le_sub (convex_closedBall xs rq) (hx (k 0))
      have : 0 < μ / q * ‖x (k 0) - xs‖ ^ q := mul_pos (div_pos hxs.pos (by linarith))
        (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) _)
      linarith)
  have hN : (f (x (k 0)) - f xs) /
      (P.η₁ * (P.σmin / ((p + 1)! : ℝ)) * R ^ (-(((p : ℝ) + 1) / p)) *
        (g / 2) ^ (((p : ℝ) + 1) / p)) = arFirstPhaseCount P p R g (f (x 0) - f xs) := by
    rw [h.eq_nth_zero (h.frequently_success hf hL), arFirstPhaseCount, Real.rpow_neg hR.le,
      Real.rpow_neg (half_pos hg).le]
    have := P.η₁_pos
    field_simp
  rw [hN] at hI
  -- Second phase: `⌈M(ε)⌉₊` further successful iterations reach `‖∇f‖ ≤ ε`.
  have h2 := le_half_rpow_pow_of_le_mul_rpow (e := fun j => ‖fderiv ℝ f (x (k (I + j)))‖) hC hρ
    (fun _ => norm_nonneg _) (fun j => hrec (I + j)) (by rw [← hgC]; exact heI)
    ⌈arSecondPhaseCount p q g ε⌉₊
  rw [← hgC] at h2
  refine ⟨k (I + ⌈arSecondPhaseCount p q g ε⌉₊),
    h2.trans (mul_half_rpow_pow_le hε hεg hρ (Nat.le_ceil _)), ?_⟩
  -- Count all iterations by (3.14).
  have hα1 : 0 ≤ α + 1 := by linarith [P.nonneg_of_γ₁_eq_rpow hα]
  have hI' : (I : ℝ) ≤ ⌈arFirstPhaseCount P p R g (f (x 0) - f xs)⌉₊ := by exact_mod_cast hI
  calc ((k (I + ⌈arSecondPhaseCount p q g ε⌉₊) : ℕ) : ℝ)
      ≤ (α + 1) * Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j)
          (k (I + ⌈arSecondPhaseCount p q g ε⌉₊)) +
        Real.log (arSigmaMax P L / P.σ₀) / Real.log P.γ₂ := h.le_mul_count_add hf hL hα _
    _ = (α + 1) * ((I : ℝ) + ⌈arSecondPhaseCount p q g ε⌉₊) +
        Real.log (arSigmaMax P L / P.σ₀) / Real.log P.γ₂ := by
      rw [hk_def, Nat.count_nth_of_infinite hinf]
      push_cast
      ring
    _ ≤ Real.log (arSigmaMax P L / P.σ₀) / Real.log P.γ₂ +
        (α + 1) * (⌈arFirstPhaseCount P p R g (f (x 0) - f xs)⌉₊ +
          ⌈arSecondPhaseCount p q g ε⌉₊) := by
      nlinarith

end IsFirstOrderARpRun

end Optimization
