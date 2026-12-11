/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Nth
import Numlib.Optimization.ModelBased.LocalConvergence.Step

/-!
# Runs of ARp with first-order steps

A **first-order ARp run** is an infinite run $(x_k, s_k, \sigma_k)$ of an adaptive-regularization
method with Taylor models of order $p$ in which every step $s_k$ is a first-order ARp step
(`Optimization.IsFirstOrderARpStep`, the conditions (2.1) of [welzel2025local]) and no
termination test is applied. With the ratio
$$\rho_k = \frac{f(x_k) - f(x_k + s_k)}{T_p(x_k, 0) - T_p(x_k, s_k)},$$
iteration $k$ is **successful** if $\rho_k \ge \eta_1$; then $x_{k+1} = x_k + s_k$, and
otherwise $x_{k+1} = x_k$. The weight follows the update (2.4.4) of [cartis2022evaluation]
(`Optimization.ARUpdate`) with the constants $0 < \eta_1 \le \eta_2 < 1$ and
$0 < \gamma_1 \le 1 < \gamma_2 \le \gamma_3$ of `Optimization.ARParams`. Algorithm 2.1 of
[welzel2025local] is the case $\eta_1 = \eta_2$, $\gamma_3 = \gamma_2$, $\sigma_{\min} = 0$ with
the exact updates $\sigma_{k+1} = \gamma_1\sigma_k$ on success and $\sigma_{k+1} = \gamma_2\sigma_k$
on failure.

Let $f$ be of class $C^p$ with $\nabla^p f$ $L$-Lipschitz, and let
$\sigma_{\max} = \max\{\sigma_0, \gamma_3 L/(1 - \eta_2)\}$ and
$R_{\max} = L/p! + \theta + \sigma_{\max}/p!$. This file proves the facts about such runs that
the local convergence analysis of [welzel2025local] uses: the bounds on the weights of Lemma 2.2
and the remark after it, infinitely many successful iterations, the counting bounds (3.13) and
(3.14), the decrease at successful iterations, and the per-success estimates (3.9) and (3.11)
near a minimizer at which $f$ is uniformly convex of degree $q$.

## Main definitions

* `Optimization.IsFirstOrderARpRun`: a first-order ARp run.

## Main results

* `Optimization.IsARpRun.isFirstOrderARpRun`: a run of ARp without termination test is a
  first-order ARp run with $\theta = \theta_1$.
* `Optimization.IsFirstOrderARpRun.sigma_le`: Lemma 2.2, $\sigma_{\min} \le \sigma_k \le
  \sigma_{\max}$.
* `Optimization.IsFirstOrderARpRun.eventually_sigma_le`: the remark after Lemma 2.2, eventually
  $\sigma_k \le \max\{\sigma_{\min}, \gamma_3 L/(1 - \eta_2)\}$.
* `Optimization.IsFirstOrderARpRun.frequently_success`: infinitely many iterations are successful.
* `Optimization.IsFirstOrderARpRun.pow_mul_pow_mul_le_sigma`: (3.13),
  $\sigma_0\gamma_1^{s_k}\gamma_2^{k - s_k} \le \sigma_k$ with $s_k$ the number of successful
  iterations before $k$.
* `Optimization.IsFirstOrderARpRun.le_card_success`: (3.14), $k \le (1 + \alpha)s_k +
  \log(\sigma_{\max}/\sigma_0)/\log\gamma_2$ with $\alpha = |\log\gamma_1|/\log\gamma_2$.
* `Optimization.IsFirstOrderARpRun.sub_ge_rpow_norm_fderiv_of_success`: the decrease bound of §6,
  $f(x_k) - f(x_{k+1}) \ge \eta_1\frac{\sigma_{\min}}{(p+1)!}R_{\max}^{-(p+1)/p}
  \|\nabla f(x_{k+1})\|^{(p+1)/p}$ at successful iterations.
* `Optimization.IsFirstOrderARpRun.norm_fderiv_succ_le`: (3.9).
* `Optimization.IsFirstOrderARpRun.exists_sub_succ_le`: (3.11).
* `Optimization.IsFirstOrderARpRun.eq_nth_count` and
  `Optimization.IsFirstOrderARpRun.nth_succ_eq`: with $k_0 < k_1 < \cdots$ the successful
  iterations, $x_k = x_{k_{s_k}}$ and $x_{k_{i+1}} = x_{k_i + 1}$.

## Implementation notes

* `Optimization.IsFirstOrderARpRun` is an instance of the generic run `Optimization.IsARRun`
  with the always-false termination tests, like `Optimization.IsARpRun`; the generic results
  apply to it through `Optimization.IsFirstOrderARpRun.isARRun`.
* The weight is $(p+1)!$ times the weight of the source, which writes the regularization term as
  $\sigma_k\|y - x_k\|^{p+1}$: the source's $(p + 1)\sigma_k$ is $\sigma_k/p!$ here, and its
  $\sigma_{\max} = \max\{\sigma_0, \frac{\gamma_2}{1-\eta}\frac{L_p}{(p+1)!}\}$ becomes
  `Optimization.arSigmaMax P L`.
* The step constant $\theta$ is an argument of the run and not a field of the constants, so that
  $\theta = 0$ is allowed. The factor $\gamma_1 = 1$ is allowed.
* The successful iterations are the predicate `fun k => P.η₁ ≤ taylorRatio f p x s k`. The number
  $s_k$ of successful iterations before $k$ is `Nat.count` of it at $k$, and the $i$-th successful
  iteration $k_i$ is `Nat.nth` of it at $i$.
* The objective $f$ is $C^p$ on all of $E$ and $\nabla^p f$ is Lipschitz on all of $E$, as in
  Definition 2.1 of the source. Uniform convexity is required only on a set $K$ that contains the
  relevant iterates.
-/

open Set Metric Filter
open scoped Nat

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Algorithm 2.1** of [welzel2025local], generalized to the update (2.4.4) of
[cartis2022evaluation]. Let $f \colon E \to \mathbb{R}$, $p \in \mathbb{N}$,
$\theta \in \mathbb{R}$ and AR constants $P$. Sequences $(x_k)$, $(s_k)$ and $(\sigma_k)$ form a
**first-order ARp run** if, for every $k$,

* $\sigma_0$ is the initial weight of $P$;
* $s_k$ is a first-order ARp step at $x_k$ with weight $\sigma_k$ and constant $\theta$
  (`Optimization.IsFirstOrderARpStep`);
* $x_{k+1} = x_k + s_k$ if $\rho_k \ge \eta_1$ and $x_{k+1} = x_k$ otherwise, where $\rho_k$ is
  the ratio `Optimization.taylorRatio f p x s k`;
* $\sigma_{k+1}$ is obtained from $\sigma_k$ by the update (2.4.4) (`Optimization.ARUpdate`).

The source updates $\sigma_{k+1} = \gamma_1\sigma_k$ at successful and
$\sigma_{k+1} = \gamma_2\sigma_k$ at unsuccessful iterations, with $\eta_1 = \eta_2$; these
updates are admissible for (2.4.4) with $\gamma_3 = \gamma_2$ and $\sigma_{\min} = 0$. The
weight here is $(p+1)!$ times the weight of the source. The run never terminates: it is
`Optimization.IsARRun` with both termination tests false. -/
def IsFirstOrderARpRun (f : E → ℝ) (p : ℕ) (θ : ℝ) (P : ARParams) (x s : ℕ → E)
    (σ : ℕ → ℝ) : Prop :=
  IsARRun P (fun _ => False) (fun k => IsFirstOrderARpStep f p θ (x k) (σ k) (s k))
    (fun _ => False) (taylorRatio f p x s) x s σ

variable {f : E → ℝ} {p : ℕ} {θ L : ℝ} {P : ARParams} {x s : ℕ → E} {σ : ℕ → ℝ}

/-- A first-order ARp run is, by definition, the generic AR run with first-order ARp steps, no
termination test and the Taylor ratio. -/
theorem isFirstOrderARpRun_iff :
    IsFirstOrderARpRun f p θ P x s σ ↔
      IsARRun P (fun _ => False) (fun k => IsFirstOrderARpStep f p θ (x k) (σ k) (s k))
        (fun _ => False) (taylorRatio f p x s) x s σ :=
  Iff.rfl

/-- A run of ARp (`Optimization.IsARpRun`) without termination test, of any order $q$, is a
first-order ARp run with the constant $\theta = \theta_1$ and the AR constants of $P$. -/
theorem IsARpRun.isFirstOrderARpRun {P : ARpParams} {q : ℕ}
    (h : IsARpRun f p P q (fun _ => False) x s σ) :
    IsFirstOrderARpRun f p P.θ₁ P.toARParams x s σ :=
  IsARRun.mono h fun _ hk => hk.isFirstOrderARpStep

namespace IsFirstOrderARpRun

variable (h : IsFirstOrderARpRun f p θ P x s σ)
include h

/-- A first-order ARp run is a generic AR run with first-order ARp steps, no termination test and
the Taylor ratio. -/
theorem isARRun :
    IsARRun P (fun _ => False) (fun k => IsFirstOrderARpStep f p θ (x k) (σ k) (s k))
      (fun _ => False) (taylorRatio f p x s) x s σ :=
  h

/-- The initial weight of a first-order ARp run is $\sigma_0$. -/
theorem sigma_zero : σ 0 = P.σ₀ :=
  h.isARRun.sigma_zero

omit h in
private theorem not_stop (k : ℕ) : ¬ IsARRun.Stop (fun _ => False) (fun _ => False) k := by
  simp

/-- Every step $s_k$ of a first-order ARp run is a first-order ARp step at $x_k$ with weight
$\sigma_k$. -/
theorem step (k : ℕ) : IsFirstOrderARpStep f p θ (x k) (σ k) (s k) :=
  h.isARRun.step k (fun j _ => not_stop j) not_false

/-- At a successful iteration $k$ ($\rho_k \ge \eta_1$), $x_{k+1} = x_k + s_k$. -/
theorem eq_add_of_success {k : ℕ} (hk : P.η₁ ≤ taylorRatio f p x s k) :
    x (k + 1) = x k + s k :=
  h.isARRun.eq_add_of_succ (fun j _ => not_stop j) hk

/-- At an unsuccessful iteration $k$ ($\rho_k < \eta_1$), $x_{k+1} = x_k$. -/
theorem eq_of_not_success {k : ℕ} (hk : taylorRatio f p x s k < P.η₁) : x (k + 1) = x k :=
  h.isARRun.eq_of_not_succ (fun j _ => not_stop j) hk

/-- In a first-order ARp run, $\sigma_{k+1}$ is obtained from $\sigma_k$ by the update (2.4.4)
with the ratio $\rho_k$, for every $k$. -/
theorem update (k : ℕ) :
    ARUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ P.γ₃ P.σmin (taylorRatio f p x s k) (σ k) (σ (k + 1)) :=
  h.isARRun.update fun j _ => not_stop j

/-- The weights of a first-order ARp run are positive: $\sigma_k > 0$. -/
theorem sigma_pos (k : ℕ) : 0 < σ k :=
  h.isARRun.sigma_pos (K := k) (fun j _ => not_stop j) k le_rfl

/-- **Lemma 2.2** of [welzel2025local], second part. Let $(x_k, s_k, \sigma_k)$ be a first-order
ARp run, and let $f$ be of class $C^p$ with $\nabla^p f$ $L$-Lipschitz on $E$. Then for every $k$
$$\sigma_{\min} \le \sigma_k \le \sigma_{\max} = \max\Bigl\{\sigma_0,
  \frac{\gamma_3 L}{1 - \eta_2}\Bigr\}.$$

In the notation of the source, $\sigma_{\max} = \max\{\sigma_0, \frac{\gamma_2}{1-\eta}
\frac{L_p}{(p+1)!}\}$. The bound $\sigma_{\max}$ is `Optimization.arSigmaMax P L`. The proof
specializes `Optimization.IsARRun.sigma_le`. -/
theorem sigma_le (hf : ContDiff ℝ p f) (hL : IteratedFDerivLipschitzOn f p L univ) (k : ℕ) :
    P.σmin ≤ σ k ∧ σ k ≤ arSigmaMax P L :=
  (h.isARRun.sigma_le convex_univ (fun _ _ => hf.contDiffAt) hL (mem_univ _)
    (fun _ _ hk => ⟨mem_univ _, hk.decrease⟩) k fun j _ => not_stop j).2

/-- Let $f$ be of class $C^p$ with $\nabla^p f$ $L$-Lipschitz on $E$. In a first-order ARp run, if
$L \le (1 - \eta)\sigma_k$, then $\rho_k \ge \eta$. -/
theorem le_taylorRatio (hf : ContDiff ℝ p f) (hL : IteratedFDerivLipschitzOn f p L univ)
    {η : ℝ} {k : ℕ} (hLσ : L ≤ (1 - η) * σ k) : η ≤ taylorRatio f p x s k :=
  (h.step k).le_reductionRatio convex_univ (fun _ _ => hf.contDiffAt) hL (mem_univ _)
    (mem_univ _) (h.sigma_pos k) hLσ

/-- **The remark after Lemma 2.2** of [welzel2025local]. Let $(x_k, s_k, \sigma_k)$ be a
first-order ARp run, let $f$ be of class $C^p$ with $\nabla^p f$ $L$-Lipschitz on $E$, $L > 0$,
and $\gamma_1 < 1$. Assume that the weight decreases at very successful iterations:
$$\sigma_{k+1} \le \max\{\gamma_1\sigma_k, \sigma_{\min}\} \qquad \text{whenever }
  \rho_k \ge \eta_2.$$
Then for all sufficiently large $k$
$$\sigma_k \le \max\Bigl\{\sigma_{\min}, \frac{\gamma_3 L}{1 - \eta_2}\Bigr\},$$
a bound independent of $\sigma_0$.

The source states $\limsup_k \sigma_k \le \frac{\gamma_2}{1-\eta}\frac{L_p}{(p+1)!}$ for
Algorithm 2.1, whose update $\sigma_{k+1} = \gamma_1\sigma_k$ satisfies the decrease hypothesis.
The update (2.4.4) alone allows $\sigma_{k+1} = \sigma_k$ at very successful iterations, and then
a large $\sigma_0$ is never reduced; hence the hypothesis. For $L = 0$ and $\sigma_{\min} = 0$ the
bound would be $0$, which positive weights never reach; hence $L > 0$. -/
theorem eventually_sigma_le (hf : ContDiff ℝ p f) (hL : IteratedFDerivLipschitzOn f p L univ)
    (hL0 : 0 < L) (hγ : P.γ₁ < 1)
    (hdec : ∀ k, P.η₂ ≤ taylorRatio f p x s k → σ (k + 1) ≤ max (P.γ₁ * σ k) P.σmin) :
    ∀ᶠ k in atTop, σ k ≤ max P.σmin (P.γ₃ * L / (1 - P.η₂)) := by
  set B := max P.σmin (P.γ₃ * L / (1 - P.η₂)) with hB
  have hη := P.one_sub_η₂_pos
  have hτ : 0 < L / (1 - P.η₂) := div_pos hL0 hη
  have hτB : P.γ₃ * L / (1 - P.η₂) ≤ B := le_max_right _ _
  have hτ3 : L / (1 - P.η₂) ≤ P.γ₃ * L / (1 - P.η₂) := by
    rw [mul_div_assoc]; exact le_mul_of_one_le_left hτ.le P.one_le_γ₃
  -- Iterations with $\sigma_k \ge L / (1 - \eta_2)$ are very successful.
  have hvs : ∀ k, L / (1 - P.η₂) ≤ σ k → P.η₂ ≤ taylorRatio f p x s k := fun k hk =>
    h.le_taylorRatio hf hL (by rw [div_le_iff₀ hη] at hk; linarith)
  -- The bound $B$ is invariant.
  have hinv : ∀ k, σ k ≤ B → σ (k + 1) ≤ B := by
    intro k hk
    by_cases hτk : L / (1 - P.η₂) ≤ σ k
    · exact ((h.update k).le_of_very_successful (hvs k hτk)).trans hk
    · calc σ (k + 1) ≤ P.γ₃ * σ k :=
            (h.update k).le_mul P.γ₂_le_γ₃ P.one_le_γ₃ (h.sigma_pos k).le
        _ ≤ P.γ₃ * (L / (1 - P.η₂)) := by
            gcongr
            · exact P.γ₃_pos.le
            · exact (not_le.1 hτk).le
        _ ≤ B := by rw [← mul_div_assoc]; exact hτB
  -- The bound $B$ is reached.
  have hreach : ∃ k₀, σ k₀ ≤ B := by
    by_contra hcon
    push Not at hcon
    have hdecay : ∀ k, σ k ≤ P.γ₁ ^ k * P.σ₀ := by
      intro k
      induction k with
      | zero => simp [h.sigma_zero]
      | succ k ih =>
        have h1 := hdec k (hvs k (hτ3.trans (hτB.trans (hcon k).le)))
        have h2 : σ (k + 1) ≤ P.γ₁ * σ k := by
          rcases le_max_iff.1 h1 with h3 | h3
          · exact h3
          · exact absurd (h3.trans (le_max_left _ _)) (not_le.2 (hcon (k + 1)))
        calc σ (k + 1) ≤ P.γ₁ * σ k := h2
          _ ≤ P.γ₁ * (P.γ₁ ^ k * P.σ₀) := by gcongr; exact P.γ₁_pos.le
          _ = P.γ₁ ^ (k + 1) * P.σ₀ := by ring
    have hBpos : 0 < B := (hτ.trans_le hτ3).trans_le hτB
    have hlim : Tendsto (fun k => P.γ₁ ^ k * P.σ₀) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one P.γ₁_pos.le hγ).mul_const P.σ₀
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hBpos)).exists
    exact absurd ((hcon k).trans ((hdecay k).trans_lt hk)) (lt_irrefl _)
  obtain ⟨k₀, hk₀⟩ := hreach
  refine eventually_atTop.2 ⟨k₀, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hk₀
  | succ k _ ih => exact hinv k ih

/-- Let $f$ be of class $C^p$ with $\nabla^p f$ $L$-Lipschitz on $E$. Then a first-order ARp run
has infinitely many successful iterations: $\rho_k \ge \eta_1$ for infinitely many $k$.

An unsuccessful iteration multiplies the weight by at least $\gamma_2 > 1$, and the weights are
bounded by `Optimization.IsFirstOrderARpRun.sigma_le`. -/
theorem frequently_success (hf : ContDiff ℝ p f) (hL : IteratedFDerivLipschitzOn f p L univ) :
    ∃ᶠ k in atTop, P.η₁ ≤ taylorRatio f p x s k := by
  by_contra hcon
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hcon)
  have hgrow : ∀ n, P.γ₂ ^ n * σ N ≤ σ (N + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc P.γ₂ ^ (n + 1) * σ N = P.γ₂ * (P.γ₂ ^ n * σ N) := by ring
        _ ≤ P.γ₂ * σ (N + n) := by gcongr; exact P.γ₂_pos.le
        _ ≤ σ (N + n + 1) := (h.update _).mul_le_of_lt (not_le.1 (hN _ (by omega)))
  have hσN := h.sigma_pos N
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt P.one_lt_γ₂).eventually_gt_atTop
    (arSigmaMax P L / σ N)).exists
  rw [div_lt_iff₀ hσN] at hn
  exact absurd ((hgrow n).trans (h.sigma_le hf hL (N + n)).2) (not_le.2 hn)

/-- **Equation (3.13)** of [welzel2025local]. In a first-order ARp run, let $s_k$ be the number
of successful iterations $j < k$. Then
$$\sigma_0\gamma_1^{s_k}\gamma_2^{k - s_k} \le \sigma_k.$$

The number $s_k$ is `Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k`, and $k - s_k$ is the
number of unsuccessful iterations before $k$. The source states equality for the exact updates
of Algorithm 2.1. -/
theorem pow_mul_pow_mul_le_sigma (k : ℕ) :
    P.σ₀ * P.γ₁ ^ Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k *
      P.γ₂ ^ (k - Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k) ≤ σ k := by
  induction k with
  | zero => simp [h.sigma_zero]
  | succ k ih =>
    have hck : Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k ≤ k := Nat.count_le _
    have hσk := (h.sigma_pos k).le
    rw [Nat.count_succ]
    by_cases hs : P.η₁ ≤ taylorRatio f p x s k
    · rw [ite_eq_left hs, show k + 1 - (Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k + 1) =
        k - Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k by omega, pow_succ]
      calc _ = P.γ₁ * (P.σ₀ * P.γ₁ ^ Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k *
            P.γ₂ ^ (k - Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k)) := by ring
        _ ≤ P.γ₁ * σ k := by gcongr; exact P.γ₁_pos.le
        _ ≤ σ (k + 1) := (h.update k).mul_le_of_le hs P.γ₁_le_one hσk
    · rw [ite_eq_right hs, add_zero,
        show k + 1 - Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k =
        k - Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k + 1 by omega, pow_succ]
      calc _ = P.γ₂ * (P.σ₀ * P.γ₁ ^ Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k *
            P.γ₂ ^ (k - Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k)) := by ring
        _ ≤ P.γ₂ * σ k := by gcongr; exact P.γ₂_pos.le
        _ ≤ σ (k + 1) := (h.update k).mul_le_of_lt (not_le.1 hs)

/-- In a first-order ARp run, let $s_k$ be the number of successful iterations $j < k$. Then
$\sigma_0\gamma_1^{s_k} \le \sigma_k$: the weight decreases only at successful iterations, and
there by at most the factor $\gamma_1$. This bound is used in the proof of Theorem 3.8 of
[welzel2025local]. -/
theorem pow_mul_le_sigma (k : ℕ) :
    P.σ₀ * P.γ₁ ^ Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k ≤ σ k := by
  refine le_trans ?_ (h.pow_mul_pow_mul_le_sigma k)
  have := P.σ₀_pos
  have := P.γ₁_pos
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ P.one_le_γ₂)

/-- **Equation (3.14)** of [welzel2025local]. In a first-order ARp run, let $s_k$ be the number
of successful iterations $j < k$, and let $\sigma_k \le \sigma_{\max}$. Then
$$k \le \Bigl(1 + \frac{|\log\gamma_1|}{\log\gamma_2}\Bigr)s_k +
  \frac{\log(\sigma_{\max}/\sigma_0)}{\log\gamma_2}.$$

With $\gamma_1 = \gamma_2^{-\alpha}$ the factor is $1 + \alpha$, as in the source. The bound
follows from (3.13), `Optimization.IsFirstOrderARpRun.pow_mul_pow_mul_le_sigma`. It sharpens
`Optimization.IsARRun.le_succ_count`, whose count also includes $k$. -/
theorem le_card_success {σmax : ℝ} {k : ℕ} (hmax : σ k ≤ σmax) :
    (k : ℝ) ≤ (1 + |Real.log P.γ₁| / Real.log P.γ₂) *
        Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k +
      Real.log (σmax / P.σ₀) / Real.log P.γ₂ := by
  have h313 := h.pow_mul_pow_mul_le_sigma k
  set c := Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k with hc
  have hck : c ≤ k := Nat.count_le _
  have hσ₀ := P.σ₀_pos
  have hγ₁ := P.γ₁_pos
  have hγ₂ := P.γ₂_pos
  have hlogγ₂ := P.log_γ₂_pos
  have hP : 0 < P.σ₀ * P.γ₁ ^ c * P.γ₂ ^ (k - c) := by positivity
  have hσmax : 0 < σmax := hP.trans_le (h313.trans hmax)
  have hlog := Real.log_le_log hP (h313.trans hmax)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  rw [Real.log_div hσmax.ne' hσ₀.ne', abs_of_nonpos (Real.log_nonpos hγ₁.le P.γ₁_le_one)]
  have hk : (k : ℝ) = c + ((k - c : ℕ) : ℝ) := by rw [Nat.cast_sub hck]; ring
  have hu : ((k - c : ℕ) : ℝ) ≤
      (Real.log σmax - Real.log P.σ₀ - c * Real.log P.γ₁) / Real.log P.γ₂ := by
    rw [le_div_iff₀ hlogγ₂]; linarith
  have heq : (1 + -Real.log P.γ₁ / Real.log P.γ₂) * c +
      (Real.log σmax - Real.log P.σ₀) / Real.log P.γ₂ =
      c + (Real.log σmax - Real.log P.σ₀ - c * Real.log P.γ₁) / Real.log P.γ₂ := by
    field_simp; ring
  rw [heq]; linarith

/-- **Decrease at successful iterations.** At a successful iteration $k$ of a first-order ARp
run,
$$x_{k+1} = x_k + s_k \qquad \text{and} \qquad f(x_k) - f(x_{k+1}) \ge
  \eta_1\frac{\sigma_k}{(p+1)!}\|s_k\|^{p+1}.$$
The proof specializes `Optimization.IsARRun.sub_ge_of_succ_taylor`. -/
theorem sub_ge_of_success {k : ℕ} (hk : P.η₁ ≤ taylorRatio f p x s k) :
    x (k + 1) = x k + s k ∧
      P.η₁ * (σ k / ((p + 1)! : ℝ) * ‖s k‖ ^ (p + 1)) ≤ f (x k) - f (x (k + 1)) :=
  h.isARRun.sub_ge_of_succ_taylor (fun j _ => not_stop j) (h.step k).decrease hk

/-- At a successful iteration the objective does not increase: $f(x_{k+1}) \le f(x_k)$. -/
theorem le_of_success {k : ℕ} (hk : P.η₁ ≤ taylorRatio f p x s k) :
    f (x (k + 1)) ≤ f (x k) := by
  have h1 := (h.sub_ge_of_success hk).2
  have := h.sigma_pos k
  have := P.η₁_pos
  have : 0 ≤ P.η₁ * (σ k / ((p + 1)! : ℝ) * ‖s k‖ ^ (p + 1)) := by positivity
  linarith

/-- The objective values along a first-order ARp run are nonincreasing: $f(x_j) \le f(x_i)$ for
$i \le j$. -/
theorem objective_antitone : Antitone fun k => f (x k) := by
  refine antitone_nat_of_succ_le fun k => ?_
  by_cases hk : P.η₁ ≤ taylorRatio f p x s k
  · exact h.le_of_success hk
  · rw [h.eq_of_not_success (not_le.1 hk)]

/-- **The decrease bound of §6** of [welzel2025local], used in the proof of Theorem 3.7 there. Let
$f$ be of class $C^p$ with $p \ge 1$ and $\nabla^p f$ $L$-Lipschitz on $E$. At a successful
iteration $k$ of a first-order ARp run, with $R_{\max} = L/p! + \theta + \sigma_{\max}/p!$,
$$f(x_k) - f(x_{k+1}) \ge \eta_1\frac{\sigma_{\min}}{(p+1)!}R_{\max}^{-\frac{p+1}{p}}
  \|\nabla f(x_{k+1})\|^{\frac{p+1}{p}}.$$

It combines `Optimization.IsFirstOrderARpRun.sub_ge_of_success` with the first inequality of
(3.8), `Optimization.IsFirstOrderARpStep.norm_fderiv_add_le`, and the bounds
$\sigma_{\min} \le \sigma_k \le \sigma_{\max}$ of Lemma 2.2. The bound $\sigma_{\max}$ is
`Optimization.arSigmaMax P L`. -/
theorem sub_ge_rpow_norm_fderiv_of_success (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ) {k : ℕ} (hk : P.η₁ ≤ taylorRatio f p x s k) :
    P.η₁ * (P.σmin / ((p + 1)! : ℝ)) *
        (L / p ! + θ + arSigmaMax P L / p !) ^ (-(((p : ℝ) + 1) / p)) *
        ‖fderiv ℝ f (x (k + 1))‖ ^ (((p : ℝ) + 1) / p) ≤
      f (x k) - f (x (k + 1)) := by
  obtain ⟨heq, hdec⟩ := h.sub_ge_of_success hk
  obtain ⟨hmin, hmax⟩ := h.sigma_le hf hL k
  have hstep := h.step k
  set Rmax := L / p ! + θ + arSigmaMax P L / p ! with hRmax
  set g := ‖fderiv ℝ f (x (k + 1))‖ with hg
  set e := ((p : ℝ) + 1) / p with he
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hL0 := hstep.lipschitz_nonneg hL (mem_univ _) (mem_univ _)
  have hθ := hstep.theta_nonneg
  have hσmax := arSigmaMax_pos P L
  have hRpos : 0 < Rmax := by positivity
  have he0 : 0 ≤ e := by positivity
  have h38 : g ≤ Rmax * ‖s k‖ ^ p := by
    rw [hg, heq]
    refine (hstep.norm_fderiv_add_le convex_univ (fun _ _ => hf.contDiffAt) hp hL (mem_univ _)
      (mem_univ _) (h.sigma_pos k).le).trans ?_
    rw [hRmax]
    gcongr
  have hpow : g ^ e ≤ Rmax ^ e * ‖s k‖ ^ (p + 1) := by
    calc g ^ e ≤ (Rmax * ‖s k‖ ^ p) ^ e := Real.rpow_le_rpow (norm_nonneg _) h38 he0
      _ = Rmax ^ e * ‖s k‖ ^ (p + 1) := by
        rw [Real.mul_rpow hRpos.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
          (norm_nonneg _), he, mul_div_cancel₀ _ hp0.ne', ← Real.rpow_natCast]
        push_cast; ring_nf
  have hs : Rmax ^ (-e) * g ^ e ≤ ‖s k‖ ^ (p + 1) := by
    calc Rmax ^ (-e) * g ^ e ≤ Rmax ^ (-e) * (Rmax ^ e * ‖s k‖ ^ (p + 1)) := by gcongr
      _ = ‖s k‖ ^ (p + 1) := by
        rw [← mul_assoc, ← Real.rpow_add hRpos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hη := P.η₁_pos
  have hmin0 := P.σmin_nonneg
  calc P.η₁ * (P.σmin / ((p + 1)! : ℝ)) * Rmax ^ (-e) * g ^ e
      = P.η₁ * (P.σmin / ((p + 1)! : ℝ) * (Rmax ^ (-e) * g ^ e)) := by ring
    _ ≤ P.η₁ * (σ k / ((p + 1)! : ℝ) * ‖s k‖ ^ (p + 1)) := by
      have : 0 ≤ Rmax ^ (-e) * g ^ e := by positivity
      have := (h.sigma_pos k).le
      gcongr
    _ ≤ f (x k) - f (x (k + 1)) := hdec

/-- **Equation (3.9)** of [welzel2025local]. Let $f$ be of class $C^p$ with $p \ge 1$ and
$\nabla^p f$ $L$-Lipschitz on $E$, let $\mu > 0$ and $q > 1$, and let $f$ be uniformly convex on a
set $K \subseteq E$:
$$f(y) \ge f(z) + \nabla f(z)(y - z) + \frac{\mu}{q}\|y - z\|^q \qquad (y, z \in K).$$
At a successful iteration $k$ of a first-order ARp run with $x_k, x_{k+1} \in K$, with
$R_{\max} = L/p! + \theta + \sigma_{\max}/p!$,
$$\|\nabla f(x_{k+1})\| \le R_{\max}\Bigl(\frac{q}{\mu}\Bigr)^{\frac{p}{q-1}}
  \|\nabla f(x_k)\|^{\frac{p}{q-1}}.$$

The source takes $K = B(x_*, r_q)$. The proof is Lemma 3.3,
`Optimization.IsFirstOrderARpStep.norm_fderiv_add_le_rpow`, with $\sigma_k \le \sigma_{\max}$. -/
theorem norm_fderiv_succ_le (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ) {K : Set E} {μ q : ℝ}
    (hK : UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f) (hμ : 0 < μ) (hq : 1 < q)
    {k : ℕ} (hxk : x k ∈ K) (hxk1 : x (k + 1) ∈ K) (hk : P.η₁ ≤ taylorRatio f p x s k) :
    ‖fderiv ℝ f (x (k + 1))‖ ≤
      (L / p ! + θ + arSigmaMax P L / p !) * (q / μ) ^ ((p : ℝ) / (q - 1)) *
        ‖fderiv ℝ f (x k)‖ ^ ((p : ℝ) / (q - 1)) := by
  have heq := h.eq_add_of_success hk
  have hstep := h.step k
  rw [heq] at hxk1 ⊢
  have h1 := hstep.norm_fderiv_add_le_rpow convex_univ (fun _ _ => hf.contDiffAt) hp hL
    (mem_univ _) (mem_univ _) (h.sigma_pos k).le hK hμ hq hxk hxk1
    (heq ▸ h.le_of_success hk)
  refine h1.trans ?_
  have hθ := hstep.theta_nonneg
  have hL0 := hstep.lipschitz_nonneg hL (mem_univ _) (mem_univ _)
  have hq0 : 0 < q := one_pos.trans hq
  gcongr
  exact (h.sigma_le hf hL k).2

/-- **Equation (3.11)** of [welzel2025local], with "the gradient small enough" made explicit. Let
$f$ be of class $C^p$ with $p \ge 1$ and $\nabla^p f$ $L$-Lipschitz on $E$, let $\mu > 0$ and
$1 < q < p + 1$, let $f$ be uniformly convex on a set $K \subseteq E$ as in
`Optimization.IsFirstOrderARpRun.norm_fderiv_succ_le`, and let $x_* \in K$ minimize $f$ on $K$.
For a first-order ARp run, there is $g_0 > 0$ such that at every successful iteration $k$ with
$x_k, x_{k+1} \in K$ and $\|\nabla f(x_k)\| \le g_0$, with
$R_{\max} = L/p! + \theta + \sigma_{\max}/p!$,
$$f(x_{k+1}) - f(x_*) \le \frac{q-1}{q}\Bigl(\frac{1}{\mu}\Bigr)^{\frac{1}{q-1}}
  \Bigl(\frac{2q}{\mu}\Bigr)^{\frac{p}{q-1}} R_{\max}^{\frac{q}{q-1}}
  \bigl(f(x_k) - f(x_*)\bigr)^{\frac{p}{q-1}}.$$

The source states (3.11) for all large successful $k$ under $\|\nabla f(x_k)\| \to 0$; the
threshold $g_0$ depends only on $L$, $\theta$, the constants $P$, $\mu$, $q$ and $p$. By (3.9),
$\|\nabla f(x_k)\| \le g_0$ gives the smallness condition (3.12) at $x_{k+1}$, and Lemma 3.4,
`Optimization.IsFirstOrderARpStep.sub_le_rpow`, concludes. -/
theorem exists_sub_succ_le (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ) {K : Set E} {μ q : ℝ} {xs : E}
    (hK : UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f) (hμ : 0 < μ) (hq : 1 < q)
    (hqp : q - 1 < p) (hxsK : xs ∈ K) (hmin : IsMinOn f K xs) :
    ∃ g₀ > 0, ∀ k, x k ∈ K → x (k + 1) ∈ K → P.η₁ ≤ taylorRatio f p x s k →
      ‖fderiv ℝ f (x k)‖ ≤ g₀ →
      f (x (k + 1)) - f xs ≤
        (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * (2 * q / μ) ^ ((p : ℝ) / (q - 1)) *
          (L / p ! + θ + arSigmaMax P L / p !) ^ (q / (q - 1)) *
          (f (x k) - f xs) ^ ((p : ℝ) / (q - 1)) := by
  have hstep₀ := h.step 0
  have hθ := hstep₀.theta_nonneg
  have hL0 := hstep₀.lipschitz_nonneg hL (mem_univ _) (mem_univ _)
  have hσmax := arSigmaMax_pos P L
  have hq0 : 0 < q := one_pos.trans hq
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set Rmax := L / p ! + θ + arSigmaMax P L / p ! with hRmax
  have hRpos : 0 < Rmax := by positivity
  set A := Rmax * (q / μ) ^ ((p : ℝ) / (q - 1)) with hA
  set r := (p : ℝ) / (q - 1) with hr
  set e := ((p : ℝ) - q + 1) / p with he
  set c := μ / (2 * q) * Rmax ^ (-(q - 1) / p) with hc
  have hApos : 0 < A := by positivity
  have hr0 : 0 < r := by positivity
  have he0 : 0 < e := div_pos (by linarith) hp0
  have hcpos : 0 < c := by positivity
  set g₀ := (c ^ (1 / e) / A) ^ (1 / r) with hg₀
  have hb : 0 < c ^ (1 / e) / A := by positivity
  refine ⟨g₀, by positivity, fun k hxk hxk1 hk hgk => ?_⟩
  have heq := h.eq_add_of_success hk
  have hstep := h.step k
  have hσk := h.sigma_pos k
  have hσle := (h.sigma_le hf hL k).2
  -- Smallness (3.12) at the new iterate, from (3.9).
  have h39 := h.norm_fderiv_succ_le hf hp hL hK hμ hq hxk hxk1 hk
  have hg₀r : g₀ ^ r = c ^ (1 / e) / A := by
    rw [hg₀, ← Real.rpow_mul hb.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hsmall₀ : ‖fderiv ℝ f (x (k + 1))‖ ^ e ≤ c := by
    have h1 : ‖fderiv ℝ f (x (k + 1))‖ ≤ c ^ (1 / e) :=
      calc ‖fderiv ℝ f (x (k + 1))‖ ≤ A * ‖fderiv ℝ f (x k)‖ ^ r := h39
        _ ≤ A * g₀ ^ r := by gcongr
        _ = c ^ (1 / e) := by rw [hg₀r]; field_simp
    calc ‖fderiv ℝ f (x (k + 1))‖ ^ e ≤ (c ^ (1 / e)) ^ e :=
          Real.rpow_le_rpow (norm_nonneg _) h1 he0.le
      _ = c := by rw [← Real.rpow_mul hcpos.le, one_div_mul_cancel he0.ne', Real.rpow_one]
  have hRk : 0 < L / p ! + θ + σ k / p ! := by positivity
  have hRkle : L / p ! + θ + σ k / p ! ≤ Rmax := by rw [hRmax]; gcongr
  have hsmall : ‖fderiv ℝ f (x k + s k)‖ ^ (((p : ℝ) - q + 1) / p) ≤
      μ / (2 * q) * (L / p ! + θ + σ k / p !) ^ (-(q - 1) / p) := by
    rw [← heq]
    refine hsmall₀.trans ?_
    rw [hc]
    gcongr μ / (2 * q) * ?_
    exact Real.rpow_le_rpow_of_nonpos hRk hRkle (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hp0.le)
  rw [heq] at hxk1 ⊢
  have h310 := hstep.sub_le_rpow convex_univ (fun _ _ => hf.contDiffAt) hp hL (mem_univ _)
    (mem_univ _) hσk.le hK hμ hq hxk hxk1 hxsK hmin hsmall
  refine h310.trans ?_
  have hD : 0 ≤ f (x k) - f xs := sub_nonneg.2 (hmin hxk)
  gcongr

/-! ### Enumerating the successful iterations -/

/-- The iterate does not change between successful iterations: if no iteration $m$ with
$i \le m < j$ is successful, then $x_j = x_i$. -/
theorem eq_of_forall_not_success {i j : ℕ} (hij : i ≤ j)
    (hns : ∀ m, i ≤ m → m < j → taylorRatio f p x s m < P.η₁) : x j = x i :=
  IsARRun.eq_of_forall_not_succ h.isARRun hij (fun _ _ => not_false) hns

omit h in
private theorem infinite_of_frequently
    (hinf : ∃ᶠ k in atTop, P.η₁ ≤ taylorRatio f p x s k) :
    (Set.ofPred fun k => P.η₁ ≤ taylorRatio f p x s k).Infinite :=
  Nat.frequently_atTop_iff_infinite.1 hinf

omit h in
/-- If infinitely many iterations are successful, the $i$-th successful iteration $k_i$ is
successful. -/
theorem success_nth (hinf : ∃ᶠ k in atTop, P.η₁ ≤ taylorRatio f p x s k) (i : ℕ) :
    P.η₁ ≤ taylorRatio f p x s (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i) :=
  Nat.nth_mem_of_infinite (infinite_of_frequently hinf) i

/-- If infinitely many iterations are successful, then $x_k = x_{k_{s_k}}$ for every $k$, where
$k_0 < k_1 < \cdots$ are the successful iterations and $s_k$ is the number of successful
iterations before $k$: the iterate $x_k$ is the iterate at the first successful iteration
$k_i \ge k$. -/
theorem eq_nth_count (hinf : ∃ᶠ k in atTop, P.η₁ ≤ taylorRatio f p x s k) (k : ℕ) :
    x k = x (Nat.nth (fun j => P.η₁ ≤ taylorRatio f p x s j)
      (Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k)) := by
  have hinf' := infinite_of_frequently hinf
  refine (h.eq_of_forall_not_success (Nat.le_nth_count hinf' k) fun m hkm hm => ?_).symm
  by_contra hs
  have he := Nat.nth_count (p := fun j => P.η₁ ≤ taylorRatio f p x s j) (not_lt.1 hs)
  rw [← he, Nat.nth_lt_nth hinf'] at hm
  exact absurd (Nat.count_monotone _ hkm) (not_le.2 hm)

/-- If infinitely many iterations are successful, then $x_{k_0} = x_0$ for the first successful
iteration $k_0$. -/
theorem eq_nth_zero (hinf : ∃ᶠ k in atTop, P.η₁ ≤ taylorRatio f p x s k) :
    x (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) 0) = x 0 := by
  rw [h.eq_nth_count hinf 0, Nat.count_zero]

/-- If infinitely many iterations are successful, then the iterate at the successful iteration
$k_i$ moves to the trial point: $x_{k_i + 1} = x_{k_i} + s_{k_i}$. -/
theorem nth_add_one_eq (hinf : ∃ᶠ k in atTop, P.η₁ ≤ taylorRatio f p x s k) (i : ℕ) :
    x (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i + 1) =
      x (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i) +
        s (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i) :=
  h.eq_add_of_success (success_nth hinf i)

/-- If infinitely many iterations are successful, with $k_0 < k_1 < \cdots$ the successful
iterations, then $x_{k_{i+1}} = x_{k_i + 1}$: the iterates along the successful iterations are
the successive accepted trial points. -/
theorem nth_succ_eq (hinf : ∃ᶠ k in atTop, P.η₁ ≤ taylorRatio f p x s k) (i : ℕ) :
    x (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) (i + 1)) =
      x (Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i + 1) := by
  have hinf' := infinite_of_frequently hinf
  have hlt : Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) i <
      Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) (i + 1) :=
    (Nat.nth_lt_nth hinf').2 i.lt_succ_self
  refine h.eq_of_forall_not_success hlt fun m him hm => ?_
  by_contra hs
  have he := Nat.nth_count (p := fun k => P.η₁ ≤ taylorRatio f p x s k) (not_lt.1 hs)
  rw [← he, Nat.nth_lt_nth hinf'] at hm
  rw [Nat.add_one_le_iff, ← he, Nat.nth_lt_nth hinf'] at him
  omega

end IsFirstOrderARpRun

end Optimization
