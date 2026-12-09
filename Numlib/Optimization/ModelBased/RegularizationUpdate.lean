/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Complexity.ParameterCount

/-!
# The adaptive-regularization parameter update

Adaptive-regularization methods update the regularization parameter $\sigma$ after each iteration
according to the reduction ratio $\rho$ of the iteration. This file formalizes the rule (2.4.4) of
[cartis2022evaluation], which is stated in the same form for AR1, for AR2 (3.3.8) and for ARp
(4.1.16). Let $0 < \eta_1 \le \eta_2 < 1$, $0 < \gamma_1 < 1 < \gamma_2 < \gamma_3$ and
$\sigma_{\min} > 0$. The new parameter $\sigma^+$ satisfies
$$\sigma^+ \in \begin{cases}
  [\max(\sigma_{\min}, \gamma_1 \sigma), \sigma] & \text{if } \rho \ge \eta_2
    \text{ (very successful iteration)}, \\
  [\sigma, \gamma_2 \sigma] & \text{if } \eta_1 \le \rho < \eta_2 \text{ (successful iteration)}, \\
  [\gamma_2 \sigma, \gamma_3 \sigma] & \text{if } \rho < \eta_1 \text{ (unsuccessful iteration)}.
  \end{cases}$$
Some later variants, for example those of Section 5.5 of [cartis2022evaluation], use different
rules, and this file does not cover them, with one exception: the ARC method of
[cartis2011adaptiveI] and [cartis2011adaptiveII] uses the rule (2.5) of [cartis2011adaptiveII],
$$\sigma^+ \in \begin{cases}
  (0, \sigma] & \text{if } \rho > \eta_2 \text{ (very successful iteration)}, \\
  [\sigma, \gamma_1 \sigma] & \text{if } \eta_1 \le \rho \le \eta_2
    \text{ (successful iteration)}, \\
  [\gamma_1 \sigma, \gamma_2 \sigma] & \text{if } \rho < \eta_1
    \text{ (unsuccessful iteration)},
  \end{cases}$$
with $1 < \gamma_1 \le \gamma_2$. It differs from (2.4.4) in three ways: the very successful
case is $\rho > \eta_2$ (strict), the weight may decrease arbitrarily at a very successful
iteration (there is no floor $\max(\sigma_{\min}, \gamma_1 \sigma)$), and the factors are named
$\gamma_1 \le \gamma_2$ instead of $\gamma_2 \le \gamma_3$. Neither rule implies the other: at
$\rho = \eta_2$, the rule (2.5) forbids a decrease of $\sigma$, which (2.4.4) requires. The
complexity analysis of [cartis2011adaptiveII] bounds the decrease at very successful iterations
separately, by $\sigma_{k+1} \ge \gamma_3 \sigma_k$ with $\gamma_3 \in (0, 1]$ (condition
(2.10)), or by a lower bound $\sigma_k \ge \sigma_{\min}$ (condition (2.11)).

The rule leaves a choice, so it is a predicate on $(\sigma, \sigma^+)$. Its consequences are shared
by all chapters: the parameters stay positive and at least $\sigma_{\min}$; they stay below
$\max(\sigma_0, \gamma_3 \bar\sigma)$ when $\sigma_k \ge \bar\sigma$ forces a very successful
iteration; and the number of iterations is bounded in terms of the number of successful iterations.
Each result also holds when some iterations leave $\sigma$ unchanged, as the accuracy-improving
iterations of Chapter 13 of [cartis2022evaluation] do.

## Main definitions

* `Optimization.ARUpdate`: $\sigma'$ is an admissible successor of $\sigma$ under the rule (2.4.4)
  after an iteration with ratio $\rho$.

* `Optimization.ARCUpdate`: $\sigma'$ is an admissible successor of $\sigma$ under the rule (2.5)
  of [cartis2011adaptiveII].

## Main results

* `Optimization.pos_of_arUpdate`: the parameters $\sigma_k$ stay positive.
* `Optimization.le_sigma_of_arUpdate`: the parameters stay at least $\sigma_{\min}$.
* `Optimization.sigma_le_max_of_arUpdate`: if $\sigma_k \ge \bar\sigma$ forces a very successful
  iteration, then $\sigma_k \le \max(\sigma_0, \gamma_3 \bar\sigma)$. This is the mechanism of
  Lemmas 2.4.2, 3.3.2 and 4.1.2 of [cartis2022evaluation].
* `Optimization.pos_of_arUpdate_of_neutral` and `Optimization.sigma_le_max_of_arUpdate_of_neutral`:
  the same statements when some iterations leave $\sigma$ unchanged. The statements without
  unchanged iterations are special cases.
* `Optimization.succ_le_of_arUpdate` and `Optimization.le_of_arUpdate`: the number of iterations is
  bounded in terms of the number of successful iterations, as in Lemma 2.4.1 of
  [cartis2022evaluation].
* `Optimization.ARCUpdate.bounds`: the elementary consequences of the rule (2.5).
* `Optimization.card_failureSet_le_of_arcUpdate` and
  `Optimization.card_failureSet_le_of_arcUpdate_of_sigmaMin`: the bounds (2.13) and (2.14) of
  Theorem 2.1 of [cartis2011adaptiveII] on the number of unsuccessful iterations, with the bound
  on $\sigma$ required also at iteration $j + 1$.

## Implementation notes

* Each hypothesis on the constants $\eta_i$, $\gamma_i$ and $\sigma_{\min}$ appears only in the
  results that use it.
* A sequence of parameters is a function `σ : ℕ → ℝ`, and the ratios are `ρ : ℕ → ℝ`.
-/

namespace Optimization

/-- The **adaptive-regularization update** (2.4.4) of [cartis2022evaluation]: $\sigma'$ is an
admissible successor of the regularization parameter $\sigma$ after an iteration with reduction
ratio $\rho$. That is,
* if $\rho \ge \eta_2$, then $\max(\sigma_{\min}, \gamma_1 \sigma) \le \sigma' \le \sigma$;
* if $\eta_1 \le \rho < \eta_2$, then $\sigma \le \sigma' \le \gamma_2 \sigma$;
* if $\rho < \eta_1$, then $\gamma_2 \sigma \le \sigma' \le \gamma_3 \sigma$.

The structure puts no conditions on the constants. In Lean, $\sigma_{\min}$ is `σmin`. -/
structure ARUpdate (η₁ η₂ γ₁ γ₂ γ₃ σmin ρ σ σ' : ℝ) : Prop where
  /-- At a very successful iteration ($\rho \ge \eta_2$), $\max(\sigma_{\min}, \gamma_1 \sigma) \le
  \sigma' \le \sigma$. -/
  very_successful : η₂ ≤ ρ → max σmin (γ₁ * σ) ≤ σ' ∧ σ' ≤ σ
  /-- At a successful iteration ($\eta_1 \le \rho < \eta_2$),
  $\sigma \le \sigma' \le \gamma_2 \sigma$. -/
  successful : η₁ ≤ ρ → ρ < η₂ → σ ≤ σ' ∧ σ' ≤ γ₂ * σ
  /-- At an unsuccessful iteration ($\rho < \eta_1$), $\gamma_2 \sigma \le \sigma' \le \gamma_3
  \sigma$. -/
  unsuccessful : ρ < η₁ → γ₂ * σ ≤ σ' ∧ σ' ≤ γ₃ * σ

namespace ARUpdate

variable {η₁ η₂ γ₁ γ₂ γ₃ σmin ρ σ σ' : ℝ} (h : ARUpdate η₁ η₂ γ₁ γ₂ γ₃ σmin ρ σ σ')
include h

/-- At a very successful iteration ($\rho \ge \eta_2$), the parameter does not increase:
$\sigma' \le \sigma$. -/
theorem le_of_very_successful (hρ : η₂ ≤ ρ) : σ' ≤ σ := (h.very_successful hρ).2

/-- At a very successful iteration ($\rho \ge \eta_2$), the new parameter is at least
$\sigma_{\min}$. -/
theorem sigmaMin_le_of_very_successful (hρ : η₂ ≤ ρ) : σmin ≤ σ' :=
  (le_max_left _ _).trans (h.very_successful hρ).1

/-- At a successful iteration ($\rho \ge \eta_1$), the parameter decreases at most by the factor
$\gamma_1$: if $\gamma_1 \le 1$ and $\sigma \ge 0$, then $\gamma_1 \sigma \le \sigma'$. -/
theorem mul_le_of_le (hρ : η₁ ≤ ρ) (hγ₁ : γ₁ ≤ 1) (hσ : 0 ≤ σ) : γ₁ * σ ≤ σ' := by
  by_cases h2 : η₂ ≤ ρ
  · exact (le_max_right _ _).trans (h.very_successful h2).1
  · exact (mul_le_of_le_one_left hσ hγ₁).trans (h.successful hρ (not_le.1 h2)).1

/-- At an unsuccessful iteration ($\rho < \eta_1$), the parameter increases at least by the factor
$\gamma_2$: $\gamma_2 \sigma \le \sigma'$. -/
theorem mul_le_of_lt (hρ : ρ < η₁) : γ₂ * σ ≤ σ' := (h.unsuccessful hρ).1

/-- At an iteration that is not very successful ($\rho < \eta_2$), the parameter does not decrease:
if $\gamma_2 \ge 1$ and $\sigma \ge 0$, then $\sigma \le \sigma'$. -/
theorem le_of_lt (hρ : ρ < η₂) (hγ₂ : 1 ≤ γ₂) (hσ : 0 ≤ σ) : σ ≤ σ' := by
  by_cases h1 : η₁ ≤ ρ
  · exact (h.successful h1 hρ).1
  · exact (le_mul_of_one_le_left hσ hγ₂).trans (h.mul_le_of_lt (not_le.1 h1))

/-- The parameter increases at most by the factor $\gamma_3$: if $\gamma_2 \le \gamma_3$,
$\gamma_3 \ge 1$ and $\sigma \ge 0$, then $\sigma' \le \gamma_3 \sigma$. -/
theorem le_mul (hγ₂₃ : γ₂ ≤ γ₃) (hγ₃ : 1 ≤ γ₃) (hσ : 0 ≤ σ) : σ' ≤ γ₃ * σ := by
  by_cases h1 : η₁ ≤ ρ
  · by_cases h2 : η₂ ≤ ρ
    · exact (h.le_of_very_successful h2).trans (le_mul_of_one_le_left hσ hγ₃)
    · exact (h.successful h1 (not_le.1 h2)).2.trans (mul_le_mul_of_nonneg_right hγ₂₃ hσ)
  · exact (h.unsuccessful (not_le.1 h1)).2

/-- The update preserves positivity: if $\gamma_1 > 0$, $\gamma_2 > 0$ and $\sigma > 0$, then
$\sigma' > 0$. -/
theorem pos (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hσ : 0 < σ) : 0 < σ' := by
  by_cases h1 : η₁ ≤ ρ
  · by_cases h2 : η₂ ≤ ρ
    · exact (mul_pos hγ₁ hσ).trans_le ((le_max_right _ _).trans (h.very_successful h2).1)
    · exact hσ.trans_le (h.successful h1 (not_le.1 h2)).1
  · exact (mul_pos hγ₂ hσ).trans_le (h.mul_le_of_lt (not_le.1 h1))

/-- The update preserves the lower bound $\sigma_{\min}$: if $\sigma_{\min} \ge 0$, $\gamma_2 \ge 1$
and $\sigma \ge \sigma_{\min}$, then $\sigma' \ge \sigma_{\min}$. -/
theorem sigmaMin_le (hmin : 0 ≤ σmin) (hγ₂ : 1 ≤ γ₂) (hσ : σmin ≤ σ) : σmin ≤ σ' := by
  by_cases h2 : η₂ ≤ ρ
  · exact h.sigmaMin_le_of_very_successful h2
  · exact hσ.trans (h.le_of_lt (not_le.1 h2) hγ₂ (hmin.trans hσ))

end ARUpdate

section sequence

variable {η₁ η₂ γ₁ γ₂ γ₃ σmin σbar σmax : ℝ} {ρ σ : ℕ → ℝ} {k K : ℕ}

/-- Let $\gamma_1 > 0$, $\gamma_2 > 0$ and $\sigma_0 > 0$. Suppose that for every $k < K$, either
$\sigma_{k+1} = \sigma_k$ or $\sigma_{k+1}$ is an admissible successor of $\sigma_k$ under the
update (2.4.4) with ratio $\rho_k$. Then $\sigma_k > 0$ for all $k \le K$. -/
theorem pos_of_arUpdate_of_neutral (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hσ0 : 0 < σ 0)
    (h : ∀ k < K, σ (k + 1) = σ k ∨ ARUpdate η₁ η₂ γ₁ γ₂ γ₃ σmin (ρ k) (σ k) (σ (k + 1))) :
    ∀ k ≤ K, 0 < σ k := by
  intro k
  induction k with
  | zero => exact fun _ => hσ0
  | succ k ih =>
    intro hk
    rcases h k hk with he | hu
    · rw [he]; exact ih (Nat.le_of_succ_le hk)
    · exact hu.pos hγ₁ hγ₂ (ih (Nat.le_of_succ_le hk))

/-- Let $\gamma_1 > 0$, $\gamma_2 > 0$ and $\sigma_0 > 0$. If $\sigma_{k+1}$ is an admissible
successor of $\sigma_k$ under the update (2.4.4) with ratio $\rho_k$ for every $k < K$, then
$\sigma_k > 0$ for all $k \le K$. -/
theorem pos_of_arUpdate (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hσ0 : 0 < σ 0)
    (h : ∀ k < K, ARUpdate η₁ η₂ γ₁ γ₂ γ₃ σmin (ρ k) (σ k) (σ (k + 1))) :
    ∀ k ≤ K, 0 < σ k :=
  pos_of_arUpdate_of_neutral hγ₁ hγ₂ hσ0 fun k hk => Or.inr (h k hk)

/-- The regularization parameters stay at least $\sigma_{\min}$. Let $\sigma_{\min} \ge 0$,
$\gamma_2 \ge 1$ and $\sigma_0 \ge \sigma_{\min}$. If $\sigma_{k+1}$ is an admissible successor
of $\sigma_k$ under the update (2.4.4) with ratio $\rho_k$ for every $k < K$, then
$$\sigma_k \ge \sigma_{\min} \quad \text{for all } k \le K.$$

This is the argument in the proof of Lemma 3.3.4 of [cartis2022evaluation]. -/
theorem le_sigma_of_arUpdate (hmin : 0 ≤ σmin) (hγ₂ : 1 ≤ γ₂) (h0 : σmin ≤ σ 0)
    (h : ∀ k < K, ARUpdate η₁ η₂ γ₁ γ₂ γ₃ σmin (ρ k) (σ k) (σ (k + 1))) :
    ∀ k ≤ K, σmin ≤ σ k := by
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih => exact fun hk => (h k hk).sigmaMin_le hmin hγ₂ (ih (Nat.le_of_succ_le hk))

/-- **Upper bound on the regularization parameter, with unchanged iterations.** Let $\gamma_1 > 0$,
$\gamma_2 > 0$, $\gamma_2 \le \gamma_3$, $\gamma_3 \ge 1$ and $\sigma_0 > 0$, and let
$\bar\sigma \in \mathbb{R}$. Suppose that every iteration $k < K$ either leaves the parameter
unchanged, $\sigma_{k+1} = \sigma_k$, or satisfies the update (2.4.4) with ratio $\rho_k$ and is
very successful ($\rho_k \ge \eta_2$) whenever $\sigma_k \ge \bar\sigma$. Then
$$\sigma_k \le \max(\sigma_0, \gamma_3 \bar\sigma) \quad \text{for all } k \le K.$$

This is the mechanism of the bound on $\sigma_k$ for the methods ARqpIDA and ARqpEDA, in Lemmas
13.1.14 and 13.3.5 of [cartis2022evaluation]. The iterations that leave $\sigma$ unchanged are
the accuracy-improving iterations of these methods. -/
theorem sigma_le_max_of_arUpdate_of_neutral (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₂₃ : γ₂ ≤ γ₃)
    (hγ₃ : 1 ≤ γ₃) (hσ0 : 0 < σ 0)
    (h : ∀ k < K, σ (k + 1) = σ k ∨
      (ARUpdate η₁ η₂ γ₁ γ₂ γ₃ σmin (ρ k) (σ k) (σ (k + 1)) ∧ (σbar ≤ σ k → η₂ ≤ ρ k))) :
    ∀ k ≤ K, σ k ≤ max (σ 0) (γ₃ * σbar) := by
  have hpos := pos_of_arUpdate_of_neutral hγ₁ hγ₂ hσ0 fun k hk => (h k hk).imp id And.left
  intro k
  induction k with
  | zero => exact fun _ => le_max_left _ _
  | succ k ih =>
    intro hk
    have hkK : k < K := hk
    rcases h k hkK with he | ⟨hu, hforce⟩
    · rw [he]; exact ih hkK.le
    by_cases hbar : σbar ≤ σ k
    · exact (hu.le_of_very_successful (hforce hbar)).trans (ih hkK.le)
    · calc σ (k + 1) ≤ γ₃ * σ k := hu.le_mul hγ₂₃ hγ₃ (hpos k hkK.le).le
        _ ≤ γ₃ * σbar := mul_le_mul_of_nonneg_left (not_le.1 hbar).le (zero_le_one.trans hγ₃)
        _ ≤ max (σ 0) (γ₃ * σbar) := le_max_right _ _

/-- **Upper bound on the regularization parameter.** Let $\gamma_1 > 0$, $\gamma_2 > 0$,
$\gamma_2 \le \gamma_3$, $\gamma_3 \ge 1$ and $\sigma_0 > 0$, and let
$\bar\sigma \in \mathbb{R}$. Suppose that $\sigma_{k+1}$ is an admissible successor of
$\sigma_k$ under the update (2.4.4) with ratio $\rho_k$ for every $k < K$, and that every
iteration $k < K$ with $\sigma_k \ge \bar\sigma$ is very successful ($\rho_k \ge \eta_2$). Then
$$\sigma_k \le \max(\sigma_0, \gamma_3 \bar\sigma) \quad \text{for all } k \le K.$$

This is the mechanism of Lemmas 2.4.2, 3.3.2 and 4.1.2 of [cartis2022evaluation]. It is the
special case of `Optimization.sigma_le_max_of_arUpdate_of_neutral` without unchanged iterations. -/
theorem sigma_le_max_of_arUpdate (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₂₃ : γ₂ ≤ γ₃)
    (hγ₃ : 1 ≤ γ₃) (hσ0 : 0 < σ 0)
    (h : ∀ k < K, ARUpdate η₁ η₂ γ₁ γ₂ γ₃ σmin (ρ k) (σ k) (σ (k + 1)))
    (hforce : ∀ k < K, σbar ≤ σ k → η₂ ≤ ρ k) :
    ∀ k ≤ K, σ k ≤ max (σ 0) (γ₃ * σbar) :=
  sigma_le_max_of_arUpdate_of_neutral hγ₁ hγ₂ hγ₂₃ hγ₃ hσ0 fun k hk =>
    Or.inr ⟨h k hk, hforce k hk⟩

/-- **Lemma 2.4.1** of [cartis2022evaluation] for the update (2.4.4), with $k + 1$ updates. Let
$\mathcal{S}_k = \{ j \le k : \rho_j \ge \eta_1 \}$ be the set of successful iterations up to
$k$. Let $0 < \gamma_1 \le 1 < \gamma_2$ and $\sigma_0 > 0$. Suppose that $\sigma_{j+1}$ is an
admissible successor of $\sigma_j$ under the update (2.4.4) with ratio $\rho_j$ for every
$j \le k$, and that $\sigma_{k+1} \le \sigma_{\max}$. Then
$$k + 1 \le |\mathcal{S}_k| \left(1 + \frac{|\log \gamma_1|}{\log \gamma_2}\right) +
  \frac{1}{\log \gamma_2} \log \frac{\sigma_{\max}}{\sigma_0}.$$

The set $\mathcal{S}_k$ is `Optimization.successSet (fun j => η₁ ≤ ρ j) k`, and $\sigma_{\max}$
is `σmax`. -/
theorem succ_le_of_arUpdate (hγ₁ : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1) (hγ₂ : 1 < γ₂) (hσ0 : 0 < σ 0)
    (h : ∀ j ≤ k, ARUpdate η₁ η₂ γ₁ γ₂ γ₃ σmin (ρ j) (σ j) (σ (j + 1)))
    (hmax : σ (k + 1) ≤ σmax) :
    (k + 1 : ℝ) ≤
      (successSet (fun j => η₁ ≤ ρ j) k).card * (1 + |Real.log γ₁| / Real.log γ₂) +
        Real.log (σmax / σ 0) / Real.log γ₂ := by
  have hpos := pos_of_arUpdate (K := k + 1) hγ₁ (zero_lt_one.trans hγ₂) hσ0
    fun j hj => h j (Nat.lt_succ_iff.1 hj)
  exact succ_le_card_successSet_of_lower_ratio hσ0 hγ₁ hγ₁1 hγ₂
    (fun j hj hs => (h j hj).mul_le_of_le hs hγ₁1 (hpos j (hj.trans k.le_succ)).le)
    (fun j hj hs => (h j hj).mul_le_of_lt (not_le.1 hs)) hmax

/-- **Lemma 2.4.1** of [cartis2022evaluation], bound (2.4.8), with the indexing of the source. Let
$\mathcal{S}_k = \{ j \le k : \rho_j \ge \eta_1 \}$. Let $0 < \gamma_1 \le 1 < \gamma_2$ and
$\sigma_0 > 0$. Suppose that $\sigma_{j+1}$ is an admissible successor of $\sigma_j$ under the
update (2.4.4) with ratio $\rho_j$ for every $j < k$, and that $\sigma_k \le \sigma_{\max}$.
Then
$$k \le |\mathcal{S}_k| \left(1 + \frac{|\log \gamma_1|}{\log \gamma_2}\right) + \frac{1}{\log
  \gamma_2} \log \frac{\sigma_{\max}}{\sigma_0}.$$

The set $\mathcal{S}_k$ is `Optimization.successSet (fun j => η₁ ≤ ρ j) k`. Its index range
$\{0, \dots, k\}$ includes $k$, so $|\mathcal{S}_k|$ counts iteration $k$ when
$\rho_k \ge \eta_1$, although the hypotheses do not use the update at $k$. -/
theorem le_of_arUpdate (hγ₁ : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1) (hγ₂ : 1 < γ₂) (hσ0 : 0 < σ 0)
    (h : ∀ j < k, ARUpdate η₁ η₂ γ₁ γ₂ γ₃ σmin (ρ j) (σ j) (σ (j + 1)))
    (hmax : σ k ≤ σmax) :
    (k : ℝ) ≤
      (successSet (fun j => η₁ ≤ ρ j) k).card * (1 + |Real.log γ₁| / Real.log γ₂) +
        Real.log (σmax / σ 0) / Real.log γ₂ := by
  have hpos := pos_of_arUpdate hγ₁ (zero_lt_one.trans hγ₂) hσ0 h
  exact le_card_successSet_of_lower_ratio hσ0 hγ₁ hγ₁1 hγ₂
    (fun j hj hs => (h j hj).mul_le_of_le hs hγ₁1 (hpos j hj.le).le)
    (fun j hj hs => (h j hj).mul_le_of_lt (not_le.1 hs)) hmax

end sequence

/-! ### The update of the ARC method

The ARC method of [cartis2011adaptiveI] and [cartis2011adaptiveII] uses the rule (2.5) of
[cartis2011adaptiveII], which differs from (2.4.4) of [cartis2022evaluation]. -/

/-- The **weight update (2.5) of the ARC method** of [cartis2011adaptiveI] and
[cartis2011adaptiveII]: $\sigma'$ is an admissible successor of the weight $\sigma$ after an
iteration with reduction ratio $\rho$ if
* $0 < \sigma' \le \sigma$ when $\rho > \eta_2$ (very successful iteration);
* $\sigma \le \sigma' \le \gamma_1\sigma$ when $\eta_1 \le \rho \le \eta_2$ (successful iteration);
* $\gamma_1\sigma \le \sigma' \le \gamma_2\sigma$ when $\rho < \eta_1$ (unsuccessful iteration).

The structure puts no conditions on the constants. The source assumes
$0 < \eta_1 \le \eta_2 < 1$ and $1 < \gamma_1 \le \gamma_2$. Compared with
`Optimization.ARUpdate`, the very successful case is $\rho > \eta_2$ (strict), the weight may
decrease arbitrarily there, and the factors $\gamma_1 \le \gamma_2$ play the roles of
$\gamma_2 \le \gamma_3$ there. -/
structure ARCUpdate (η₁ η₂ γ₁ γ₂ ρ σ σ' : ℝ) : Prop where
  /-- At a very successful iteration ($\rho > \eta_2$), $0 < \sigma' \le \sigma$. -/
  very_successful : η₂ < ρ → 0 < σ' ∧ σ' ≤ σ
  /-- At a successful iteration ($\eta_1 \le \rho \le \eta_2$),
  $\sigma \le \sigma' \le \gamma_1\sigma$. -/
  successful : η₁ ≤ ρ → ρ ≤ η₂ → σ ≤ σ' ∧ σ' ≤ γ₁ * σ
  /-- At an unsuccessful iteration ($\rho < \eta_1$),
  $\gamma_1\sigma \le \sigma' \le \gamma_2\sigma$. -/
  unsuccessful : ρ < η₁ → γ₁ * σ ≤ σ' ∧ σ' ≤ γ₂ * σ

namespace ARCUpdate

variable {η₁ η₂ γ₁ γ₂ ρ σ σ' : ℝ} (h : ARCUpdate η₁ η₂ γ₁ γ₂ ρ σ σ')
include h

/-- At a very successful iteration of the update (2.5) ($\rho > \eta_2$), the weight does not
increase: $\sigma' \le \sigma$. -/
theorem le_of_very_successful (hρ : η₂ < ρ) : σ' ≤ σ := (h.very_successful hρ).2

/-- At an unsuccessful iteration of the update (2.5) ($\rho < \eta_1$), the weight increases at
least by the factor $\gamma_1$: $\gamma_1 \sigma \le \sigma'$. -/
theorem mul_le_of_lt (hρ : ρ < η₁) : γ₁ * σ ≤ σ' := (h.unsuccessful hρ).1

/-- At an iteration of the update (2.5) that is not very successful ($\rho \le \eta_2$), the weight
does not decrease: if $\gamma_1 \ge 1$ and $\sigma \ge 0$, then $\sigma \le \sigma'$. -/
theorem le_of_le_of_le (hρ : ρ ≤ η₂) (hγ₁ : 1 ≤ γ₁) (hσ : 0 ≤ σ) : σ ≤ σ' := by
  by_cases h1 : η₁ ≤ ρ
  · exact (h.successful h1 hρ).1
  · exact (le_mul_of_one_le_left hσ hγ₁).trans (h.mul_le_of_lt (not_le.1 h1))

/-- The update (2.5) preserves positivity: if $\gamma_1 > 0$ and $\sigma > 0$, then
$\sigma' > 0$. -/
theorem pos (hγ₁ : 0 < γ₁) (hσ : 0 < σ) : 0 < σ' := by
  by_cases h2 : η₂ < ρ
  · exact (h.very_successful h2).1
  by_cases h1 : η₁ ≤ ρ
  · exact hσ.trans_le (h.successful h1 (not_lt.1 h2)).1
  · exact (mul_pos hγ₁ hσ).trans_le (h.mul_le_of_lt (not_le.1 h1))

/-- The update (2.5) increases the weight at most by the factor $\gamma_2$: if
$1 \le \gamma_1 \le \gamma_2$ and $\sigma \ge 0$, then $\sigma' \le \gamma_2 \sigma$. -/
theorem le_mul (hγ₁ : 1 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hσ : 0 ≤ σ) : σ' ≤ γ₂ * σ := by
  by_cases h2 : η₂ < ρ
  · exact (h.le_of_very_successful h2).trans (le_mul_of_one_le_left hσ (hγ₁.trans hγ))
  by_cases h1 : η₁ ≤ ρ
  · exact (h.successful h1 (not_lt.1 h2)).2.trans (mul_le_mul_of_nonneg_right hγ hσ)
  · exact (h.unsuccessful (not_le.1 h1)).2

/-- At a successful iteration of the update (2.5) ($\rho \ge \eta_1$) that satisfies the
condition (2.10) of [cartis2011adaptiveII] if it is very successful, the weight decreases at
most by the factor $\gamma_3$. Precisely, let $\gamma_3 \le 1$ and $\sigma \ge 0$, and suppose
that $\gamma_3 \sigma \le \sigma'$ if $\rho > \eta_2$. Then $\gamma_3 \sigma \le \sigma'$. -/
theorem mul_le_of_le {γ₃ : ℝ} (hρ : η₁ ≤ ρ) (hγ₃ : γ₃ ≤ 1) (hσ : 0 ≤ σ)
    (hvs : η₂ < ρ → γ₃ * σ ≤ σ') : γ₃ * σ ≤ σ' := by
  by_cases h2 : η₂ < ρ
  · exact hvs h2
  · exact (mul_le_of_le_one_left hσ hγ₃).trans (h.successful hρ (not_lt.1 h2)).1

/-- Elementary consequences of the ARC update (2.5) of [cartis2011adaptiveII]. Let
$\sigma > 0$ and $1 \le \gamma_1 \le \gamma_2$, and let $\sigma'$ be an
admissible successor of $\sigma$ after an iteration with ratio $\rho$. Then
* $\sigma' > 0$ and $\sigma' \le \gamma_2\sigma$;
* if $\rho < \eta_1$, then $\gamma_1\sigma \le \sigma'$;
* if $\rho \le \eta_2$, then $\sigma \le \sigma'$;
* if $\rho > \eta_2$, then $\sigma' \le \sigma$.

No relation between $\eta_1$ and $\eta_2$ is needed. The parts are also
`Optimization.ARCUpdate.pos`, `Optimization.ARCUpdate.le_mul`,
`Optimization.ARCUpdate.mul_le_of_lt`, `Optimization.ARCUpdate.le_of_le_of_le` and
`Optimization.ARCUpdate.le_of_very_successful`. -/
theorem bounds (hσ : 0 < σ) (hγ₁ : 1 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    0 < σ' ∧ σ' ≤ γ₂ * σ ∧ (ρ < η₁ → γ₁ * σ ≤ σ') ∧ (ρ ≤ η₂ → σ ≤ σ') ∧
      (η₂ < ρ → σ' ≤ σ) :=
  ⟨h.pos (zero_lt_one.trans_le hγ₁) hσ, h.le_mul hγ₁ hγ hσ.le, h.mul_le_of_lt,
    fun hρ => h.le_of_le_of_le hρ hγ₁ hσ.le, h.le_of_very_successful⟩

end ARCUpdate

/-- Let $\gamma_1 > 0$ and $\sigma_0 > 0$. If $\sigma_{k+1}$ is an admissible successor of
$\sigma_k$ under the ARC update (2.5) of [cartis2011adaptiveII] with ratio $\rho_k$ for every
$k < K$, then $\sigma_k > 0$ for all $k \le K$. -/
theorem pos_of_arcUpdate {η₁ η₂ γ₁ γ₂ : ℝ} {ρ σ : ℕ → ℝ} {K : ℕ} (hγ₁ : 0 < γ₁) (hσ0 : 0 < σ 0)
    (h : ∀ k < K, ARCUpdate η₁ η₂ γ₁ γ₂ (ρ k) (σ k) (σ (k + 1))) :
    ∀ k ≤ K, 0 < σ k := by
  intro k
  induction k with
  | zero => exact fun _ => hσ0
  | succ k ih => exact fun hk => (h k hk).pos hγ₁ (ih (Nat.le_of_succ_le hk))

/-- **Counting unsuccessful iterations**, Theorem 2.1 of [cartis2011adaptiveII], bound (2.13). Let
$\sigma_0 > 0$, $\gamma_1 > 1$ and $\gamma_3 \in (0, 1]$, and let $j \in \mathbb{N}$. Suppose
that for every $k \le j$, $\sigma_{k+1}$ is an admissible successor of $\sigma_k$ under the update
(2.5) with ratio $\rho_k$, and that (2.10) holds: $\gamma_3\sigma_k \le \sigma_{k+1}$ if
$\rho_k > \eta_2$. Let $\mathcal{S}_j = \{k \le j : \rho_k \ge \eta_1\}$ and
$\mathcal{U}_j = \{k \le j : \rho_k < \eta_1\}$. If $\sigma_{j+1} \le \bar\sigma$, then
$$|\mathcal{U}_j| \le -\frac{\log\gamma_3}{\log\gamma_1}|\mathcal{S}_j|
  + \frac{1}{\log\gamma_1}\log\frac{\bar\sigma}{\sigma_0}.$$

The source assumes $\sigma_k \le \bar\sigma$ for $k \le j$ only, but its product bound (2.15)
bounds $\sigma_{j+1}$, not $\sigma_j$: the hypothesis here is on $\sigma_{j+1}$. The ceiling of
(2.13) is dropped, which gives a stronger bound. The sets $\mathcal{S}_j$ and $\mathcal{U}_j$ are
`Optimization.successSet (fun k => η₁ ≤ ρ k) j` and `Optimization.failureSet (fun k => η₁ ≤ ρ k) j`.
The proof specializes `Optimization.card_fail_le_of_lower_ratio`. -/
theorem card_failureSet_le_of_arcUpdate {η₁ η₂ γ₁ γ₂ γ₃ σbar : ℝ} {ρ σ : ℕ → ℝ} {j : ℕ}
    (hσ0 : 0 < σ 0) (hγ₁ : 1 < γ₁) (hγ₃ : 0 < γ₃) (hγ₃1 : γ₃ ≤ 1)
    (hupd : ∀ k ≤ j, ARCUpdate η₁ η₂ γ₁ γ₂ (ρ k) (σ k) (σ (k + 1)))
    (hvs : ∀ k ≤ j, η₂ < ρ k → γ₃ * σ k ≤ σ (k + 1)) (hmax : σ (j + 1) ≤ σbar) :
    ((failureSet (fun k => η₁ ≤ ρ k) j).card : ℝ) ≤
      -(Real.log γ₃ / Real.log γ₁) * (successSet (fun k => η₁ ≤ ρ k) j).card +
        Real.log (σbar / σ 0) / Real.log γ₁ := by
  have hpos := pos_of_arcUpdate (K := j + 1) (zero_lt_one.trans hγ₁) hσ0
    fun k hk => hupd k (Nat.lt_succ_iff.1 hk)
  have h := card_fail_le_of_lower_ratio (succ := fun k => η₁ ≤ ρ k)
    (fail := fun k => ¬ η₁ ≤ ρ k) hσ0 hγ₃ hγ₃1 hγ₁
    (fun k hk hs => (hupd k hk).mul_le_of_le hs hγ₃1 (hpos k (hk.trans j.le_succ)).le (hvs k hk))
    (fun k hk hs => (hupd k hk).mul_le_of_lt (not_le.1 hs)) (fun k _ h1 h2 => absurd h1 h2) hmax
  rw [abs_of_nonpos (Real.log_nonpos hγ₃.le hγ₃1)] at h
  rw [neg_div, mul_comm] at h
  exact h

/-- **Counting unsuccessful iterations with a lower bound on the weights**, Theorem 2.1 of
[cartis2011adaptiveII], bound (2.14). Let $\sigma_{\min} > 0$, $\gamma_1 > 1$ and
$j \in \mathbb{N}$. Suppose that for every $k \le j$, $\sigma_{k+1}$ is an admissible successor
of $\sigma_k$ under the update (2.5) with ratio $\rho_k$, and that
$\sigma_{\min} \le \sigma_k \le \bar\sigma$ for all $k \le j + 1$. Then, with $\mathcal{S}_j$ and
$\mathcal{U}_j$ as in `Optimization.card_failureSet_le_of_arcUpdate`,
$$|\mathcal{U}_j| \le (|\mathcal{S}_j| + 1)\,\frac{1}{\log\gamma_1}
  \log\frac{\bar\sigma}{\sigma_{\min}}.$$

The source assumes the bounds for $k \le j$ only. The bounds at $k = j + 1$ are needed for the
reason given in `Optimization.card_failureSet_le_of_arcUpdate`. The ceiling of (2.14) is
dropped. The proof applies `Optimization.card_failureSet_le_of_arcUpdate` with
$\gamma_3 = \sigma_{\min}/\bar\sigma$. -/
theorem card_failureSet_le_of_arcUpdate_of_sigmaMin {η₁ η₂ γ₁ γ₂ σmin σbar : ℝ}
    {ρ σ : ℕ → ℝ} {j : ℕ} (hσmin : 0 < σmin) (hγ₁ : 1 < γ₁)
    (hupd : ∀ k ≤ j, ARCUpdate η₁ η₂ γ₁ γ₂ (ρ k) (σ k) (σ (k + 1)))
    (hlow : ∀ k ≤ j + 1, σmin ≤ σ k) (hup : ∀ k ≤ j + 1, σ k ≤ σbar) :
    ((failureSet (fun k => η₁ ≤ ρ k) j).card : ℝ) ≤
      ((successSet (fun k => η₁ ≤ ρ k) j).card + 1) * (Real.log (σbar / σmin) / Real.log γ₁) := by
  have h0 : σmin ≤ σ 0 := hlow 0 (Nat.zero_le _)
  have hσ0 : 0 < σ 0 := hσmin.trans_le h0
  have hbar : σmin ≤ σbar := h0.trans (hup 0 (Nat.zero_le _))
  have hbar0 : 0 < σbar := hσmin.trans_le hbar
  have hγ₃ : 0 < σmin / σbar := div_pos hσmin hbar0
  have hγ₃1 : σmin / σbar ≤ 1 := (div_le_one hbar0).2 hbar
  have h := card_failureSet_le_of_arcUpdate hσ0 hγ₁ hγ₃ hγ₃1 hupd (fun k hk _ => by
      have h1 := hlow (k + 1) (Nat.succ_le_succ hk)
      have h2 := hup k (hk.trans j.le_succ)
      rw [div_mul_eq_mul_div, div_le_iff₀ hbar0]
      nlinarith) (hup (j + 1) le_rfl)
  have hlog : 0 < Real.log γ₁ := Real.log_pos hγ₁
  have e1 : -Real.log (σmin / σbar) = Real.log (σbar / σmin) := by
    rw [← Real.log_inv, inv_div]
  have e2 : Real.log (σbar / σ 0) ≤ Real.log (σbar / σmin) :=
    Real.log_le_log (div_pos hbar0 hσ0) (div_le_div_of_nonneg_left hbar0.le hσmin h0)
  have e3 : Real.log (σbar / σ 0) / Real.log γ₁ ≤ Real.log (σbar / σmin) / Real.log γ₁ :=
    div_le_div_of_nonneg_right e2 hlog.le
  rw [← neg_div, e1] at h
  nlinarith

end Optimization
