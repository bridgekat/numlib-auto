/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.CubicRegularization
import NumlibSurface.Papers.CartisGouldTointPartII.Section01

set_option linter.style.longLine false in
/-!
# Cartis, Gould and Toint, Part II, Section 2: A cubic regularisation framework for unconstrained minimization

This module formalizes §2 of [cartis2011adaptiveII]: the method ARC (Algorithm 2.1) for minimizing
$f \in C^1(\mathbb{R}^n)$ and two counting results for its iterations. At iteration $k$, ARC
computes a step $s_k$ whose cubic model value (1.2) is at most that of the Cauchy point
(2.2)–(2.3), computes the ratio $\rho_k$ (2.4) of the actual to the predicted decrease, accepts
$x_k + s_k$ when $\rho_k \ge \eta_1$, and updates the weight $\sigma_k$ by (2.5). Theorem 2.1 bounds
the number of unsuccessful iterations by the number of successful ones when the weights stay
bounded, and Theorem 2.2 bounds the number of successful iterations with a uniform model decrease
$\alpha\epsilon^p$ by $\lceil\kappa_p\epsilon^{-p}\rceil$.

The run, the ratio and the update are `Optimization.IsARCRun`, `Optimization.arcRatio` and
`Optimization.ARCUpdate` of `Numlib.Optimization.ModelBased.CubicRegularization` and
`Numlib.Optimization.ModelBased.RegularizationUpdate`, which also supply the proofs. The
implication (2.7) is proved in §3 as `CartisGouldTointPartII.eq_2_7`, since it rests on Lemma 3.1.

## Main definitions

* AF.1 (2.1), `CartisGouldTointPartII.AssumptionAF1`: $f \in C^1(\mathbb{R}^n)$.
* (2.2)–(2.3), `CartisGouldTointPartII.cauchyCondition`: the step does at least as well on the
  model as a Cauchy point.
* Algorithm 2.1, `CartisGouldTointPartII.algorithm_2_1`: a run of ARC whose steps satisfy the
  Cauchy condition.
* (2.6), `CartisGouldTointPartII.eq_2_6`: the model decreases, $m_k(s_k) < f(x_k)$.
* (2.8), `CartisGouldTointPartII.successfulSet`: the successful iterations before termination.
* (2.10), `CartisGouldTointPartII.eq_2_10`: $\sigma_{k+1} \ge \gamma_3\sigma_k$ on very
  successful iterations before termination.
* (2.11), `CartisGouldTointPartII.eq_2_11`: $\sigma_k \ge \sigma_{\min} > 0$.
* (2.16), `CartisGouldTointPartII.eq_2_16`: the successful iterations with $F_k > \epsilon$.

## Main results

* Theorem 2.1, `CartisGouldTointPartII.counterexample_2_1`: the printed bounds (2.13) and (2.14)
  fail.
* Theorem 2.1, `CartisGouldTointPartII.counterexample_2_1_of_run`: they fail at $j = 0$ in every
  run of ARC whose iteration $0$ is unsuccessful.
* Theorem 2.1, `CartisGouldTointPartII.theorem_2_1_of_le_succ`: the bound (2.13) on
  $|\mathcal{U}_j|$ when $\sigma_k \le \bar\sigma$ for $k \le j + 1$.
* Theorem 2.1, `CartisGouldTointPartII.theorem_2_1_sigmaMin_of_le_succ`: under (2.11), (2.10)
  holds with $\gamma_3 = \sigma_{\min}/\bar\sigma$, and the bound (2.14) on $|\mathcal{U}_j|$.
* Theorem 2.2, `CartisGouldTointPartII.theorem_2_2`:
  $|\mathcal{S}_o| \le \lceil\kappa_p\epsilon^{-p}\rceil$ when
  $f(x_k) - m_k(s_k) \ge \alpha\epsilon^p$ on $\mathcal{S}_o$.

## Conventions

* A run terminates at the first iteration $k$ at which (2.6) fails. Iteration $k$ is *reached* if
  (2.6) holds at all $j < k$, and it is *before termination* if (2.6) holds at all $j \le k$.
* The sets (2.9) are `Optimization.successSet (fun k => P.η₁ ≤ ρ k) j` ($\mathcal{S}_j$) and
  `Optimization.failureSet (fun k => P.η₁ ≤ ρ k) j` ($\mathcal{U}_j$), with
  $\rho_k$ = `Optimization.arcRatio f (B k) (σ k) (x k) (s k)` for a run.
* The constants $\gamma_1, \gamma_2, \eta_1, \eta_2, \sigma_0$ of Algorithm 2.1 form
  `P : Optimization.ARCParams`.

## Implementation notes

* Powers $\epsilon^p$ with real $p$ are `Real.rpow`. The ceiling in Theorem 2.1 is `Int.ceil`, the
  one in Theorem 2.2 is `Nat.ceil`. Both theorems also have a form without the ceiling:
  `CartisGouldTointPartII.theorem_2_1_of_le_succ_real`,
  `CartisGouldTointPartII.theorem_2_1_sigmaMin_of_le_succ_real` and
  `CartisGouldTointPartII.theorem_2_2_real`.
* The lemmas `CartisGouldTointPartII.algorithm_2_1.cauchyCondition`,
  `CartisGouldTointPartII.algorithm_2_1.arcUpdate`, `CartisGouldTointPartII.algorithm_2_1.x_succ`
  and `CartisGouldTointPartII.algorithm_2_1.sigma_pos` give the steps of a run.

## Deviations from the source

* **Theorem 2.1** (correction). The hypothesis (2.12), $\sigma_k \le \bar\sigma$ for $k \le j$,
  does not imply (2.13) or (2.14), since the proof bounds $\sigma_{j+1}$; the library also assumes
  $\sigma_{j+1} \le \bar\sigma$. See `CartisGouldTointPartII.counterexample_2_1`,
  `CartisGouldTointPartII.counterexample_2_1_of_run`,
  `CartisGouldTointPartII.theorem_2_1_of_le_succ` and
  `CartisGouldTointPartII.theorem_2_1_sigmaMin_of_le_succ`.
* **Theorem 2.1** (generalization). The bounds hold for all real sequences $\rho_k, \sigma_k$ that
  satisfy the update (2.5) for $k \le j$, and (2.13) does not need $\bar\sigma > 0$.
* **(2.10)** (reading). The condition is required only at iterations before termination.
* **(2.16)** (generalization). $F_k$ and $\epsilon$ are any real numbers, not only
  $F_k \ge 0$ and $\epsilon > 0$.
* **Theorem 2.2** (reading). "$\{f(x_k)\}$ bounded below" is read as $f(x_k) \ge f_{\mathrm{low}}$
  at every reached iteration.
-/

open scoped RealInnerProductSpace
open Optimization

namespace CartisGouldTointPartII

variable {n : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Assumption AF.1** (2.1) of [cartis2011adaptiveII]. A function
$f : \mathbb{R}^n \to \mathbb{R}$ satisfies **AF.1** if $f \in C^1(\mathbb{R}^n)$, that is, $f$ is
continuously differentiable. -/
def AssumptionAF1 (f : 𝔼 → ℝ) : Prop := ContDiff ℝ 1 f

/-- A function that satisfies AF.1 of [cartis2011adaptiveII] is differentiable. -/
theorem AssumptionAF1.differentiable {f : 𝔼 → ℝ} (hf : AssumptionAF1 f) : Differentiable ℝ f :=
  ContDiff.differentiable hf one_ne_zero

/-- **Equations (2.2)–(2.3)** of [cartis2011adaptiveII]. Let $f : \mathbb{R}^n \to \mathbb{R}$,
$x \in \mathbb{R}^n$, $B$ a linear operator on $\mathbb{R}^n$, $\sigma \in \mathbb{R}$, and let
$m$ be the cubic model (1.2) of $f$ at $x$ with $B$ and $\sigma$. A step $s$ satisfies the
**Cauchy condition** if
$$m(s) \le m(s^C) \quad (2.2)$$
for a Cauchy point $s^C = -\alpha^C g$ with
$\alpha^C \in \operatorname{arg\,min}_{\alpha \ge 0} m(-\alpha g)$ (2.3), where $g = \nabla f(x)$.

The Cauchy points are the vectors satisfying
`Subproblem.IsRegCauchyStep (gradient f x) B σ 3`. All Cauchy points have the same
model value, so "a" Cauchy point is the same as "the" Cauchy point of the source. -/
def cauchyCondition (f : 𝔼 → ℝ) (x : 𝔼) (B : 𝔼 →L[ℝ] 𝔼) (σ : ℝ) (s : 𝔼) : Prop :=
  ∃ sC, Subproblem.IsRegCauchyStep (gradient f x) B σ 3 sC ∧
    cubicModel f x B σ s ≤ cubicModel f x B σ sC

/-- **Algorithm 2.1** of [cartis2011adaptiveII] (ARC). Let $f : \mathbb{R}^n \to \mathbb{R}$ and let
$P$ hold constants $\gamma_2 \ge \gamma_1 > 1$, $1 > \eta_2 \ge \eta_1 > 0$ and $\sigma_0 > 0$.
Sequences of iterates $x_k$, steps $s_k$, weights $\sigma_k$ and symmetric operators $B_k$ form a
**run of ARC** if the first weight is $\sigma_0$ and, with $m_k$ the cubic model (1.2) at $x_k$
with $B_k$ and $\sigma_k$:
1. at every reached iteration $k$, the step $s_k$ satisfies the Cauchy condition (2.2);
2. at every iteration $k$ before termination, with $\rho_k$ the ratio (2.4),
   $x_{k+1} = x_k + s_k$ if $\rho_k \ge \eta_1$ and $x_{k+1} = x_k$ otherwise (Step 3);
3. and $\sigma_{k+1}$ satisfies the update (2.5): $\sigma_{k+1} \in (0, \sigma_k]$ if
   $\rho_k > \eta_2$, $\sigma_{k+1} \in [\sigma_k, \gamma_1\sigma_k]$ if
   $\eta_1 \le \rho_k \le \eta_2$, and $\sigma_{k+1} \in [\gamma_1\sigma_k, \gamma_2\sigma_k]$
   otherwise (Step 4).

The run terminates at the first $k$ with $m_k(s_k) \ge f(x_k)$, the convention of the source
after (2.7): iteration $k$ is reached if (2.6) holds at all $j < k$, and it is before termination
if (2.6) holds at all $j \le k$. The definition is `Optimization.IsARCRun` with the Step-1
condition `CartisGouldTointPartII.cauchyCondition`; the ratio is `Optimization.arcRatio` and the
update is `Optimization.ARCUpdate`. -/
def algorithm_2_1 (f : 𝔼 → ℝ) (P : ARCParams) (x s : ℕ → 𝔼) (σ : ℕ → ℝ)
    (B : ℕ → 𝔼 →L[ℝ] 𝔼) : Prop :=
  IsARCRun P f (fun k => cauchyCondition f (x k) (B k) (σ k) (s k)) x s σ B

/-- **Condition (2.6)** of [cartis2011adaptiveII]. For sequences $x_k, s_k, \sigma_k, B_k$ and
$k \in \mathbb{N}$, **(2.6) holds at $k$** if $m_k(s_k) < f(x_k)$, where $m_k$ is the cubic model
(1.2) at $x_k$ with $B_k$ and $\sigma_k$. It makes the ratio (2.4) well defined.

Iteration $k$ is reached when `∀ j < k, CartisGouldTointPartII.eq_2_6 f x s σ B j`. -/
def eq_2_6 (f : 𝔼 → ℝ) (x s : ℕ → 𝔼) (σ : ℕ → ℝ) (B : ℕ → 𝔼 →L[ℝ] 𝔼) (k : ℕ) : Prop :=
  cubicModel f (x k) (B k) (σ k) (s k) < f (x k)

section API

variable {f : 𝔼 → ℝ} {P : ARCParams} {x s : ℕ → 𝔼} {σ : ℕ → ℝ} {B : ℕ → 𝔼 →L[ℝ] 𝔼} {k : ℕ}

/-- Condition (2.6) of [cartis2011adaptiveII] at iteration $k$ is the condition
$m_k(s_k) < f(x_k)$ for the backbone model `Optimization.arcModel`. -/
theorem eq_2_6_iff : eq_2_6 f x s σ B k ↔ arcModel f (B k) (σ k) (x k) (s k) < f (x k) := by
  rw [eq_2_6, cubicModel_eq_arcModel]

/-- The Cauchy condition (2.2) of [cartis2011adaptiveII] holds if and only if
$m^R(s) \le m^R(s^C)$ for a Cauchy step $s^C$ of the regularized model $m^R$ =
`Subproblem.regModel (gradient f x) B σ 3`. -/
theorem cauchyCondition_iff {xk sk : 𝔼} {Bk : 𝔼 →L[ℝ] 𝔼} {σk : ℝ} :
    cauchyCondition f xk Bk σk sk ↔ ∃ sC, Subproblem.IsRegCauchyStep (gradient f xk) Bk σk 3 sC ∧
      Subproblem.regModel (gradient f xk) Bk σk 3 sk ≤
        Subproblem.regModel (gradient f xk) Bk σk 3 sC := by
  simp only [cauchyCondition, cubicModel_eq_add_regModel, add_le_add_iff_left]

/-- A run of Algorithm 2.1 of [cartis2011adaptiveII] is a run `Optimization.IsARCRun` whose Step-1
condition is the Cauchy condition (2.2). -/
theorem algorithm_2_1.isARCRun (h : algorithm_2_1 f P x s σ B) :
    IsARCRun P f (fun k => cauchyCondition f (x k) (B k) (σ k) (s k)) x s σ B := h

/-- In a run of Algorithm 2.1 of [cartis2011adaptiveII], the step of every reached iteration $k$
(that is, (2.6) holds at all $j < k$) satisfies the Cauchy condition (2.2). -/
theorem algorithm_2_1.cauchyCondition (h : algorithm_2_1 f P x s σ B)
    (hk : ∀ j < k, CartisGouldTointPartII.eq_2_6 f x s σ B j) :
    cauchyCondition f (x k) (B k) (σ k) (s k) :=
  h.step k fun j hj => eq_2_6_iff.1 (hk j hj)

/-- In a run of Algorithm 2.1 of [cartis2011adaptiveII], if (2.6) holds at all $j \le k$, then
$\sigma_{k+1}$ is obtained from $\sigma_k$ by the update (2.5) with the ratio $\rho_k$ of (2.4). -/
theorem algorithm_2_1.arcUpdate (h : algorithm_2_1 f P x s σ B)
    (hk : ∀ j ≤ k, CartisGouldTointPartII.eq_2_6 f x s σ B j) :
    ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (arcRatio f (B k) (σ k) (x k) (s k)) (σ k) (σ (k + 1)) :=
  h.isARCRun.update fun j hj => eq_2_6_iff.1 (hk j hj)

/-- In a run of Algorithm 2.1 of [cartis2011adaptiveII], if (2.6) holds at all $j \le k$, then the
iterate $x_{k+1}$ is $x_k + s_k$ if $\rho_k \ge \eta_1$ and $x_k$ otherwise (Step 3). -/
theorem algorithm_2_1.x_succ (h : algorithm_2_1 f P x s σ B)
    (hk : ∀ j ≤ k, CartisGouldTointPartII.eq_2_6 f x s σ B j) :
    x (k + 1) = if P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k) then x k + s k else x k :=
  (h.isARCRun.accept_of_forall_le fun j hj => eq_2_6_iff.1 (hk j hj)).1

/-- In a run of Algorithm 2.1 of [cartis2011adaptiveII], if (2.6) holds at all $j < K$, then
$\sigma_k > 0$ for all $k \le K$. -/
theorem algorithm_2_1.sigma_pos (h : algorithm_2_1 f P x s σ B) {K : ℕ}
    (hK : ∀ j < K, CartisGouldTointPartII.eq_2_6 f x s σ B j) : ∀ k ≤ K, 0 < σ k :=
  IsARCRun.sigma_pos h fun j hj => eq_2_6_iff.1 (hK j hj)

end API

/-- **The set (2.8)** of [cartis2011adaptiveII]. For a run of ARC, the set of **successful
iterations** is
$$\mathcal{S} = \{k \ge 0 : (2.6) \text{ holds at all } j \le k \text{ and } \rho_k \ge \eta_1\},$$
where $\rho_k$ is the ratio (2.4), `Optimization.arcRatio f (B k) (σ k) (x k) (s k)`. It contains
the successful and the very successful iterations of (2.5).

The condition on (2.6) restricts $\mathcal{S}$ to the iterations before termination, which are the
iterations of the source. -/
def successfulSet (f : 𝔼 → ℝ) (P : ARCParams) (x s : ℕ → 𝔼) (σ : ℕ → ℝ)
    (B : ℕ → 𝔼 →L[ℝ] 𝔼) : Set ℕ :=
  {k | (∀ j ≤ k, eq_2_6 f x s σ B j) ∧ P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)}

/-- An iteration $k$ is in the set (2.8) of [cartis2011adaptiveII] if and only if (2.6) holds at
all $j \le k$ and $\rho_k \ge \eta_1$. -/
theorem mem_successfulSet {f : 𝔼 → ℝ} {P : ARCParams} {x s : ℕ → 𝔼} {σ : ℕ → ℝ}
    {B : ℕ → 𝔼 →L[ℝ] 𝔼} {k : ℕ} :
    k ∈ successfulSet f P x s σ B ↔
      (∀ j ≤ k, eq_2_6 f x s σ B j) ∧ P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k) :=
  Iff.rfl

/-- **Condition (2.10)** of [cartis2011adaptiveII]. For a run of ARC and $\gamma_3 \in \mathbb{R}$,
**(2.10) holds with $\gamma_3$** if $\gamma_3 \in (0, 1]$ and
$$\sigma_{k+1} \ge \gamma_3 \sigma_k$$
at every very successful iteration $k$ before termination, that is, whenever (2.6) holds at all
$i \le k$ and $\rho_k > \eta_2$.

**Reading.** The source imposes (2.10) on the very successful iterations of the algorithm, which
are iterations before termination; a run does not constrain the weights after termination.

The ratio $\rho_k$ is `Optimization.arcRatio f (B k) (σ k) (x k) (s k)`. -/
def eq_2_10 (f : 𝔼 → ℝ) (P : ARCParams) (x s : ℕ → 𝔼) (σ : ℕ → ℝ) (B : ℕ → 𝔼 →L[ℝ] 𝔼)
    (γ₃ : ℝ) : Prop :=
  0 < γ₃ ∧ γ₃ ≤ 1 ∧ ∀ k, (∀ i ≤ k, eq_2_6 f x s σ B i) →
    P.η₂ < arcRatio f (B k) (σ k) (x k) (s k) → γ₃ * σ k ≤ σ (k + 1)

/-- **Condition (2.11)** of [cartis2011adaptiveII]. A sequence of weights $\sigma_k$ satisfies
**(2.11) with $\sigma_{\min}$** if $\sigma_{\min} > 0$ and $\sigma_k \ge \sigma_{\min}$ for all
$k \ge 0$. -/
def eq_2_11 (σmin : ℝ) (σ : ℕ → ℝ) : Prop := 0 < σmin ∧ ∀ k, σmin ≤ σ k

/-- If iteration $0$ is unsuccessful, then $|\mathcal{S}_0| = 0$ and $|\mathcal{U}_0| = 1$. -/
private theorem card_successSet_zero_and_card_failureSet_zero {succ : ℕ → Prop} (h : ¬ succ 0) :
    (successSet succ 0).card = 0 ∧ (failureSet succ 0).card = 1 := by
  have h1 := successSet_zero_of_not_succ h
  have h2 := card_successSet_add_card_failureSet (succ := succ) (k := 0)
  rw [h1, Finset.card_empty, zero_add] at h2
  exact ⟨by rw [h1, Finset.card_empty], h2⟩

/-- **Theorem 2.1** of [cartis2011adaptiveII], counterexample to (2.13) and (2.14) as printed. For
all constants $P$ of ARC and every $\gamma_3 \in \mathbb{R}$, there are sequences $\rho_k$,
$\sigma_k$ and numbers $\bar\sigma > 0$, $\sigma_{\min}$ such that $\sigma_0$ is the initial weight
of $P$, $\sigma_{k+1}$ satisfies the update (2.5) with ratio $\rho_k$ for all $k$,
$\rho_k > \eta_2 \Rightarrow \gamma_3\sigma_k \le \sigma_{k+1}$ for all $k$ (2.10),
$\sigma_k \le \bar\sigma$ for all $k \le j = 0$ (2.12), and (2.11) holds with $\sigma_{\min}$, but
$$|\mathcal{U}_0| > \Bigl\lceil -\frac{\log\gamma_3}{\log\gamma_1}|\mathcal{S}_0| +
  \frac{1}{\log\gamma_1}\log\frac{\bar\sigma}{\sigma_0}\Bigr\rceil \quad (\text{against } (2.13))$$
and
$$|\mathcal{U}_0| > \Bigl\lceil (|\mathcal{S}_0| + 1)\frac{1}{\log\gamma_1}
  \log\frac{\bar\sigma}{\sigma_{\min}}\Bigr\rceil \quad (\text{against } (2.14)).$$

**Correction.** The proof of the source derives (2.15),
$\sigma_0\gamma_3^{|\mathcal{S}_j|}\gamma_1^{|\mathcal{U}_j|} \le \sigma_j$, but the product runs
over the updates of iterations $0, \dots, j$ and bounds $\sigma_{j+1}$. Here $\rho_k = 0$,
$\sigma_k = \gamma_1^k\sigma_0$ and $\bar\sigma = \sigma_{\min} = \sigma_0$: iteration $0$ is
unsuccessful, so $|\mathcal{U}_0| = 1$ and $|\mathcal{S}_0| = 0$, while both right-hand sides are
$\lceil 0 \rceil = 0$. The same happens in every run of ARC whose iteration $0$ is unsuccessful,
see `CartisGouldTointPartII.counterexample_2_1_of_run`. The corrected statements are
`CartisGouldTointPartII.theorem_2_1_of_le_succ` and
`CartisGouldTointPartII.theorem_2_1_sigmaMin_of_le_succ`.

The sets (2.9) are `Optimization.successSet` and `Optimization.failureSet` of
`fun k => P.η₁ ≤ ρ k`, and the inequalities are between integers. -/
theorem counterexample_2_1 (P : ARCParams) (γ₃ : ℝ) :
    ∃ (ρ σ : ℕ → ℝ) (σbar σmin : ℝ), σ 0 = P.σ₀ ∧
      (∀ k, ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (ρ k) (σ k) (σ (k + 1))) ∧
      (∀ k, P.η₂ < ρ k → γ₃ * σ k ≤ σ (k + 1)) ∧ 0 < σbar ∧ (∀ k ≤ 0, σ k ≤ σbar) ∧
      eq_2_11 σmin σ ∧
      ¬ (((failureSet (fun k => P.η₁ ≤ ρ k) 0).card : ℤ) ≤
        ⌈-(Real.log γ₃ / Real.log P.γ₁) * (successSet (fun k => P.η₁ ≤ ρ k) 0).card +
          1 / Real.log P.γ₁ * Real.log (σbar / σ 0)⌉) ∧
      ¬ (((failureSet (fun k => P.η₁ ≤ ρ k) 0).card : ℤ) ≤
        ⌈((successSet (fun k => P.η₁ ≤ ρ k) 0).card + 1) * (1 / Real.log P.γ₁) *
          Real.log (σbar / σmin)⌉) := by
  have hη₂ : ¬ P.η₂ < 0 := not_lt.2 (P.η₁_pos.le.trans P.η₁_le_η₂)
  have hη₁ : ¬ P.η₁ ≤ 0 := not_le.2 P.η₁_pos
  obtain ⟨hS, hU⟩ := card_successSet_zero_and_card_failureSet_zero
    (succ := fun _ : ℕ => P.η₁ ≤ 0) hη₁
  refine ⟨fun _ => 0, fun k => P.γ₁ ^ k * P.σ₀, P.σ₀, P.σ₀, by simp, fun k => ?_,
    fun k hk => absurd hk hη₂, P.σ₀_pos, fun k hk => ?_,
    ⟨P.σ₀_pos, fun k => le_mul_of_one_le_left P.σ₀_pos.le (one_le_pow₀ P.one_le_γ₁)⟩, ?_, ?_⟩
  · have hpos : 0 < P.γ₁ ^ k * P.σ₀ := mul_pos (pow_pos P.γ₁_pos k) P.σ₀_pos
    refine ⟨fun h => absurd h hη₂, fun h => absurd h hη₁, fun _ => ⟨le_of_eq (by ring), ?_⟩⟩
    calc P.γ₁ ^ (k + 1) * P.σ₀ = P.γ₁ * (P.γ₁ ^ k * P.σ₀) := by ring
      _ ≤ P.γ₂ * (P.γ₁ ^ k * P.σ₀) := mul_le_mul_of_nonneg_right P.γ₁_le_γ₂ hpos.le
  · obtain rfl : k = 0 := by omega
    simp
  · simp only [hS, hU, pow_zero, one_mul, div_self P.σ₀_pos.ne', Real.log_one]
    norm_num
  · simp only [hS, hU, div_self P.σ₀_pos.ne', Real.log_one]
    norm_num

/-- **Theorem 2.1** of [cartis2011adaptiveII], counterexample to (2.13) and (2.14) as printed, for
runs of ARC. Let $x_k, s_k, \sigma_k, B_k$ be a run of ARC (Algorithm 2.1) for
$f : \mathbb{R}^n \to \mathbb{R}$ whose iteration $0$ is unsuccessful, $\rho_0 < \eta_1$, and let
$\gamma_3 \in \mathbb{R}$. Then, with $j = 0$,
$\bar\sigma = \sigma_{\min} = \sigma_0$, the hypotheses of Theorem 2.1 hold up to $j$: (2.10)
holds at all $k \le j$ (vacuously), $\sigma_k \le \bar\sigma$ (2.12) and
$\sigma_k \ge \sigma_{\min}$ for all $k \le j$; but
$$|\mathcal{U}_0| > \Bigl\lceil -\frac{\log\gamma_3}{\log\gamma_1}|\mathcal{S}_0| +
  \frac{1}{\log\gamma_1}\log\frac{\bar\sigma}{\sigma_0}\Bigr\rceil
  \quad\text{and}\quad
  |\mathcal{U}_0| > \Bigl\lceil (|\mathcal{S}_0| + 1)\frac{1}{\log\gamma_1}
  \log\frac{\bar\sigma}{\sigma_{\min}}\Bigr\rceil.$$

**Correction.** Such runs exist: for instance, if $g_0 \ne 0$, $s_0$ is the Cauchy step and
$\sigma_0$ is so small that this step overshoots, so that $f(x_0 + s_0) \ge f(x_0)$, then
$\rho_0 \le 0 < \eta_1$. In every such run the printed (2.13) and (2.14) fail at $j = 0$, since
both right-hand sides are $\lceil 0 \rceil = 0$ while $|\mathcal{U}_0| = 1$. The printed proof
uses (2.11) only for $k \le j$, which is the form stated here; for a sequence satisfying (2.11)
at all $k$ see `CartisGouldTointPartII.counterexample_2_1`.

The ratio $\rho_k$ is `Optimization.arcRatio f (B k) (σ k) (x k) (s k)`, the sets (2.9) are
`Optimization.successSet` and `Optimization.failureSet` of `fun k => P.η₁ ≤ ρ k`, and the
inequalities are between integers. -/
theorem counterexample_2_1_of_run {f : 𝔼 → ℝ} {P : ARCParams} {x s : ℕ → 𝔼} {σ : ℕ → ℝ}
    {B : ℕ → 𝔼 →L[ℝ] 𝔼} (h : algorithm_2_1 f P x s σ B)
    (hρ : arcRatio f (B 0) (σ 0) (x 0) (s 0) < P.η₁) (γ₃ : ℝ) :
    (∀ k ≤ 0, P.η₂ < arcRatio f (B k) (σ k) (x k) (s k) → γ₃ * σ k ≤ σ (k + 1)) ∧
      (∀ k ≤ 0, σ k ≤ P.σ₀) ∧ (∀ k ≤ 0, P.σ₀ ≤ σ k) ∧
      ¬ (((failureSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) 0).card : ℤ) ≤
        ⌈-(Real.log γ₃ / Real.log P.γ₁) *
            (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) 0).card +
          1 / Real.log P.γ₁ * Real.log (P.σ₀ / σ 0)⌉) ∧
      ¬ (((failureSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) 0).card : ℤ) ≤
        ⌈((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) 0).card + 1) *
          (1 / Real.log P.γ₁) * Real.log (P.σ₀ / P.σ₀)⌉) := by
  have hσ0 := h.isARCRun.sigma_zero
  obtain ⟨hS, hU⟩ := card_successSet_zero_and_card_failureSet_zero
    (succ := fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) (not_le.2 hρ)
  refine ⟨fun k hk hv => ?_, fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩
  · obtain rfl : k = 0 := by omega
    linarith [P.η₁_le_η₂]
  · obtain rfl : k = 0 := by omega
    exact hσ0.le
  · obtain rfl : k = 0 := by omega
    exact hσ0.ge
  · simp only [hS, hU, hσ0, div_self P.σ₀_pos.ne', Real.log_one]
    norm_num
  · simp only [hS, hU, div_self P.σ₀_pos.ne', Real.log_one]
    norm_num

/-- Theorem 2.1 of [cartis2011adaptiveII], (2.13), corrected and without the ceiling. Let $P$ be the
constants of ARC, $\rho_k, \sigma_k$ real sequences with $\sigma_0$ the initial weight of $P$,
$j \in \mathbb{N}$ and $\gamma_3 \in (0, 1]$. If, for all $k \le j$, $\sigma_{k+1}$ satisfies the
update (2.5) with ratio $\rho_k$ and $\rho_k > \eta_2 \Rightarrow \gamma_3\sigma_k \le
\sigma_{k+1}$, and if $\sigma_{j+1} \le \bar\sigma$, then
$$|\mathcal{U}_j| \le -\frac{\log\gamma_3}{\log\gamma_1}|\mathcal{S}_j| +
  \frac{1}{\log\gamma_1}\log\frac{\bar\sigma}{\sigma_0}.$$ -/
theorem theorem_2_1_of_le_succ_real (P : ARCParams) {ρ σ : ℕ → ℝ} (hσ0 : σ 0 = P.σ₀) {j : ℕ}
    {γ₃ σbar : ℝ} (hγ₃ : 0 < γ₃) (hγ₃1 : γ₃ ≤ 1)
    (hupd : ∀ k ≤ j, ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (ρ k) (σ k) (σ (k + 1)))
    (h210 : ∀ k ≤ j, P.η₂ < ρ k → γ₃ * σ k ≤ σ (k + 1)) (hmax : σ (j + 1) ≤ σbar) :
    ((failureSet (fun k => P.η₁ ≤ ρ k) j).card : ℝ) ≤
      -(Real.log γ₃ / Real.log P.γ₁) * (successSet (fun k => P.η₁ ≤ ρ k) j).card +
        Real.log (σbar / P.σ₀) / Real.log P.γ₁ := by
  have hσ0' : 0 < σ 0 := hσ0 ▸ P.σ₀_pos
  have := card_failureSet_le_of_arcUpdate hσ0' P.one_lt_γ₁ hγ₃ hγ₃1 hupd h210 hmax
  rwa [hσ0] at this

/-- **Theorem 2.1** of [cartis2011adaptiveII], (2.13). Let $P$ be the constants of ARC,
$\rho_k, \sigma_k$ real sequences with $\sigma_0$ the initial weight of $P$, $j \in \mathbb{N}$,
$\gamma_3 \in (0, 1]$ and $\bar\sigma \in \mathbb{R}$. Suppose that for all $k \le j$ the weight
$\sigma_{k+1}$ satisfies the update (2.5) with ratio $\rho_k$, and
$\sigma_{k+1} \ge \gamma_3\sigma_k$ if $\rho_k > \eta_2$ (2.10). If $\sigma_k \le \bar\sigma$ for
all $k \le j + 1$, then
$$|\mathcal{U}_j| \le \Bigl\lceil -\frac{\log\gamma_3}{\log\gamma_1}|\mathcal{S}_j| +
  \frac{1}{\log\gamma_1}\log\frac{\bar\sigma}{\sigma_0}\Bigr\rceil.$$

**Correction.** The source assumes (2.12), $\sigma_k \le \bar\sigma$, only for $k \le j$, which
does not suffice, see `CartisGouldTointPartII.counterexample_2_1`. Here the bound is also assumed
at $k = j + 1$, which is the bound that the proof uses.

**Generalization.** The statement is about any real sequences satisfying the update (2.5), such
as the ratios `Optimization.arcRatio` and the weights of a run of ARC, and the assumption
$\bar\sigma > 0$ of the source is not needed.

The sets $\mathcal{S}_j$, $\mathcal{U}_j$ of (2.9) are `Optimization.successSet` and
`Optimization.failureSet` of `fun k => P.η₁ ≤ ρ k`, and the inequality is between integers. The
proof specializes `Optimization.card_failureSet_le_of_arcUpdate`. -/
theorem theorem_2_1_of_le_succ (P : ARCParams) {ρ σ : ℕ → ℝ} (hσ0 : σ 0 = P.σ₀) {j : ℕ}
    {γ₃ σbar : ℝ} (hγ₃ : 0 < γ₃) (hγ₃1 : γ₃ ≤ 1)
    (hupd : ∀ k ≤ j, ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (ρ k) (σ k) (σ (k + 1)))
    (h210 : ∀ k ≤ j, P.η₂ < ρ k → γ₃ * σ k ≤ σ (k + 1)) (h212 : ∀ k ≤ j + 1, σ k ≤ σbar) :
    ((failureSet (fun k => P.η₁ ≤ ρ k) j).card : ℤ) ≤
      ⌈-(Real.log γ₃ / Real.log P.γ₁) * (successSet (fun k => P.η₁ ≤ ρ k) j).card +
        1 / Real.log P.γ₁ * Real.log (σbar / P.σ₀)⌉ := by
  have hb := theorem_2_1_of_le_succ_real P hσ0 hγ₃ hγ₃1 hupd h210 (h212 _ le_rfl)
  have h1 : (((failureSet (fun k => P.η₁ ≤ ρ k) j).card : ℤ) : ℝ) ≤
      -(Real.log γ₃ / Real.log P.γ₁) * (successSet (fun k => P.η₁ ≤ ρ k) j).card +
        1 / Real.log P.γ₁ * Real.log (σbar / P.σ₀) := by
    push_cast; exact hb.trans (le_of_eq (by ring))
  exact_mod_cast h1.trans (Int.le_ceil _)

/-- Theorem 2.1 of [cartis2011adaptiveII], (2.14), corrected and without the ceiling. Let $P$ be the
constants of ARC, $\rho_k, \sigma_k$ real sequences, $j \in \mathbb{N}$, $\sigma_{\min} > 0$ and
$\bar\sigma \in \mathbb{R}$. If $\sigma_{k+1}$ satisfies the update (2.5) with ratio $\rho_k$ for
all $k \le j$, and $\sigma_{\min} \le \sigma_k \le \bar\sigma$ for all $k \le j + 1$, then
$$|\mathcal{U}_j| \le (|\mathcal{S}_j| + 1)\,\frac{1}{\log\gamma_1}
  \log\frac{\bar\sigma}{\sigma_{\min}}.$$ -/
theorem theorem_2_1_sigmaMin_of_le_succ_real (P : ARCParams) {ρ σ : ℕ → ℝ} {j : ℕ}
    {σmin σbar : ℝ} (hσmin : 0 < σmin)
    (hupd : ∀ k ≤ j, ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (ρ k) (σ k) (σ (k + 1)))
    (hlow : ∀ k ≤ j + 1, σmin ≤ σ k) (h212 : ∀ k ≤ j + 1, σ k ≤ σbar) :
    ((failureSet (fun k => P.η₁ ≤ ρ k) j).card : ℝ) ≤
      ((successSet (fun k => P.η₁ ≤ ρ k) j).card + 1) *
        (Real.log (σbar / σmin) / Real.log P.γ₁) :=
  card_failureSet_le_of_arcUpdate_of_sigmaMin hσmin P.one_lt_γ₁ hupd hlow h212

/-- **Theorem 2.1** of [cartis2011adaptiveII], (2.14). Let $P$ be the constants of ARC,
$\rho_k, \sigma_k$ real sequences, $j \in \mathbb{N}$, $\sigma_{\min} > 0$ and
$\bar\sigma \in \mathbb{R}$. Suppose that $\sigma_{k+1}$ satisfies the update (2.5) with ratio
$\rho_k$ for all $k \le j$, and $\sigma_{\min} \le \sigma_k \le \bar\sigma$ for all $k \le j + 1$
((2.11) and (2.12)). Then (2.10) holds with $\gamma_3 = \sigma_{\min}/\bar\sigma$, that is,
$0 < \sigma_{\min}/\bar\sigma \le 1$ and
$\rho_k > \eta_2 \Rightarrow \sigma_{k+1} \ge (\sigma_{\min}/\bar\sigma)\sigma_k$ for all
$k \le j$, and
$$|\mathcal{U}_j| \le \Bigl\lceil (|\mathcal{S}_j| + 1)\frac{1}{\log\gamma_1}
  \log\frac{\bar\sigma}{\sigma_{\min}}\Bigr\rceil.$$

**Correction.** The source assumes (2.12) only for $k \le j$, which does not suffice, see
`CartisGouldTointPartII.counterexample_2_1` and `CartisGouldTointPartII.counterexample_2_1_of_run`.
Here both bounds are also assumed at $k = j + 1$. The lower bound is needed only for
$k \le j + 1$, so it follows from (2.11), `CartisGouldTointPartII.eq_2_11 σmin σ`.

**Generalization.** As in `CartisGouldTointPartII.theorem_2_1_of_le_succ`, the sequences are any
sequences satisfying the update (2.5), and $\sigma_0$ need not be the initial weight of $P$.

The sets of (2.9) are `Optimization.successSet` and `Optimization.failureSet` of
`fun k => P.η₁ ≤ ρ k`, and the inequality is between integers. The proof specializes
`Optimization.card_failureSet_le_of_arcUpdate_of_sigmaMin`. -/
theorem theorem_2_1_sigmaMin_of_le_succ (P : ARCParams) {ρ σ : ℕ → ℝ} {j : ℕ}
    {σmin σbar : ℝ} (hσmin : 0 < σmin)
    (hupd : ∀ k ≤ j, ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (ρ k) (σ k) (σ (k + 1)))
    (hlow : ∀ k ≤ j + 1, σmin ≤ σ k) (h212 : ∀ k ≤ j + 1, σ k ≤ σbar) :
    (0 < σmin / σbar ∧ σmin / σbar ≤ 1 ∧ ∀ k ≤ j, P.η₂ < ρ k → σmin / σbar * σ k ≤ σ (k + 1)) ∧
      ((failureSet (fun k => P.η₁ ≤ ρ k) j).card : ℤ) ≤
        ⌈((successSet (fun k => P.η₁ ≤ ρ k) j).card + 1) * (1 / Real.log P.γ₁) *
          Real.log (σbar / σmin)⌉ := by
  have hσbar : 0 < σbar :=
    hσmin.trans_le ((hlow 0 (Nat.zero_le _)).trans (h212 0 (Nat.zero_le _)))
  refine ⟨⟨div_pos hσmin hσbar,
    (div_le_one hσbar).2 ((hlow 0 (Nat.zero_le _)).trans (h212 0 (Nat.zero_le _))),
    fun k hk _ => ?_⟩, ?_⟩
  · calc σmin / σbar * σ k ≤ σmin / σbar * σbar :=
          mul_le_mul_of_nonneg_left (h212 k (by omega)) (div_pos hσmin hσbar).le
      _ = σmin := div_mul_cancel₀ _ hσbar.ne'
      _ ≤ σ (k + 1) := hlow _ (by omega)
  · have hb := theorem_2_1_sigmaMin_of_le_succ_real P hσmin hupd hlow h212
    have h1 : (((failureSet (fun k => P.η₁ ≤ ρ k) j).card : ℤ) : ℝ) ≤
        ((successSet (fun k => P.η₁ ≤ ρ k) j).card + 1) * (1 / Real.log P.γ₁) *
          Real.log (σbar / σmin) := by
      push_cast; exact hb.trans (le_of_eq (by ring))
    exact_mod_cast h1.trans (Int.le_ceil _)

/-- **The set (2.16)** of [cartis2011adaptiveII]. For a run of ARC, a measure of optimality
$F : \mathbb{N} \to \mathbb{R}$ and $\epsilon \in \mathbb{R}$, the set
$$\mathcal{S}^\epsilon_F = \{k \in \mathcal{S} : F_k > \epsilon\}$$
consists of the successful iterations (2.8) with $F_k > \epsilon$.

**Generalization.** The source asks $F_k \ge 0$ and $\epsilon > 0$; the definition allows any real
$F_k$ and $\epsilon$.

The condition
(2.17), $\mathcal{S}_o \subseteq \mathcal{S}^\epsilon_F$, is a hypothesis of
`CartisGouldTointPartII.theorem_2_2`. -/
def eq_2_16 (f : 𝔼 → ℝ) (P : ARCParams) (x s : ℕ → 𝔼) (σ : ℕ → ℝ) (B : ℕ → 𝔼 →L[ℝ] 𝔼)
    (F : ℕ → ℝ) (ε : ℝ) : Set ℕ :=
  {k | k ∈ successfulSet f P x s σ B ∧ ε < F k}

/-- An iteration $k$ is in the set (2.16) of [cartis2011adaptiveII] if and only if it is in the set
(2.8) of successful iterations and $F_k > \epsilon$. -/
theorem mem_eq_2_16 {f : 𝔼 → ℝ} {P : ARCParams} {x s : ℕ → 𝔼} {σ : ℕ → ℝ}
    {B : ℕ → 𝔼 →L[ℝ] 𝔼} {F : ℕ → ℝ} {ε : ℝ} {k : ℕ} :
    k ∈ eq_2_16 f P x s σ B F ε ↔ k ∈ successfulSet f P x s σ B ∧ ε < F k :=
  Iff.rfl

/-- Theorem 2.2 of [cartis2011adaptiveII] without the ceiling. Under the hypotheses of
`CartisGouldTointPartII.theorem_2_2` except $p > 0$, the set $\mathcal{S}_o$ is finite and
$$|\mathcal{S}_o| \le \kappa_p\epsilon^{-p}, \qquad
  \kappa_p = \frac{f(x_0) - f_{\mathrm{low}}}{\eta_1\alpha}.$$ -/
theorem theorem_2_2_real {f : 𝔼 → ℝ} {P : ARCParams} {x s : ℕ → 𝔼} {σ : ℕ → ℝ}
    {B : ℕ → 𝔼 →L[ℝ] 𝔼} (h : algorithm_2_1 f P x s σ B) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {ε : ℝ} (hε : 0 < ε)
    (F : ℕ → ℝ) {α p : ℝ} (hα : 0 < α) {So : Set ℕ}
    (hSo : So ⊆ eq_2_16 f P x s σ B F ε)
    (h218 : ∀ k ∈ So, α * ε ^ p ≤ f (x k) - cubicModel f (x k) (B k) (σ k) (s k)) :
    So.Finite ∧ (So.ncard : ℝ) ≤ (f (x 0) - flow) / (P.η₁ * α) * ε ^ (-p) := by
  have hc : 0 < α * ε ^ p := mul_pos hα (Real.rpow_pos_of_pos hε p)
  obtain ⟨hfin, hcard⟩ := IsARCRun.ncard_le_of_decrease h hc
    (fun k hk => hlow k fun j hj => eq_2_6_iff.2 (hk j hj))
    (fun k hk j hj => eq_2_6_iff.1 ((hSo hk).1.1 j hj)) (fun k hk => (hSo hk).1.2)
    (fun k hk => by rw [← cubicModel_eq_arcModel]; exact h218 k hk)
  refine ⟨hfin, hcard.trans (le_of_eq ?_)⟩
  rw [Real.rpow_neg hε.le]
  field_simp

/-- **Theorem 2.2** of [cartis2011adaptiveII]. Let $x_k, s_k, \sigma_k, B_k$ be a run of ARC
(Algorithm 2.1) for $f : \mathbb{R}^n \to \mathbb{R}$, and let $f(x_k) \ge f_{\mathrm{low}}$ at
every reached iteration $k$. Let $\epsilon > 0$, $F : \mathbb{N} \to \mathbb{R}$, $\alpha > 0$,
$p > 0$, and let $\mathcal{S}_o \subseteq \mathcal{S}^\epsilon_F$ ((2.16)–(2.17)) be such that
$$f(x_k) - m_k(s_k) \ge \alpha\epsilon^p \quad \text{for all } k \in \mathcal{S}_o. \quad (2.18)$$
Then $\mathcal{S}_o$ is finite and
$$|\mathcal{S}_o| \le \lceil\kappa_p\epsilon^{-p}\rceil, \qquad
  \kappa_p = \frac{f(x_0) - f_{\mathrm{low}}}{\eta_1\alpha}. \quad (2.19)$$

**Reading.** The source assumes that $\{f(x_k)\}$ is bounded below by $f_{\mathrm{low}}$; here
the bound is assumed only at the reached iterations, since a run does not constrain later ones.

The powers are `Real.rpow` and the ceiling is `Nat.ceil`. The hypothesis $p > 0$ of the source is
kept but not used. The proof specializes `Optimization.IsARCRun.ncard_le_of_decrease`. -/
theorem theorem_2_2 {f : 𝔼 → ℝ} {P : ARCParams} {x s : ℕ → 𝔼} {σ : ℕ → ℝ}
    {B : ℕ → 𝔼 →L[ℝ] 𝔼} (h : algorithm_2_1 f P x s σ B) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {ε : ℝ} (hε : 0 < ε)
    (F : ℕ → ℝ) {α p : ℝ} (hα : 0 < α) (_hp : 0 < p) {So : Set ℕ}
    (hSo : So ⊆ eq_2_16 f P x s σ B F ε)
    (h218 : ∀ k ∈ So, α * ε ^ p ≤ f (x k) - cubicModel f (x k) (B k) (σ k) (s k)) :
    So.Finite ∧ So.ncard ≤ ⌈(f (x 0) - flow) / (P.η₁ * α) * ε ^ (-p)⌉₊ := by
  obtain ⟨hfin, hcard⟩ := theorem_2_2_real h hlow hε F hα hSo h218
  exact ⟨hfin, by exact_mod_cast hcard.trans (Nat.le_ceil _)⟩

end CartisGouldTointPartII
