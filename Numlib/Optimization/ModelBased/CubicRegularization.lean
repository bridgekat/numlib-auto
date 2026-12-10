/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Complexity.Basic
import Numlib.Optimization.Complexity.Telescoping
import Numlib.Optimization.ModelBased.QuadraticModel
import Numlib.Optimization.ModelBased.RegularizationUpdate
import Numlib.Optimization.Subproblem.CauchyStep
import Numlib.Optimization.Subproblem.Stopping

/-!
# The adaptive cubic regularization method ARC

The method ARC of [cartis2011adaptiveI] and [cartis2011adaptiveII] (Algorithm 2.1 of Part II)
minimizes $f : E \to \mathbb{R}$ on a real Hilbert space $E$. At the iterate $x_k$, with an
approximate Hessian $B_k$ and a weight $\sigma_k > 0$, it uses the cubic model (1.2)
$$m_k(s) = f(x_k) + \langle g_k, s\rangle + \tfrac12\langle s, B_k s\rangle +
  \tfrac{\sigma_k}{3}\|s\|^3, \qquad g_k = \nabla f(x_k).$$
A step $s_k$ is computed (Step 1), the ratio (2.4)
$\rho_k = (f(x_k) - f(x_k + s_k)) / (f(x_k) - m_k(s_k))$ is formed, the trial point is accepted
if $\rho_k \ge \eta_1$, and the weight is updated by the rule (2.5)
(`Optimization.ARCUpdate`). The run terminates at the first iteration at which the model
decrease condition (2.6), $m_k(s_k) < f(x_k)$, fails; this is the convention of Part II, which
assumes (2.6) "unless the algorithm terminates".

This file defines the model, the ratio and the runs, and proves the estimates of the complexity
analysis of Part II: the decrease and the counting of successful iterations (Theorem 2.2); the
very successful iteration forced by a large $\sqrt{\sigma\|g\|}$ (Lemma 3.2) and the resulting
weight bound while the gradient is large (Lemma 3.3); the overestimation property and the
uniform weight bound for a Lipschitz Hessian (Lemma 5.1); and the bound on the gradient at the
trial point under the stopping test TC.s (Lemma 5.2). The single-iteration estimates take $x$,
$s$, $B$ and $\sigma$ as arguments, so that they apply to the variants of ARC with different
Step-1 conditions.

## Main definitions

* `Optimization.ARCParams`: the constants $\sigma_0$, $\eta_1 \le \eta_2$ and
  $\gamma_1 \le \gamma_2$ of ARC.
* `Optimization.arcModel`: the cubic model (1.2).
* `Optimization.arcRatio`: the ratio (2.4).
* `Optimization.IsARCRun`: a run of ARC with a given Step-1 condition.

## Main results

* `Optimization.IsARCRun.sub_ge_of_succ`: $f(x_{k+1}) \le f(x_k)$ before termination, and a
  successful iteration decreases $f$ by at least $\eta_1 (f(x_k) - m_k(s_k))$.
* `Optimization.IsARCRun.ncard_le_of_decrease`: Theorem 2.2 of [cartis2011adaptiveII], a bound on
  the number of successful iterations with a uniform model decrease.
* `Optimization.lt_arcRatio_of_lipschitzOn_gradient`: Lemma 3.2 for one iteration: if
  $\sqrt{\sigma\|g\|} > \kappa_{HB}$, then the iteration is very successful.
* `Optimization.IsARCRun.sigma_le_of_norm_gradient_gt`: Lemma 3.3, the weight bound
  $\sigma_k \le \max(\sigma_0, \gamma_2 \kappa_{HB}^2 / \epsilon)$ while $\|g_k\| > \epsilon$.
* `Optimization.le_arcModel_of_hessian_lipschitzAnchored` and
  `Optimization.one_le_arcRatio_of_hessian_lipschitzAnchored`: Lemma 5.1 for one iteration: if
  $\sigma \ge (L + 3C)/2$, then $f(x + s) \le m(s)$ and $\rho \ge 1$.
* `Optimization.IsARCRun.sigma_le_of_hessian_lipschitzAnchored`: Lemma 5.1, the uniform weight
  bound $\sigma_k \le \max(\sigma_0, \gamma_2 (L + 3C)/2)$.
* `Optimization.norm_gradient_le_of_relGradientTest`: Lemma 5.2 for one iteration, the bound
  $(1 - \kappa_\theta)\|\nabla f(x + s)\| \le (L/2 + C + \sigma + \kappa_\theta\kappa_H)\|s\|^2$.

## Implementation notes

* The model is `f x + Subproblem.regModel (gradient f x) B σ 3 s`, with the real exponent $3$.
  `Optimization.arcModel_def` gives the form with a natural power.
* Iteration $k$ is *reached* if (2.6) holds at every $j < k$, and it is *before termination* if
  (2.6) holds at every $j \le k$. The Step-1 condition holds at reached iterations; the
  acceptance and the update hold before termination, through `Optimization.UntilHit`. An
  iteration is successful if $\rho_k \ge \eta_1$, and the sets $\mathcal{S}_j$ and
  $\mathcal{U}_j$ of (2.9) are `Optimization.successSet` and `Optimization.failureSet` of this
  predicate.
* `Optimization.IsARCRun` has the shape of `Optimization.IsARRun` but is not an instance of it:
  the update (2.5) is not the rule (2.4.4) of [cartis2022evaluation] behind `Optimization.IsARRun`,
  and ARC has neither a floor $\sigma_{\min}$ nor a decrease factor $\gamma_1 < 1$. The
  method-independent arguments come from `Numlib.Optimization.Complexity`.
* The counting of unsuccessful iterations (Theorem 2.1 of [cartis2011adaptiveII]) is
  `Optimization.card_failureSet_le_of_arcUpdate`. Its run form is
  `Optimization.IsARCRun.card_failureSet_le`.
* The weight bounds are stated up to $\sigma_{j+1}$, as the counting of unsuccessful iterations
  up to $j$ requires.
-/

open Set
open scoped RealInnerProductSpace

namespace Optimization

/-- The **constants of ARC**, Algorithm 2.1 of [cartis2011adaptiveII]: the initial weight
$\sigma_0 > 0$, the thresholds $\eta_1, \eta_2$ with $0 < \eta_1 \le \eta_2 < 1$ and the factors
$\gamma_1, \gamma_2$ with $1 < \gamma_1 \le \gamma_2$. -/
structure ARCParams where
  /-- The initial weight $\sigma_0$. -/
  σ₀ : ℝ
  /-- The threshold $\eta_1$ of successful iterations. -/
  η₁ : ℝ
  /-- The threshold $\eta_2$ of very successful iterations. -/
  η₂ : ℝ
  /-- The increase factor $\gamma_1$. -/
  γ₁ : ℝ
  /-- The largest increase factor $\gamma_2$. -/
  γ₂ : ℝ
  /-- $\sigma_0 > 0$. -/
  σ₀_pos : 0 < σ₀
  /-- $\eta_1 > 0$. -/
  η₁_pos : 0 < η₁
  /-- $\eta_1 \le \eta_2$. -/
  η₁_le_η₂ : η₁ ≤ η₂
  /-- $\eta_2 < 1$. -/
  η₂_lt_one : η₂ < 1
  /-- $\gamma_1 > 1$. -/
  one_lt_γ₁ : 1 < γ₁
  /-- $\gamma_1 \le \gamma_2$. -/
  γ₁_le_γ₂ : γ₁ ≤ γ₂

namespace ARCParams

variable (P : ARCParams)

/-- The increase factor of ARC constants satisfies $\gamma_1 > 0$. -/
theorem γ₁_pos : 0 < P.γ₁ := one_pos.trans P.one_lt_γ₁

/-- The increase factor of ARC constants satisfies $\gamma_1 \ge 1$. -/
theorem one_le_γ₁ : 1 ≤ P.γ₁ := P.one_lt_γ₁.le

/-- The largest increase factor of ARC constants satisfies $\gamma_2 > 1$. -/
theorem one_lt_γ₂ : 1 < P.γ₂ := P.one_lt_γ₁.trans_le P.γ₁_le_γ₂

/-- The largest increase factor of ARC constants satisfies $\gamma_2 \ge 1$. -/
theorem one_le_γ₂ : 1 ≤ P.γ₂ := P.one_lt_γ₂.le

/-- The largest increase factor of ARC constants satisfies $\gamma_2 > 0$. -/
theorem γ₂_pos : 0 < P.γ₂ := one_pos.trans P.one_lt_γ₂

/-- The increase factor of ARC constants satisfies $\log \gamma_1 > 0$. -/
theorem log_γ₁_pos : 0 < Real.log P.γ₁ := Real.log_pos P.one_lt_γ₁

/-- The second threshold of ARC constants satisfies $\eta_2 > 0$. -/
theorem η₂_pos : 0 < P.η₂ := P.η₁_pos.trans_le P.η₁_le_η₂

/-- The first threshold of ARC constants satisfies $\eta_1 < 1$. -/
theorem η₁_lt_one : P.η₁ < 1 := P.η₁_le_η₂.trans_lt P.η₂_lt_one

/-- The second threshold of ARC constants satisfies $1 - \eta_2 > 0$. -/
theorem one_sub_η₂_pos : 0 < 1 - P.η₂ := sub_pos.2 P.η₂_lt_one

end ARCParams

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **ARC cubic model** (1.2) of [cartis2011adaptiveII]. Let $E$ be a real Hilbert space,
$f : E \to \mathbb{R}$, $x \in E$, $B$ a bounded linear operator on $E$ and $\sigma \in \mathbb{R}$.
The model at $x$ with approximate Hessian $B$ and weight $\sigma$ is
$$m(s) = f(x) + \langle\nabla f(x), s\rangle + \tfrac12\langle s, Bs\rangle +
  \tfrac{\sigma}{3}\|s\|^3.$$

It is defined as $f(x)$ plus `Subproblem.regModel (gradient f x) B σ 3`. The explicit form is
`Optimization.arcModel_def`. -/
noncomputable def arcModel (f : E → ℝ) (B : E →L[ℝ] E) (σ : ℝ) (x s : E) : ℝ :=
  f x + Subproblem.regModel (gradient f x) B σ 3 s

/-- The **ARC ratio** (2.4) of [cartis2011adaptiveII]: for $f$, $B$, $\sigma$, $x$ and a step
$s$,
$$\rho = \frac{f(x) - f(x + s)}{f(x) - m(s)},$$
with the model $m$ of `Optimization.arcModel`. If $f(x) = m(s)$, then $\rho = 0$.

It is `Optimization.reductionRatio` with the predicted decrease $f(x) - m(s)$. -/
noncomputable def arcRatio (f : E → ℝ) (B : E →L[ℝ] E) (σ : ℝ) (x s : E) : ℝ :=
  reductionRatio f x s (f x - arcModel f B σ x s)

/-- The ARC model is $m(s) = f(x) + m^R(s)$ with the regularized model $m^R$ of
`Subproblem.regModel` for $r = 3$. -/
theorem arcModel_eq_regModel (f : E → ℝ) (B : E →L[ℝ] E) (σ : ℝ) (x s : E) :
    arcModel f B σ x s = f x + Subproblem.regModel (gradient f x) B σ 3 s := rfl

/-- The ARC model is the quadratic model plus the cubic term:
$m(s) = f(x) + q(s) + \frac{\sigma}{3}\|s\|^3$ with
$q(s) = \langle\nabla f(x), s\rangle + \frac12\langle s, Bs\rangle$ (`Subproblem.quadModel`). -/
theorem arcModel_eq_quadModel (f : E → ℝ) (B : E →L[ℝ] E) (σ : ℝ) (x s : E) :
    arcModel f B σ x s = f x + Subproblem.quadModel (gradient f x) B s + σ / 3 * ‖s‖ ^ 3 := by
  rw [arcModel, Subproblem.regModel_def, ← add_assoc,
    show ‖s‖ ^ (3 : ℝ) = ‖s‖ ^ (3 : ℕ) from mod_cast Real.rpow_natCast ‖s‖ 3]

/-- The ARC model (1.2) of [cartis2011adaptiveII] in explicit form:
$$m(s) = f(x) + \langle\nabla f(x), s\rangle + \tfrac12\langle s, Bs\rangle +
  \tfrac{\sigma}{3}\|s\|^3.$$ -/
theorem arcModel_def (f : E → ℝ) (B : E →L[ℝ] E) (σ : ℝ) (x s : E) :
    arcModel f B σ x s =
      f x + ⟪gradient f x, s⟫ + 1 / 2 * ⟪s, B s⟫ + σ / 3 * ‖s‖ ^ 3 := by
  rw [arcModel_eq_quadModel, Subproblem.quadModel_def]
  ring

/-- The ARC model at the zero step is the objective value: $m(0) = f(x)$. -/
@[simp]
theorem arcModel_zero (f : E → ℝ) (B : E →L[ℝ] E) (σ : ℝ) (x : E) : arcModel f B σ x 0 = f x := by
  simp [arcModel_def]

/-- The ARC ratio is $\rho = (f(x) - f(x+s))/(f(x) - m(s))$, through
`Optimization.reductionRatio`. -/
theorem arcRatio_def (f : E → ℝ) (B : E →L[ℝ] E) (σ : ℝ) (x s : E) :
    arcRatio f B σ x s = reductionRatio f x s (f x - arcModel f B σ x s) := rfl

/-- A **run of ARC**, Algorithm 2.1 of [cartis2011adaptiveII]. Let $P$ be ARC constants,
$f : E \to \mathbb{R}$, and let $\mathrm{step}(k)$ be the condition that Step 1 imposes on the
step at iteration $k$. Sequences of iterates $x_k$, steps $s_k$, weights $\sigma_k$ and
approximate Hessians $B_k$ form a run if
* $\sigma_0$ is the initial weight of $P$, and every $B_k$ is symmetric;
* $\mathrm{step}(k)$ holds at every reached iteration $k$, that is, whenever
  $m_j(s_j) < f(x_j)$ (condition (2.6)) holds for all $j < k$;
* at every iteration $k$ before termination, that is, whenever (2.6) holds for all $j \le k$,
  $x_{k+1} = x_k + s_k$ if $\rho_k \ge \eta_1$ and $x_{k+1} = x_k$ otherwise, and $\sigma_{k+1}$
  is an admissible successor of $\sigma_k$ under the update (2.5) with ratio $\rho_k$.

Here $m_k$ is `Optimization.arcModel f (B k) (σ k) (x k)` and $\rho_k$ is
`Optimization.arcRatio f (B k) (σ k) (x k) (s k)`. The run terminates at the first iteration at
which (2.6) fails, and nothing is required afterwards. -/
structure IsARCRun (P : ARCParams) (f : E → ℝ) (step : ℕ → Prop) (x s : ℕ → E) (σ : ℕ → ℝ)
    (B : ℕ → E →L[ℝ] E) : Prop where
  /-- The initial weight is $\sigma_0$. -/
  sigma_zero : σ 0 = P.σ₀
  /-- The approximate Hessians are symmetric. -/
  symm : ∀ k, (B k : E →ₗ[ℝ] E).IsSymmetric
  /-- Step 1 holds at every reached iteration. -/
  step : ∀ k, (∀ j < k, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) → step k
  /-- Steps 3–4 hold at every iteration before termination. -/
  accept : UntilHit (fun j => ¬ arcModel f (B j) (σ j) (x j) (s j) < f (x j)) fun k =>
    x (k + 1) = (if P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k) then x k + s k else x k) ∧
      ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (arcRatio f (B k) (σ k) (x k) (s k)) (σ k) (σ (k + 1))

variable {P : ARCParams} {f : E → ℝ} {step : ℕ → Prop} {x s : ℕ → E} {σ : ℕ → ℝ}
  {B : ℕ → E →L[ℝ] E}

namespace IsARCRun

variable (h : IsARCRun P f step x s σ B)
include h

/-- An ARC run whose Step-1 conditions $\mathrm{step}(k)$ imply conditions $\mathrm{step}'(k)$ for
every $k$ is also a run with the Step-1 conditions $\mathrm{step}'$. -/
theorem mono {step' : ℕ → Prop} (hst : ∀ k, step k → step' k) :
    IsARCRun P f step' x s σ B :=
  ⟨h.sigma_zero, h.symm, fun k hk => hst k (h.step k hk), h.accept⟩

/-- In an ARC run, the Step-1 conditions hold at every iteration before termination. -/
theorem step_of_forall_le {k : ℕ}
    (hk : ∀ j ≤ k, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) : step k :=
  h.step k fun j hj => hk j hj.le

/-- In an ARC run, Steps 3–4 hold at every iteration $k$ before termination: the new iterate is
$x_k + s_k$ if $\rho_k \ge \eta_1$ and $x_k$ otherwise, and $\sigma_{k+1}$ is an admissible
successor of $\sigma_k$ under the update (2.5) of [cartis2011adaptiveII]. -/
theorem accept_of_forall_le {k : ℕ}
    (hk : ∀ j ≤ k, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) :
    x (k + 1) = (if P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k) then x k + s k else x k) ∧
      ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (arcRatio f (B k) (σ k) (x k) (s k)) (σ k) (σ (k + 1)) :=
  h.accept k fun j hj => not_not.2 (hk j hj)

/-- In an ARC run, the weight update (2.5) from $\sigma_k$ to $\sigma_{k+1}$ holds at every
iteration $k$ before termination. -/
theorem update {k : ℕ} (hk : ∀ j ≤ k, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) :
    ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (arcRatio f (B k) (σ k) (x k) (s k)) (σ k) (σ (k + 1)) :=
  (h.accept_of_forall_le hk).2

/-- In an ARC run, if (2.6) holds at every $k \le j$, then the weight update (2.5) from
$\sigma_k$ to $\sigma_{k+1}$ holds at every $k \le j$. This is the form of the hypothesis of
`Optimization.card_failureSet_le_of_arcUpdate`. -/
theorem updates {j : ℕ} (hj : ∀ k ≤ j, arcModel f (B k) (σ k) (x k) (s k) < f (x k)) :
    ∀ k ≤ j, ARCUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ (arcRatio f (B k) (σ k) (x k) (s k)) (σ k)
      (σ (k + 1)) :=
  fun _ hk => h.update fun i hi => hj i (hi.trans hk)

/-- In an ARC run, a successful iteration $k$ before termination moves to the trial point:
$x_{k+1} = x_k + s_k$. -/
theorem eq_add_of_succ {k : ℕ} (hk : ∀ j ≤ k, arcModel f (B j) (σ j) (x j) (s j) < f (x j))
    (hs : P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) : x (k + 1) = x k + s k := by
  rw [(h.accept_of_forall_le hk).1, ite_eq_left hs]

/-- In an ARC run, an unsuccessful iteration $k$ before termination keeps the iterate:
$x_{k+1} = x_k$. -/
theorem eq_of_not_succ {k : ℕ} (hk : ∀ j ≤ k, arcModel f (B j) (σ j) (x j) (s j) < f (x j))
    (hs : arcRatio f (B k) (σ k) (x k) (s k) < P.η₁) : x (k + 1) = x k := by
  rw [(h.accept_of_forall_le hk).1, ite_eq_right (not_le.2 hs)]

end IsARCRun

/-- In an ARC run, every reached iteration has a positive weight. Let $K \in \mathbb{N}$ and
suppose that (2.6), $m_j(s_j) < f(x_j)$, holds for every $j < K$. Then $\sigma_k > 0$ for every
$k \le K$. -/
theorem IsARCRun.sigma_pos (h : IsARCRun P f step x s σ B) {K : ℕ}
    (hK : ∀ j < K, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) : ∀ k ≤ K, 0 < σ k := by
  have h0 : 0 < σ 0 := h.sigma_zero ▸ P.σ₀_pos
  exact pos_of_arcUpdate P.γ₁_pos h0 fun k hk => h.update fun j hj => hK j (hj.trans_lt hk)

/-- **Decrease and monotonicity** in an ARC run, (2.20) of [cartis2011adaptiveII]. Let $k$ be an
iteration before termination: (2.6) holds at every $j \le k$. Then $f(x_{k+1}) \le f(x_k)$, and
if $k$ is successful ($\rho_k \ge \eta_1$), then
$$f(x_k) - f(x_{k+1}) \ge \eta_1\,(f(x_k) - m_k(s_k)).$$
-/
theorem IsARCRun.sub_ge_of_succ (h : IsARCRun P f step x s σ B) {k : ℕ}
    (hk : ∀ j ≤ k, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) :
    f (x (k + 1)) ≤ f (x k) ∧
      (P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k) →
        P.η₁ * (f (x k) - arcModel f (B k) (σ k) (x k) (s k)) ≤ f (x k) - f (x (k + 1))) := by
  have hpred : 0 < f (x k) - arcModel f (B k) (σ k) (x k) (s k) := sub_pos.2 (hk k le_rfl)
  have hsucc : P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k) →
      P.η₁ * (f (x k) - arcModel f (B k) (σ k) (x k) (s k)) ≤ f (x k) - f (x (k + 1)) := by
    intro hs
    rw [h.eq_add_of_succ hk hs]
    exact sub_le_of_le_reductionRatio hpred hs
  refine ⟨?_, hsucc⟩
  by_cases hs : P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)
  · nlinarith [hsucc hs, P.η₁_pos]
  · rw [h.eq_of_not_succ hk (not_le.1 hs)]

/-- **Counting successful iterations** with a uniform model decrease. In an ARC run, let $c > 0$,
let $f(x_k) \ge f_{\mathrm{low}}$ for every reached iteration $k$, and let $\mathcal{S}_o \subseteq
\mathbb{N}$ be a set of iterations before termination that are successful ($\rho_k \ge \eta_1$) and
satisfy $f(x_k) - m_k(s_k) \ge c$. Then $\mathcal{S}_o$ is finite and
$$|\mathcal{S}_o| \le \frac{f(x_0) - f_{\mathrm{low}}}{\eta_1 c}.$$
This is Theorem 2.2 of [cartis2011adaptiveII].

The source takes for $\mathcal{S}_o$ the successful iterations with $F_k > \epsilon$ and $c$ a
lower bound in terms of $\epsilon$. The ceiling of (2.19) is dropped, which gives a stronger
bound. The number $|\mathcal{S}_o|$ is `Set.ncard So`. -/
theorem IsARCRun.ncard_le_of_decrease (h : IsARCRun P f step x s σ B) {c flow : ℝ} (hc : 0 < c)
    (hlow : ∀ k, (∀ j < k, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) → flow ≤ f (x k))
    {So : Set ℕ} (hSo : ∀ k ∈ So, ∀ j ≤ k, arcModel f (B j) (σ j) (x j) (s j) < f (x j))
    (hsucc : ∀ k ∈ So, P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k))
    (hdec : ∀ k ∈ So, c ≤ f (x k) - arcModel f (B k) (σ k) (x k) (s k)) :
    So.Finite ∧ (So.ncard : ℝ) ≤ (f (x 0) - flow) / (P.η₁ * c) := by
  have hc' : 0 < P.η₁ * c := mul_pos P.η₁_pos hc
  have hfore : ∀ k ∈ So, ∀ j ≤ k, ∀ i ≤ j, arcModel f (B i) (σ i) (x i) (s i) < f (x i) :=
    fun k hk j hj i hi => hSo k hk i (hi.trans hj)
  obtain ⟨hfin, hle⟩ := ncard_mul_le_of_decrease (φ := fun j => f (x j)) (T := So) hc'
    (hlow 0 fun _ hj => absurd hj (Nat.not_lt_zero _))
    (fun k hk j hj => (h.sub_ge_of_succ (hfore k hk j hj)).1)
    (fun k hk => (mul_le_mul_of_nonneg_left (hdec k hk) P.η₁_pos.le).trans
      ((h.sub_ge_of_succ (hSo k hk)).2 (hsucc k hk)))
    (fun k hk => hlow (k + 1) fun j hj => hSo k hk j (Nat.lt_succ_iff.1 hj))
  refine ⟨hfin, ?_⟩
  rw [le_div_iff₀ hc', mul_comm]
  exact hle

/-- **A large weight times gradient forces a very successful iteration.** Let $E$ be a real Hilbert
space, $C \subseteq E$ convex, $f : E \to \mathbb{R}$ differentiable at every point of $C$ with
$\|\nabla f(y) - \nabla f(z)\| \le \kappa_H\|y - z\|$ for $y, z \in C$, and $\kappa_H \ge 1$. Let
$x, x + s \in C$, let $B$ be a bounded linear operator with $\|B\| \le \kappa_B$, and let
$\sigma > 0$ and $0 \le \eta_2 < 1$. Let $s^C$ be a Cauchy step of the model
$m^R(s) = \langle \nabla f(x), s\rangle + \frac12\langle s, Bs\rangle + \frac{\sigma}{3}\|s\|^3$
and let $s$ satisfy the Cauchy condition (2.2), $m^R(s) \le m^R(s^C)$. If
$$\sqrt{\sigma\|\nabla f(x)\|} > \frac{108\sqrt2}{1 - \eta_2}(\kappa_H + \kappa_B),$$
then $m(s) < f(x)$ and $\rho > \eta_2$, with $m$ and $\rho$ of `Optimization.arcModel` and
`Optimization.arcRatio`. This is Lemma 3.2 of [cartis2011adaptiveII] for one iteration.

The source assumes $f \in C^1$ and that $\nabla f$ is Lipschitz on an open convex set containing
the iterates (AF.4). Here the convex set $C$ also contains the trial point $x + s$, which the
mean value argument of the source needs; $C$ need not be open. The Cauchy step
is `Subproblem.IsRegCauchyStep`. The proof follows (3.7)–(3.12): the step bound
$\|s\| \le 3\sqrt{\|\nabla f(x)\|/\sigma}$, the model error
$f(x + s) - m(s) \le \frac{\kappa_H + \kappa_B}{2}\|s\|^2$, and the Cauchy decrease
$f(x) - m(s) \ge \|\nabla f(x)\|^{3/2}/(12\sqrt2\sqrt\sigma)$. -/
theorem lt_arcRatio_of_lipschitzOn_gradient {C : Set E} {x s sC : E} {B : E →L[ℝ] E}
    {σ κH κB η₂ : ℝ} (hC : Convex ℝ C) (hf : ∀ y ∈ C, DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ κH * ‖y - z‖) (hκH : 1 ≤ κH)
    (hx : x ∈ C) (hxs : x + s ∈ C) (hB : ‖B‖ ≤ κB) (hσ : 0 < σ) (hη₂0 : 0 ≤ η₂) (hη₂ : η₂ < 1)
    (hsC : Subproblem.IsRegCauchyStep (gradient f x) B σ 3 sC)
    (hs : Subproblem.regModel (gradient f x) B σ 3 s ≤
      Subproblem.regModel (gradient f x) B σ 3 sC)
    (hbig : 108 * √2 / (1 - η₂) * (κH + κB) < √(σ * ‖gradient f x‖)) :
    arcModel f B σ x s < f x ∧ η₂ < arcRatio f B σ x s := by
  set g := gradient f x with hgdef
  set n := ‖g‖
  set K := κH + κB
  set a := √(σ * n) with ha
  have hBn : 0 ≤ ‖B‖ := norm_nonneg B
  have hK1 : 1 + ‖B‖ ≤ K := by simp only [K]; linarith
  have hKpos : 0 < K := by linarith
  have hc : 0 < 1 - η₂ := by linarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h1s2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hbig' : 108 * √2 * K < (1 - η₂) * a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc] at hbig
    linarith
  have hKa : 108 * √2 * K < a := by
    nlinarith [mul_nonneg hη₂0 (Real.sqrt_nonneg (σ * n))]
  have hapos : 0 < a := lt_of_le_of_lt (by positivity) hKa
  have hn : 0 < n := by
    refine lt_of_le_of_ne (norm_nonneg g) fun h0 => ?_
    have : a = 0 := by rw [ha, ← h0, mul_zero, Real.sqrt_zero]
    linarith
  have ha2 : a ^ 2 = σ * n := Real.sq_sqrt (by positivity)
  -- step length
  have hmR0 : Subproblem.regModel g B σ 3 s ≤ 0 :=
    hs.trans (Subproblem.regModel_nonpos_of_isRegCauchyStep hsC (by norm_num))
  have hslen := Subproblem.norm_le_of_regModel_nonpos hσ hmR0
  have hBa : ‖B‖ ≤ a := by nlinarith
  rw [max_eq_right hBa] at hslen
  have hsn : ‖s‖ ^ 2 ≤ 9 * n / σ := by
    have h0 : 0 ≤ ‖s‖ := norm_nonneg s
    have : ‖s‖ ^ 2 ≤ (3 / σ * a) ^ 2 := pow_le_pow_left₀ h0 hslen 2
    calc ‖s‖ ^ 2 ≤ (3 / σ * a) ^ 2 := this
      _ = 9 * a ^ 2 / σ ^ 2 := by field_simp; ring
      _ = 9 * n / σ := by rw [ha2]; field_simp
  -- Cauchy decrease
  have hdec : Subproblem.regModel g B σ 3 s ≤
      -(n / (6 * √2) * min (n / (1 + ‖B‖)) (1 / 2 * √(n / σ))) :=
    Subproblem.regModel_le_of_isRegCauchyStep hσ hsC hs
  have hsq : √(n / σ) = a / σ := by
    rw [show n / σ = σ * n / σ ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hσ.le]
  have hmin : 1 / 2 * √(n / σ) ≤ n / (1 + ‖B‖) := by
    rw [hsq, le_div_iff₀ (by positivity)]
    have hKa' : 1 + ‖B‖ ≤ a := by nlinarith
    have : a * (1 + ‖B‖) ≤ 2 * a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hKa' hapos.le]
    rw [ha2] at this
    calc 1 / 2 * (a / σ) * (1 + ‖B‖) = a * (1 + ‖B‖) / (2 * σ) := by ring
      _ ≤ 2 * (σ * n) / (2 * σ) := by gcongr
      _ = n := by field_simp
  rw [min_eq_right hmin, hsq] at hdec
  have hpred : n * a / (12 * √2 * σ) ≤ f x - arcModel f B σ x s := by
    rw [arcModel_eq_regModel]
    have : n / (6 * √2) * (1 / 2 * (a / σ)) = n * a / (12 * √2 * σ) := by
      field_simp; ring
    linarith
  have hpredpos : 0 < n * a / (12 * √2 * σ) := by positivity
  -- model error
  have hdesc := sub_le_inner_add_of_lipschitzOn_gradient hC hf hL hx hxs
  have hBs : -(‖B‖ * ‖s‖ ^ 2) ≤ ⟪s, B s⟫ := by
    have h1 := abs_real_inner_le_norm s (B s)
    have h2 := B.le_opNorm s
    have : ‖s‖ * ‖B s‖ ≤ ‖B‖ * ‖s‖ ^ 2 := by nlinarith [norm_nonneg s]
    linarith [neg_abs_le ⟪s, B s⟫]
  have herr : f (x + s) - arcModel f B σ x s ≤ K / 2 * ‖s‖ ^ 2 := by
    rw [arcModel_def]
    have : 0 ≤ σ / 3 * ‖s‖ ^ 3 := by positivity
    have : κB * ‖s‖ ^ 2 ≥ ‖B‖ * ‖s‖ ^ 2 := by gcongr
    simp only [K]
    nlinarith
  have herr' : f (x + s) - arcModel f B σ x s < (1 - η₂) * (f x - arcModel f B σ x s) := by
    have e1 : K / 2 * ‖s‖ ^ 2 ≤ K / 2 * (9 * n / σ) := by gcongr
    have e2 : K / 2 * (9 * n / σ) < (1 - η₂) * (n * a / (12 * √2 * σ)) := by
      rw [show K / 2 * (9 * n / σ) = (108 * √2 * K) * (n / (24 * √2 * σ)) by field_simp; ring,
        show (1 - η₂) * (n * a / (12 * √2 * σ)) = ((1 - η₂) * a) * (n / (12 * √2 * σ)) by ring]
      have hq : 0 < n / (24 * √2 * σ) := by positivity
      have hq2 : n / (24 * √2 * σ) < n / (12 * √2 * σ) := by
        apply div_lt_div_of_pos_left hn (by positivity); nlinarith
      have h108 : 0 < 108 * √2 * K := by positivity
      calc 108 * √2 * K * (n / (24 * √2 * σ)) < (1 - η₂) * a * (n / (24 * √2 * σ)) :=
            mul_lt_mul_of_pos_right hbig' hq
        _ ≤ (1 - η₂) * a * (n / (12 * √2 * σ)) := by
            apply mul_le_mul_of_nonneg_left hq2.le; positivity
    have e3 : (1 - η₂) * (n * a / (12 * √2 * σ)) ≤ (1 - η₂) * (f x - arcModel f B σ x s) :=
      mul_le_mul_of_nonneg_left hpred hc.le
    linarith
  have hP : 0 < f x - arcModel f B σ x s := hpredpos.trans_le hpred
  refine ⟨sub_pos.1 hP, ?_⟩
  rw [arcRatio_def, reductionRatio_def, lt_div_iff₀ hP]
  linarith

/-- **Weight bound while the gradient is large.** Let an ARC run have a Step-1 condition that
implies the Cauchy condition (2.2): for every $k$ with $\mathrm{step}(k)$ there is a Cauchy step
$s^C$ of the model $m^R_k$ of iteration $k$ with $m^R_k(s_k) \le m^R_k(s^C)$. Let $C \subseteq E$ be
convex, $f$ differentiable at every point of $C$ with
$\|\nabla f(y) - \nabla f(z)\| \le \kappa_H\|y - z\|$ for $y, z \in C$, $\kappa_H \ge 1$, and let
$j \in \mathbb{N}$ with $x_k, x_k + s_k \in C$ and $\|B_k\| \le \kappa_B$ for every $k \le j$. Let
$\epsilon > 0$ and $\|\nabla f(x_k)\| > \epsilon$ for every $k \le j$. Then (2.6) holds at every
$k \le j$, and
$$\sigma_k \le \max\Bigl(\sigma_0, \frac{\gamma_2 \kappa_{HB}^2}{\epsilon}\Bigr)
  \quad \text{for all } k \le j + 1, \qquad
  \kappa_{HB} = \frac{108\sqrt2}{1 - \eta_2}(\kappa_H + \kappa_B).$$
This is Lemma 3.3 of [cartis2011adaptiveII].

The source states the bound for $k \le j$; the bound at $k = j + 1$ is what the counting of
unsuccessful iterations up to $j$ uses (`Optimization.card_failureSet_le_of_arcUpdate`). The
proof combines `Optimization.lt_arcRatio_of_lipschitzOn_gradient` with
`Optimization.le_max_mul_of_forcing`. -/
theorem IsARCRun.sigma_le_of_norm_gradient_gt (h : IsARCRun P f step x s σ B)
    (hstep : ∀ k, step k → ∃ sC, Subproblem.IsRegCauchyStep (gradient f (x k)) (B k) (σ k) 3 sC ∧
      Subproblem.regModel (gradient f (x k)) (B k) (σ k) 3 (s k) ≤
        Subproblem.regModel (gradient f (x k)) (B k) (σ k) 3 sC)
    {C : Set E} {κH κB : ℝ} (hC : Convex ℝ C) (hf : ∀ y ∈ C, DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ κH * ‖y - z‖) (hκH : 1 ≤ κH)
    {j : ℕ} (hx : ∀ k ≤ j, x k ∈ C) (hxs : ∀ k ≤ j, x k + s k ∈ C) (hB : ∀ k ≤ j, ‖B k‖ ≤ κB)
    {ε : ℝ} (hε : 0 < ε) (hg : ∀ k ≤ j, ε < ‖gradient f (x k)‖) :
    (∀ k ≤ j, arcModel f (B k) (σ k) (x k) (s k) < f (x k)) ∧
      ∀ k ≤ j + 1, σ k ≤ max P.σ₀ (P.γ₂ * ((108 * √2 / (1 - P.η₂) * (κH + κB)) ^ 2 / ε)) := by
  have hD : ∀ k ≤ j, arcModel f (B k) (σ k) (x k) (s k) < f (x k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hreach : ∀ i < k, arcModel f (B i) (σ i) (x i) (s i) < f (x i) :=
        fun i hi => ih i hi (hi.le.trans hk)
      have hσk := h.sigma_pos hreach k le_rfl
      obtain ⟨sC, hsC, hsle⟩ := hstep k (h.step k hreach)
      have hdec := Subproblem.regModel_le_of_isRegCauchyStep hσk hsC hsle
      have hgpos : 0 < ‖gradient f (x k)‖ := hε.trans (hg k hk)
      have hmin : 0 < min (‖gradient f (x k)‖ / (1 + ‖B k‖))
          (1 / 2 * √(‖gradient f (x k)‖ / σ k)) :=
        lt_min (by positivity) (by have := Real.sqrt_pos.2 (div_pos hgpos hσk); positivity)
      have : 0 < ‖gradient f (x k)‖ / (6 * √2) * min (‖gradient f (x k)‖ / (1 + ‖B k‖))
          (1 / 2 * √(‖gradient f (x k)‖ / σ k)) := by positivity
      rw [arcModel_eq_regModel]
      linarith
  refine ⟨hD, ?_⟩
  have hreach : ∀ i < j + 1, arcModel f (B i) (σ i) (x i) (s i) < f (x i) :=
    fun i hi => hD i (Nat.lt_succ_iff.1 hi)
  have hpos := h.sigma_pos hreach
  have hK : 0 ≤ κH + κB := by linarith [(norm_nonneg (B 0)).trans (hB 0 (Nat.zero_le j))]
  have hKHB : 0 ≤ 108 * √2 / (1 - P.η₂) * (κH + κB) := by
    have := P.one_sub_η₂_pos; positivity
  have hmax := le_max_mul_of_forcing (K := j + 1) (σbar :=
      (108 * √2 / (1 - P.η₂) * (κH + κB)) ^ 2 / ε) P.γ₂_pos.le
    (fun k hk => (h.update fun i hi => hD i (hi.trans (Nat.lt_succ_iff.1 hk))).le_mul
      P.one_le_γ₁ P.γ₁_le_γ₂ (hpos k hk.le).le)
    (fun k hk hbar => by
      have hkj := Nat.lt_succ_iff.1 hk
      have hupd := h.update fun i hi => hD i (hi.trans hkj)
      obtain ⟨sC, hsC, hsle⟩ := hstep k (h.step k fun i hi => hD i (hi.le.trans hkj))
      refine hupd.le_of_very_successful (lt_arcRatio_of_lipschitzOn_gradient hC hf hL hκH (hx k hkj)
        (hxs k hkj) (hB k hkj) (hpos k hk.le) P.η₂_pos.le P.η₂_lt_one hsC hsle ?_).2
      rw [Real.lt_sqrt hKHB]
      have hg' := hg k hkj
      have hσk := hpos k hk.le
      have hb0 : 0 ≤ (108 * √2 / (1 - P.η₂) * (κH + κB)) ^ 2 / ε := by positivity
      rw [div_lt_iff₀ hε] at hbar
      nlinarith)
  rw [h.sigma_zero] at hmax
  exact hmax

/-- **Overestimation for a large weight**, the core of Lemma 5.1 of [cartis2011adaptiveII]. Let
$E$ be a real Hilbert space and let $f : E \to \mathbb{R}$ be twice continuously differentiable
at every point of the segment $[x, x + s]$, with
$\|\nabla^2 f(y) - \nabla^2 f(x)\| \le L\|y - x\|$ for $y \in [x, x + s]$. Let $B$ be a bounded
linear operator with $\|(\nabla^2 f(x) - B)s\| \le C\|s\|^2$, and let $\sigma \ge (L + 3C)/2$.
Then $f(x + s) \le m(s)$, with the model $m$ of `Optimization.arcModel`.

The Hessian $\nabla^2 f$ is `Optimization.hessianOperator f`. -/
theorem le_arcModel_of_hessian_lipschitzAnchored {x s : E} {B : E →L[ℝ] E} {σ L C : ℝ}
    (hf : ∀ y ∈ segment ℝ x (x + s), ContDiffAt ℝ 2 f y)
    (hL : ∀ y ∈ segment ℝ x (x + s), ‖hessianOperator f y - hessianOperator f x‖ ≤ L * ‖y - x‖)
    (hBs : ‖(hessianOperator f x - B) s‖ ≤ C * ‖s‖ ^ 2) (hσ : (L + 3 * C) / 2 ≤ σ) :
    f (x + s) ≤ arcModel f B σ x s := by
  have hT := (le_abs_self _).trans (abs_sub_quadModel_le_of_hessian_lipschitzAnchored hf hL)
  have hdiff : ⟪s, (hessianOperator f x - B) s⟫ ≤ C * ‖s‖ ^ 3 := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm s ((hessianOperator f x - B) s))
    have h2 : ‖s‖ * ‖(hessianOperator f x - B) s‖ ≤ ‖s‖ * (C * ‖s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hBs (norm_nonneg s)
    nlinarith
  rw [sub_apply, inner_sub_right] at hdiff
  rw [arcModel_def]
  rw [Subproblem.quadModel_def] at hT
  have hs3 : 0 ≤ ‖s‖ ^ 3 := by positivity
  have : (L + 3 * C) / 2 * ‖s‖ ^ 3 ≤ σ * ‖s‖ ^ 3 := mul_le_mul_of_nonneg_right hσ hs3
  nlinarith

/-- **A large weight forces a very successful iteration.** Let $E$ be a real
Hilbert space and let $f : E \to \mathbb{R}$ be twice continuously differentiable at every point of
$[x, x + s]$, with $\|\nabla^2 f(y) - \nabla^2 f(x)\| \le L\|y - x\|$ for $y \in [x, x + s]$. Let
$B$ be a bounded linear operator with $\|(\nabla^2 f(x) - B)s\| \le C\|s\|^2$, let
$\sigma \ge (L + 3C)/2$, and let $m(s) < f(x)$. Then $\rho \ge 1$, with the ratio $\rho$ of
`Optimization.arcRatio`. This is Lemma 5.1 of [cartis2011adaptiveII] (Lemma 5.2 of
[cartis2011adaptiveI]) for one iteration.

The proof is `Optimization.le_arcModel_of_hessian_lipschitzAnchored`. -/
theorem one_le_arcRatio_of_hessian_lipschitzAnchored {x s : E} {B : E →L[ℝ] E} {σ L C : ℝ}
    (hf : ∀ y ∈ segment ℝ x (x + s), ContDiffAt ℝ 2 f y)
    (hL : ∀ y ∈ segment ℝ x (x + s), ‖hessianOperator f y - hessianOperator f x‖ ≤ L * ‖y - x‖)
    (hBs : ‖(hessianOperator f x - B) s‖ ≤ C * ‖s‖ ^ 2) (hσ : (L + 3 * C) / 2 ≤ σ)
    (hpred : arcModel f B σ x s < f x) :
    1 ≤ arcRatio f B σ x s := by
  rw [arcRatio_def]
  exact one_le_reductionRatio (sub_pos.2 hpred)
    (by rw [sub_sub_cancel]; exact le_arcModel_of_hessian_lipschitzAnchored hf hL hBs hσ)

/-- **Uniform weight bound for a Lipschitz Hessian.** In an ARC run, let
$K \in \mathbb{N}$ be reached: (2.6) holds at every $j < K$. Suppose that for every $k < K$ the
function $f$ is twice continuously differentiable at every point of $[x_k, x_k + s_k]$, with
$\|\nabla^2 f(y) - \nabla^2 f(x_k)\| \le L\|y - x_k\|$ for $y \in [x_k, x_k + s_k]$, and that
$\|(\nabla^2 f(x_k) - B_k)s_k\| \le C\|s_k\|^2$. Then
$$\sigma_k \le \max\Bigl(\sigma_0, \frac{\gamma_2 (L + 3C)}{2}\Bigr) \quad \text{for all }
  k \le K.$$
This is Lemma 5.1 of [cartis2011adaptiveII].

The hypotheses are the segment condition AF.6 of the source and its condition AM.4, (5.3), on
$B_k$, imposed only at the iterations $k < K$. The bound is sharper than the bound
$\max(\sigma_0, \frac32 \gamma_2 (C + L))$ of (5.4) and implies it when $L, C \ge 0$. -/
theorem IsARCRun.sigma_le_of_hessian_lipschitzAnchored (h : IsARCRun P f step x s σ B)
    {L C : ℝ} {K : ℕ} (hf : ∀ k < K, ∀ y ∈ segment ℝ (x k) (x k + s k), ContDiffAt ℝ 2 f y)
    (hL : ∀ k < K, ∀ y ∈ segment ℝ (x k) (x k + s k),
      ‖hessianOperator f y - hessianOperator f (x k)‖ ≤ L * ‖y - x k‖)
    (hBs : ∀ k < K, ‖(hessianOperator f (x k) - B k) (s k)‖ ≤ C * ‖s k‖ ^ 2)
    (hK : ∀ j < K, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) :
    ∀ k ≤ K, σ k ≤ max P.σ₀ (P.γ₂ * ((L + 3 * C) / 2)) := by
  have hpos := h.sigma_pos hK
  have hmax := le_max_mul_of_forcing (K := K) (σbar := (L + 3 * C) / 2) P.γ₂_pos.le
    (fun k hk => (h.update fun i hi => hK i (hi.trans_lt hk)).le_mul P.one_le_γ₁ P.γ₁_le_γ₂
      (hpos k hk.le).le)
    (fun k hk hbar => (h.update fun i hi => hK i (hi.trans_lt hk)).le_of_very_successful
      (P.η₂_lt_one.trans_le (one_le_arcRatio_of_hessian_lipschitzAnchored (hf k hk) (hL k hk)
        (hBs k hk) hbar.le (hK k hk))))
  rw [h.sigma_zero] at hmax
  exact hmax

/-- **The step controls the gradient at the trial point.** Let $E$ be a real Hilbert space, let
$\kappa_\theta, \sigma \ge 0$ and $\kappa_H \in \mathbb{R}$, and let $f : E \to \mathbb{R}$ be twice
continuously differentiable at every point of $[x, x + s]$, with
$\|\nabla^2 f(y) - \nabla^2 f(x)\| \le L\|y - x\|$ for $y \in [x, x + s]$. Let $B$ be a bounded
linear operator with $\|(\nabla^2 f(x) - B)s\| \le C\|s\|^2$, and let
$\|\nabla f(x + s) - \nabla f(x)\| \le \kappa_H\|s\|$. If $s$ passes the stopping test TC.s,
$$\|\nabla f(x) + Bs + \sigma\|s\|s\| \le \kappa_\theta\min(1, \|s\|)\|\nabla f(x)\|,$$
then
$$(1 - \kappa_\theta)\|\nabla f(x + s)\| \le \Bigl(\frac{L}{2} + C + \sigma +
  \kappa_\theta\kappa_H\Bigr)\|s\|^2.$$
This is (5.7)–(5.13) of [cartis2011adaptiveII], the core of Lemma 5.2 there.

The test is `Subproblem.RegRelativeGradientTest` with $r = 3$ and
$\theta = \kappa_\theta\min(1, \|s\|)$. The source has $\kappa_\theta \in (0, 1)$, which makes
the left side a positive multiple of $\|\nabla f(x + s)\|$. -/
theorem norm_gradient_le_of_relGradientTest {x s : E} {B : E →L[ℝ] E} {κθ σ L C κH : ℝ}
    (hκθ : 0 ≤ κθ) (hσ : 0 ≤ σ)
    (hf : ∀ y ∈ segment ℝ x (x + s), ContDiffAt ℝ 2 f y)
    (hL : ∀ y ∈ segment ℝ x (x + s), ‖hessianOperator f y - hessianOperator f x‖ ≤ L * ‖y - x‖)
    (hBs : ‖(hessianOperator f x - B) s‖ ≤ C * ‖s‖ ^ 2)
    (hg : ‖gradient f (x + s) - gradient f x‖ ≤ κH * ‖s‖)
    (htest : Subproblem.RegRelativeGradientTest (gradient f x) B σ 3 (κθ * min 1 ‖s‖) s) :
    (1 - κθ) * ‖gradient f (x + s)‖ ≤ (L / 2 + C + σ + κθ * κH) * ‖s‖ ^ 2 := by
  set g := gradient f x
  set G := gradient f (x + s)
  set H := hessianOperator f x
  have hT : ‖G - g - H s‖ ≤ L / 2 * ‖s‖ ^ 2 :=
    norm_gradient_sub_le_of_hessian_lipschitzAnchored hf hL
  have htest' : ‖g + B s + (σ * ‖s‖) • s‖ ≤ κθ * min 1 ‖s‖ * ‖g‖ := by
    have e : ‖s‖ ^ ((3 : ℝ) - 2) = ‖s‖ := by norm_num
    have := htest
    rw [Subproblem.RegRelativeGradientTest, e] at this
    exact this
  have hdecomp : G = (G - g - H s) + (H - B) s + (g + B s + (σ * ‖s‖) • s) - (σ * ‖s‖) • s := by
    rw [sub_apply]; abel
  have hns : ‖(σ * ‖s‖) • s‖ = σ * ‖s‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
  have hG : ‖G‖ ≤ L / 2 * ‖s‖ ^ 2 + C * ‖s‖ ^ 2 + κθ * min 1 ‖s‖ * ‖g‖ + σ * ‖s‖ ^ 2 := by
    calc ‖G‖ = ‖(G - g - H s) + (H - B) s + (g + B s + (σ * ‖s‖) • s) - (σ * ‖s‖) • s‖ := by
          rw [← hdecomp]
      _ ≤ ‖G - g - H s‖ + ‖(H - B) s‖ + ‖g + B s + (σ * ‖s‖) • s‖ + ‖(σ * ‖s‖) • s‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by rw [hns]; gcongr
  have hgG : ‖g‖ ≤ ‖G‖ + κH * ‖s‖ := by
    have := norm_sub_norm_le g G
    rw [← norm_neg (g - G), neg_sub] at this
    linarith
  have hm1 : min 1 ‖s‖ ≤ 1 := min_le_left _ _
  have hms : min 1 ‖s‖ ≤ ‖s‖ := min_le_right _ _
  have hm0 : 0 ≤ min 1 ‖s‖ := le_min zero_le_one (norm_nonneg s)
  have h1 : κθ * min 1 ‖s‖ * ‖g‖ ≤ κθ * min 1 ‖s‖ * (‖G‖ + κH * ‖s‖) :=
    mul_le_mul_of_nonneg_left hgG (by positivity)
  have h2 : κθ * min 1 ‖s‖ * ‖G‖ ≤ κθ * ‖G‖ := by
    have := mul_le_mul_of_nonneg_left hm1 hκθ
    nlinarith [norm_nonneg G]
  have hκHs : 0 ≤ κH * ‖s‖ := (norm_nonneg _).trans hg
  have h3 : κθ * min 1 ‖s‖ * (κH * ‖s‖) ≤ κθ * κH * ‖s‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hms (mul_nonneg hκθ hκHs)
    nlinarith
  nlinarith

/-- In an ARC run, the objective does not increase up to a reached iteration: if (2.6) holds at
every $j < k$, then $f(x_k) \le f(x_0)$. -/
theorem IsARCRun.objective_le (h : IsARCRun P f step x s σ B) {k : ℕ}
    (hk : ∀ j < k, arcModel f (B j) (σ j) (x j) (s j) < f (x j)) : f (x k) ≤ f (x 0) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact ((h.sub_ge_of_succ fun j hj => hk j (Nat.lt_succ_of_le hj)).1).trans
      (ih fun j hj => hk j (hj.trans k.lt_succ_self))

/-- **Counting unsuccessful iterations** in an ARC run. Let $\gamma_3 \in
(0, 1]$ and $j \in \mathbb{N}$, and suppose that (2.6) holds at every $k \le j$ and that
$\sigma_{k+1} \ge \gamma_3 \sigma_k$ at every very successful iteration $k \le j$ ($\rho_k >
\eta_2$, condition (2.10)). If $\sigma_{j+1} \le \bar\sigma$, then
$$|\mathcal{U}_j| \le -\frac{\log\gamma_3}{\log\gamma_1}|\mathcal{S}_j| +
  \frac{1}{\log\gamma_1}\log\frac{\bar\sigma}{\sigma_0}.$$
This is the bound (2.13) of Theorem 2.1 of [cartis2011adaptiveII], without the ceiling.

The source assumes $\sigma_k \le \bar\sigma$ for $k \le j$ only, but its product bound (2.15)
bounds $\sigma_{j+1}$; the hypothesis here is on $\sigma_{j+1}$. This specializes
`Optimization.card_failureSet_le_of_arcUpdate`. -/
theorem IsARCRun.card_failureSet_le (h : IsARCRun P f step x s σ B) {γ₃ σbar : ℝ} {j : ℕ}
    (hγ₃ : 0 < γ₃) (hγ₃1 : γ₃ ≤ 1)
    (hj : ∀ k ≤ j, arcModel f (B k) (σ k) (x k) (s k) < f (x k))
    (hvs : ∀ k ≤ j, P.η₂ < arcRatio f (B k) (σ k) (x k) (s k) → γ₃ * σ k ≤ σ (k + 1))
    (hmax : σ (j + 1) ≤ σbar) :
    ((failureSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) j).card : ℝ) ≤
      -(Real.log γ₃ / Real.log P.γ₁) *
          (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) j).card +
        Real.log (σbar / P.σ₀) / Real.log P.γ₁ := by
  rw [← h.sigma_zero]
  exact card_failureSet_le_of_arcUpdate (h.sigma_zero ▸ P.σ₀_pos) P.one_lt_γ₁ hγ₃ hγ₃1
    (h.updates hj) hvs hmax

end Optimization
