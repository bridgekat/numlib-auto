/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.RatioTest
import Numlib.Optimization.ModelBased.TaylorRegularizationRun
import Numlib.Optimization.ModelBased.TaylorModel

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, Section 1: the ARp framework

Section 1 of [cartis2026efficient]: the Taylor expansion (1) and the regularized model (2),
Algorithm 1.1 (the generic AR$p$ framework), Procedure 1.2 (the simple update), the subproblem
termination conditions (TC.a) and (TC.r), the variant AR$p$-Simple of Table 1, and the claim of
§1.1 that AR$p$-Simple with (TC.r) has the optimal $O(\varepsilon^{-(p+1)/p})$ evaluation bound.
The model (2) is `Subproblem.regularized` of the Taylor sum, which is the regularized model
`Optimization.regularizedModel` of [cartis2022evaluation] with weight $p!\,\sigma$; the
complexity claim is derived from the ARp run `Optimization.IsARpRun` of
`Numlib.Optimization.ModelBased.TaylorRegularizationRun`.

## Main definitions

* (1), `CartisHauserLiuWelzelZhu.eq_1`: the Taylor expansion $t^p_x$.
* (2), `CartisHauserLiuWelzelZhu.eq_2`: the regularized model $m^p_{x,\sigma}$.
* Algorithm 1.1, `CartisHauserLiuWelzelZhu.algorithm_1_1`: the generic AR$p$ framework, as a
  predicate on sequences.
* Procedure 1.2, `CartisHauserLiuWelzelZhu.procedure_1_2`, with the parameters
  `CartisHauserLiuWelzelZhu.SimpleParams`.
* (TC.a), `CartisHauserLiuWelzelZhu.tc_a`; (TC.r), `CartisHauserLiuWelzelZhu.tc_r`.
* Table 1, AR$p$-Simple, `CartisHauserLiuWelzelZhu.ARpSimple`.

## Main results

* (2), `CartisHauserLiuWelzelZhu.eq_2_eq_regularizedModel`: the model (2) is the book model with
  weight $p!\,\sigma$.
* Procedure 1.2, `CartisHauserLiuWelzelZhu.procedure_1_2_arUpdate`: the simple update is an
  instance of the update rule (2.4.4) of [cartis2022evaluation] with $\gamma_3 = \gamma_2$.
* §1.1, `CartisHauserLiuWelzelZhu.ARpSimple_isARpRun`: AR$p$-Simple with (TC.r) is a run of ARp
  of [cartis2022evaluation] with weights $p!\,\sigma_k$.
* §1.1, `CartisHauserLiuWelzelZhu.ARpSimple_complexity`: the $O(\varepsilon^{-(p+1)/p})$ bound on
  the numbers of evaluations of $f$ and of its derivatives.

## Conventions

* $E$ is a real inner product space (the paper's $\mathbb{R}^d$) and $f : E \to \mathbb{R}$.
* The jet of $f$ at $x$ is `ftaylorSeries ℝ f x`, and the gradient is `fderiv ℝ f x`.

## Deviations from the source

* Algorithm 1.1 (reading): the test $\|\nabla f(x_k)\| < \varepsilon$ is checked at every $k$, and
  the updating strategy is a relation parameter.
* Complexity of AR$p$-Simple (reading): derived from the ARp run of [cartis2022evaluation] for
  every $\theta > 0$, with the first hit of $\|\nabla f(x_k)\| \le \varepsilon$, under the extra
  hypothesis $\sigma_{\min} \le \sigma_0$, which Algorithm 1.1 does not ask for; the update rule
  (2.4.4) of [cartis2022evaluation] needs $\sigma_k \ge \sigma_{\min}$.

## Not formalized

* Footnote 1: the multi-index form of (1) is a remark on notation.
* The default values of the parameters of Procedure 1.2.
-/

open Set
open scoped Nat

namespace CartisHauserLiuWelzelZhu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Equation (1)** of [cartis2026efficient]. The Taylor expansion of order $p$ of
$f : E \to \mathbb{R}$ at $x$:
$$t^p_x(s) = f(x) + \sum_{j=1}^p \frac{1}{j!} \nabla^j f(x)[s]^j.$$

It is the Taylor sum `FormalMultilinearSeries.taylorSum` of the jet `ftaylorSeries ℝ f x`. -/
noncomputable def eq_1 (f : E → ℝ) (p : ℕ) (x : E) : E → ℝ := (ftaylorSeries ℝ f x).taylorSum p

/-- **Equation (2)** of [cartis2026efficient]. The regularized model of order $p$ with weight
$\sigma$:
$$m^p_{x,\sigma}(s) = t^p_x(s) + \frac{\sigma}{p+1}\|s\|^{p+1}.$$

It is `Subproblem.regularized` of the Taylor expansion (1). -/
noncomputable def eq_2 (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) : E → ℝ :=
  Subproblem.regularized (eq_1 f p x) p σ

/-- The Taylor expansion (1) is the Taylor sum of the jet of $f$ at $x$. -/
theorem eq_1_def (f : E → ℝ) (p : ℕ) (x : E) : eq_1 f p x = (ftaylorSeries ℝ f x).taylorSum p :=
  rfl

/-- The Taylor expansion (1) is the Taylor polynomial `taylorPolynomial f p x`. -/
theorem eq_1_eq_taylorPolynomial (f : E → ℝ) (p : ℕ) (x : E) :
    eq_1 f p x = taylorPolynomial f p x :=
  rfl

/-- The Taylor expansion (1) at $s = 0$ is $t^p_x(0) = f(x)$. -/
@[simp]
theorem eq_1_zero (f : E → ℝ) (p : ℕ) (x : E) : eq_1 f p x 0 = f x :=
  taylorPolynomial_zero_right f p x

/-- The model (2) is $m^p_{x,\sigma}(s) = t^p_x(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$. -/
theorem eq_2_apply (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) :
    eq_2 f p x σ s = eq_1 f p x s + σ / (p + 1) * ‖s‖ ^ (p + 1) :=
  rfl

/-- The model (2) at $s = 0$ is $m^p_{x,\sigma}(0) = f(x)$. -/
@[simp]
theorem eq_2_zero (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) : eq_2 f p x σ 0 = f x := by
  simp [eq_2]

/-- The model (2) of [cartis2026efficient] is the regularized Taylor model of
[cartis2022evaluation] with the weight $p!\,\sigma$:
$$m^p_{x,\sigma}(s) = t^p_x(s) + \frac{\sigma}{p+1}\|s\|^{p+1}
  = t^p_x(s) + \frac{p!\,\sigma}{(p+1)!}\|s\|^{p+1}.$$

The right side is `Optimization.regularizedModel (ftaylorSeries ℝ f x) p (p ! * σ)`; the proof
specializes `Optimization.regularized_taylorSum_eq_regularizedModel`. -/
theorem eq_2_eq_regularizedModel (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) :
    eq_2 f p x σ = Optimization.regularizedModel (ftaylorSeries ℝ f x) p (p ! * σ) :=
  Optimization.regularized_taylorSum_eq_regularizedModel _ _ _

/-- **(TC.a)** of [cartis2026efficient], the absolute subproblem termination condition:
$\|\nabla m^p_{x,\sigma}(s)\| \le \varepsilon_{\mathrm{sub}}$. -/
def tc_a (f : E → ℝ) (p : ℕ) (x : E) (σ εsub : ℝ) (s : E) : Prop :=
  ‖fderiv ℝ (eq_2 f p x σ) s‖ ≤ εsub

/-- **(TC.r)** of [cartis2026efficient], the relative subproblem termination condition:
$\|\nabla m^p_{x,\sigma}(s)\| \le \theta \|s\|^p$. -/
def tc_r (f : E → ℝ) (p : ℕ) (x : E) (σ θ : ℝ) (s : E) : Prop :=
  ‖fderiv ℝ (eq_2 f p x σ) s‖ ≤ θ * ‖s‖ ^ p

/-- The parameters of **Procedure 1.2** of [cartis2026efficient]:
$0 < \eta_1 \le \eta_2 < 1$, $0 < \gamma_1 < 1 < \gamma_2$ and $\sigma_{\min} > 0$. -/
structure SimpleParams where
  /-- The acceptance threshold $\eta_1$. -/
  η₁ : ℝ
  /-- The very-successful threshold $\eta_2$. -/
  η₂ : ℝ
  /-- The decrease factor $\gamma_1$. -/
  γ₁ : ℝ
  /-- The increase factor $\gamma_2$. -/
  γ₂ : ℝ
  /-- The lower bound $\sigma_{\min}$ on the weight. -/
  σmin : ℝ
  /-- The acceptance threshold is positive: $\eta_1 > 0$. -/
  η₁_pos : 0 < η₁
  /-- The thresholds are ordered: $\eta_1 \le \eta_2$. -/
  η₁_le_η₂ : η₁ ≤ η₂
  /-- The very-successful threshold is less than one: $\eta_2 < 1$. -/
  η₂_lt_one : η₂ < 1
  /-- The decrease factor is positive: $\gamma_1 > 0$. -/
  γ₁_pos : 0 < γ₁
  /-- The decrease factor is less than one: $\gamma_1 < 1$. -/
  γ₁_lt_one : γ₁ < 1
  /-- The increase factor is greater than one: $\gamma_2 > 1$. -/
  one_lt_γ₂ : 1 < γ₂
  /-- The lower bound on the weight is positive: $\sigma_{\min} > 0$. -/
  σmin_pos : 0 < σmin

/-- **Procedure 1.2** of [cartis2026efficient] (the simple update), as a relation between the
data $(x, \sigma, s)$ of an iteration and the next iterate and weight $(x', \sigma')$. With
$\delta^{\mathrm{pred}} = t^p_x(0) - t^p_x(s)$ and
$\rho = (f(x) - f(x + s))/\delta^{\mathrm{pred}}$ (`Optimization.reductionRatio`):
if $\rho \ge \eta_2$ then $x' = x + s$ and $\sigma' = \max\{\gamma_1\sigma, \sigma_{\min}\}$; if
$\eta_1 \le \rho < \eta_2$ then $x' = x + s$ and $\sigma' = \sigma$; otherwise $x' = x$ and
$\sigma' = \gamma_2\sigma$. -/
def procedure_1_2 (P : SimpleParams) (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s x' : E)
    (σ' : ℝ) : Prop :=
  let ρ := Optimization.reductionRatio f x s (eq_1 f p x 0 - eq_1 f p x s)
  (P.η₂ ≤ ρ ∧ x' = x + s ∧ σ' = max (P.γ₁ * σ) P.σmin) ∨
    (P.η₁ ≤ ρ ∧ ρ < P.η₂ ∧ x' = x + s ∧ σ' = σ) ∨
    (ρ < P.η₁ ∧ x' = x ∧ σ' = P.γ₂ * σ)

/-- Procedure 1.2 with a scaled weight. Let $\sigma \ge \sigma_{\min}$, let $(x', \sigma')$ be
given by Procedure 1.2 from $(x, \sigma, s)$, and let $c > 0$. Then the scaled weights satisfy the
update rule (2.4.4) of [cartis2022evaluation] with $\gamma_3 = \gamma_2$ and the lower bound
$c\,\sigma_{\min}$: `Optimization.ARUpdate η₁ η₂ γ₁ γ₂ γ₂ (c * σmin) ρ (c * σ) (c * σ')`. -/
theorem procedure_1_2_arUpdate_mul {P : SimpleParams} {f : E → ℝ} {p : ℕ} {x : E} {σ : ℝ}
    {s x' : E} {σ' : ℝ} (hσ : P.σmin ≤ σ) (h : procedure_1_2 P f p x σ s x' σ') {c : ℝ}
    (hc : 0 < c) :
    Optimization.ARUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ P.γ₂ (c * P.σmin)
      (Optimization.reductionRatio f x s (eq_1 f p x 0 - eq_1 f p x s)) (c * σ) (c * σ') := by
  have hσ0 : 0 ≤ σ := P.σmin_pos.le.trans hσ
  have hγσ : P.γ₁ * σ ≤ σ := mul_le_of_le_one_left hσ0 P.γ₁_lt_one.le
  have hγ₂ : σ ≤ P.γ₂ * σ := le_mul_of_one_le_left hσ0 P.one_lt_γ₂.le
  have h12 := P.η₁_le_η₂
  rcases h with ⟨h2, -, rfl⟩ | ⟨h1, h2, -, rfl⟩ | ⟨h1, -, rfl⟩
  · refine ⟨fun _ => ⟨?_, ?_⟩, fun _ h2' => absurd h2 (not_le.2 h2'),
      fun h1' => absurd (h12.trans h2) (not_le.2 h1')⟩
    · rw [mul_max_of_nonneg _ _ hc.le, max_comm, mul_left_comm]
    · exact mul_le_mul_of_nonneg_left (max_le hγσ hσ) hc.le
  · refine ⟨fun h2' => absurd h2' (not_le.2 h2), fun _ _ => ⟨le_rfl, ?_⟩,
      fun h1' => absurd h1 (not_le.2 h1')⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hγ₂ hc.le
  · refine ⟨fun h2' => absurd (h12.trans h2') (not_le.2 h1),
      fun h1' => absurd h1' (not_le.2 h1), fun _ => ?_⟩
    rw [mul_left_comm]
    exact ⟨le_rfl, le_rfl⟩

/-- Procedure 1.2 keeps the weight above its lower bound: if $\sigma \ge \sigma_{\min}$ and
$(x', \sigma')$ is given by Procedure 1.2 from $(x, \sigma, s)$, then $\sigma' \ge \sigma_{\min}$.
-/
theorem procedure_1_2_sigmaMin_le {P : SimpleParams} {f : E → ℝ} {p : ℕ} {x : E} {σ : ℝ}
    {s x' : E} {σ' : ℝ} (hσ : P.σmin ≤ σ) (h : procedure_1_2 P f p x σ s x' σ') :
    P.σmin ≤ σ' := by
  have hσ0 : 0 ≤ σ := P.σmin_pos.le.trans hσ
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact le_max_right _ _
  · exact hσ
  · exact hσ.trans (le_mul_of_one_le_left hσ0 P.one_lt_γ₂.le)

/-- Procedure 1.2 accepts the trial point exactly when $\rho \ge \eta_1$: if $(x', \sigma')$ is
given by Procedure 1.2 from $(x, \sigma, s)$, then $x' = x + s$ if $\rho \ge \eta_1$ and $x' = x$
otherwise, which is `Optimization.acceptStep η₁ f x s δpred`. -/
theorem procedure_1_2_eq_acceptStep {P : SimpleParams} {f : E → ℝ} {p : ℕ} {x : E} {σ : ℝ}
    {s x' : E} {σ' : ℝ} (h : procedure_1_2 P f p x σ s x' σ') :
    x' = Optimization.acceptStep P.η₁ f x s (eq_1 f p x 0 - eq_1 f p x s) := by
  rcases h with ⟨h2, rfl, -⟩ | ⟨h1, -, rfl, -⟩ | ⟨h1, rfl, -⟩
  · exact (Optimization.acceptStep_of_le (P.η₁_le_η₂.trans h2)).symm
  · exact (Optimization.acceptStep_of_le h1).symm
  · exact (Optimization.acceptStep_of_lt h1).symm

/-- **Procedure 1.2** of [cartis2026efficient] is an instance of the update rule (2.4.4) of
[cartis2022evaluation]. Let $\sigma \ge \sigma_{\min}$ and let $(x', \sigma')$ be given by
Procedure 1.2 from $(x, \sigma, s)$, with
$\rho = (f(x) - f(x + s)) / (t^p_x(0) - t^p_x(s))$. Then

* $\sigma'$ is an admissible successor of $\sigma$ in the sense of (2.4.4) with
  $\gamma_3 = \gamma_2$: $\max\{\sigma_{\min}, \gamma_1\sigma\} \le \sigma' \le \sigma$ if
  $\rho \ge \eta_2$, $\sigma \le \sigma' \le \gamma_2\sigma$ if $\eta_1 \le \rho < \eta_2$, and
  $\sigma' = \gamma_2\sigma$ if $\rho < \eta_1$;
* $\sigma' \ge \sigma_{\min}$;
* $x' = x + s$ if $\rho \ge \eta_1$ and $x' = x$ otherwise.

The update rule is `Optimization.ARUpdate`, and the new iterate is `Optimization.acceptStep`. -/
theorem procedure_1_2_arUpdate {P : SimpleParams} {f : E → ℝ} {p : ℕ} {x : E} {σ : ℝ}
    {s x' : E} {σ' : ℝ} (hσ : P.σmin ≤ σ) (h : procedure_1_2 P f p x σ s x' σ') :
    Optimization.ARUpdate P.η₁ P.η₂ P.γ₁ P.γ₂ P.γ₂ P.σmin
        (Optimization.reductionRatio f x s (eq_1 f p x 0 - eq_1 f p x s)) σ σ' ∧
      P.σmin ≤ σ' ∧ x' = Optimization.acceptStep P.η₁ f x s (eq_1 f p x 0 - eq_1 f p x s) := by
  refine ⟨?_, procedure_1_2_sigmaMin_le hσ h, procedure_1_2_eq_acceptStep h⟩
  simpa using procedure_1_2_arUpdate_mul hσ h one_pos

/-- **Algorithm 1.1** of [cartis2026efficient] (the generic AR$p$ framework), as a predicate on
sequences $(x_k, \sigma_k, s_k)$. It is parametrized by a subproblem termination condition
`TC x σ s` and an updating strategy `U x σ s x' σ'` (line 11). The run starts at $x_0$ with
$\sigma_0 > 0$, and for every $k$ such that $\|\nabla f(x_j)\| \ge \varepsilon$ for all $j \le k$:
the step decreases the model, $m^p_{x_k,\sigma_k}(s_k) < m^p_{x_k,\sigma_k}(0)$, it satisfies the
termination condition, and $(x_{k+1}, \sigma_{k+1})$ is given by the update. The algorithm returns
the first $x_k$ with $\|\nabla f(x_k)\| < \varepsilon$.

**Reading.** Line 3 recomputes $f$ and $\nabla f$ only when $x_k \ne x_{k-1}$; since the test
$\|\nabla f(x_k)\| < \varepsilon$ gives the same answer at equal points, the predicate checks it at
every $k$. The termination condition of line 10 and the updating strategy of line 11 are
parameters. -/
def algorithm_1_1 (f : E → ℝ) (p : ℕ) (ε : ℝ) (x₀ : E) (σ₀ : ℝ) (TC : E → ℝ → E → Prop)
    (U : E → ℝ → E → E → ℝ → Prop) (x : ℕ → E) (σ : ℕ → ℝ) (s : ℕ → E) : Prop :=
  x 0 = x₀ ∧ σ 0 = σ₀ ∧ 0 < σ₀ ∧
    ∀ k, (∀ j ≤ k, ε ≤ ‖fderiv ℝ f (x j)‖) →
      eq_2 f p (x k) (σ k) (s k) < eq_2 f p (x k) (σ k) 0 ∧ TC (x k) (σ k) (s k) ∧
        U (x k) (σ k) (s k) (x (k + 1)) (σ (k + 1))

/-- **Table 1** of [cartis2026efficient], AR$p$-Simple: Algorithm 1.1 with the update of
Procedure 1.2 and a given termination condition `TC`. -/
def ARpSimple (P : SimpleParams) (f : E → ℝ) (p : ℕ) (ε : ℝ) (x₀ : E) (σ₀ : ℝ)
    (TC : E → ℝ → E → Prop) (x : ℕ → E) (σ : ℕ → ℝ) (s : ℕ → E) : Prop :=
  algorithm_1_1 f p ε x₀ σ₀ TC (procedure_1_2 P f p) x σ s

/-! ### Complexity of AR$p$-Simple with (TC.r) -/

/-- The constants of the ARp method of [cartis2022evaluation] (Algorithm 4.1.1) that correspond to
AR$p$-Simple with (TC.r), the parameters $P$ of Procedure 1.2, the initial weight
$\sigma_0 \ge \sigma_{\min}$ and $\theta > 0$: the weights are scaled by $p!$ (initial weight
$p!\,\sigma_0$, lower bound $p!\,\sigma_{\min}$), the thresholds and the factors
$\gamma_1, \gamma_2$ are those of $P$, $\gamma_3 = \gamma_2$, $\theta_1 = \theta$, and
$\theta_2 = \theta_3 = 1$ (unused for first-order criticality).

**Reading.** Algorithm 1.1 does not ask $\sigma_0 \ge \sigma_{\min}$. The constants of
[cartis2022evaluation] require it, since the update rule (2.4.4) keeps $\sigma_k \ge \sigma_{\min}$
along the run. -/
noncomputable def simpleARpParams (P : SimpleParams) (p : ℕ) (σ₀ θ : ℝ) (hσ₀ : P.σmin ≤ σ₀)
    (hθ : 0 < θ) : Optimization.ARpParams where
  σ₀ := p ! * σ₀
  σmin := p ! * P.σmin
  η₁ := P.η₁
  η₂ := P.η₂
  γ₁ := P.γ₁
  γ₂ := P.γ₂
  γ₃ := P.γ₂
  θ₁ := θ
  θ₂ := 1
  θ₃ := 1
  σ₀_pos := by have := P.σmin_pos.trans_le hσ₀; positivity
  σmin_nonneg := by have := P.σmin_pos; positivity
  σmin_le_σ₀ := mul_le_mul_of_nonneg_left hσ₀ (by positivity)
  η₁_pos := P.η₁_pos
  η₁_le_η₂ := P.η₁_le_η₂
  η₂_lt_one := P.η₂_lt_one
  γ₁_pos := P.γ₁_pos
  γ₁_le_one := P.γ₁_lt_one.le
  one_lt_γ₂ := P.one_lt_γ₂
  γ₂_le_γ₃ := le_rfl
  θ₁_pos := hθ
  θ₂_pos := one_pos
  θ₃_pos := one_pos

/-- In a run of AR$p$-Simple from $\sigma_0 \ge \sigma_{\min}$, every weight $\sigma_k$ of an
iteration $k$ that is reached (the test $\|\nabla f(x_j)\| \ge \varepsilon$ holds for all
$j < k$) satisfies $\sigma_k \ge \sigma_{\min}$. -/
theorem ARpSimple.sigmaMin_le {P : SimpleParams} {f : E → ℝ} {p : ℕ} {ε : ℝ} {x₀ : E} {σ₀ : ℝ}
    {TC : E → ℝ → E → Prop} {x : ℕ → E} {σ : ℕ → ℝ} {s : ℕ → E}
    (h : ARpSimple P f p ε x₀ σ₀ TC x σ s) (hσ₀ : P.σmin ≤ σ₀) :
    ∀ k, (∀ j < k, ε ≤ ‖fderiv ℝ f (x j)‖) → P.σmin ≤ σ k := by
  intro k
  induction k with
  | zero => exact fun _ => h.2.1 ▸ hσ₀
  | succ k ih =>
    intro hk
    exact procedure_1_2_sigmaMin_le (ih fun j hj => hk j (Nat.lt_succ_of_lt hj))
      (h.2.2.2 k fun j hj => hk j (Nat.lt_succ_of_le hj)).2.2

/-- **§1.1** of [cartis2026efficient]: AR$p$-Simple with (TC.r) is a run of AR$p$ in the sense of
[cartis2022evaluation]. Let $P$ be parameters of Procedure 1.2, $\sigma_0 \ge \sigma_{\min}$,
$\theta > 0$, and let $(x_k, \sigma_k, s_k)$ be a run of AR$p$-Simple from $x_0$ and $\sigma_0$
with tolerance $\varepsilon$ and the termination condition (TC.r)
$\|\nabla m^p_{x_k,\sigma_k}(s_k)\| \le \theta\|s_k\|^p$. Then $(x_k, s_k, p!\,\sigma_k)$ is a run
of Algorithm 4.1.1 of [cartis2022evaluation] for first-order criticality ($q = 1$) with the
constants `CartisHauserLiuWelzelZhu.simpleARpParams` (weights scaled by $p!$, $\gamma_3 = \gamma_2$,
$\theta_1 = \theta$) and the termination test $\|\nabla f(x_k)\| \le \varepsilon$.

**Reading.** Algorithm 1.1 stops at the first $k$ with $\|\nabla f(x_k)\| < \varepsilon$; the run
of [cartis2022evaluation] stops at the first $k$ with $\|\nabla f(x_k)\| \le \varepsilon$, which is
reached no later, and up to that iteration both runs impose the same conditions. The hypothesis
$\sigma_{\min} \le \sigma_0$ is not part of Algorithm 1.1; it is needed on this route, because the
update rule (2.4.4) of [cartis2022evaluation] is only matched by Procedure 1.2 for
$\sigma_k \ge \sigma_{\min}$ (`CartisHauserLiuWelzelZhu.procedure_1_2_arUpdate`).

The run is `Optimization.IsARpRun`. The model (2) is the book model with weight $p!\,\sigma_k$
(`CartisHauserLiuWelzelZhu.eq_2_eq_regularizedModel`), and Procedure 1.2 is the update rule
(2.4.4) (`CartisHauserLiuWelzelZhu.procedure_1_2_arUpdate`). -/
theorem ARpSimple_isARpRun {P : SimpleParams} {f : E → ℝ} {p : ℕ} {ε : ℝ} {x₀ : E} {σ₀ θ : ℝ}
    (hσ₀ : P.σmin ≤ σ₀) (hθ : 0 < θ) {x : ℕ → E} {σ : ℕ → ℝ} {s : ℕ → E}
    (h : ARpSimple P f p ε x₀ σ₀ (fun x σ s => tc_r f p x σ θ s) x σ s) :
    Optimization.IsARpRun f p (simpleARpParams P p σ₀ θ hσ₀ hθ) 1
      (fun k => ‖fderiv ℝ f (x k)‖ ≤ ε) x s (fun k => p ! * σ k) := by
  have hguard : ∀ k, (∀ j ≤ k, ¬ ‖fderiv ℝ f (x j)‖ ≤ ε) → ∀ j ≤ k, ε ≤ ‖fderiv ℝ f (x j)‖ :=
    fun k hk j hj => (not_le.1 (hk j hj)).le
  have hfac : (0 : ℝ) < p ! := by positivity
  refine ⟨by simp [h.2.1, simpleARpParams], fun k hk htk => ?_, fun k hk => ?_⟩
  · have hk' : ∀ j ≤ k, ¬ ‖fderiv ℝ f (x j)‖ ≤ ε := fun j hj => by
      rcases hj.lt_or_eq with hj | rfl
      · exact (Optimization.IsARRun.forall_lt_not_stop_iff.1 hk) j hj
      · exact htk
    obtain ⟨hdec, htc, -⟩ := h.2.2.2 k (hguard k hk')
    rw [eq_2_eq_regularizedModel] at hdec
    refine ⟨hdec, ?_, fun h2 => absurd h2 (by omega), fun h3 => absurd h3 (by omega)⟩
    have := htc
    rw [tc_r, eq_2_eq_regularizedModel] at this
    exact this
  · have hk' := Optimization.IsARRun.forall_le_not_stop_iff.1 hk
    have hU := (h.2.2.2 k (hguard k hk')).2.2
    have hσk := h.sigmaMin_le hσ₀ k fun j hj => hguard k hk' j hj.le
    refine ⟨?_, procedure_1_2_arUpdate_mul hσk hU hfac⟩
    exact procedure_1_2_eq_acceptStep hU

/-- The bound $\sigma_{\max} = \max\{p!\,\sigma_0, \gamma_2 L / (1 - \eta_2)\}$ on the scaled
weights $p!\,\sigma_k$ of a run of AR$p$-Simple, (4.1.19) of [cartis2022evaluation] with
$\gamma_3 = \gamma_2$. -/
noncomputable def simpleSigmaMax (P : SimpleParams) (p : ℕ) (σ₀ L : ℝ) : ℝ :=
  max (p ! * σ₀) (P.γ₂ * L / (1 - P.η₂))

/-- The decrease constant of AR$p$-Simple with (TC.r), (4.1.32) of [cartis2022evaluation]:
$$\kappa = \frac{\eta_1\, p!\,\sigma_{\min}}{(p+1)!}
  \Bigl(\frac{p!}{L + \sigma_{\max} + \theta\, p!}\Bigr)^{(p+1)/p},$$
with $\sigma_{\max}$ = `CartisHauserLiuWelzelZhu.simpleSigmaMax`. A successful iteration decreases
$f$ by at least $\kappa\|\nabla f(x_{k+1})\|^{(p+1)/p}$. -/
noncomputable def simpleKappa (P : SimpleParams) (p : ℕ) (σ₀ θ L : ℝ) : ℝ :=
  P.η₁ * (p ! * P.σmin) / ((p + 1)! : ℝ) *
    ((p ! : ℝ) / (L + simpleSigmaMax P p σ₀ L + θ * p !)) ^ (((p : ℝ) + 1) / p)

/-- The decrease constant of AR$p$-Simple is positive when $L \ge 0$ and $\sigma_0 > 0$. -/
theorem simpleKappa_pos (P : SimpleParams) (p : ℕ) {σ₀ θ L : ℝ} (hσ₀ : 0 < σ₀) (hθ : 0 < θ)
    (hL : 0 ≤ L) : 0 < simpleKappa P p σ₀ θ L := by
  have := P.η₁_pos
  have := P.σmin_pos
  have : 0 < simpleSigmaMax P p σ₀ L := lt_max_of_lt_left (by positivity)
  unfold simpleKappa
  positivity

/-- **§1.1** of [cartis2026efficient], the complexity of AR$p$-Simple with (TC.r) (the optimal
$O(\varepsilon^{-(p+1)/p})$ bound of [birgin2017worst] and [cartis2022evaluation]). Let
$f : E \to \mathbb{R}$ be bounded below by $f_{\mathrm{low}}$ and $p$ times continuously
differentiable with $\nabla^p f$ Lipschitz continuous with constant $L \ge 0$, let $p \ge 1$,
$\varepsilon > 0$, $\theta > 0$, $\sigma_0 \ge \sigma_{\min}$, and let $(x_k, \sigma_k, s_k)$ be a
run of AR$p$-Simple from $x_0$ and $\sigma_0$ with (TC.r). Then there is a first $k_\varepsilon$
with $\|\nabla f(x_{k_\varepsilon})\| \le \varepsilon$, and with
$\kappa_A = 1 + |\log\gamma_1| / \log\gamma_2$, the decrease constant $\kappa$
(`CartisHauserLiuWelzelZhu.simpleKappa`) and $\sigma_{\max}$
(`CartisHauserLiuWelzelZhu.simpleSigmaMax`), the numbers of evaluations of $f$ and of its
derivatives up to $k_\varepsilon$ are at most
$$\frac{\kappa_A (f(x_0) - f_{\mathrm{low}})}{\kappa\, \varepsilon^{(p+1)/p}} +
  \frac{|\log\gamma_1| + \log(\sigma_{\max} / (p!\,\sigma_0))}{\log\gamma_2} + 2
  \quad\text{and}\quad
  \frac{f(x_0) - f_{\mathrm{low}}}{\kappa\, \varepsilon^{(p+1)/p}} + 2.$$

**Reading.** The paper states the bound without proof, citing [birgin2017worst] and
[cartis2022evaluation]. It is derived here from the ARp run of [cartis2022evaluation]
(`CartisHauserLiuWelzelZhu.ARpSimple_isARpRun`), for every $\theta > 0$, and the paper's test
$\|\nabla f(x_k)\| < \varepsilon$ is replaced by the first hit of
$\|\nabla f(x_k)\| \le \varepsilon$, which is reached no later. The hypothesis
$\sigma_{\min} \le \sigma_0$ is not part of Algorithm 1.1; this route needs it, since the update
rule (2.4.4) of [cartis2022evaluation] needs $\sigma_k \ge \sigma_{\min}$.

The counts are `Optimization.funEvalCount` and `Optimization.derivEvalCount`, the latter counting
the successful iterations $\rho_k \ge \eta_1$. -/
theorem ARpSimple_complexity {P : SimpleParams} {f : E → ℝ} {p : ℕ} {ε : ℝ} {x₀ : E}
    {σ₀ θ L flow : ℝ} (hσ₀ : P.σmin ≤ σ₀) (hθ : 0 < θ) (hlow : ∀ y, flow ≤ f y)
    (hf : ContDiff ℝ p f) (hL : IteratedFDerivLipschitzOn f p L univ) (hL0 : 0 ≤ L)
    (hp : 1 ≤ p) (hε : 0 < ε) {x : ℕ → E} {σ : ℕ → ℝ} {s : ℕ → E}
    (h : ARpSimple P f p ε x₀ σ₀ (fun x σ s => tc_r f p x σ θ s) x σ s) :
    ∃ kε, Optimization.IsFirstHit (fun k => ‖fderiv ℝ f (x k)‖ ≤ ε) kε ∧
      (Optimization.funEvalCount kε : ℝ) ≤
        (1 + |Real.log P.γ₁| / Real.log P.γ₂) * (f x₀ - flow) /
            (simpleKappa P p σ₀ θ L * ε ^ (((p : ℝ) + 1) / p)) +
          ((|Real.log P.γ₁| + Real.log (simpleSigmaMax P p σ₀ L / (p ! * σ₀))) /
            Real.log P.γ₂ + 2) ∧
      (Optimization.derivEvalCount (fun k => P.η₁ ≤ Optimization.taylorRatio f p x s k) kε : ℝ) ≤
        (f x₀ - flow) / (simpleKappa P p σ₀ θ L * ε ^ (((p : ℝ) + 1) / p)) + 2 := by
  have hr := ARpSimple_isARpRun hσ₀ hθ h
  set P' := simpleARpParams P p σ₀ θ hσ₀ hθ
  set e := ((p : ℝ) + 1) / p
  have hκ := simpleKappa_pos P p (P.σmin_pos.trans_le hσ₀) hθ hL0 (σ₀ := σ₀)
  have hδ : 0 < simpleKappa P p σ₀ θ L * ε ^ e := mul_pos hκ (Real.rpow_pos_of_pos hε _)
  have hmono : ∀ k, (∀ j ≤ k, ¬ Optimization.IsARRun.Stop
      (fun k => ‖fderiv ℝ f (x k)‖ ≤ ε) (fun _ => False) j) → f (x (k + 1)) ≤ f (x k) := by
    intro k hk
    have hk' := Optimization.IsARRun.forall_le_not_stop_iff.1 hk
    have hσ0 := hr.sigma_pos (k := k) fun j hj => hk' j hj.le
    have hdec := Optimization.lt_taylorDecrement_of_regularizedModel_lt (hr.step_spec hk').decrease
    exact (hr.toIsARRun.accept k hk).le (w := f) rfl
      (lt_of_le_of_lt (by positivity) hdec)
  obtain ⟨kε, hk, hF, hD⟩ := hr.toIsARRun.exists_isFirstHit_of_decrease
    (σmax := Optimization.arSigmaMax P'.toARParams L)
    (fun k hk => (hr.sigma_le hf hL (Optimization.IsARRun.forall_lt_not_stop_iff.1 hk)).2)
    (V := fun k => f (x k)) (Vlow := flow) hδ hmono (fun k _ => hlow _) (fun k hk hs => by
      have hk' := Optimization.IsARRun.forall_le_not_stop_iff.1 hk
      have hg : ε < ‖fderiv ℝ f (x (k + 1))‖ := not_le.1 (hk' (k + 1) le_rfl)
      have h1 := (hr.decrease_ge hf hL hL0 hp hp (fun j hj => hk' j (hj.trans k.le_succ)) hs).2.1
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hg.le (by positivity)) hκ.le)
  refine ⟨kε, Optimization.IsARRun.isFirstHit_stop_iff.1 hk, ?_, ?_⟩
  · refine hF.trans_eq ?_
    simp only [h.1, mul_div_assoc]
    rfl
  · refine hD.trans_eq ?_
    simp only [h.1]

end CartisHauserLiuWelzelZhu
