/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.AcceleratedGradient.AveragedGradient
import Numlib.Optimization.AcceleratedGradient.Potential

/-!
# Accelerated gradient descent with two restarts and adaptive Lipschitz estimates

This file formalizes Algorithm 4.1 of [marumo2024parameter], a parameter-free accelerated gradient
descent (AGD) for nonconvex $f : E \to \mathbb{R}$ on a real Hilbert space $E$. Its inputs are
$x_{\rm init} \in E$, $L_{\rm init}, M_0 > 0$, $\alpha > 1$, $0 < \beta \le 1$, and the choice of
the update rule (4.9) or (4.10) of the Hessian-Lipschitz estimate. The algorithm runs AGD with
momentum $\theta_k = k/(k+1)$ and a fixed estimate $L$ of the gradient-Lipschitz constant during an
**epoch**. At iteration $k \ge 1$ of an epoch started at $x_0$ it checks
$$f(x_k) \le f(x_0) - \frac{L S_k}{2(k+1)}, \tag{4.3}$$
where $S_k = \sum_{i=1}^k \|x_i - x_{i-1}\|^2$. If (4.3) fails, it restarts from $x_{k-1}$ with
$L \leftarrow \alpha L$ (an *unsuccessful* restart). Otherwise it checks
$$(k+1)^5 M_k^2 S_k \le L^2 \tag{4.4}$$
and, if (4.4) fails, restarts from $x_k$ with $L \leftarrow \beta L$ (a *successful* restart). A
restart resets the epoch counter to $0$ and the estimate $M_k$ to $M_0$. The estimate $M_k$ is
$M_k = \max\{M_{k-1}, \text{ratios at } k\}$, (4.9) or (4.10), which makes the Hessian-free
inequalities (4.7), (4.8) (and (4.11) for (4.10)) hold by construction.

The file proves these inequalities, the epoch forms of Lemma 5.2, Proposition 5.4 and Lemma 5.6,
Proposition 5.1 ($L \le \max\{L_{\rm init}, \alpha L_f\}$), the epoch structure of the run, and that
the run depends on $f$ only through $f$ and $\nabla f$ at $1 + 2K$ or $1 + 3K$ points.

## Main definitions

* `AcceleratedGradient.AdaptiveRestart.Params`, `AcceleratedGradient.AdaptiveRestart.HessianRule`:
  the inputs.
* `AcceleratedGradient.AdaptiveRestart.trapezoidRatio`,
  `AcceleratedGradient.AdaptiveRestart.extrapolationRatio`,
  `AcceleratedGradient.AdaptiveRestart.averageRatio`, `AcceleratedGradient.AdaptiveRestart.hessEst`:
  the estimate $M_k$ of (4.9), (4.10).
* `AcceleratedGradient.AdaptiveRestart.DescentCondition`,
  `AcceleratedGradient.AdaptiveRestart.DisplacementCondition`: (4.3), (4.4).
* `AcceleratedGradient.AdaptiveRestart.State`, `AcceleratedGradient.AdaptiveRestart.step`,
  `AcceleratedGradient.AdaptiveRestart.state`, `AcceleratedGradient.AdaptiveRestart.output`:
  Algorithm 4.1 as a state machine and its averaged solution $z_K$.
* `AcceleratedGradient.AdaptiveRestart.numSuccessful`,
  `AcceleratedGradient.AdaptiveRestart.numUnsuccessful`: the restart counts.
* `AcceleratedGradient.AdaptiveRestart.Params.lbar`,
  `AcceleratedGradient.AdaptiveRestart.Params.mbar`:
  $\bar L = \max\{L_{\rm init}, \alpha L_f\}$ and $\bar M = \max\{M_0, M_f\}$.
* `AcceleratedGradient.AdaptiveRestart.evalPoints`,
  `AcceleratedGradient.AdaptiveRestart.evalPointsUpTo`: the points evaluated by the run.

## Main results

* `AcceleratedGradient.AdaptiveRestart.trapezoid_le_hessEst`,
  `AcceleratedGradient.AdaptiveRestart.extrapolation_le_hessEst`,
  `AcceleratedGradient.AdaptiveRestart.norm_gradient_avgIter_le_hessEst`: (4.7), (4.8), (4.11) hold
  with the constant $M_k$.
* `AcceleratedGradient.AdaptiveRestart.hessEst_isLeast`: rule (4.9) gives the least admissible
  value.
* `AcceleratedGradient.AdaptiveRestart.descentCondition_of_lipschitz`: Lemma 5.2, (4.4) at
  $k - 1$ implies (4.3) at $k$ when $L \ge L_f$.
* `AcceleratedGradient.AdaptiveRestart.hessEst_le_max`: Proposition 5.4, $M_k \le \bar M$.
* `AcceleratedGradient.AdaptiveRestart.exists_norm_gradient_avgIter_le`,
  `AcceleratedGradient.AdaptiveRestart.exists_norm_gradient_avgIter_le_averaged`: Lemma 5.6, a
  small gradient at some averaged iterate of a long epoch.
* `AcceleratedGradient.AdaptiveRestart.state_sub_add_eq`,
  `AcceleratedGradient.AdaptiveRestart.conditions_of_state`,
  `AcceleratedGradient.AdaptiveRestart.output_eq`: the epoch structure of the run.
* `AcceleratedGradient.AdaptiveRestart.state_L_le`: Proposition 5.1, $L \le \bar L$.
* `AcceleratedGradient.AdaptiveRestart.state_congr`,
  `AcceleratedGradient.AdaptiveRestart.length_evalPointsUpTo`: the first $K$ iterations use $f$
  and $\nabla f$ at $1 + 2K$ (rule (4.9)) or $1 + 3K$ (rule (4.10)) points.

## Implementation notes

* Inside an epoch every quantity of the algorithm ($x_k$, $y_k$, $S_k$, $Z_k$, $\bar y_k$, $M_k$)
  is a function of the epoch data $(x_0, L)$ and the counter $k$, given by the sequences of
  `Numlib.Optimization.AcceleratedGradient.Basic` with $\theta$ =
  `AcceleratedGradient.restartMomentum` and by `AcceleratedGradient.AdaptiveRestart.hessEst`. The
  state between iterations is therefore the triple $(x_0, L, k)$ of epoch start, current estimate
  and epoch counter. One pass of the loop (Lines 3–9) is `AcceleratedGradient.AdaptiveRestart.step`,
  and the state after $K$ passes is its $K$-fold iterate. The total iteration counter $K$ of
  [marumo2024parameter] is the iterate index. The solution at total iteration $K \ge 1$ is
  $z_K = \bar y_k$, computed from the state after $K - 1$ passes with $k$ its counter plus one.
* The iteration with counter $k$ evaluates $f$ and $\nabla f$ at the new points $x_k, y_k$ (and
  $\nabla f$ at $\bar y_k$ for rule (4.10)); everything else it reads was evaluated earlier.
* Divisions by zero in the ratios (when $y_k = x_k$, $x_k = x_{k-1}$, or $k = 1$ or $S_k = 0$ in
  the last ratio of (4.10)) give $0$. Since $M_k \ge M_0 > 0$, such a ratio never affects the
  maximum, and the corresponding inequality (4.7), (4.8) or (4.11) holds trivially.
* The branching in `AcceleratedGradient.AdaptiveRestart.step` uses classical decidability.
* Assumption 1.1(a) of [marumo2024parameter] is stated as `Differentiable ℝ f` together with
  `∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖`, and Assumption 1.1(b) as
  `Differentiable ℝ f`, `Differentiable ℝ (gradient f)` and
  `∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤ Mf * ‖x - y‖`.
-/

open Finset

open scoped RealInnerProductSpace

namespace AcceleratedGradient.AdaptiveRestart

/-! ### Inputs -/

/-- The inputs of Algorithm 4.1 of [marumo2024parameter] other than the initial point
$x_{\rm init}$: an initial estimate $L_{\rm init} > 0$ of the gradient-Lipschitz constant, an
initial estimate $M_0 > 0$ of the Hessian-Lipschitz constant, an increase factor $\alpha > 1$ and a
decrease factor $0 < \beta \le 1$ of the estimate $L$. -/
structure Params where
  /-- The initial estimate $L_{\rm init}$ of the gradient-Lipschitz constant. -/
  Linit : ℝ
  /-- The initial estimate $M_0$ of the Hessian-Lipschitz constant. -/
  M₀ : ℝ
  /-- The increase factor $\alpha$ of $L$ at an unsuccessful restart. -/
  α : ℝ
  /-- The decrease factor $\beta$ of $L$ at a successful restart. -/
  β : ℝ
  /-- $L_{\rm init} > 0$. -/
  Linit_pos : 0 < Linit
  /-- $M_0 > 0$. -/
  M₀_pos : 0 < M₀
  /-- $\alpha > 1$. -/
  one_lt_α : 1 < α
  /-- $\beta > 0$. -/
  β_pos : 0 < β
  /-- $\beta \le 1$. -/
  β_le_one : β ≤ 1

/-- The choice of the update rule of the Hessian-Lipschitz estimate $M_k$ in Algorithm 4.1 of
[marumo2024parameter]: `basic` is rule (4.9), `averaged` is rule (4.10). -/
inductive HessianRule
  /-- Rule (4.9). -/
  | basic
  /-- Rule (4.10). -/
  | averaged
  deriving DecidableEq

/-- The number of points at which one iteration newly evaluates $f$ or $\nabla f$: two for
rule (4.9), three for rule (4.10). -/
def HessianRule.numEvals : HessianRule → ℕ
  | .basic => 2
  | .averaged => 3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "θ" => restartMomentum

/-! ### The Hessian-Lipschitz estimate -/

/-- The **trapezoidal ratio**, the second entry of (4.9) in [marumo2024parameter], at iteration
$k$ of the epoch $(x_0, L)$:
$$\frac{12\bigl(f(y_k) - f(x_k) - \frac12\langle\nabla f(y_k) + \nabla f(x_k),
  y_k - x_k\rangle\bigr)}{\|y_k - x_k\|^3}.$$

It is $0$ when $y_k = x_k$ (division by zero). -/
noncomputable def trapezoidRatio (f : E → ℝ) (L : ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  12 * (f (yIter f L θ x₀ k) - f (xIter f L θ x₀ k) -
      1 / 2 * ⟪gradient f (yIter f L θ x₀ k) + gradient f (xIter f L θ x₀ k),
        yIter f L θ x₀ k - xIter f L θ x₀ k⟫) / ‖yIter f L θ x₀ k - xIter f L θ x₀ k‖ ^ 3

/-- The **extrapolation ratio**, the third entry of (4.9) in [marumo2024parameter], at
iteration $k$ of the epoch $(x_0, L)$:
$$\frac{\|\nabla f(y_k) + \theta_k \nabla f(x_{k-1}) - (1 + \theta_k)\nabla f(x_k)\|}
  {\theta_k \|x_k - x_{k-1}\|^2}.$$

It is $0$ when $x_k = x_{k-1}$ (division by zero); for $k = 0$, $x_{k-1}$ is read as $x_0$. -/
noncomputable def extrapolationRatio (f : E → ℝ) (L : ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  ‖gradient f (yIter f L θ x₀ k) + θ k • gradient f (xIter f L θ x₀ (k - 1)) -
      (1 + θ k) • gradient f (xIter f L θ x₀ k)‖ /
    (θ k * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 2)

/-- The **averaging ratio**, the fourth entry of (4.10) in [marumo2024parameter], at iteration
$k$ of the epoch $(x_0, L)$:
$$\frac{16\bigl(Z_k^2 \|\nabla f(\bar y_k)\| - Z_k L \|x_k - x_{k-1}\|\bigr)}
  {(k-1)(k+5)^2 S_k},$$
where $Z_k$, $\bar y_k$ and $S_k$ are `AcceleratedGradient.avgNormalizer`,
`AcceleratedGradient.avgIter` and `AcceleratedGradient.sqStepSum`. It is $0$ when the denominator
vanishes. -/
noncomputable def averageRatio (f : E → ℝ) (L : ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  16 * (avgNormalizer θ k ^ 2 * ‖gradient f (avgIter f L θ x₀ k)‖ -
      avgNormalizer θ k * L * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖) /
    (((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 * sqStepSum f L θ x₀ k)

/-- The **Hessian-Lipschitz estimate** $M_k$ of the epoch $(x_0, L)$, (4.9) or (4.10) of
[marumo2024parameter]: $M_0$ is the input, and $M_{k+1}$ is the maximum of $M_k$, the
trapezoidal ratio and the extrapolation ratio at $k + 1$, together with the averaging ratio at
$k + 1$ for rule (4.10). -/
noncomputable def hessEst (rule : HessianRule) (M₀ : ℝ) (f : E → ℝ) (L : ℝ) (x₀ : E) : ℕ → ℝ
  | 0 => M₀
  | k + 1 =>
    match rule with
    | .basic => max (max (hessEst rule M₀ f L x₀ k) (trapezoidRatio f L x₀ (k + 1)))
        (extrapolationRatio f L x₀ (k + 1))
    | .averaged => max (max (max (hessEst rule M₀ f L x₀ k) (trapezoidRatio f L x₀ (k + 1)))
        (extrapolationRatio f L x₀ (k + 1))) (averageRatio f L x₀ (k + 1))

section Estimate

variable {rule : HessianRule} {M₀ L : ℝ} {f : E → ℝ} {x₀ : E}

/-- $M_0$ is the input estimate. -/
@[simp]
theorem hessEst_zero : hessEst rule M₀ f L x₀ 0 = M₀ := rfl

/-- Rule (4.9): $M_{k+1}$ is the maximum of $M_k$ and the two ratios at $k + 1$. -/
theorem hessEst_succ_basic (k : ℕ) :
    hessEst .basic M₀ f L x₀ (k + 1) = max (max (hessEst .basic M₀ f L x₀ k)
      (trapezoidRatio f L x₀ (k + 1))) (extrapolationRatio f L x₀ (k + 1)) := rfl

/-- Rule (4.10): $M_{k+1}$ is the maximum of $M_k$ and the three ratios at $k + 1$. -/
theorem hessEst_succ_averaged (k : ℕ) :
    hessEst .averaged M₀ f L x₀ (k + 1) = max (max (max (hessEst .averaged M₀ f L x₀ k)
      (trapezoidRatio f L x₀ (k + 1))) (extrapolationRatio f L x₀ (k + 1)))
      (averageRatio f L x₀ (k + 1)) := rfl

/-- For both rules, $M_k \le M_{k+1}$. -/
theorem hessEst_le_hessEst_succ (k : ℕ) :
    hessEst rule M₀ f L x₀ k ≤ hessEst rule M₀ f L x₀ (k + 1) := by
  cases rule
  · simp only [hessEst_succ_basic, le_max_iff, le_refl, true_or]
  · simp only [hessEst_succ_averaged, le_max_iff, le_refl, true_or]

/-- For both rules, the trapezoidal ratio at $k + 1$ is at most $M_{k+1}$. -/
theorem trapezoidRatio_le_hessEst (k : ℕ) :
    trapezoidRatio f L x₀ (k + 1) ≤ hessEst rule M₀ f L x₀ (k + 1) := by
  cases rule
  · simp only [hessEst_succ_basic, le_max_iff, le_refl, true_or, or_true]
  · simp only [hessEst_succ_averaged, le_max_iff, le_refl, true_or, or_true]

/-- For both rules, the extrapolation ratio at $k + 1$ is at most $M_{k+1}$. -/
theorem extrapolationRatio_le_hessEst (k : ℕ) :
    extrapolationRatio f L x₀ (k + 1) ≤ hessEst rule M₀ f L x₀ (k + 1) := by
  cases rule
  · simp only [hessEst_succ_basic, le_max_iff, le_refl, or_true]
  · simp only [hessEst_succ_averaged, le_max_iff, le_refl, true_or, or_true]

/-- For rule (4.10), the averaging ratio at $k + 1$ is at most $M_{k+1}$. -/
theorem averageRatio_le_hessEst (k : ℕ) :
    averageRatio f L x₀ (k + 1) ≤ hessEst .averaged M₀ f L x₀ (k + 1) := by
  rw [hessEst_succ_averaged]; exact le_max_right _ _

/-- The estimates of an epoch do not decrease: $k \mapsto M_k$ is monotone, for both rules. -/
theorem hessEst_mono : Monotone (hessEst rule M₀ f L x₀) :=
  monotone_nat_of_le_succ fun k => hessEst_le_hessEst_succ k

/-- $M_0 \le M_k$ for every $k$. -/
theorem le_hessEst (k : ℕ) : M₀ ≤ hessEst rule M₀ f L x₀ k :=
  hessEst_mono (Nat.zero_le k)

/-- The ratio $c a / d$ is at most $M$ when $0 < d$ and $a \le (M / c) d$, and conversely. -/
private theorem div_le_iff_aux {a c d M : ℝ} (hc : 0 < c) (hd : 0 < d) :
    c * a / d ≤ M ↔ a ≤ M / c * d := by
  rw [div_le_iff₀ hd, div_mul_eq_mul_div, le_div_iff₀ hc]; constructor <;> intro h <;> linarith

/-- The trapezoidal inequality holds with the estimate: for both rules and every $k$,
$$f(y_k) - f(x_k) \le \frac12\langle\nabla f(y_k) + \nabla f(x_k), y_k - x_k\rangle +
  \frac{M_k}{12}\|y_k - x_k\|^3.$$
This is (4.7) of [marumo2024parameter], which holds by construction of $M_k$.

If $y_k = x_k$ (in particular for $k = 0$), both sides vanish. -/
theorem trapezoid_le_hessEst (k : ℕ) :
    f (yIter f L θ x₀ k) - f (xIter f L θ x₀ k) ≤
      1 / 2 * ⟪gradient f (yIter f L θ x₀ k) + gradient f (xIter f L θ x₀ k),
        yIter f L θ x₀ k - xIter f L θ x₀ k⟫ +
      hessEst rule M₀ f L x₀ k / 12 * ‖yIter f L θ x₀ k - xIter f L θ x₀ k‖ ^ 3 := by
  rcases eq_or_ne (yIter f L θ x₀ k) (xIter f L θ x₀ k) with h | h
  · rw [h]; simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · simp at h
    · exact ⟨j, rfl⟩
  have hd : 0 < ‖yIter f L θ x₀ (j + 1) - xIter f L θ x₀ (j + 1)‖ ^ 3 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity
  have h₁ := trapezoidRatio_le_hessEst (rule := rule) (M₀ := M₀) (f := f) (L := L) (x₀ := x₀) j
  rw [trapezoidRatio, mul_div_assoc, ← mul_div_assoc, div_le_iff_aux (by norm_num) hd] at h₁
  linarith

/-- The extrapolation inequality holds with the estimate: for both rules and every $k$,
$$\|\nabla f(y_k) + \theta_k\nabla f(x_{k-1}) - (1 + \theta_k)\nabla f(x_k)\| \le
  \theta_k M_k \|x_k - x_{k-1}\|^2.$$
This is (4.8) of [marumo2024parameter], which holds by construction of $M_k$.

If $x_k = x_{k-1}$ then $y_k = x_k$ and the left side is $0$. -/
theorem extrapolation_le_hessEst (k : ℕ) :
    ‖gradient f (yIter f L θ x₀ k) + θ k • gradient f (xIter f L θ x₀ (k - 1)) -
        (1 + θ k) • gradient f (xIter f L θ x₀ k)‖ ≤
      θ k * hessEst rule M₀ f L x₀ k * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 2 := by
  rcases eq_or_ne (xIter f L θ x₀ k) (xIter f L θ x₀ (k - 1)) with h | h
  · have hy : yIter f L θ x₀ k = xIter f L θ x₀ k := by
      rw [yIter_eq, h, sub_self, smul_zero, add_zero]
    rw [hy, ← h, sub_self, norm_zero]
    simp only [add_smul, one_smul]
    rw [add_sub_add_left_eq_sub, sub_self, norm_zero]
    simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · simp at h
    · exact ⟨j, rfl⟩
  have hd : 0 < θ (j + 1) * ‖xIter f L θ x₀ (j + 1) - xIter f L θ x₀ (j + 1 - 1)‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 h); have := restartMomentum_pos (j + 1); positivity
  have h₁ := extrapolationRatio_le_hessEst (rule := rule) (M₀ := M₀) (f := f) (L := L) (x₀ := x₀) j
  rw [extrapolationRatio, div_le_iff₀ hd] at h₁
  linarith

/-- For both rules and $M_0 \ge 0$, the inequalities (4.7) and (4.8) of [marumo2024parameter] hold
at every $k$ with the constant $M_k$, as `AcceleratedGradient.HessianFreeBounds`. -/
theorem hessianFreeBounds_hessEst (hM₀ : 0 ≤ M₀) (k : ℕ) :
    HessianFreeBounds f L θ x₀ (hessEst rule M₀ f L x₀ k) k :=
  ⟨hM₀.trans (le_hessEst k), trapezoid_le_hessEst k, extrapolation_le_hessEst k⟩

/-- If $y_0 = \dots = y_{k-1} = z$, then (4.11) holds with equality and without the last term:
$\|\nabla f(\bar y_k)\| = \frac{L}{Z_k}\|x_k - x_{k-1}\|$. -/
private theorem norm_gradient_avgIter_of_const (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) {z : E}
    (hz : ∀ i < k, yIter f L θ x₀ i = z) :
    ‖gradient f (avgIter f L θ x₀ k)‖ =
      L / avgNormalizer θ k * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ := by
  have hθ : ∀ j < k, 0 ≤ θ j := fun j _ => restartMomentum_nonneg j
  have hz' : avgIter f L θ x₀ k = z := by
    rw [avgIter, Finset.sum_congr rfl fun i hi => by rw [hz i (Finset.mem_range.1 hi)],
      ← Finset.sum_smul, sum_avgWeight θ hk hθ, one_smul]
  have h := sum_avgWeight_smul_gradient f θ x₀ hL.ne' k
  rw [Finset.sum_congr rfl fun i hi => by rw [hz i (Finset.mem_range.1 hi)],
    ← Finset.sum_smul, sum_avgWeight θ hk hθ, one_smul] at h
  have hZ : 0 < avgNormalizer θ k := zero_lt_one.trans_le (one_le_avgNormalizer θ hk hθ)
  rw [hz', h, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]

/-- The gradient bound at the averaged iterate holds with the estimate of rule (4.10): for
$M_0 \ge 0$, $L > 0$ and $k \ge 1$,
$$\|\nabla f(\bar y_k)\| \le \frac{L}{Z_k}\|x_k - x_{k-1}\| +
  \frac{(k-1)(k+5)^2}{16 Z_k^2} M_k S_k.$$
This is (4.11) of [marumo2024parameter], which holds by construction of $M_k$.

When the denominator of the averaging ratio vanishes ($k = 1$ or $S_k = 0$), all $y_i$ with
$i < k$ coincide and the inequality holds with equality without the last term, by
`AcceleratedGradient.sum_avgWeight_smul_gradient`. -/
theorem norm_gradient_avgIter_le_hessEst (hM₀ : 0 ≤ M₀) (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    ‖gradient f (avgIter f L θ x₀ k)‖ ≤
      L / avgNormalizer θ k * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ +
        ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / (16 * avgNormalizer θ k ^ 2) *
          hessEst .averaged M₀ f L x₀ k * sqStepSum f L θ x₀ k := by
  have hZ : 1 ≤ avgNormalizer θ k := one_le_avgNormalizer θ hk fun j _ => restartMomentum_nonneg j
  have hk' : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    rw [sub_nonneg]; exact_mod_cast hk
  have hM : 0 ≤ hessEst .averaged M₀ f L x₀ k := hM₀.trans (le_hessEst k)
  have hS := sqStepSum_nonneg f L θ x₀ k
  have hrest : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / (16 * avgNormalizer θ k ^ 2) *
      hessEst .averaged M₀ f L x₀ k * sqStepSum f L θ x₀ k := by positivity
  rcases (by positivity : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 * sqStepSum f L θ x₀ k).eq_or_lt
    with hD | hD
  · -- Degenerate case: $k = 1$ or $S_k = 0$; all $y_i$ with $i < k$ coincide.
    have hconst : ∀ i < k, yIter f L θ x₀ i = x₀ := by
      rcases mul_eq_zero.1 hD.symm with h | h
      · rcases mul_eq_zero.1 h with h | h
        · have : k = 1 := by
            have : (k : ℝ) = 1 := by linarith
            exact_mod_cast this
          intro i hi
          obtain rfl : i = 0 := by omega
          simp
        · have : (0 : ℝ) < (k : ℝ) + 5 := by positivity
          exact absurd h (pow_ne_zero 2 this.ne')
      · exact fun i hi => (iterates_eq_of_sqStepSum_eq_zero f L θ x₀ h hi.le).2
    rw [norm_gradient_avgIter_of_const hL hk hconst]
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h₁ := averageRatio_le_hessEst (M₀ := M₀) (f := f) (L := L) (x₀ := x₀) j
  rw [averageRatio, div_le_iff₀ hD] at h₁
  have hZ0 : 0 < avgNormalizer θ (j + 1) := zero_lt_one.trans_le hZ
  have heq : L / avgNormalizer θ (j + 1) * ‖xIter f L θ x₀ (j + 1) - xIter f L θ x₀ (j + 1 - 1)‖ +
      (((j + 1 : ℕ) : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) + 5) ^ 2 / (16 * avgNormalizer θ (j + 1) ^ 2) *
        hessEst .averaged M₀ f L x₀ (j + 1) * sqStepSum f L θ x₀ (j + 1) =
      (16 * (avgNormalizer θ (j + 1) * L *
          ‖xIter f L θ x₀ (j + 1) - xIter f L θ x₀ (j + 1 - 1)‖) +
        hessEst .averaged M₀ f L x₀ (j + 1) * ((((j + 1 : ℕ) : ℝ) - 1) *
          (((j + 1 : ℕ) : ℝ) + 5) ^ 2 * sqStepSum f L θ x₀ (j + 1))) /
        (16 * avgNormalizer θ (j + 1) ^ 2) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith

/-- For rule (4.9), $M_0 \ge 0$ and $k \ge 1$, $M_k$ is the **least admissible value**: the least
$M \ge M_{k-1}$ such that (4.7) and (4.8) of [marumo2024parameter] hold at $k$ with the
constant $M$. This is the claim in Section 4 of [marumo2024parameter] before (4.9). -/
theorem hessEst_isLeast (hM₀ : 0 ≤ M₀) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {M | hessEst .basic M₀ f L x₀ (k - 1) ≤ M ∧ HessianFreeBounds f L θ x₀ M k}
      (hessEst .basic M₀ f L x₀ k) := by
  refine ⟨⟨hessEst_mono (Nat.sub_le k 1), hessianFreeBounds_hessEst hM₀ k⟩, ?_⟩
  rintro M ⟨hle, hB⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hessEst_succ_basic]
  refine max_le (max_le hle ?_) ?_
  · rw [trapezoidRatio]
    rcases (norm_nonneg (yIter f L θ x₀ (j + 1) - xIter f L θ x₀ (j + 1))).eq_or_lt with hd | hd
    · rw [← hd]; simpa using hB.nonneg
    rw [mul_div_assoc, ← mul_div_assoc, div_le_iff_aux (by norm_num) (by positivity)]
    linarith [hB.trapezoid]
  · rw [extrapolationRatio]
    rcases (norm_nonneg (xIter f L θ x₀ (j + 1) - xIter f L θ x₀ (j + 1 - 1))).eq_or_lt
      with hd | hd
    · rw [← hd]; simpa using hB.nonneg
    rw [div_le_iff₀ (by have := restartMomentum_pos (j + 1); positivity)]
    linarith [hB.extrapolation]

/-! ### The restart conditions -/

/-- The **descent condition** (4.3) of [marumo2024parameter] at iteration $k$ of the epoch
$(x_0, L)$: $f(x_k) \le f(x_0) - \frac{L S_k}{2(k+1)}$. -/
def DescentCondition (f : E → ℝ) (L : ℝ) (x₀ : E) (k : ℕ) : Prop :=
  f (xIter f L θ x₀ k) ≤ f x₀ - L * sqStepSum f L θ x₀ k / (2 * (k + 1))

/-- The **displacement condition** (4.4) of [marumo2024parameter] at iteration $k$ of the epoch
$(x_0, L)$: $(k+1)^5 M_k^2 S_k \le L^2$. -/
def DisplacementCondition (rule : HessianRule) (M₀ : ℝ) (f : E → ℝ) (L : ℝ) (x₀ : E) (k : ℕ) :
    Prop :=
  ((k : ℝ) + 1) ^ 5 * hessEst rule M₀ f L x₀ k ^ 2 * sqStepSum f L θ x₀ k ≤ L ^ 2

/-- Under (4.3) with $L \ge 0$, $f(x_k) \le f(x_0)$. -/
theorem DescentCondition.apply_xIter_le {k : ℕ} (h : DescentCondition f L x₀ k) (hL : 0 ≤ L) :
    f (xIter f L θ x₀ k) ≤ f x₀ := by
  have := sqStepSum_nonneg f L θ x₀ k
  have : 0 ≤ L * sqStepSum f L θ x₀ k / (2 * ((k : ℝ) + 1)) := by positivity
  exact h.trans (by linarith)

/-- For $k \ge 1$, (4.3) is equivalent to
$f(x_k) - f(x_0) \le -\frac{1 - \theta_k}{2} L S_k$, the form used in Lemma 5.2 of
[marumo2024parameter] (since $1 - \theta_k = 1/(k+1)$). -/
theorem descentCondition_iff {k : ℕ} (hk : 1 ≤ k) :
    DescentCondition f L x₀ k ↔
      f (xIter f L θ x₀ k) - f x₀ ≤ -((1 - θ k) / 2) * L * sqStepSum f L θ x₀ k := by
  have h : L * sqStepSum f L θ x₀ k / (2 * ((k : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) / 2 * L * sqStepSum f L θ x₀ k := by
    field_simp
  rw [DescentCondition, one_sub_restartMomentum (by omega), h]
  constructor <;> intro h <;> linarith

/-- For $k \ge 1$, (4.4) is equivalent to $M_k^2 S_k \le L^2 (1 - \theta_k)^5$, the first form of
(4.4) in [marumo2024parameter]; at the index $k - 1$ it is (5.2). -/
theorem displacementCondition_iff {k : ℕ} (hk : 1 ≤ k) :
    DisplacementCondition rule M₀ f L x₀ k ↔
      hessEst rule M₀ f L x₀ k ^ 2 * sqStepSum f L θ x₀ k ≤ L ^ 2 * (1 - θ k) ^ 5 := by
  rw [DisplacementCondition, one_sub_restartMomentum (by omega), div_pow, one_pow, mul_one_div,
    le_div_iff₀ (by positivity)]
  exact Iff.of_eq (congrArg (· ≤ L ^ 2) (by ring))

/-- (4.4) always holds at $k = 0$, since $S_0 = 0$. -/
theorem displacementCondition_zero : DisplacementCondition rule M₀ f L x₀ 0 := by
  simp only [DisplacementCondition, sqStepSum_zero, mul_zero]
  positivity

/-- The descent condition holds in an epoch with $L \ge L_f$. Let $f$ be differentiable with
$\|\nabla f(x) - \nabla f(y)\| \le L_f\|x - y\|$ for all $x, y$, let $0 < L$ with $L_f \le L$,
$M_0 \ge 0$, $x_0 \in E$, either rule, and $k \ge 1$. If (4.4) holds at $k - 1$ in the epoch
$(x_0, L)$, then (4.3) holds at $k$. This is the epoch form of Lemma 5.2 of [marumo2024parameter].

The proof applies `AcceleratedGradient.sub_le_neg_mul_sqStepSum` with the estimates $M_i$ of the
epoch, which satisfy (4.7) and (4.8) by construction. -/
theorem descentCondition_of_lipschitz {Lf : ℝ} (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) (hL : 0 < L) (hLfL : Lf ≤ L)
    (hM₀ : 0 ≤ M₀) {k : ℕ} (hk : 1 ≤ k) (h : DisplacementCondition rule M₀ f L x₀ (k - 1)) :
    DescentCondition f L x₀ k := by
  rw [descentCondition_iff hk]
  refine sub_le_neg_mul_sqStepSum hf hLf hL hLfL hk (fun i _ => restartMomentum_nonneg i)
    (fun i _ => restartMomentum_le_one i)
    (fun i _ => ⟨sq_restartMomentum_succ_le i, restartMomentum_monotone (Nat.le_succ i)⟩)
    (M := hessEst rule M₀ f L x₀) (fun i hi => hessEst_mono hi)
    (fun i _ => hessianFreeBounds_hessEst hM₀ i) ?_
  rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
  · rw [h0, sqStepSum_zero, mul_zero, restartMomentum_zero]
    positivity
  · exact (displacementCondition_iff h0).1 h

/-- Let $f$ and $\nabla f$ be differentiable with
$\|\nabla^2 f(x) - \nabla^2 f(y)\| \le M_f \|x - y\|$ for all $x, y$ (Assumption 1.1(b)), and let
$M_0 \ge 0$. Then for every $k$ the trapezoidal ratio at $k + 1$ is at most $\max\{M_0, M_f\}$. -/
theorem trapezoidRatio_le_max {Mf : ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 ≤ M₀) (k : ℕ) :
    trapezoidRatio f L x₀ (k + 1) ≤ max M₀ Mf := by
  rw [trapezoidRatio]
  rcases (norm_nonneg (yIter f L θ x₀ (k + 1) - xIter f L θ x₀ (k + 1))).eq_or_lt with hd | hd
  · rw [← hd]; simpa using le_max_of_le_left hM₀
  refine le_trans ?_ (le_max_right _ _)
  rw [mul_div_assoc, ← mul_div_assoc, div_le_iff_aux (by norm_num) (by positivity)]
  have := abs_sub_sub_inner_gradient_add_le hf hg hMf (yIter f L θ x₀ (k + 1))
    (xIter f L θ x₀ (k + 1))
  linarith [le_abs_self (f (yIter f L θ x₀ (k + 1)) - f (xIter f L θ x₀ (k + 1)) -
    1 / 2 * ⟪gradient f (yIter f L θ x₀ (k + 1)) + gradient f (xIter f L θ x₀ (k + 1)),
      yIter f L θ x₀ (k + 1) - xIter f L θ x₀ (k + 1)⟫)]

/-- Let $\nabla f$ be differentiable with $\|\nabla^2 f(x) - \nabla^2 f(y)\| \le M_f \|x - y\|$ for
all $x, y$, and let $M_0 \ge 0$. Then for every $k$ the extrapolation ratio at $k + 1$ is at most
$\max\{M_0, M_f\}$. -/
theorem extrapolationRatio_le_max {Mf : ℝ} (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 ≤ M₀) (k : ℕ) :
    extrapolationRatio f L x₀ (k + 1) ≤ max M₀ Mf := by
  rw [extrapolationRatio]
  rcases (norm_nonneg (xIter f L θ x₀ (k + 1) - xIter f L θ x₀ (k + 1 - 1))).eq_or_lt
    with hd | hd
  · rw [← hd]; simpa using le_max_of_le_left hM₀
  have hθ := restartMomentum_pos (k + 1)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ θ (k + 1) * Mf * ‖xIter f L θ x₀ (k + 1) - xIter f L θ x₀ (k + 1 - 1)‖ ^ 2 :=
        norm_gradient_yIter_add_sub_le hg hMf L θ x₀ hθ.le (restartMomentum_le_one _)
    _ = Mf * (θ (k + 1) * ‖xIter f L θ x₀ (k + 1) - xIter f L θ x₀ (k + 1 - 1)‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Let $\nabla f$ be differentiable with $\|\nabla^2 f(x) - \nabla^2 f(y)\| \le M_f \|x - y\|$ for
all $x, y$, and let $M_0 \ge 0$ and $L > 0$. Then for every $k$ the averaging ratio at $k + 1$ is at
most $\max\{M_0, M_f\}$. -/
theorem averageRatio_le_max {Mf : ℝ} (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 ≤ M₀) (hL : 0 < L) (k : ℕ) :
    averageRatio f L x₀ (k + 1) ≤ max M₀ Mf := by
  rw [averageRatio]
  have hc : 0 ≤ (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) + 5) ^ 2 := by
    push_cast; rw [add_sub_cancel_right]; positivity
  have hS := sqStepSum_nonneg f L θ x₀ (k + 1)
  rcases (mul_nonneg hc hS).eq_or_lt with hD | hD
  · rw [← hD, div_zero]; exact le_max_of_le_left hM₀
  have hMf0 : 0 ≤ Mf := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · have h0 : sqStepSum f L θ x₀ (k + 1) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [Subsingleton.elim (xIter f L θ x₀ i) (xIter f L θ x₀ (i - 1)), sub_self, norm_zero]
          ring
      rw [h0, mul_zero] at hD
      exact absurd hD (lt_irrefl _)
    · exact nonneg_of_forall_norm_sub_le_mul_norm_sub hMf
  have hθ₀ : ∀ j < k + 1, 0 ≤ θ j := fun j _ => restartMomentum_nonneg j
  have hZ : 0 < avgNormalizer θ (k + 1) :=
    zero_lt_one.trans_le (one_le_avgNormalizer θ (Nat.le_add_left 1 k) hθ₀)
  have h512 := norm_gradient_avgIter_le hg hMf hL θ x₀ (Nat.le_add_left 1 k) hθ₀
    fun j _ => restartMomentum_le_one j
  have key : avgNormalizer θ (k + 1) ^ 2 * ‖gradient f (avgIter f L θ x₀ (k + 1))‖ ≤
      avgNormalizer θ (k + 1) * L * ‖xIter f L θ x₀ (k + 1) - xIter f L θ x₀ (k + 1 - 1)‖ +
        (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) + 5) ^ 2 / 16 * Mf *
          sqStepSum f L θ x₀ (k + 1 - 1) := by
    refine (mul_le_mul_of_nonneg_left h512 (sq_nonneg _)).trans_eq ?_
    field_simp
  have hcs : (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) + 5) ^ 2 * Mf *
      sqStepSum f L θ x₀ (k + 1 - 1) ≤
      (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) + 5) ^ 2 * max M₀ Mf *
        sqStepSum f L θ x₀ (k + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)
      (sqStepSum_mono f L θ x₀ (Nat.sub_le _ _)) (sqStepSum_nonneg _ _ _ _ _)
      (mul_nonneg hc (hMf0.trans (le_max_right _ _)))
  rw [div_le_iff₀ hD]
  linear_combination 16 * key + hcs

/-- The estimates are bounded by the Hessian-Lipschitz constant. Let $f$ and $\nabla f$ be
differentiable with $\|\nabla^2 f(x) - \nabla^2 f(y)\| \le M_f \|x - y\|$ for all $x, y$. For
either rule, $M_0 \ge 0$, $L > 0$, $x_0$ and $k$: $M_k \le \max\{M_0, M_f\}$. This is the epoch
form of Proposition 5.4 of [marumo2024parameter].

Each ratio is at most $M_f$ by Lemma 3.2 (`abs_sub_sub_inner_gradient_add_le`), (5.11)
(`AcceleratedGradient.norm_gradient_yIter_add_sub_le`) and (5.12)
(`AcceleratedGradient.norm_gradient_avgIter_le`) with $S_{k-1} \le S_k$; a ratio with a vanishing
denominator is $0 \le M_0$. -/
theorem hessEst_le_max {Mf : ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 ≤ M₀) (hL : 0 < L) (k : ℕ) :
    hessEst rule M₀ f L x₀ k ≤ max M₀ Mf := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    cases rule
    · rw [hessEst_succ_basic]
      exact max_le (max_le ih (trapezoidRatio_le_max hf hg hMf hM₀ k))
        (extrapolationRatio_le_max hg hMf hM₀ k)
    · rw [hessEst_succ_averaged]
      exact max_le (max_le (max_le ih (trapezoidRatio_le_max hf hg hMf hM₀ k))
        (extrapolationRatio_le_max hg hMf hM₀ k)) (averageRatio_le_max hg hMf hM₀ hL k)

/-! ### The gradient norm at the averaged iterates -/

/-- If $k^5 M^2 S \le L^2$ with $k > 0$ and $S, L \ge 0$, then with $r = \sqrt{S / k^3}$:
$k^4 M r \le L$ and $\frac k2 M S \le \frac L2 r$. -/
private theorem sqrt_bounds_aux {k M S L : ℝ} (hk : 0 < k) (hS : 0 ≤ S)
    (hL : 0 ≤ L) (h : k ^ 5 * M ^ 2 * S ≤ L ^ 2) :
    k ^ 4 * M * √(S / k ^ 3) ≤ L ∧ k / 2 * M * S ≤ L / 2 * √(S / k ^ 3) := by
  set r := √(S / k ^ 3) with hr_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hSr : S = r ^ 2 * k ^ 3 := by
    rw [hr_def, Real.sq_sqrt (by positivity)]; field_simp
  have h₁ : k ^ 4 * M * r ≤ L := by
    by_contra hlt
    have := pow_lt_pow_left₀ (not_le.1 hlt) hL two_ne_zero
    rw [hSr] at h
    nlinarith
  refine ⟨h₁, ?_⟩
  rw [hSr]
  nlinarith [mul_le_mul_of_nonneg_right h₁ hr0]

/-- The condition (4.4) at $k - 1$, for $k \ge 1$, in the form $k^5 M_{k-1}^2 S_{k-1} \le L^2$. -/
private theorem displacementCondition_sub_one {k : ℕ} (hk : 1 ≤ k)
    (h : DisplacementCondition rule M₀ f L x₀ (k - 1)) :
    (k : ℝ) ^ 5 * hessEst rule M₀ f L x₀ (k - 1) ^ 2 * sqStepSum f L θ x₀ (k - 1) ≤ L ^ 2 := by
  rwa [DisplacementCondition, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at h

private theorem sqrt_twelve_le : √12 ≤ 7 / 2 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- The common last step of Lemma 5.6: with $r = \sqrt{S_{k-1}/k^3}$, $0 < L \le \bar L'$,
$0 < M_0 \le M'$, $k^4 M' r \le L$ and $c \ge 0$, one has
$\frac{4 L c}{M'} r \le \frac{4 \bar L'^2 c}{M_0^2 k^4}$. -/
private theorem four_mul_le_aux {k M₀ M' L Lb c r : ℝ} (hk : 0 < k) (hM₀ : 0 < M₀)
    (hM' : M₀ ≤ M') (hL : 0 < L) (hLb : L ≤ Lb) (hc : 0 ≤ c) (hr : k ^ 4 * M' * r ≤ L) :
    4 * L * c / M' * r ≤ 4 * Lb ^ 2 * c / (M₀ ^ 2 * k ^ 4) := by
  have hM'0 : 0 < M' := hM₀.trans_le hM'
  have hr' : r ≤ L / (k ^ 4 * M') := by rw [le_div_iff₀ (by positivity)]; linarith
  calc 4 * L * c / M' * r ≤ 4 * L * c / M' * (L / (k ^ 4 * M')) := by gcongr
    _ = 4 * L ^ 2 * c / (M' ^ 2 * k ^ 4) := by field_simp
    _ ≤ 4 * Lb ^ 2 * c / (M₀ ^ 2 * k ^ 4) := by gcongr

/-- A small gradient at an averaged iterate of a long epoch. Let $f$ and $\nabla f$ be
differentiable with $\|\nabla^2 f(x) - \nabla^2 f(y)\| \le M_f\|x - y\|$ for all $x, y$, and let
$\bar M = \max\{M_0, M_f\}$. Let either rule, $M_0 > 0$, $0 < L \le \bar L'$, $x_0 \in E$ and
$k \ge 2$, and assume (4.4) at $k - 1$ in the epoch $(x_0, L)$. Then there is $i$ with
$1 \le i < k$ and
$$\|\nabla f(\bar y_i)\| \le \frac{4 L \bar M}{M_{k-1}}\sqrt{\frac{S_{k-1}}{k^3}}
  \le \frac{4 \bar L'^2 \bar M}{M_0^2 k^4}.$$
This is the epoch form of (5.15) of Lemma 5.6 of [marumo2024parameter].

The proof combines `AcceleratedGradient.exists_norm_gradient_avgIter_le_of_forall` with (5.12),
(4.4) at $k - 1$ and `AcceleratedGradient.AdaptiveRestart.hessEst_le_max`. -/
theorem exists_norm_gradient_avgIter_le {Mf Lb : ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 < M₀) (hL : 0 < L) (hLb : L ≤ Lb) {k : ℕ} (hk : 2 ≤ k)
    (h : DisplacementCondition rule M₀ f L x₀ (k - 1)) :
    ∃ i, 1 ≤ i ∧ i < k ∧
      ‖gradient f (avgIter f L θ x₀ i)‖ ≤
        4 * L * max M₀ Mf / hessEst rule M₀ f L x₀ (k - 1) *
          √(sqStepSum f L θ x₀ (k - 1) / (k : ℝ) ^ 3) ∧
      4 * L * max M₀ Mf / hessEst rule M₀ f L x₀ (k - 1) *
          √(sqStepSum f L θ x₀ (k - 1) / (k : ℝ) ^ 3) ≤
        4 * Lb ^ 2 * max M₀ Mf / (M₀ ^ 2 * (k : ℝ) ^ 4) := by
  set M' := hessEst rule M₀ f L x₀ (k - 1)
  set S := sqStepSum f L θ x₀ (k - 1)
  set r := √(S / (k : ℝ) ^ 3)
  have hk0 : (0 : ℝ) < k := by positivity
  have hM'₀ : M₀ ≤ M' := le_hessEst _
  have hM'0 : 0 < M' := hM₀.trans_le hM'₀
  have hMb : M' ≤ max M₀ Mf := hessEst_le_max hf hg hMf hM₀.le hL _
  have hMb0 : 0 < max M₀ Mf := hM'0.trans_le hMb
  obtain ⟨hA, hB⟩ := sqrt_bounds_aux hk0 (sqStepSum_nonneg _ _ _ _ _) hL.le
    (displacementCondition_sub_one (by omega) h)
  obtain ⟨i, hi1, hik, hi⟩ := exists_norm_gradient_avgIter_le_of_forall f hL x₀ hMb0.le hk
    fun i hi1 _ => by
      refine (norm_gradient_avgIter_le hg hMf hL θ x₀ hi1 (fun j _ => restartMomentum_nonneg j)
        fun j _ => restartMomentum_le_one j).trans ?_
      have : (0 : ℝ) ≤ (i : ℝ) - 1 := by rw [sub_nonneg]; exact_mod_cast hi1
      gcongr
      · exact sqStepSum_nonneg _ _ _ _ _
      · exact le_max_right _ _
      · exact sqStepSum_mono f L θ x₀ (Nat.sub_le i 1)
  refine ⟨i, hi1, hik, hi.trans ?_, four_mul_le_aux hk0 hM₀ hM'₀ hL hLb hMb0.le hA⟩
  have hq : 1 ≤ max M₀ Mf / M' := by rw [le_div_iff₀ hM'0]; linarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have e1 : (k : ℝ) / 2 * max M₀ Mf * S = max M₀ Mf / M' * ((k : ℝ) / 2 * M' * S) := by
    field_simp
  have e2 : 4 * L * max M₀ Mf / M' * r = 4 * L * (max M₀ Mf / M') * r := by ring
  rw [mul_div_assoc, Real.sqrt_mul (by norm_num), e1, e2]
  have := mul_le_mul_of_nonneg_left hB (zero_le_one.trans hq)
  nlinarith [mul_le_mul_of_nonneg_right sqrt_twelve_le (mul_nonneg hL.le hr0),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hq) hL.le) hr0]

/-- A small gradient at an averaged iterate of a long epoch, for rule (4.10). For $M_0 > 0$,
$0 < L \le \bar L'$, $x_0 \in E$ and $k \ge 2$, if (4.4) holds at $k - 1$ in the epoch $(x_0, L)$,
then there is $i$ with $1 \le i < k$ and
$$\|\nabla f(\bar y_i)\| \le 4L\sqrt{\frac{S_{k-1}}{k^3}} \le \frac{4\bar L'^2}{M_0 k^4}.$$
No assumption on $f$ is needed. This is the epoch form of (5.16) of Lemma 5.6 of
[marumo2024parameter].

The proof is that of (5.15) with (4.11)
(`AcceleratedGradient.AdaptiveRestart.norm_gradient_avgIter_le_hessEst`) and
$M_i \le M_{k-1}$ in place of (5.12). -/
theorem exists_norm_gradient_avgIter_le_averaged {Lb : ℝ} (hM₀ : 0 < M₀) (hL : 0 < L)
    (hLb : L ≤ Lb) {k : ℕ} (hk : 2 ≤ k) (h : DisplacementCondition .averaged M₀ f L x₀ (k - 1)) :
    ∃ i, 1 ≤ i ∧ i < k ∧
      ‖gradient f (avgIter f L θ x₀ i)‖ ≤ 4 * L * √(sqStepSum f L θ x₀ (k - 1) / (k : ℝ) ^ 3) ∧
      4 * L * √(sqStepSum f L θ x₀ (k - 1) / (k : ℝ) ^ 3) ≤ 4 * Lb ^ 2 / (M₀ * (k : ℝ) ^ 4) := by
  set M' := hessEst .averaged M₀ f L x₀ (k - 1)
  set S := sqStepSum f L θ x₀ (k - 1)
  set r := √(S / (k : ℝ) ^ 3)
  have hk0 : (0 : ℝ) < k := by positivity
  have hM'₀ : M₀ ≤ M' := le_hessEst _
  have hM'0 : 0 < M' := hM₀.trans_le hM'₀
  obtain ⟨hA, hB⟩ := sqrt_bounds_aux hk0 (sqStepSum_nonneg _ _ _ _ _) hL.le
    (displacementCondition_sub_one (by omega) h)
  obtain ⟨i, hi1, hik, hi⟩ := exists_norm_gradient_avgIter_le_of_forall f hL x₀ hM'0.le hk
    fun i hi1 hik => by
      refine (norm_gradient_avgIter_le_hessEst hM₀.le hL hi1).trans ?_
      have : (0 : ℝ) ≤ (i : ℝ) - 1 := by rw [sub_nonneg]; exact_mod_cast hi1
      gcongr
      · exact sqStepSum_nonneg _ _ _ _ _
      exact hessEst_mono (rule := .averaged) (M₀ := M₀) (f := f) (L := L) (x₀ := x₀)
        (show i ≤ k - 1 by omega)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨i, hi1, hik, hi.trans ?_, ?_⟩
  · rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right sqrt_twelve_le (mul_nonneg hL.le hr0)]
  · have hr' : r ≤ L / ((k : ℝ) ^ 4 * M') := by rw [le_div_iff₀ (by positivity)]; linarith
    calc 4 * L * r ≤ 4 * L * (L / ((k : ℝ) ^ 4 * M')) := by gcongr
      _ = 4 * L ^ 2 / (M' * (k : ℝ) ^ 4) := by field_simp
      _ ≤ 4 * Lb ^ 2 / (M₀ * (k : ℝ) ^ 4) := by gcongr

end Estimate

/-! ### Dependence of an epoch on the oracle values -/

section Congr

variable {rule : HessianRule} {M₀ L : ℝ} {f g : E → ℝ} {x₀ : E}

/-- $f$ and $g$ have the same value and gradient at $z$. -/
private def Agree (f g : E → ℝ) (z : E) : Prop := f z = g z ∧ gradient f z = gradient g z

/-- $f$ and $g$ have the same values and gradients at the points evaluated by the first $n$
iterations of the epoch $(x_0, L)$ of $f$. -/
private def EpochAgree (rule : HessianRule) (f g : E → ℝ) (L : ℝ) (x₀ : E) (n : ℕ) : Prop :=
  Agree f g x₀ ∧ ∀ i, 1 ≤ i → i ≤ n → Agree f g (xIter f L θ x₀ i) ∧
    Agree f g (yIter f L θ x₀ i) ∧ (rule = .averaged → Agree f g (avgIter f L θ x₀ i))

namespace EpochAgree

variable {n : ℕ} (h : EpochAgree rule f g L x₀ n)
include h

private theorem x {i : ℕ} (hi : i ≤ n) : Agree f g (xIter f L θ x₀ i) := by
  rcases i with _ | i
  · rw [xIter_zero]; exact h.1
  · exact (h.2 _ (by omega) hi).1

private theorem y {i : ℕ} (hi : i ≤ n) : Agree f g (yIter f L θ x₀ i) := by
  rcases i with _ | i
  · rw [yIter_zero]; exact h.1
  · exact (h.2 _ (by omega) hi).2.1

private theorem grad : ∀ i < n + 1, gradient g (yIter f L θ x₀ i) = gradient f (yIter f L θ x₀ i) :=
  fun _ hi => (h.y (by omega)).2.symm

private theorem xIter_eq {i : ℕ} (hi : i ≤ n + 1) : xIter g L θ x₀ i = xIter f L θ x₀ i :=
  xIter_congr h.grad hi

private theorem yIter_eq {i : ℕ} (hi : i ≤ n + 1) : yIter g L θ x₀ i = yIter f L θ x₀ i :=
  yIter_congr h.grad hi

private theorem sqStepSum_eq {i : ℕ} (hi : i ≤ n + 1) :
    sqStepSum g L θ x₀ i = sqStepSum f L θ x₀ i :=
  Finset.sum_congr rfl fun j hj => by
    rw [Finset.mem_Icc] at hj
    rw [h.xIter_eq (by omega), h.xIter_eq (by omega)]

private theorem avgIter_eq {i : ℕ} (hi : i ≤ n + 1) : avgIter g L θ x₀ i = avgIter f L θ x₀ i :=
  Finset.sum_congr rfl fun j hj => by
    rw [Finset.mem_range] at hj
    rw [h.yIter_eq (by omega)]

private theorem hessEst_eq {m : ℕ} (hm : m ≤ n) :
    hessEst rule M₀ g L x₀ m = hessEst rule M₀ f L x₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hT : trapezoidRatio g L x₀ (m + 1) = trapezoidRatio f L x₀ (m + 1) := by
      simp only [trapezoidRatio, h.xIter_eq (by omega : m + 1 ≤ n + 1),
        h.yIter_eq (by omega : m + 1 ≤ n + 1), ← (h.x hm).1, ← (h.y hm).1, ← (h.x hm).2,
        ← (h.y hm).2]
    have hE : extrapolationRatio g L x₀ (m + 1) = extrapolationRatio f L x₀ (m + 1) := by
      simp only [extrapolationRatio, h.xIter_eq (by omega : m + 1 ≤ n + 1),
        h.xIter_eq (by omega : m + 1 - 1 ≤ n + 1), h.yIter_eq (by omega : m + 1 ≤ n + 1),
        ← (h.x hm).2, ← (h.y hm).2, ← (h.x (by omega : m + 1 - 1 ≤ n)).2]
    cases rule
    · rw [hessEst_succ_basic, hessEst_succ_basic, ih (by omega), hT, hE]
    · have hA : averageRatio g L x₀ (m + 1) = averageRatio f L x₀ (m + 1) := by
        simp only [averageRatio, h.xIter_eq (by omega : m + 1 ≤ n + 1),
          h.xIter_eq (by omega : m + 1 - 1 ≤ n + 1), h.avgIter_eq (by omega : m + 1 ≤ n + 1),
          h.sqStepSum_eq (by omega : m + 1 ≤ n + 1),
          ← ((h.2 (m + 1) (by omega) hm).2.2 rfl).2]
      rw [hessEst_succ_averaged, hessEst_succ_averaged, ih (by omega), hT, hE, hA]

private theorem descentCondition_iff :
    DescentCondition g L x₀ n ↔ DescentCondition f L x₀ n := by
  rw [DescentCondition, DescentCondition, h.xIter_eq (by omega), h.sqStepSum_eq (by omega),
    ← (h.x le_rfl).1, ← h.1.1]

private theorem displacementCondition_iff :
    DisplacementCondition rule M₀ g L x₀ n ↔ DisplacementCondition rule M₀ f L x₀ n := by
  rw [DisplacementCondition, DisplacementCondition, h.hessEst_eq le_rfl,
    h.sqStepSum_eq (by omega)]

end EpochAgree

end Congr

/-! ### The algorithm as a state machine -/

/-- The **state** of Algorithm 4.1 of [marumo2024parameter] between two iterations: the start
$x_0 = y_0$ of the current epoch, the current estimate $L$ and the epoch counter $k$. All iterates
of the current epoch are functions of $(x_0, L)$ and their index. -/
@[ext]
structure State (E : Type*) where
  /-- The epoch start $x_0 = y_0$. -/
  start : E
  /-- The current estimate $L$. -/
  L : ℝ
  /-- The epoch counter $k$. -/
  k : ℕ

/-- The **initial state** of Algorithm 4.1 (Line 1): the epoch starts at $x_{\rm init}$ with
$L = L_{\rm init}$ and counter $0$. -/
def init (p : Params) (xinit : E) : State E := ⟨xinit, p.Linit, 0⟩

/-- The **outcome** of one iteration of Algorithm 4.1 of [marumo2024parameter]: the epoch
continues, or it ends with an unsuccessful restart (Line 7) or a successful restart (Line 9). -/
inductive Outcome
  /-- The epoch continues. -/
  | continue
  /-- Restart at Line 7. -/
  | unsuccessful
  /-- Restart at Line 9. -/
  | successful
  deriving DecidableEq

open Classical in
/-- The outcome of the iteration run from the state $s = (x_0, L, k - 1)$, at the epoch counter
$k$: unsuccessful if (4.3) fails at $k$, otherwise successful if (4.4) fails at $k$, otherwise
continue. -/
noncomputable def outcome (p : Params) (rule : HessianRule) (f : E → ℝ) (s : State E) :
    Outcome :=
  if ¬ DescentCondition f s.L s.start (s.k + 1) then .unsuccessful
  else if ¬ DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1) then .successful
  else .continue

/-- One iteration (Lines 3–9) of Algorithm 4.1 of [marumo2024parameter] from the state
$s = (x_0, L, k - 1)$: after an unsuccessful restart the new state is $(x_{k-1}, \alpha L, 0)$,
after a successful restart $(x_k, \beta L, 0)$, and otherwise $(x_0, L, k)$. -/
noncomputable def step (p : Params) (rule : HessianRule) (f : E → ℝ) (s : State E) : State E :=
  match outcome p rule f s with
  | .unsuccessful => ⟨xIter f s.L θ s.start s.k, p.α * s.L, 0⟩
  | .successful => ⟨xIter f s.L θ s.start (s.k + 1), p.β * s.L, 0⟩
  | .continue => ⟨s.start, s.L, s.k + 1⟩

/-- The **state after $K$ iterations** of Algorithm 4.1 of [marumo2024parameter] started at
$x_{\rm init}$: the $K$-fold iterate of `AcceleratedGradient.AdaptiveRestart.step` applied to the
initial state. -/
noncomputable def state (p : Params) (rule : HessianRule) (f : E → ℝ) (xinit : E) (K : ℕ) :
    State E :=
  (step p rule f)^[K] (init p xinit)

/-- The **averaged solution** $z_K$ of Algorithm 4.1 of [marumo2024parameter] at total
iteration $K \ge 1$: the averaged iterate $\bar y_k$ of the epoch of iteration $K$, where $k$ is the
epoch counter after iteration $K$ continued, i.e. the counter of `state … (K - 1)` plus one. For
$K = 0$ the value is that for $K = 1$. -/
noncomputable def output (p : Params) (rule : HessianRule) (f : E → ℝ) (xinit : E) (K : ℕ) : E :=
  avgIter f (state p rule f xinit (K - 1)).L θ (state p rule f xinit (K - 1)).start
    ((state p rule f xinit (K - 1)).k + 1)

variable (p : Params) (rule : HessianRule) (f : E → ℝ) (xinit : E)

/-- An iteration restarts unsuccessfully if and only if (4.3) fails at its counter. -/
theorem outcome_eq_unsuccessful_iff (s : State E) :
    outcome p rule f s = .unsuccessful ↔ ¬ DescentCondition f s.L s.start (s.k + 1) := by
  unfold outcome; split_ifs <;> simp_all

/-- An iteration restarts successfully if and only if (4.3) holds and (4.4) fails at its
counter. -/
theorem outcome_eq_successful_iff (s : State E) :
    outcome p rule f s = .successful ↔ DescentCondition f s.L s.start (s.k + 1) ∧
      ¬ DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1) := by
  unfold outcome; split_ifs <;> simp_all

/-- An iteration continues the epoch if and only if (4.3) and (4.4) hold at its counter. -/
theorem outcome_eq_continue_iff (s : State E) :
    outcome p rule f s = .continue ↔ DescentCondition f s.L s.start (s.k + 1) ∧
      DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1) := by
  unfold outcome; split_ifs <;> simp_all

/-- If (4.3) fails at the counter $k$, the iteration from $(x_0, L, k - 1)$ moves to
$(x_{k-1}, \alpha L, 0)$. -/
theorem step_of_unsuccessful {s : State E} (h : ¬ DescentCondition f s.L s.start (s.k + 1)) :
    step p rule f s = ⟨xIter f s.L θ s.start s.k, p.α * s.L, 0⟩ := by
  unfold step; rw [(outcome_eq_unsuccessful_iff p rule f s).2 h]

/-- If (4.3) holds and (4.4) fails at the counter $k$, the iteration from $(x_0, L, k - 1)$ moves
to $(x_k, \beta L, 0)$. -/
theorem step_of_successful {s : State E} (h₁ : DescentCondition f s.L s.start (s.k + 1))
    (h₂ : ¬ DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1)) :
    step p rule f s = ⟨xIter f s.L θ s.start (s.k + 1), p.β * s.L, 0⟩ := by
  unfold step; rw [(outcome_eq_successful_iff p rule f s).2 ⟨h₁, h₂⟩]

/-- If (4.3) and (4.4) hold at the counter $k$, the iteration from $(x_0, L, k - 1)$ moves to
$(x_0, L, k)$. -/
theorem step_of_continue {s : State E} (h₁ : DescentCondition f s.L s.start (s.k + 1))
    (h₂ : DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1)) :
    step p rule f s = ⟨s.start, s.L, s.k + 1⟩ := by
  unfold step; rw [(outcome_eq_continue_iff p rule f s).2 ⟨h₁, h₂⟩]

open Classical in
/-- One iteration of Algorithm 4.1 of [marumo2024parameter] from the state $(x_0, L, k - 1)$, as a
case distinction on (4.3) and (4.4) at the counter $k$: $(x_{k-1}, \alpha L, 0)$ if (4.3) fails,
else $(x_k, \beta L, 0)$ if (4.4) fails, else $(x_0, L, k)$. -/
theorem step_eq (s : State E) :
    step p rule f s =
      if ¬ DescentCondition f s.L s.start (s.k + 1) then
        ⟨xIter f s.L θ s.start s.k, p.α * s.L, 0⟩
      else if ¬ DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1) then
        ⟨xIter f s.L θ s.start (s.k + 1), p.β * s.L, 0⟩
      else ⟨s.start, s.L, s.k + 1⟩ := by
  by_cases h₁ : DescentCondition f s.L s.start (s.k + 1)
  · by_cases h₂ : DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1)
    · simp only [h₁, h₂, not_true_eq_false, ↓reduceIte, step_of_continue p rule f h₁ h₂]
    · simp only [h₁, h₂, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        step_of_successful p rule f h₁ h₂]
  · simp only [h₁, not_false_eq_true, ↓reduceIte, step_of_unsuccessful p rule f h₁]

/-- The three cases of one iteration, each with its conditions. -/
theorem step_cases (s : State E) :
    (¬ DescentCondition f s.L s.start (s.k + 1) ∧
        step p rule f s = ⟨xIter f s.L θ s.start s.k, p.α * s.L, 0⟩) ∨
      (DescentCondition f s.L s.start (s.k + 1) ∧
        ¬ DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1) ∧
        step p rule f s = ⟨xIter f s.L θ s.start (s.k + 1), p.β * s.L, 0⟩) ∨
      (DescentCondition f s.L s.start (s.k + 1) ∧
        DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1) ∧
        step p rule f s = ⟨s.start, s.L, s.k + 1⟩) := by
  by_cases h₁ : DescentCondition f s.L s.start (s.k + 1)
  · by_cases h₂ : DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1)
    · exact Or.inr (Or.inr ⟨h₁, h₂, step_of_continue p rule f h₁ h₂⟩)
    · exact Or.inr (Or.inl ⟨h₁, h₂, step_of_successful p rule f h₁ h₂⟩)
  · exact Or.inl ⟨h₁, step_of_unsuccessful p rule f h₁⟩

/-- The state after $0$ iterations is the initial state. -/
@[simp]
theorem state_zero : state p rule f xinit 0 = init p xinit := rfl

/-- The state after $K + 1$ iterations is one iteration from the state after $K$. -/
theorem state_succ (K : ℕ) :
    state p rule f xinit (K + 1) = step p rule f (state p rule f xinit K) :=
  Function.iterate_succ_apply' _ _ _

/-- $z_{K+1} = \bar y_{k+1}$ in the epoch of the state after $K$ iterations, with $k$ its
counter. -/
theorem output_eq_avgIter (K : ℕ) :
    output p rule f xinit (K + 1) = avgIter f (state p rule f xinit K).L θ
      (state p rule f xinit K).start ((state p rule f xinit K).k + 1) := rfl

/-- One iteration either restarts (the new epoch counter is $0$) or continues the epoch. -/
theorem step_k_eq_zero_or (s : State E) :
    (step p rule f s).k = 0 ∨ step p rule f s = ⟨s.start, s.L, s.k + 1⟩ := by
  rcases step_cases p rule f s with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp [h]

/-- If an iteration does not restart, both conditions (4.3) and (4.4) held at its counter. -/
theorem conditions_of_step_k_ne_zero {s : State E} (h : (step p rule f s).k ≠ 0) :
    DescentCondition f s.L s.start (s.k + 1) ∧
      DisplacementCondition rule p.M₀ f s.L s.start (s.k + 1) := by
  rcases step_cases p rule f s with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨h₁, h₂, -⟩
  · exact absurd (by rw [h']) h
  · exact absurd (by rw [h']) h
  · exact ⟨h₁, h₂⟩

/-- The estimate $L$ stays positive: $0 < L$ after every number of iterations. -/
theorem state_L_pos (K : ℕ) : 0 < (state p rule f xinit K).L := by
  induction K with
  | zero => exact p.Linit_pos
  | succ K ih =>
    rw [state_succ]
    rcases step_cases p rule f (state p rule f xinit K) with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
      rw [h]
    · exact mul_pos (zero_lt_one.trans p.one_lt_α) ih
    · exact mul_pos p.β_pos ih
    · exact ih

/-- The epoch counter after $K$ iterations is at most $K$. -/
theorem state_k_le (K : ℕ) : (state p rule f xinit K).k ≤ K := by
  induction K with
  | zero => exact le_rfl
  | succ K ih =>
    rw [state_succ]
    rcases step_k_eq_zero_or p rule f (state p rule f xinit K) with h | h
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact Nat.succ_le_succ ih

/-- The epoch structure of the run. Let $(x_0, L, k)$ be the state after $K$ iterations. Then the
state after $K - k + j$ iterations is $(x_0, L, j)$ for every $j \le k$: the current epoch began at
iteration $K - k$ and has continued since. -/
theorem state_sub_add_eq (K : ℕ) {j : ℕ} (hj : j ≤ (state p rule f xinit K).k) :
    state p rule f xinit (K - (state p rule f xinit K).k + j) =
      ⟨(state p rule f xinit K).start, (state p rule f xinit K).L, j⟩ := by
  induction K generalizing j with
  | zero =>
    obtain rfl : j = 0 := by simpa [init] using hj
    rfl
  | succ K ih =>
    rcases step_k_eq_zero_or p rule f (state p rule f xinit K) with h | h
    · rw [← state_succ] at h
      obtain rfl : j = 0 := by omega
      rw [h]
      exact State.ext rfl rfl h
    · have hK := state_k_le p rule f xinit K
      rw [state_succ, h] at hj ⊢
      dsimp only at hj ⊢
      rcases Nat.lt_or_ge j ((state p rule f xinit K).k + 1) with hj' | hj'
      · rw [show K + 1 - ((state p rule f xinit K).k + 1) + j =
          K - (state p rule f xinit K).k + j by omega]
        exact ih (by omega)
      · obtain rfl : j = (state p rule f xinit K).k + 1 := by omega
        rw [show K + 1 - ((state p rule f xinit K).k + 1) + ((state p rule f xinit K).k + 1) =
          K + 1 by omega, state_succ, h]

/-- Let $(x_0, L, k)$ be the state after $K$ iterations. For every $j \le k$, (4.4) holds at $j$ in
the epoch $(x_0, L)$, and (4.3) holds at $j$ if $j \ge 1$. In particular the next iteration,
with counter $k + 1$, satisfies (5.2) of [marumo2024parameter] at $k$. -/
theorem conditions_of_state (K : ℕ) {j : ℕ} (hj : j ≤ (state p rule f xinit K).k) :
    (1 ≤ j → DescentCondition f (state p rule f xinit K).L (state p rule f xinit K).start j) ∧
      DisplacementCondition rule p.M₀ f (state p rule f xinit K).L
        (state p rule f xinit K).start j := by
  have key : ∀ i < (state p rule f xinit K).k,
      DescentCondition f (state p rule f xinit K).L (state p rule f xinit K).start (i + 1) ∧
        DisplacementCondition rule p.M₀ f (state p rule f xinit K).L
          (state p rule f xinit K).start (i + 1) := fun i hi => by
    have h₁ := state_sub_add_eq p rule f xinit K hi.le
    have h₂ := state_sub_add_eq p rule f xinit K (j := i + 1) hi
    rw [← add_assoc, state_succ, h₁] at h₂
    exact conditions_of_step_k_ne_zero p rule f (s := ⟨_, _, i⟩)
      (by rw [h₂]; exact Nat.succ_ne_zero i)
  rcases j with _ | i
  · exact ⟨fun h => absurd h (by omega), displacementCondition_zero⟩
  · exact ⟨fun _ => (key i hj).1, (key i hj).2⟩

/-- Outputs of the current epoch. Let $(x_0, L, k)$ be the state after $K$ iterations. For every
$1 \le j \le k + 1$, the output at total iteration $K - k + j$ is the averaged iterate $\bar y_j$ of
the epoch $(x_0, L)$. -/
theorem output_eq (K : ℕ) {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ (state p rule f xinit K).k + 1) :
    output p rule f xinit (K - (state p rule f xinit K).k + j) =
      avgIter f (state p rule f xinit K).L θ (state p rule f xinit K).start j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← add_assoc, output_eq_avgIter, state_sub_add_eq p rule f xinit K (by omega)]

/-! ### Restart counts -/

/-- The **number of successful restarts** among the first $K$ iterations of Algorithm 4.1. -/
noncomputable def numSuccessful (K : ℕ) : ℕ :=
  #{K₁ ∈ range K | outcome p rule f (state p rule f xinit K₁) = .successful}

/-- The **number of unsuccessful restarts** among the first $K$ iterations of
Algorithm 4.1. -/
noncomputable def numUnsuccessful (K : ℕ) : ℕ :=
  #{K₁ ∈ range K | outcome p rule f (state p rule f xinit K₁) = .unsuccessful}

section Run

variable {f} {ε : ℝ}

/-- No successful restart occurs among zero iterations. -/
@[simp]
theorem numSuccessful_zero : numSuccessful p rule f xinit 0 = 0 := by
  simp [numSuccessful]

/-- No unsuccessful restart occurs among zero iterations. -/
@[simp]
theorem numUnsuccessful_zero : numUnsuccessful p rule f xinit 0 = 0 := by
  simp [numUnsuccessful]

/-- The number of successful restarts among the first $n + 1$ iterations is that among the
first $n$, plus one if iteration $n$ restarts successfully. -/
theorem numSuccessful_succ (n : ℕ) :
    numSuccessful p rule f xinit (n + 1) = numSuccessful p rule f xinit n +
      if outcome p rule f (state p rule f xinit n) = .successful then 1 else 0 := by
  unfold numSuccessful
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The number of unsuccessful restarts among the first $n + 1$ iterations is that among the
first $n$, plus one if iteration $n$ restarts unsuccessfully. -/
theorem numUnsuccessful_succ (n : ℕ) :
    numUnsuccessful p rule f xinit (n + 1) = numUnsuccessful p rule f xinit n +
      if outcome p rule f (state p rule f xinit n) = .unsuccessful then 1 else 0 := by
  unfold numUnsuccessful
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- After a successful restart at iteration $n$ from the state $(x_0, L, k)$, the state is
$(x_{k+1}, \beta L, 0)$. -/
theorem state_succ_of_successful {n : ℕ}
    (h : outcome p rule f (state p rule f xinit n) = .successful) :
    state p rule f xinit (n + 1) =
      ⟨xIter f (state p rule f xinit n).L θ (state p rule f xinit n).start
        ((state p rule f xinit n).k + 1), p.β * (state p rule f xinit n).L, 0⟩ := by
  obtain ⟨h₁, h₂⟩ := (outcome_eq_successful_iff p rule f _).1 h
  rw [state_succ, step_of_successful p rule f h₁ h₂]

/-- After an unsuccessful restart at iteration $n$ from the state $(x_0, L, k)$, the state is
$(x_k, \alpha L, 0)$. -/
theorem state_succ_of_unsuccessful {n : ℕ}
    (h : outcome p rule f (state p rule f xinit n) = .unsuccessful) :
    state p rule f xinit (n + 1) =
      ⟨xIter f (state p rule f xinit n).L θ (state p rule f xinit n).start
        (state p rule f xinit n).k, p.α * (state p rule f xinit n).L, 0⟩ := by
  rw [state_succ, step_of_unsuccessful p rule f ((outcome_eq_unsuccessful_iff p rule f _).1 h)]

/-- If iteration $n$ continues the epoch from the state $(x_0, L, k)$, the next state is
$(x_0, L, k + 1)$. -/
theorem state_succ_of_continue {n : ℕ}
    (h : outcome p rule f (state p rule f xinit n) = .continue) :
    state p rule f xinit (n + 1) =
      ⟨(state p rule f xinit n).start, (state p rule f xinit n).L,
        (state p rule f xinit n).k + 1⟩ := by
  obtain ⟨h₁, h₂⟩ := (outcome_eq_continue_iff p rule f _).1 h
  rw [state_succ, step_of_continue p rule f h₁ h₂]

/-- If none of the averaged solutions $z_1, \dots, z_m$ is $\varepsilon$-stationary, then
the averaged iterate $\bar y_j$ ($1 \le j \le k + 1$) of the epoch $(x_0, L)$ of the state
$(x_0, L, k)$ after $n$ iterations satisfies $\varepsilon < \|\nabla f(\bar y_j)\|$, provided that
$z_{n - k + j}$ is among $z_1, \dots, z_m$. -/
theorem lt_norm_gradient_avgIter {m n : ℕ}
    (hnot : ∀ i, 1 ≤ i → i ≤ m → ε < ‖gradient f (output p rule f xinit i)‖) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj : j ≤ (state p rule f xinit n).k + 1)
    (hm : n - (state p rule f xinit n).k + j ≤ m) :
    ε < ‖gradient f (avgIter f (state p rule f xinit n).L θ (state p rule f xinit n).start j)‖ := by
  rw [← output_eq p rule f xinit n hj₁ hj]
  exact hnot _ (by omega) hm

/-- If iteration $n$ restarts successfully from the state $(x_0, L, k)$ and
$\varepsilon < \|\nabla f(z_i)\|$ for $1 \le i \le n + 1$, then in the epoch $(x_0, L)$ the
condition (4.4) holds at $k$, (4.3) holds and (4.4) fails at $k + 1$, and
$\varepsilon < \|\nabla f(\bar y_i)\|$ for $1 \le i \le k + 1$. -/
theorem successful_epoch {n : ℕ}
    (hnot : ∀ i, 1 ≤ i → i ≤ n + 1 → ε < ‖gradient f (output p rule f xinit i)‖)
    (h : outcome p rule f (state p rule f xinit n) = .successful) :
    DisplacementCondition rule p.M₀ f (state p rule f xinit n).L (state p rule f xinit n).start
        ((state p rule f xinit n).k + 1 - 1) ∧
      DescentCondition f (state p rule f xinit n).L (state p rule f xinit n).start
        ((state p rule f xinit n).k + 1) ∧
      ¬ DisplacementCondition rule p.M₀ f (state p rule f xinit n).L
        (state p rule f xinit n).start ((state p rule f xinit n).k + 1) ∧
      ∀ i, 1 ≤ i → i ≤ (state p rule f xinit n).k + 1 →
        ε < ‖gradient f
          (avgIter f (state p rule f xinit n).L θ (state p rule f xinit n).start i)‖ := by
  obtain ⟨h₁, h₂⟩ := (outcome_eq_successful_iff p rule f _).1 h
  have hk := state_k_le p rule f xinit n
  refine ⟨by simpa using (conditions_of_state p rule f xinit n le_rfl).2, h₁, h₂,
    fun i hi₁ hi₂ => lt_norm_gradient_avgIter p rule xinit hnot hi₁ hi₂ (by omega)⟩

end Run

/-- The estimate after $K$ iterations is
$L = L_{\rm init}\,\alpha^{N_{\rm unsuc}}\,\beta^{N_{\rm suc}}$, with $N_{\rm unsuc}$ and
$N_{\rm suc}$ the numbers of unsuccessful and successful restarts among the first $K$ iterations.
This is used in the proof of (5.26) of [marumo2024parameter]. -/
theorem state_L_eq (K : ℕ) :
    (state p rule f xinit K).L =
      p.Linit * p.α ^ numUnsuccessful p rule f xinit K * p.β ^ numSuccessful p rule f xinit K := by
  induction K with
  | zero => simp [numUnsuccessful, numSuccessful, init]
  | succ K ih =>
    simp only [numUnsuccessful, numSuccessful, card_filter, sum_range_succ] at ih ⊢
    rw [state_succ]
    unfold step
    rcases outcome p rule f (state p rule f xinit K) <;> simp [ih, pow_succ] <;> ring

/-- The objective value at the epoch start does not increase along Algorithm 4.1: a successful
restart moves to $x_k$ with (4.3) at $k$, and an unsuccessful one to $x_{k-1}$, which satisfies
(4.3) at $k - 1$ (or is the old start if $k = 1$). -/
theorem start_antitone : Antitone fun K => f (state p rule f xinit K).start := by
  refine antitone_nat_of_succ_le fun K => ?_
  have hL := (state_L_pos p rule f xinit K).le
  rw [state_succ]
  rcases step_cases p rule f (state p rule f xinit K) with ⟨-, h⟩ | ⟨h₁, -, h⟩ | ⟨-, -, h⟩ <;>
    rw [h]
  · rcases Nat.eq_zero_or_pos (state p rule f xinit K).k with h | h
    · simp [h]
    · exact ((conditions_of_state p rule f xinit K le_rfl).1 h).apply_xIter_le hL
  · exact h₁.apply_xIter_le hL

/-- The bound $\bar L = \max\{L_{\rm init}, \alpha L_f\}$ of [marumo2024parameter] on the
estimates $L$, for a gradient-Lipschitz constant $L_f$. -/
def Params.lbar (p : Params) (Lf : ℝ) : ℝ := max p.Linit (p.α * Lf)

/-- The bound $\bar M = \max\{M_0, M_f\}$ of [marumo2024parameter] on the estimates $M_k$, for
a Hessian-Lipschitz constant $M_f$. -/
def Params.mbar (p : Params) (Mf : ℝ) : ℝ := max p.M₀ Mf

/-- The estimates $L$ stay bounded. Let $f$ be differentiable with
$\|\nabla f(x) - \nabla f(y)\| \le L_f\|x - y\|$ for all $x, y$. For either rule, every
$x_{\rm init}$ and $K$, the estimate after $K$ iterations satisfies
$L \le \bar L = \max\{L_{\rm init}, \alpha L_f\}$. This is Proposition 5.1 of
[marumo2024parameter].

An unsuccessful restart happens only when $L < L_f$, by Lemma 5.2
(`AcceleratedGradient.AdaptiveRestart.descentCondition_of_lipschitz`), and a successful one
multiplies $L$ by $\beta \le 1$. -/
theorem state_L_le {Lf : ℝ} (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) (K : ℕ) :
    (state p rule f xinit K).L ≤ p.lbar Lf := by
  induction K with
  | zero => exact le_max_left _ _
  | succ K ih =>
    rw [state_succ]
    rcases step_cases p rule f (state p rule f xinit K) with ⟨h₁, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
      rw [h]
    · have hlt : (state p rule f xinit K).L < Lf := by
        by_contra hge
        exact h₁ (descentCondition_of_lipschitz hf hLf (state_L_pos p rule f xinit K)
          (not_lt.1 hge) p.M₀_pos.le (Nat.le_add_left 1 _)
          (conditions_of_state p rule f xinit K le_rfl).2)
      exact le_max_of_le_right
        (mul_le_mul_of_nonneg_left hlt.le (zero_le_one.trans p.one_lt_α.le))
    · exact (mul_le_of_le_one_left (state_L_pos p rule f xinit K).le p.β_le_one).trans ih
    · exact ih

/-! ### Evaluation points -/

/-- The points at which the iteration run from the state $s = (x_0, L, k - 1)$ newly evaluates $f$
and $\nabla f$: the list $[x_k, y_k]$ for rule (4.9) and $[x_k, y_k, \bar y_k]$ for rule (4.10)
(only $\nabla f$ is needed at $\bar y_k$). -/
noncomputable def evalPoints (s : State E) : List E :=
  match rule with
  | .basic => [xIter f s.L θ s.start (s.k + 1), yIter f s.L θ s.start (s.k + 1)]
  | .averaged => [xIter f s.L θ s.start (s.k + 1), yIter f s.L θ s.start (s.k + 1),
      avgIter f s.L θ s.start (s.k + 1)]

/-- One iteration newly evaluates at two points for rule (4.9) and at three points for
rule (4.10). -/
theorem length_evalPoints (s : State E) : (evalPoints rule f s).length = rule.numEvals := by
  cases rule <;> rfl

/-- The iteration with counter $k$ evaluates at $x_k$. -/
theorem xIter_mem_evalPoints (s : State E) :
    xIter f s.L θ s.start (s.k + 1) ∈ evalPoints rule f s := by
  cases rule <;> simp [evalPoints]

/-- The iteration with counter $k$ evaluates at $y_k$. -/
theorem yIter_mem_evalPoints (s : State E) :
    yIter f s.L θ s.start (s.k + 1) ∈ evalPoints rule f s := by
  cases rule <;> simp [evalPoints]

/-- For rule (4.10), the iteration with counter $k$ evaluates $\nabla f$ at $\bar y_k$. -/
theorem avgIter_mem_evalPoints (s : State E) :
    avgIter f s.L θ s.start (s.k + 1) ∈ evalPoints .averaged f s := by
  simp [evalPoints]

/-- The points at which the first $K$ iterations of Algorithm 4.1 evaluate $f$ or $\nabla f$: the
initial point $x_{\rm init}$ followed by the points of
`AcceleratedGradient.AdaptiveRestart.evalPoints` of the iterations $0, \dots, K - 1$. -/
noncomputable def evalPointsUpTo (K : ℕ) : List E :=
  xinit :: (List.range K).flatMap fun K' => evalPoints rule f (state p rule f xinit K')

/-- The first $K$ iterations evaluate at $1 + 2K$ points for rule (4.9) and at $1 + 3K$ points for
rule (4.10), counted with repetition. -/
theorem length_evalPointsUpTo (K : ℕ) :
    (evalPointsUpTo p rule f xinit K).length = 1 + rule.numEvals * K := by
  simp only [evalPointsUpTo, List.length_cons, List.length_flatMap, length_evalPoints,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

/-- A point is evaluated during the first $K$ iterations if and only if it is $x_{\rm init}$ or
it is evaluated by an iteration $K' < K$. -/
theorem mem_evalPointsUpTo {K : ℕ} {z : E} :
    z ∈ evalPointsUpTo p rule f xinit K ↔
      z = xinit ∨ ∃ K' < K, z ∈ evalPoints rule f (state p rule f xinit K') := by
  simp [evalPointsUpTo]

/-- Points evaluated during the first $K_1$ iterations are evaluated during the first
$K_2 \ge K_1$ iterations. -/
theorem evalPointsUpTo_mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {z : E}
    (hz : z ∈ evalPointsUpTo p rule f xinit K₁) : z ∈ evalPointsUpTo p rule f xinit K₂ := by
  rw [mem_evalPointsUpTo] at hz ⊢
  rcases hz with hz | ⟨K', hK', hz⟩
  · exact Or.inl hz
  · exact Or.inr ⟨K', by omega, hz⟩

/-- The points evaluated by the iterations $0, \dots, j$ of the current epoch, $j$ less than the
epoch counter, were evaluated during the first $K$ iterations. -/
theorem evalPoints_mem_evalPointsUpTo (K : ℕ) {j : ℕ} (hj : j < (state p rule f xinit K).k)
    {z : E} (hz : z ∈ evalPoints rule f
      ⟨(state p rule f xinit K).start, (state p rule f xinit K).L, j⟩) :
    z ∈ evalPointsUpTo p rule f xinit K := by
  rw [← state_sub_add_eq p rule f xinit K hj.le] at hz
  have := state_k_le p rule f xinit K
  exact (mem_evalPointsUpTo p rule f xinit).2 (Or.inr ⟨_, by omega, hz⟩)

/-- The start of the current epoch is $x_{\rm init}$ or a point evaluated earlier. -/
theorem start_mem_evalPointsUpTo (K : ℕ) :
    (state p rule f xinit K).start ∈ evalPointsUpTo p rule f xinit K := by
  induction K with
  | zero => exact (mem_evalPointsUpTo p rule f xinit).2 (Or.inl rfl)
  | succ K ih =>
    rw [state_succ]
    rcases step_cases p rule f (state p rule f xinit K) with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
      rw [h]
    · rcases Nat.eq_zero_or_pos (state p rule f xinit K).k with hk | hk
      · rw [hk, xIter_zero]; exact evalPointsUpTo_mono p rule f xinit K.le_succ ih
      · obtain ⟨j, hj⟩ : ∃ j, (state p rule f xinit K).k = j + 1 :=
          ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
        refine evalPointsUpTo_mono p rule f xinit K.le_succ
          (evalPoints_mem_evalPointsUpTo p rule f xinit K (j := j) (by omega) ?_)
        rw [hj]
        exact xIter_mem_evalPoints rule f ⟨_, _, j⟩
    · exact (mem_evalPointsUpTo p rule f xinit).2
        (Or.inr ⟨K, K.lt_succ_self, xIter_mem_evalPoints rule f _⟩)
    · exact evalPointsUpTo_mono p rule f xinit K.le_succ ih

section Congr

variable {p rule f xinit} {g : E → ℝ}

private theorem EpochAgree.of_points {L : ℝ} {x₀ : E} {n : ℕ} (h₀ : Agree f g x₀)
    (h : ∀ j < n, ∀ z ∈ evalPoints rule f ⟨x₀, L, j⟩, Agree f g z) :
    EpochAgree rule f g L x₀ n := by
  refine ⟨h₀, fun i hi₁ hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine ⟨h j (by omega) _ (xIter_mem_evalPoints rule f ⟨x₀, L, j⟩),
    h j (by omega) _ (yIter_mem_evalPoints rule f ⟨x₀, L, j⟩), ?_⟩
  rintro rfl
  exact h j (by omega) _ (avgIter_mem_evalPoints f ⟨x₀, L, j⟩)

private theorem epochAgree_state {K : ℕ} (h : ∀ z ∈ evalPointsUpTo p rule f xinit K, Agree f g z)
    {K' : ℕ} (hK' : K' ≤ K) {n : ℕ}
    (hn : n ≤ (state p rule f xinit K').k ∨ (n = (state p rule f xinit K').k + 1 ∧ K' < K)) :
    EpochAgree rule f g (state p rule f xinit K').L (state p rule f xinit K').start n := by
  refine EpochAgree.of_points
    (h _ (evalPointsUpTo_mono p rule f xinit hK' (start_mem_evalPointsUpTo p rule f xinit K')))
    fun j hj z hz => h _ ?_
  rcases Nat.lt_or_ge j (state p rule f xinit K').k with hj' | hj'
  · exact evalPointsUpTo_mono p rule f xinit hK'
      (evalPoints_mem_evalPointsUpTo p rule f xinit K' hj' hz)
  · obtain ⟨rfl, hK'⟩ : n = (state p rule f xinit K').k + 1 ∧ K' < K := by omega
    obtain rfl : j = (state p rule f xinit K').k := by omega
    exact (mem_evalPointsUpTo p rule f xinit).2 (Or.inr ⟨K', hK', hz⟩)

private theorem step_congr {s : State E} (h : EpochAgree rule f g s.L s.start (s.k + 1)) :
    step p rule g s = step p rule f s := by
  rw [step_eq, step_eq, h.descentCondition_iff, h.displacementCondition_iff,
    h.xIter_eq (by omega), h.xIter_eq (by omega)]

end Congr

/-- The run depends on $f$ only through the evaluated values. Let $f, g : E \to \mathbb{R}$ and
$K \in \mathbb{N}$, and suppose $f(z) = g(z)$ and $\nabla f(z) = \nabla g(z)$ at every point $z$
evaluated during the first $K$ iterations for $f$
(`AcceleratedGradient.AdaptiveRestart.evalPointsUpTo`). Then for every $K' \le K$ the states after
$K'$ iterations for $g$ and $f$ agree, and so do the outputs $z_{K'}$. Thus Algorithm 4.1 is a
first-order oracle method with the evaluations counted in the remark after Theorem 5.7 of
[marumo2024parameter].

Together with `AcceleratedGradient.AdaptiveRestart.length_evalPointsUpTo`, the first $K$
iterations use $f$ and $\nabla f$ at $1 + 2K$ points (rule (4.9)) or $1 + 3K$ points
(rule (4.10)). -/
theorem state_congr {g : E → ℝ} {K : ℕ}
    (h : ∀ z ∈ evalPointsUpTo p rule f xinit K, f z = g z ∧ gradient f z = gradient g z) :
    ∀ K' ≤ K, state p rule g xinit K' = state p rule f xinit K' ∧
      output p rule g xinit K' = output p rule f xinit K' := by
  have hs : ∀ K' ≤ K, state p rule g xinit K' = state p rule f xinit K' := by
    intro K' hK'
    induction K' with
    | zero => rfl
    | succ K' ih =>
      rw [state_succ, state_succ, ih (by omega)]
      exact step_congr (epochAgree_state h (by omega) (Or.inr ⟨rfl, by omega⟩))
  refine fun K' hK' => ⟨hs K' hK', ?_⟩
  rw [output, output, hs (K' - 1) (by omega)]
  exact (epochAgree_state h (by omega) (Or.inl le_rfl)).avgIter_eq le_rfl

end AcceleratedGradient.AdaptiveRestart
