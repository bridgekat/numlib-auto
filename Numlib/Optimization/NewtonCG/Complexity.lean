/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.NewtonCG
import Numlib.Optimization.NewtonCG.MinEigOracle
import Numlib.Probability.AdaptiveTrials

/-!
# Complexity of the damped Newton-CG method

This file proves the iteration and operation complexity of Algorithm 3 of [royer2020newton]
(`NewtonCG.run`) for $f : E \to \mathbb{R}$ on a finite-dimensional real inner product space $E$
with $n = \dim E$. Let $\mathcal{L} = \{x \mid f(x) \le f(x_0)\}$ be the level set of the starting
point, $\Delta = f(x_0) - f_{low}$, and
$$\bar K_1 = \Big\lceil \frac{\Delta}{\min\{c_{sol}, c_{nc}\}}
\max\{\varepsilon_g^{-3}\varepsilon_H^3, \varepsilon_H^{-3}\}\Big\rceil, \qquad
\bar K_2 = \Big\lceil \frac{3\Delta}{\min\{c_{sol}, c_{nc}/8\}}
\max\{\varepsilon_g^{-3}\varepsilon_H^3, \varepsilon_H^{-3}\}\Big\rceil + 2.$$
Deterministically, some iterate $x_k$ with $k \le \bar K_1 + 1$ has
$\|\nabla f(x_k)\| \le \varepsilon_g$ (Theorem 3), after at most
$(2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2)(\bar K_1 + 1)$ gradient evaluations and
Hessian-vector products (Corollary 1). With seeds drawn independently from a probability measure
$\nu$ and a minimum eigenvalue oracle that fails with probability at most $\delta$, the method
terminates within $\bar K_2$ iterations at a point with $\|\nabla f(x)\| \le \varepsilon_g$ and
$\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H$ with probability at least
$(1 - \delta)^{\bar K_2}$ (Theorem 4), after at most
$\max\{2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2, N\}\,\bar K_2$ operations (Corollary 2).

## Main definitions

* `NewtonCG.kBar1`, `NewtonCG.kBar2`: the iteration bounds $\bar K_1$ and $\bar K_2$.
* `NewtonCG.Assumptions`: the standing assumptions (Assumptions 1 and 2 with the bounds (3)).
* `NewtonCG.iterationCost`, `NewtonCG.runCost`: the number of gradient evaluations and
  Hessian-vector products of one iteration and of the first $k$ iterations.
* `NewtonCG.IsFalseCertificate`, `NewtonCG.IsOracleFailure`: iteration $k$ ends with a false
  certificate, or calls the oracle and the oracle fails.

## Main results

* `NewtonCG.run_mem_levelSet`: every iterate lies in the level set.
* `NewtonCG.exists_norm_gradient_le`: Theorem 3.
* `NewtonCG.cost_le_of_norm_gradient_le`: Corollary 1.
* `NewtonCG.exists_terminatesAt_of_forall_not_isFalseCertificate`: Theorem 4, deterministic part:
  without false certificates in the first $\bar K_2$ iterations the method terminates at an
  approximate second-order point.
* `NewtonCG.measure_terminatesAt_ge`, `NewtonCG.measure_not_terminatesAt_le`: Theorem 4.
* `NewtonCG.cost_le_of_forall_not_isOracleFailure`: Corollary 2, deterministic part.
* `NewtonCG.measure_cost_le_ge`: Corollary 2.

## Proof outline

Every iteration with $\|\nabla f(x_k)\| > \varepsilon_g$ decreases $f$ by at least
$\min\{c_{sol}, c_{nc}\}\min\{\|\nabla f(x_{k+1})\|^3\varepsilon_H^{-3}, \varepsilon_H^3\}$
(Lemmas 4 and 5), and an oracle iteration by at least $\frac{c_{nc}}{8}\varepsilon_H^3$ (Lemma 6).
For Theorem 4 the iterations are split into oracle steps $\mathcal{K}_1$, Capped CG steps followed
by a large gradient $\mathcal{K}_2$, and Capped CG steps followed by a small gradient
$\mathcal{K}_3$; a step of $\mathcal{K}_3$ is followed by an oracle call, so
$|\mathcal{K}_3| \le |\mathcal{K}_1| + 1$. The probability bound is the disjunction argument of
`ProbabilityTheory.measure_iInter_compl_ge_pow`: a false certificate at iteration $k$ depends on
$\omega_0, \dots, \omega_k$, and for fixed $\omega_0, \dots, \omega_{k-1}$ it is an event of
probability at most $\delta$ in $\omega_k$.

## Implementation notes

* The standing assumptions are static. The smoothness set $C$ contains the closed
  $R$-thickening of $\mathcal{L}$, $R = \max\{1.1\,U_g/\varepsilon_H, U_H\}$
  (`NewtonCG.trialRadius`). By induction every iterate lies in $\mathcal{L}$, every search
  direction has length at most $R$ (`NewtonCG.norm_direction_le`), and the decrease lemmas apply on
  the convex set $\bar B(x_k, R) \subseteq C$. No hypothesis quantifies over the runs of the method.
  The constants $f_{low}, U_g, U_H$ exist when $\mathcal{L}$ is compact
  (`NewtonCG.exists_bounds_of_isCompact`, Assumption 1 of [royer2020newton]), which is not
  assumed.
* The seeds $\omega = (\omega_k)$ have the law `MeasureTheory.Measure.infinitePi (fun _ => ν)`.
  No measurability is assumed: the run is a complicated function of the seeds, and an arbitrary
  oracle need not be measurable. The probability of a good event is its outer measure, which is
  the usual probability when the event is measurable. The bound on the complementary event needs
  the good event to be measurable and is stated under that hypothesis.
* Cost model: iteration $k$ costs one gradient evaluation plus the Hessian-vector products of
  Capped CG without stored iterates (`CappedCG.matVecCountNoStore`) or of the oracle. The cost of
  reaching $x_k$ is the cost of iterations $0, \dots, k - 1$.
* $(1 - \delta)^{\bar K_2}$ is computed in `ℝ≥0∞` with truncated subtraction, as
  `(1 - ENNReal.ofReal δ) ^ kBar2 P L (f x₀ - flow)`.
* Corollary 2 is proved by a finer count than the printed proof ("Theorem 4 times the cost per
  iteration"), which overlooks that an oracle iteration costs $N + 1$ with its gradient
  evaluation; the printed bound holds as stated.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace NewtonCG

/-! ### Iteration bounds -/

/-- The **first-order iteration bound** of Theorem 3 of [royer2020newton]: for parameters $P$, a
Lipschitz constant $L$ and $\Delta = f(x_0) - f_{low}$,
$$\bar K_1 = \Big\lceil \frac{\Delta}{\min\{c_{sol}, c_{nc}\}}
\max\{\varepsilon_g^{-3}\varepsilon_H^3, \varepsilon_H^{-3}\}\Big\rceil,$$
with $c_{sol}$ = `NewtonCG.cSol L θ ζ η` and
$c_{nc}$ = `NewtonCG.cNc L θ η`. The ceiling is `Nat.ceil`. -/
noncomputable def kBar1 (P : Params) (L Δ : ℝ) : ℕ :=
  ⌈Δ / min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η) *
    max (P.εH ^ 3 / P.εg ^ 3) (1 / P.εH ^ 3)⌉₊

/-- The **second-order iteration bound** (30) of [royer2020newton]: for parameters $P$, a
Lipschitz constant $L$ and $\Delta = f(x_0) - f_{low}$,
$$\bar K_2 = \Big\lceil \frac{3\Delta}{\min\{c_{sol}, c_{nc}/8\}}
\max\{\varepsilon_g^{-3}\varepsilon_H^3, \varepsilon_H^{-3}\}\Big\rceil + 2,$$
with $c_{sol}$ = `NewtonCG.cSol L θ ζ η` and
$c_{nc}$ = `NewtonCG.cNc L θ η`. The ceiling is `Nat.ceil`. -/
noncomputable def kBar2 (P : Params) (L Δ : ℝ) : ℕ :=
  ⌈3 * Δ / min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η / 8) *
    max (P.εH ^ 3 / P.εg ^ 3) (1 / P.εH ^ 3)⌉₊ + 2

/-- For $a, b > 0$: $\frac{\Delta}{c}\max\{b/a, 1/b\} = \Delta / (c\min\{a/b, b\})$, the form of
the iteration bounds with the decrease per step in the denominator. -/
private theorem div_mul_max_eq {Δ c a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Δ / c * max (b / a) (1 / b) = Δ / (c * min (a / b) b) := by
  have h : max (b / a) (1 / b) = (min (a / b) b)⁻¹ := by
    rcases le_total (a / b) b with h | h
    · rw [min_eq_left h, inv_div, max_eq_left]
      rw [div_le_div_iff₀ hb ha]
      rw [div_le_iff₀ hb] at h
      nlinarith
    · rw [min_eq_right h, max_eq_right, one_div]
      rw [div_le_div_iff₀ ha hb]
      rw [le_div_iff₀ hb] at h
      nlinarith
  rw [h, div_mul_eq_div_div, div_eq_mul_inv (Δ / c)]

/-- $\bar K_1 = \lceil \Delta / D_1 \rceil$ with the decrease per step
$D_1 = \min\{c_{sol}, c_{nc}\}\min\{\varepsilon_g^3\varepsilon_H^{-3}, \varepsilon_H^3\}$, for
$\varepsilon_g, \varepsilon_H > 0$. -/
theorem kBar1_eq {P : Params} (hg : 0 < P.εg) (hH : 0 < P.εH) (L Δ : ℝ) :
    kBar1 P L Δ = ⌈Δ / (min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η) *
      min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3))⌉₊ := by
  rw [kBar1, div_mul_max_eq (by positivity) (by positivity)]

/-- $\bar K_2 = \lceil 3\Delta / D_2 \rceil + 2$ with the decrease per step
$D_2 = \min\{c_{sol}, c_{nc}/8\}\min\{\varepsilon_g^3\varepsilon_H^{-3}, \varepsilon_H^3\}$, for
$\varepsilon_g, \varepsilon_H > 0$. -/
theorem kBar2_eq {P : Params} (hg : 0 < P.εg) (hH : 0 < P.εH) (L Δ : ℝ) :
    kBar2 P L Δ = ⌈3 * Δ / (min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η / 8) *
      min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3))⌉₊ + 2 := by
  rw [kBar2, div_mul_max_eq (by positivity) (by positivity)]

/-! ### Standing assumptions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type*}

/-- The **standing assumptions** of the complexity analysis of [royer2020newton] (Assumptions 1
and 2 with the bounds (3)), for $f : E \to \mathbb{R}$, a starting point $x_0$, parameters $P$,
constants $f_{low}, U_g, U_H, L$ and a set $C \subseteq E$. With the level set
$\mathcal{L} = \{x \mid f(x) \le f(x_0)\}$ and $R = \max\{1.1\,U_g/\varepsilon_H, U_H\}$:
the parameters are valid; $f \ge f_{low}$, $\|\nabla f\| \le U_g$ and $\|\nabla^2 f\| \le U_H$ on
$\mathcal{L}$; the closed $R$-thickening of $\mathcal{L}$ lies in $C$; $f$ is twice
continuously differentiable at every point of $C$, with $\nabla^2 f$ Lipschitz on $C$ with
constant $L \ge 0$.

The radius $R$ is `NewtonCG.trialRadius Ug UH P.εH`, which bounds every search direction at a
point of $\mathcal{L}$ (`NewtonCG.norm_direction_le`), so $C$ contains every trial point of every
run of the method. -/
structure Assumptions (f : E → ℝ) (x₀ : E) (P : Params) (flow Ug UH L : ℝ) (C : Set E) :
    Prop where
  /-- The parameters are valid. -/
  valid : P.Valid
  /-- $f \ge f_{low}$ on the level set. -/
  flow_le : ∀ x, f x ≤ f x₀ → flow ≤ f x
  /-- $\|\nabla f\| \le U_g$ on the level set. -/
  norm_gradient_le : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ Ug
  /-- $\|\nabla^2 f\| \le U_H$ on the level set. -/
  norm_hessian_le : ∀ x, f x ≤ f x₀ → ‖Optimization.hessianOperator f x‖ ≤ UH
  /-- The closed $R$-thickening of the level set lies in $C$. -/
  cthickening_subset : cthickening (trialRadius Ug UH P.εH) {x | f x ≤ f x₀} ⊆ C
  /-- $f$ is twice continuously differentiable on $C$. -/
  contDiffAt : ∀ y ∈ C, ContDiffAt ℝ 2 f y
  /-- $\nabla^2 f$ is $L$-Lipschitz on $C$. -/
  lipschitz : IteratedFDerivLipschitzOn f 2 L C
  /-- $L \ge 0$. -/
  L_nonneg : 0 ≤ L

variable {f : E → ℝ} {x₀ : E} {P : Params} {flow Ug UH L : ℝ} {C : Set E}
  {meo : (E →L[ℝ] E) → S → Option E} {x d : E} {s : S}

variable {ω : ℕ → S} {k : ℕ}

namespace Assumptions

omit [FiniteDimensional ℝ E] in
/-- A step that satisfies the cubic decrease condition decreases $f$. -/
private theorem lt_of_isCubicDecrease {η α : ℝ} (hη : 0 ≤ η) (hα : 0 ≤ α)
    (h : LineSearch.IsCubicDecrease f η x d α) : f (x + α • d) < f x := by
  rw [LineSearch.isCubicDecrease_iff] at h
  have : 0 ≤ η / 6 * α ^ 3 * ‖d‖ ^ 3 := by positivity
  linarith

/-- The closed ball of radius $R$ around a point of the level set lies in $C$. -/
theorem closedBall_subset (hA : Assumptions f x₀ P flow Ug UH L C) (hx : f x ≤ f x₀) :
    closedBall x (trialRadius Ug UH P.εH) ⊆ C :=
  (closedBall_subset_cthickening (show x ∈ {x | f x ≤ f x₀} from hx) _).trans
    hA.cthickening_subset

/-- $f$ is twice continuously differentiable at every point of the level set. -/
theorem contDiffAt_of_le (hA : Assumptions f x₀ P flow Ug UH L C) (hx : f x ≤ f x₀) :
    ContDiffAt ℝ 2 f x :=
  hA.contDiffAt x (hA.cthickening_subset
    (self_subset_cthickening _ (show x ∈ {x | f x ≤ f x₀} from hx)))

/-- At a point $x$ of the level set, every search direction $d$ satisfies $\|d\| \le R$, the
closed ball $\bar B(x, R)$ lies in $C$, and it contains $x$ and $x + d$. -/
theorem ball_spec (hA : Assumptions f x₀ P flow Ug UH L C) (hx : f x ≤ f x₀)
    (hd : direction f P meo x s = some d) :
    ‖d‖ ≤ trialRadius Ug UH P.εH ∧ x ∈ closedBall x (trialRadius Ug UH P.εH) ∧
      x + d ∈ closedBall x (trialRadius Ug UH P.εH) := by
  have hdR := norm_direction_le hA.valid (hA.contDiffAt_of_le hx) (hA.norm_gradient_le x hx)
    (hA.norm_hessian_le x hx) hd
  refine ⟨hdR, mem_closedBall_self ((norm_nonneg d).trans hdR), ?_⟩
  rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]

/-- **Capped CG step.** Under the standing assumptions, let $x$ be a point of the level set with
$\|\nabla f(x)\| > \varepsilon_g$ and let $d$ be the direction of Algorithm 3 at $x$. Then the next
iterate $x^+$ satisfies $f(x^+) < f(x)$ and
$$f(x) - f(x^+) \ge \min\{c_{sol}, c_{nc}\}\min\{\|\nabla f(x^+)\|^3\varepsilon_H^{-3},
\varepsilon_H^3\}.$$

This is Lemmas 4 and 5 of [royer2020newton] along the method. -/
theorem step_capped (hA : Assumptions f x₀ P flow Ug UH L C) (hx : f x ≤ f x₀)
    (hg : P.εg < ‖gradient f x‖) (hd : direction f P meo x s = some d) :
    f (step f P x d) < f x ∧
      min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η) *
          min (‖gradient f (step f P x d)‖ ^ 3 / P.εH ^ 3) (P.εH ^ 3) ≤
        f x - f (step f P x d) := by
  have hP := hA.valid
  obtain ⟨-, hxB, hxdB⟩ := hA.ball_spec hx hd
  have hBC := hA.closedBall_subset hx
  have hfB : ∀ y ∈ closedBall x (trialRadius Ug UH P.εH), ContDiffAt ℝ 2 f y :=
    fun y hy => hA.contDiffAt y (hBC hy)
  have hLB := hA.lipschitz.mono hBC
  have hcv := convex_closedBall x (trialRadius Ug UH P.εH)
  obtain ⟨d', hd', hcase⟩ := direction_capped_spec hP (hA.contDiffAt_of_le hx) hg meo s
  obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
  have hg0 : gradient f x ≠ 0 := norm_pos_iff.1 (hP.εg_pos.trans hg)
  have hcNc := (cNc_pos hA.L_nonneg hP.η_pos hP.θ_pos).le
  have hεH := hP.εH_pos
  rw [step_def]
  rcases hcase with ⟨-, h13a, h13b, h13c⟩ | ⟨-, hgd, hHd, hdε⟩
  · refine ⟨lt_of_isCubicDecrease hP.η_pos.le (by have := hP.θ_pos; positivity)
      (isCubicDecrease_sol hcv hfB hLB hA.L_nonneg hP.εH_pos hP.ζ_lt_one hP.η_pos hP.θ_pos
        hP.θ_lt_one hxB hxdB hg0 h13a h13c), le_trans ?_ (decrease_sol hcv hfB hLB hA.L_nonneg
        hP.εH_pos hP.ζ_pos hP.ζ_lt_one hP.η_pos hP.θ_pos hP.θ_lt_one hxB hxdB hg0
        (hA.norm_gradient_le x hx) h13a h13b h13c).2⟩
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min (by positivity) (by positivity))
  · have hd0 : d ≠ 0 := norm_pos_iff.1 (hP.εH_pos.trans_le hdε)
    refine ⟨lt_of_isCubicDecrease hP.η_pos.le (by have := hP.θ_pos; positivity)
      (isCubicDecrease_nc hcv hfB hLB hA.L_nonneg hP.η_pos hP.θ_pos hP.θ_lt_one hxB hxdB hd0 hgd
        hHd), le_trans ?_ (decrease_nc hcv hfB hLB hA.L_nonneg hP.η_pos hP.θ_pos hP.θ_lt_one
        hP.εH_pos hxB hxdB hgd hHd hdε).2⟩
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min (by positivity) (by have := hP.εH_pos; positivity)) hcNc

/-- **Oracle step.** Under the standing assumptions, let $x$ be a point of the level set with
$\|\nabla f(x)\| \le \varepsilon_g$, let every output $v$ of the oracle at $(\nabla^2 f(x), s)$ be a
unit vector with $\langle \nabla^2 f(x) v, v\rangle \le -\varepsilon_H/2$, and let $d$ be the
direction of Algorithm 3 at $x$ with seed $s$. Then the next iterate $x^+$ satisfies $f(x^+) < f(x)$
and
$$f(x) - f(x^+) \ge \frac{c_{nc}}{8}\varepsilon_H^3.$$

This is Lemma 6 of [royer2020newton] along the method. -/
theorem step_oracle (hA : Assumptions f x₀ P flow Ug UH L C) (hx : f x ≤ f x₀)
    (hg : ‖gradient f x‖ ≤ P.εg)
    (hmeo : ∀ v, meo (Optimization.hessianOperator f x) s = some v →
      ‖v‖ = 1 ∧ ⟪Optimization.hessianOperator f x v, v⟫ ≤ -(P.εH / 2))
    (hd : direction f P meo x s = some d) :
    f (step f P x d) < f x ∧ cNc L P.θ P.η / 8 * P.εH ^ 3 ≤ f x - f (step f P x d) := by
  have hP := hA.valid
  obtain ⟨-, hxB, hxdB⟩ := hA.ball_spec hx hd
  have hBC := hA.closedBall_subset hx
  have hfB : ∀ y ∈ closedBall x (trialRadius Ug UH P.εH), ContDiffAt ℝ 2 f y :=
    fun y hy => hA.contDiffAt y (hBC hy)
  have hLB := hA.lipschitz.mono hBC
  have hcv := convex_closedBall x (trialRadius Ug UH P.εH)
  have hd' := hd
  rw [direction_of_le hg] at hd'
  obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hd'
  obtain ⟨hv1, hHv⟩ := hmeo v hv
  obtain ⟨d', hd'', hgd, hHd, hdε⟩ := direction_oracle_spec hP.εH_pos hg hv hv1 hHv
  obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd'')
  have hd0 : d ≠ 0 := norm_pos_iff.1 ((half_pos hP.εH_pos).trans_le hdε)
  rw [step_def]
  refine ⟨lt_of_isCubicDecrease hP.η_pos.le (by have := hP.θ_pos; positivity)
    (isCubicDecrease_nc hcv hfB hLB hA.L_nonneg hP.η_pos hP.θ_pos hP.θ_lt_one hxB hxdB hd0 hgd
      hHd), le_trans (le_of_eq (by ring)) (decrease_nc hcv hfB hLB hA.L_nonneg hP.η_pos hP.θ_pos
      hP.θ_lt_one (half_pos hP.εH_pos) hxB hxdB hgd hHd hdε).2⟩

/-- Under the standing assumptions, at a point $x$ of the level set, a step along the direction
$d$ of Algorithm 3 decreases $f$, provided that $\|\nabla f(x)\| > \varepsilon_g$ or every output
of the oracle at $(\nabla^2 f(x), s)$ is a unit vector of curvature at most $-\varepsilon_H/2$. -/
theorem step_lt (hA : Assumptions f x₀ P flow Ug UH L C) (hx : f x ≤ f x₀)
    (hmeo : ‖gradient f x‖ ≤ P.εg → ∀ v, meo (Optimization.hessianOperator f x) s = some v →
      ‖v‖ = 1 ∧ ⟪Optimization.hessianOperator f x v, v⟫ ≤ -(P.εH / 2))
    (hd : direction f P meo x s = some d) : f (step f P x d) < f x := by
  rcases lt_or_ge P.εg ‖gradient f x‖ with hg | hg
  · exact (hA.step_capped hx hg hd).1
  · exact (hA.step_oracle hx hg (hmeo hg) hd).1

/-- Under the standing assumptions, if the oracle behaves as in `NewtonCG.Assumptions.step_lt` at
every iterate $x_l$, $l < k$, then $x_k$ (if defined) lies in the level set and, for $k \ge 1$,
$f(x_k) < f(x_0)$. -/
theorem run_le_of_forall (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ l < k, ∀ y, run f P meo x₀ ω l = some y → ‖gradient f y‖ ≤ P.εg →
      ∀ v, meo (Optimization.hessianOperator f y) (ω l) = some v →
        ‖v‖ = 1 ∧ ⟪Optimization.hessianOperator f y v, v⟫ ≤ -(P.εH / 2))
    (hk : run f P meo x₀ ω k = some x) : f x ≤ f x₀ ∧ (0 < k → f x < f x₀) := by
  induction k generalizing x with
  | zero =>
    obtain rfl := Option.some_injective _ (run_zero.symm.trans hk)
    exact ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
  | succ k ih =>
    obtain ⟨y, d, hy, hd, rfl⟩ := run_succ_eq_some_iff.1 hk
    have hy' := ih (fun l hl => hmeo l (by omega)) hy
    have hlt := hA.step_lt hy'.1 (hmeo k (by omega) y hy) hd
    exact ⟨hlt.le.trans hy'.1, fun _ => hlt.trans_le hy'.1⟩

end Assumptions

/-! ### Theorem 3 and Corollary 1 -/

/-- **Iterates stay in the level set.** Under the standing assumptions, let every output $v$ of
the oracle be a unit vector with $\langle H v, v\rangle \le -\varepsilon_H/2$ (property (i) of
`NewtonCG.IsMinEigOracle` with $\varepsilon = \varepsilon_H$). Then for every seed sequence
$\omega$, every iterate $x_k$ of Algorithm 3 satisfies $f(x_k) \le f(x_0)$, and $f(x_k) < f(x_0)$
for $k \ge 1$.

The proof is by induction on $k$: at $x_k \in \mathcal{L}$ the bounds (3) give
$\|d_k\| \le R$ (`NewtonCG.norm_direction_le`), so $\bar B(x_k, R) \subseteq C$, and the accepted
step decreases $f$ (`NewtonCG.decrease_sol`, `NewtonCG.decrease_nc`). -/
theorem run_mem_levelSet (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    (hk : run f P meo x₀ ω k = some x) : f x ≤ f x₀ ∧ (0 < k → f x < f x₀) :=
  hA.run_le_of_forall (fun _ _ _ _ _ _ hv => hmeo hv) hk

/-- Under the hypotheses of `NewtonCG.run_mem_levelSet`, $f$ decreases strictly along
the iterates: if $x_k = x$ and $x_{k+1} = y$, then $f(y) < f(x)$. -/
theorem lt_of_run_succ (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    {y : E} (hk : run f P meo x₀ ω k = some x) (hk1 : run f P meo x₀ ω (k + 1) = some y) :
    f y < f x := by
  rw [run_succ_of_eq_some hk] at hk1
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hk1
  exact hA.step_lt (run_mem_levelSet hA hmeo hk).1 (fun _ _ hv => hmeo hv) hd

/-- The invariant of the proof of Theorem 3 of [royer2020newton]. Under the standing assumptions,
if $\|\nabla f(x_l)\| > \varepsilon_g$ for every defined iterate $x_l$ with $l \le m$, then $x_m$
is defined, lies in the level set, and
$$m\,\min\{c_{sol}, c_{nc}\}\min\{\varepsilon_g^3\varepsilon_H^{-3}, \varepsilon_H^3\} \le
f(x_0) - f(x_m).$$
-/
theorem firstOrder_invariant (hA : Assumptions f x₀ P flow Ug UH L C) :
    ∀ m : ℕ, (∀ l ≤ m, ∀ y, run f P meo x₀ ω l = some y → P.εg < ‖gradient f y‖) →
      ∃ x, run f P meo x₀ ω m = some x ∧ f x ≤ f x₀ ∧
        m * (min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η) * min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3)) ≤
          f x₀ - f x := by
  have hP := hA.valid
  have hεg := hP.εg_pos
  have hεH := hP.εH_pos
  have hc : 0 ≤ min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η) :=
    le_min (cSol_pos hA.L_nonneg hP.η_pos hP.θ_pos hP.ζ_pos hP.ζ_lt_one).le
      (cNc_pos hA.L_nonneg hP.η_pos hP.θ_pos).le
  intro m
  induction m with
  | zero => intro _; exact ⟨x₀, run_zero, le_rfl, by simp⟩
  | succ m ih =>
    intro h
    obtain ⟨x, hx, hxL, hdec⟩ := ih fun l hl => h l (by omega)
    have hg := h m (by omega) x hx
    have hd : direction f P meo x (ω m) = some (cappedDirection f P x) := direction_of_lt hg
    have hx1 : run f P meo x₀ ω (m + 1) = some (step f P x (cappedDirection f P x)) := by
      rw [run_succ_of_eq_some hx, hd, Option.map_some]
    have hg1 := h (m + 1) le_rfl _ hx1
    obtain ⟨hlt, hstep⟩ := hA.step_capped hxL hg hd
    refine ⟨_, hx1, hlt.le.trans hxL, ?_⟩
    have hmono : min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3) ≤
        min (‖gradient f (step f P x (cappedDirection f P x))‖ ^ 3 / P.εH ^ 3) (P.εH ^ 3) := by
      gcongr
    have := mul_le_mul_of_nonneg_left hmono hc
    push_cast
    nlinarith

/-- **Theorem 3 of [royer2020newton].** Under the standing assumptions
(`NewtonCG.Assumptions`), for every oracle and every seed sequence $\omega$, some iterate $x_k$
of Algorithm 3 with $k \le \bar K_1 + 1$ is defined and satisfies
$$\|\nabla f(x_k)\| \le \varepsilon_g,$$
where $\bar K_1$ = `NewtonCG.kBar1 P L (f x₀ - flow)`. No property of the oracle is needed: it is
not called before the first such iterate.

The proof follows [royer2020newton]: every iteration before that index decreases $f$ by at least
$\min\{c_{sol}, c_{nc}\}\min\{\varepsilon_g^3\varepsilon_H^{-3}, \varepsilon_H^3\}$, and
$f \ge f_{low}$ on the level set. -/
theorem exists_norm_gradient_le (hA : Assumptions f x₀ P flow Ug UH L C)
    (meo : (E →L[ℝ] E) → S → Option E) (ω : ℕ → S) :
    ∃ k ≤ kBar1 P L (f x₀ - flow) + 1, ∃ x, run f P meo x₀ ω k = some x ∧
      ‖gradient f x‖ ≤ P.εg := by
  have hP := hA.valid
  have hεg := hP.εg_pos
  have hεH := hP.εH_pos
  by_contra hne
  push Not at hne
  set K := kBar1 P L (f x₀ - flow)
  obtain ⟨x, -, hxL, hdec⟩ := firstOrder_invariant hA (meo := meo) (ω := ω) (K + 1)
    fun l hl y hy => hne l hl y hy
  set D := min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η) * min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3)
  have hD : 0 < D := mul_pos
    (lt_min (cSol_pos hA.L_nonneg hP.η_pos hP.θ_pos hP.ζ_pos hP.ζ_lt_one)
      (cNc_pos hA.L_nonneg hP.η_pos hP.θ_pos)) (lt_min (by positivity) (by positivity))
  have hK : (f x₀ - flow) / D ≤ K := by
    rw [show K = _ from kBar1_eq hεg hεH L (f x₀ - flow)]; exact Nat.le_ceil _
  rw [div_le_iff₀ hD] at hK
  have hlow := hA.flow_le x hxL
  push_cast at hdec
  nlinarith

/-! ### Operation counts -/

variable (f P) in
/-- The **cost of an iteration** of Algorithm 3 of [royer2020newton] at $x$ with seed $s$: the
number of gradient evaluations and Hessian-vector products, for an oracle cost function `cost`.
It is $1$ (the gradient $\nabla f(x)$) plus `CappedCG.matVecCountNoStore` of the Capped CG call if
$\|\nabla f(x)\| > \varepsilon_g$, and $1$ plus `cost (∇²f(x)) s` otherwise. -/
noncomputable def iterationCost (cost : (E →L[ℝ] E) → S → ℕ) (x : E) (s : S) : ℕ :=
  if P.εg < ‖gradient f x‖ then
    1 + CappedCG.matVecCountNoStore (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀
  else 1 + cost (Optimization.hessianOperator f x) s

variable (f P meo) in
/-- The **cost of the first $k$ iterations** of Algorithm 3 of [royer2020newton] with seeds
$\omega$: the sum of `NewtonCG.iterationCost` over the defined iterates $x_l$, $l < k$, at seeds
$\omega_l$. The cost of reaching $x_k$ is the cost of the first $k$ iterations; the gradient
evaluation at $x_k$ belongs to iteration $k$. -/
noncomputable def runCost (cost : (E →L[ℝ] E) → S → ℕ) (x₀ : E) (ω : ℕ → S) (k : ℕ) : ℕ :=
  ∑ l ∈ Finset.range k, (run f P meo x₀ ω l).elim 0 fun x => iterationCost f P cost x (ω l)

variable {cost : (E →L[ℝ] E) → S → ℕ}

/-- The cost of an iteration with $\|\nabla f(x)\| > \varepsilon_g$ is $1$ plus the Capped CG
count. -/
theorem iterationCost_of_lt (hg : P.εg < ‖gradient f x‖) :
    iterationCost f P cost x s = 1 + CappedCG.matVecCountNoStore
      (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀ := by
  simp [iterationCost, hg]

/-- The cost of an iteration with $\|\nabla f(x)\| \le \varepsilon_g$ is $1$ plus the oracle
cost. -/
theorem iterationCost_of_le (hg : ‖gradient f x‖ ≤ P.εg) :
    iterationCost f P cost x s = 1 + cost (Optimization.hessianOperator f x) s := by
  simp [iterationCost, not_lt.2 hg]

/-- No iterations cost nothing. -/
@[simp] theorem runCost_zero : runCost f P meo cost x₀ ω 0 = 0 := by simp [runCost]

/-- If $x_k = x$, the cost of the first $k + 1$ iterations is the cost of the first $k$ plus the
cost of iteration $k$ at $x$. -/
theorem runCost_succ_of_eq_some (h : run f P meo x₀ ω k = some x) :
    runCost f P meo cost x₀ ω (k + 1) =
      runCost f P meo cost x₀ ω k + iterationCost f P cost x (ω k) := by
  simp [runCost, Finset.sum_range_succ, h]

/-- If every defined iterate $x_l$, $l < k$, costs at most $A$, the first $k$ iterations cost at
most $A k$. -/
theorem runCost_le_mul {A : ℕ}
    (h : ∀ l < k, ∀ y, run f P meo x₀ ω l = some y → iterationCost f P cost y (ω l) ≤ A) :
    runCost f P meo cost x₀ ω k ≤ A * k := by
  have h' := Finset.sum_le_card_nsmul (Finset.range k)
    (fun l => (run f P meo x₀ ω l).elim 0 fun x => iterationCost f P cost x (ω l)) A
    fun l hl => ?_
  · rwa [Finset.card_range, smul_eq_mul, mul_comm] at h'
  cases hy : run f P meo x₀ ω l with
  | none => exact Nat.zero_le _
  | some y => exact h l (Finset.mem_range.1 hl) y hy

/-- Under the standing assumptions and $M_0 \le U_H$, an iteration at a point $x$ of the level set
with $\|\nabla f(x)\| > \varepsilon_g$ costs at most $2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2$,
where $n = \dim E$ and $J$ = `CappedCG.capIndex` ((7) and Lemma 1 of [royer2020newton]). -/
theorem iterationCost_le_of_lt (hA : Assumptions f x₀ P flow Ug UH L C) (hM₀ : P.M₀ ≤ UH)
    (hx : f x ≤ f x₀) (hg : P.εg < ‖gradient f x‖) :
    iterationCost f P cost x s ≤
      2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2 := by
  have hP := hA.valid
  rw [iterationCost_of_lt hg]
  have := (CappedCG.matVecCount_le_of_le
    (Optimization.hessianOperator_isSymmetric (hA.contDiffAt_of_le hx))
    (norm_pos_iff.1 (hP.εg_pos.trans hg)) hP.εH_pos hP.ζ_pos hP.ζ_lt_one hP.M₀_nonneg
    hM₀ (hA.norm_hessian_le x hx)).2
  omega

/-- **First-order cost bound.** Under the standing assumptions and $M_0 \le U_H$, for every
oracle, every oracle cost function and every seed sequence $\omega$, let $k$ be the least index
such that $x_k$ is defined with $\|\nabla f(x_k)\| \le \varepsilon_g$. Then
$k \le \bar K_1 + 1$, and the first $k$ iterations use at most
$$\big(2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2\big)(\bar K_1 + 1)$$
gradient evaluations and Hessian-vector products, where $n = \dim E$,
$J$ = `CappedCG.capIndex` and
$\bar K_1$ = `NewtonCG.kBar1 P L (f x₀ - flow)`. This is Corollary 1 of [royer2020newton].

The least index is expressed by the clause that every defined $x_l$, $l < k$, has
$\|\nabla f(x_l)\| > \varepsilon_g$. Capped CG does not store its iterates
(`CappedCG.matVecCountNoStore`), and the gradient evaluation at $x_k$ is not counted. -/
theorem cost_le_of_norm_gradient_le (hA : Assumptions f x₀ P flow Ug UH L C) (hM₀ : P.M₀ ≤ UH)
    (meo : (E →L[ℝ] E) → S → Option E) (cost : (E →L[ℝ] E) → S → ℕ) (ω : ℕ → S) :
    ∃ k x, run f P meo x₀ ω k = some x ∧ ‖gradient f x‖ ≤ P.εg ∧
      (∀ l < k, ∀ y, run f P meo x₀ ω l = some y → P.εg < ‖gradient f y‖) ∧
      k ≤ kBar1 P L (f x₀ - flow) + 1 ∧
      runCost f P meo cost x₀ ω k ≤
        (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2) *
          (kBar1 P L (f x₀ - flow) + 1) := by
  classical
  have hex := exists_norm_gradient_le hA meo ω
  have hex' : ∃ k, ∃ x, run f P meo x₀ ω k = some x ∧ ‖gradient f x‖ ≤ P.εg := by
    obtain ⟨k, -, h⟩ := hex; exact ⟨k, h⟩
  set k := Nat.find hex'
  obtain ⟨x, hx, hgx⟩ := Nat.find_spec hex'
  have hmin : ∀ l < k, ∀ y, run f P meo x₀ ω l = some y → P.εg < ‖gradient f y‖ := by
    intro l hl y hy
    by_contra hle
    exact Nat.find_min hex' hl ⟨y, hy, not_lt.1 hle⟩
  have hk : k ≤ kBar1 P L (f x₀ - flow) + 1 := by
    obtain ⟨k', hk', h⟩ := hex
    exact (Nat.find_min' hex' h).trans hk'
  refine ⟨k, x, hx, hgx, hmin, hk, ?_⟩
  refine (runCost_le_mul fun l hl y hy => ?_).trans (Nat.mul_le_mul_left _ hk)
  obtain ⟨y', hy', hyL, -⟩ := firstOrder_invariant hA (meo := meo) (ω := ω) l
    fun l' hl' y'' hy'' => hmin l' (by omega) y'' hy''
  obtain rfl : y = y' := Option.some_injective _ (hy.symm.trans hy')
  exact iterationCost_le_of_lt hA hM₀ hyL (hmin l hl y hy)

/-! ### Theorem 4 and Corollary 2 -/

variable (f P meo) in
/-- **False certificate**: Algorithm 3 with seeds $\omega$ terminates at iteration $k$ at a point
$x$ (so $\|\nabla f(x)\| \le \varepsilon_g$ and the oracle returns a certificate) with
$\lambda_{\min}(\nabla^2 f(x)) < -\varepsilon_H$.

The minimal eigenvalue $\lambda_{\min}(\nabla^2 f(x))$ is
`minCurvature (iteratedFDeriv ℝ 2 f x)`, as in `Optimization.IsApproxSecondOrder`.

This event appears in the proof of Theorem 4 of [royer2020newton]. -/
def IsFalseCertificate (x₀ : E) (ω : ℕ → S) (k : ℕ) : Prop :=
  ∃ x, TerminatesAt f P meo x₀ ω k x ∧ minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH

variable (f P meo) in
/-- **Oracle failure**: iteration $k$ of Algorithm 3 with seeds $\omega$ calls the oracle at a point
$x = x_k$ with $\|\nabla f(x)\| \le \varepsilon_g$, and the oracle fails in the sense of
`NewtonCG.IsMinEigOracle`: it returns a certificate although
$\lambda_{\min}(\nabla^2 f(x)) < -\varepsilon_H$, or it uses more than $N$ Hessian-vector
products, as counted by `cost`.

This event appears in Assumption 3 and in the proof of Corollary 2 of [royer2020newton]. -/
def IsOracleFailure (cost : (E →L[ℝ] E) → S → ℕ) (N : ℕ) (x₀ : E) (ω : ℕ → S) (k : ℕ) : Prop :=
  ∃ x, run f P meo x₀ ω k = some x ∧ ‖gradient f x‖ ≤ P.εg ∧
    ((meo (Optimization.hessianOperator f x) (ω k) = none ∧
        minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH) ∨
      N < cost (Optimization.hessianOperator f x) (ω k))

/-- A false certificate at iteration $k$: $x_k = x$, $\|\nabla f(x)\| \le \varepsilon_g$, the
oracle returns a certificate and $\lambda_{\min}(\nabla^2 f(x)) < -\varepsilon_H$. -/
theorem isFalseCertificate_iff : IsFalseCertificate f P meo x₀ ω k ↔
    ∃ x, run f P meo x₀ ω k = some x ∧ ‖gradient f x‖ ≤ P.εg ∧
      meo (Optimization.hessianOperator f x) (ω k) = none ∧
      minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH := by
  simp only [IsFalseCertificate, terminatesAt_iff, and_assoc]

/-- A false certificate is an oracle failure. -/
theorem IsFalseCertificate.isOracleFailure {cost : (E →L[ℝ] E) → S → ℕ} {N : ℕ}
    (h : IsFalseCertificate f P meo x₀ ω k) : IsOracleFailure f P meo cost N x₀ ω k := by
  obtain ⟨x, hx, hg, hn, hc⟩ := isFalseCertificate_iff.1 h
  exact ⟨x, hx, hg, Or.inl ⟨hn, hc⟩⟩

/-- If Algorithm 3 terminates at iteration $k$ at $x$ without a false certificate, then $x$ is an
$(\varepsilon_g, \varepsilon_H)$-approximate second-order point. -/
theorem isApproxSecondOrder_of_terminatesAt (h : TerminatesAt f P meo x₀ ω k x)
    (hn : ¬ IsFalseCertificate f P meo x₀ ω k) :
    Optimization.IsApproxSecondOrder f x P.εg P.εH := by
  refine ⟨?_, not_lt.1 fun hc => hn ⟨x, h, hc⟩⟩
  rw [← Optimization.norm_gradient_eq]
  exact (terminatesAt_iff.1 h).2.1

/-- The invariant of the proofs of Theorem 4 and Corollary 2 of [royer2020newton]. Under the
standing assumptions, let every output of the oracle be a unit vector of curvature at most
$-\varepsilon_H/2$, and let the method not terminate before iteration $m$. Then $x_m$ is defined,
lies in the level set ($f(x_m) < f(x_0)$ if $m \ge 1$), and the iterations $l < m$ split into
$n_1$ oracle iterations ($\mathcal{K}_1$), $n_2$ Capped CG iterations with
$\|\nabla f(x_{l+1})\| > \varepsilon_g$ ($\mathcal{K}_2$) and $n_3$ Capped CG iterations with
$\|\nabla f(x_{l+1})\| \le \varepsilon_g$ ($\mathcal{K}_3$), with $m = n_1 + n_2 + n_3$,
$n_3 \le n_1 + 1$ ($n_3 \le n_1$ if $\|\nabla f(x_m)\| > \varepsilon_g$),
$$(n_1 + n_2)\min\{c_{sol}, c_{nc}/8\}\min\{\varepsilon_g^3\varepsilon_H^{-3}, \varepsilon_H^3\}
\le f(x_0) - f(x_m),$$
and, if $M_0 \le U_H$, then for every $N$ that bounds the oracle cost at the iterations
$l < m$, the first $m$ iterations cost at most $A(n_2 + n_3) + (N + 1)n_1$ with
$A = 2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2$. -/
theorem secondOrder_invariant (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    (cost : (E →L[ℝ] E) → S → ℕ) :
    ∀ m : ℕ, (∀ l < m, ∀ y, ¬ TerminatesAt f P meo x₀ ω l y) →
      ∃ x, ∃ n₁ n₂ n₃ : ℕ, run f P meo x₀ ω m = some x ∧ f x ≤ f x₀ ∧
        (0 < m → f x < f x₀) ∧ m = n₁ + n₂ + n₃ ∧ n₃ ≤ n₁ + 1 ∧
        (P.εg < ‖gradient f x‖ → n₃ ≤ n₁) ∧
        ((n₁ + n₂ : ℕ) : ℝ) * (min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η / 8) *
          min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3)) ≤ f x₀ - f x ∧
        (P.M₀ ≤ UH → ∀ N : ℕ,
          (∀ l < m, ∀ y, run f P meo x₀ ω l = some y → ‖gradient f y‖ ≤ P.εg →
            cost (Optimization.hessianOperator f y) (ω l) ≤ N) →
          runCost f P meo cost x₀ ω m ≤
            (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2) * (n₂ + n₃) +
              (N + 1) * n₁) := by
  have hP := hA.valid
  have hεg := hP.εg_pos
  have hεH := hP.εH_pos
  have hcSol := (cSol_pos hA.L_nonneg hP.η_pos hP.θ_pos hP.ζ_pos hP.ζ_lt_one).le
  have hcNc := (cNc_pos hA.L_nonneg hP.η_pos hP.θ_pos).le
  set D := min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η / 8) * min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3)
    with hD
  set A := 2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨x₀, 0, 0, 0, run_zero, le_rfl, fun h => absurd h (lt_irrefl 0), rfl, by omega,
      fun _ => le_rfl, by simp, fun _ N _ => by simp⟩
  | succ m ih =>
    intro hnt
    obtain ⟨x, n₁, n₂, n₃, hx, hxL, -, hm, h31, h3, hdec, hcost⟩ :=
      ih fun l hl => hnt l (by omega)
    obtain ⟨d, hd, hx1⟩ := exists_run_succ_of_not_terminatesAt hx (hnt m (by omega) x)
    set x' := step f P x d
    have hcostm : ∀ N : ℕ, (∀ l < m + 1, ∀ y, run f P meo x₀ ω l = some y →
        ‖gradient f y‖ ≤ P.εg → cost (Optimization.hessianOperator f y) (ω l) ≤ N) →
        runCost f P meo cost x₀ ω (m + 1) ≤
          runCost f P meo cost x₀ ω m + iterationCost f P cost x (ω m) := fun N _ =>
      (runCost_succ_of_eq_some hx).le
    rcases le_or_gt ‖gradient f x‖ P.εg with hg | hg
    · -- an oracle iteration
      obtain ⟨hlt, hstep⟩ := hA.step_oracle hxL hg (fun v hv => hmeo hv) hd
      have hDle : D ≤ cNc L P.θ P.η / 8 * P.εH ^ 3 :=
        mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (by positivity)
          (by positivity)) (by positivity)
      refine ⟨x', n₁ + 1, n₂, n₃, hx1, hlt.le.trans hxL, fun _ => hlt.trans_le hxL, by omega,
        by omega, fun _ => h31, ?_, fun hM N hN => ?_⟩
      · push_cast at hdec ⊢; nlinarith
      · rw [runCost_succ_of_eq_some hx, iterationCost_of_le hg]
        have h1 := hcost hM N fun l hl => hN l (by omega)
        have h2 := hN m (by omega) x hx hg
        nlinarith
    · -- a Capped CG iteration
      obtain ⟨hlt, hstep⟩ := hA.step_capped hxL hg hd
      have hcA : P.M₀ ≤ UH → iterationCost f P cost x (ω m) ≤ A := fun hM =>
        iterationCost_le_of_lt hA hM hxL hg
      have hn3 := h3 hg
      rcases le_or_gt ‖gradient f x'‖ P.εg with hg' | hg'
      · -- the next gradient is small (𝒦₃)
        refine ⟨x', n₁, n₂, n₃ + 1, hx1, hlt.le.trans hxL, fun _ => hlt.trans_le hxL, by omega,
          by omega, fun h => absurd hg' (not_le.2 h), ?_, fun hM N hN => ?_⟩
        · linarith
        · rw [runCost_succ_of_eq_some hx]
          have h1 := hcost hM N fun l hl => hN l (by omega)
          have h2 := hcA hM
          nlinarith
      · -- the next gradient is large (𝒦₂)
        have hDle : D ≤ min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η) *
            min (‖gradient f x'‖ ^ 3 / P.εH ^ 3) (P.εH ^ 3) := by
          refine mul_le_mul (min_le_min le_rfl (by linarith)) (by gcongr)
            (le_min (by positivity) (by positivity)) (le_min hcSol hcNc)
        refine ⟨x', n₁, n₂ + 1, n₃, hx1, hlt.le.trans hxL, fun _ => hlt.trans_le hxL, by omega,
          by omega, fun _ => by omega, ?_, fun hM N hN => ?_⟩
        · push_cast at hdec ⊢; nlinarith
        · rw [runCost_succ_of_eq_some hx]
          have h1 := hcost hM N fun l hl => hN l (by omega)
          have h2 := hcA hM
          nlinarith

/-- The counting step of the proof of Theorem 4 of [royer2020newton]: if
$(n_1 + n_2) D \le f(x_0) - f(x)$ for a point $x$ of the level set, with $D$ the decrease per
step of `NewtonCG.secondOrder_invariant`, then $3(n_1 + n_2) \le \bar K_2 - 2$. -/
private theorem three_mul_le_kBar2 (hA : Assumptions f x₀ P flow Ug UH L C) {n : ℕ}
    (hx : f x ≤ f x₀)
    (hdec : (n : ℝ) * (min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η / 8) *
      min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3)) ≤ f x₀ - f x) :
    3 * n + 2 ≤ kBar2 P L (f x₀ - flow) := by
  have hP := hA.valid
  have hεg := hP.εg_pos
  have hεH := hP.εH_pos
  rw [kBar2_eq hεg hεH]
  set D := min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η / 8) * min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3)
  have hD : 0 < D := mul_pos
    (lt_min (cSol_pos hA.L_nonneg hP.η_pos hP.θ_pos hP.ζ_pos hP.ζ_lt_one)
      (by have := cNc_pos hA.L_nonneg hP.η_pos hP.θ_pos; positivity))
    (lt_min (by positivity) (by positivity))
  have hlow := hA.flow_le x hx
  have h1 : ((3 * n : ℕ) : ℝ) ≤ 3 * (f x₀ - flow) / D := by
    rw [le_div_iff₀ hD]; push_cast; nlinarith
  have h2 : 3 * n ≤ ⌈3 * (f x₀ - flow) / D⌉₊ := by exact_mod_cast h1.trans (Nat.le_ceil _)
  omega

/-- If some iterate $x$ of the level set has $f(x) < f(x_0)$, then $\bar K_2 \ge 3$. -/
private theorem three_le_kBar2 (hA : Assumptions f x₀ P flow Ug UH L C) (hx : f x < f x₀) :
    3 ≤ kBar2 P L (f x₀ - flow) := by
  have hP := hA.valid
  have hεg := hP.εg_pos
  have hεH := hP.εH_pos
  have hlow := hA.flow_le x hx.le
  rw [kBar2_eq hεg hεH]
  have hD : 0 < min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η / 8) *
      min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3) := mul_pos
    (lt_min (cSol_pos hA.L_nonneg hP.η_pos hP.θ_pos hP.ζ_pos hP.ζ_lt_one)
      (by have := cNc_pos hA.L_nonneg hP.η_pos hP.θ_pos; positivity))
    (lt_min (by positivity) (by positivity))
  have : 0 < ⌈3 * (f x₀ - flow) / (min (cSol L P.θ P.ζ P.η) (cNc L P.θ P.η / 8) *
      min (P.εg ^ 3 / P.εH ^ 3) (P.εH ^ 3))⌉₊ :=
    Nat.ceil_pos.2 (div_pos (by linarith) hD)
  omega

/-- **Theorem 4 of [royer2020newton], deterministic part.** Under the standing assumptions
(`NewtonCG.Assumptions`), let every output $v$ of the oracle be a unit vector with
$\langle H v, v\rangle \le -\varepsilon_H/2$ (property (i) of `NewtonCG.IsMinEigOracle` with
$\varepsilon = \varepsilon_H$). If, for a seed sequence $\omega$, no iteration $k < \bar K_2$ ends
with a false certificate (`NewtonCG.IsFalseCertificate`), then Algorithm 3 terminates at some
iteration $k < \bar K_2$ at a point $x$ with
$$\|\nabla f(x)\| \le \varepsilon_g \quad \text{and} \quad
\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H.$$
Here $\bar K_2$ = `NewtonCG.kBar2 P L (f x₀ - flow)` and the conclusion is
`Optimization.IsApproxSecondOrder f x P.εg P.εH`.

The proof partitions the iterations as in [royer2020newton] into $\mathcal{K}_1$ (oracle steps),
$\mathcal{K}_2$ and $\mathcal{K}_3$ (Capped CG steps followed by a large or small gradient), with
$|\mathcal{K}_3| \le |\mathcal{K}_1| + 1$ (`NewtonCG.secondOrder_invariant`). -/
theorem exists_terminatesAt_of_forall_not_isFalseCertificate
    (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    (h : ∀ k < kBar2 P L (f x₀ - flow), ¬ IsFalseCertificate f P meo x₀ ω k) :
    ∃ k < kBar2 P L (f x₀ - flow), ∃ x, TerminatesAt f P meo x₀ ω k x ∧
      Optimization.IsApproxSecondOrder f x P.εg P.εH := by
  by_contra hne
  push Not at hne
  obtain ⟨x, n₁, n₂, n₃, -, hxL, -, hm, h31, -, hdec, -⟩ :=
    secondOrder_invariant hA hmeo (fun _ _ => 0) (kBar2 P L (f x₀ - flow))
      fun l hl y ht => hne l hl y ht (isApproxSecondOrder_of_terminatesAt ht (h l hl))
  have := three_mul_le_kBar2 hA hxL hdec
  omega

/-- The arithmetic of the proof of Corollary 2: if $A \ge 2$, $n_3 \le n_1 + 1$,
$3(n_1 + n_2) \le c$, $c \ge 1$ whenever $n_1 + n_2 + n_3 \ge 1$, and
$W \le A(n_2 + n_3) + (N + 1)(n_1 + 1)$, then $W \le \max\{A, N\}(c + 2)$. -/
private theorem le_max_mul_of_counts {A N n₁ n₂ n₃ c W : ℕ} (hA : 2 ≤ A) (h3 : n₃ ≤ n₁ + 1)
    (hc : 3 * (n₁ + n₂) ≤ c) (hpos : 0 < n₁ + n₂ + n₃ → 0 < c)
    (hW : W ≤ A * (n₂ + n₃) + (N + 1) * (n₁ + 1)) : W ≤ max A N * (c + 2) := by
  rcases le_or_gt (N + 1) A with hNA | hNA
  · rw [max_eq_left (by omega)]
    calc W ≤ A * (n₂ + n₃) + A * (n₁ + 1) :=
          hW.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hNA) _)
      _ = A * (n₁ + n₂ + n₃ + 1) := by ring
      _ ≤ A * (c + 2) := Nat.mul_le_mul_left _ (by omega)
  · rw [max_eq_right (by omega)]
    have hN : 2 ≤ N := by omega
    have hW' : W ≤ N * (n₂ + n₃) + (N + 1) * (n₁ + 1) :=
      hW.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    rcases Nat.eq_zero_or_pos n₁ with h1 | h1
    · subst h1
      rcases Nat.eq_zero_or_pos n₂ with h2 | h2
      · subst h2
        rcases Nat.eq_zero_or_pos n₃ with h0 | h0
        · subst h0; nlinarith
        · have := hpos (by omega)
          have : n₃ = 1 := by omega
          subst this; nlinarith
      · nlinarith
    · nlinarith

/-- **Second-order cost bound, deterministic part.** Under the standing assumptions and
$M_0 \le U_H$, let
every output of the oracle be a unit vector of curvature at most $-\varepsilon_H/2$, and let
`cost` count the Hessian-vector products of the oracle. If, for a seed sequence $\omega$, no
iteration $k < \bar K_2$ is an oracle failure (`NewtonCG.IsOracleFailure` with the bound $N$),
then Algorithm 3 terminates at some iteration $k < \bar K_2$ at a point $x$ with
`Optimization.IsApproxSecondOrder f x P.εg P.εH`, and the iterations $0, \dots, k$ use at most
$$\max\{2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2, N\}\,\bar K_2$$
gradient evaluations and Hessian-vector products, where $n = \dim E$,
$J$ = `CappedCG.capIndex` and
$\bar K_2$ = `NewtonCG.kBar2 P L (f x₀ - flow)`. This is the deterministic part of Corollary 2 of
[royer2020newton].

The proof counts more finely than "Theorem 4 times the cost per iteration", since an oracle
iteration costs up to $N + 1$ with its gradient evaluation. With $A = 2\min\{n, J\} + 2$ and the
partition of `NewtonCG.secondOrder_invariant`, the cost is at most
$A(|\mathcal{K}_2| + |\mathcal{K}_3|) + (N + 1)(|\mathcal{K}_1| + 1)$, while
$3(|\mathcal{K}_1| + |\mathcal{K}_2|) \le \bar K_2 - 2$ and
$|\mathcal{K}_3| \le |\mathcal{K}_1| + 1$. -/
theorem cost_le_of_forall_not_isOracleFailure (hA : Assumptions f x₀ P flow Ug UH L C)
    (hM₀ : P.M₀ ≤ UH)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    {cost : (E →L[ℝ] E) → S → ℕ} {N : ℕ}
    (h : ∀ k < kBar2 P L (f x₀ - flow), ¬ IsOracleFailure f P meo cost N x₀ ω k) :
    ∃ k < kBar2 P L (f x₀ - flow), ∃ x, TerminatesAt f P meo x₀ ω k x ∧
      Optimization.IsApproxSecondOrder f x P.εg P.εH ∧
      runCost f P meo cost x₀ ω (k + 1) ≤
        max (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2) N *
          kBar2 P L (f x₀ - flow) := by
  obtain ⟨k, hk, x, ht, happrox⟩ := exists_terminatesAt_of_forall_not_isFalseCertificate hA hmeo
    fun l hl hf => h l hl hf.isOracleFailure
  refine ⟨k, hk, x, ht, happrox, ?_⟩
  obtain ⟨x', n₁, n₂, n₃, hx', hxL, hpos, hm, h31, -, hdec, hcost⟩ :=
    secondOrder_invariant hA hmeo cost k fun l hl y => ht.not_terminatesAt_of_lt hl
  obtain rfl : x = x' := Option.some_injective _ (ht.1.symm.trans hx')
  have hNl : ∀ l < k, ∀ y, run f P meo x₀ ω l = some y → ‖gradient f y‖ ≤ P.εg →
      cost (Optimization.hessianOperator f y) (ω l) ≤ N := fun l hl y hy hg =>
    not_lt.1 fun hlt => h l (hl.trans hk) ⟨y, hy, hg, Or.inr hlt⟩
  have hgx := (terminatesAt_iff.1 ht).2.1
  have hNk : cost (Optimization.hessianOperator f x) (ω k) ≤ N :=
    not_lt.1 fun hlt => h k hk ⟨x, ht.1, hgx, Or.inr hlt⟩
  have hW : runCost f P meo cost x₀ ω (k + 1) ≤
      (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2) * (n₂ + n₃) +
        (N + 1) * (n₁ + 1) := by
    rw [runCost_succ_of_eq_some ht.1, iterationCost_of_le hgx]
    have := hcost hM₀ N hNl
    nlinarith
  have hc := three_mul_le_kBar2 hA hxL hdec
  obtain ⟨c, hcK⟩ : ∃ c, kBar2 P L (f x₀ - flow) = c + 2 := ⟨_, (Nat.sub_add_cancel
    (le_of_add_le_right hc)).symm⟩
  rw [hcK] at hc ⊢
  refine le_max_mul_of_counts (by omega) h31 (by omega) (fun hp => ?_) hW
  have := three_le_kBar2 hA (hpos (by omega))
  omega

/-! ### Probability bounds -/

/-- Whether iteration $k$ is an oracle failure depends only on the seeds
$\omega_0, \dots, \omega_k$. -/
theorem isOracleFailure_congr {cost : (E →L[ℝ] E) → S → ℕ} {N : ℕ} {ω' : ℕ → S}
    (h : ∀ i ≤ k, ω i = ω' i) (hω : IsOracleFailure f P meo cost N x₀ ω k) :
    IsOracleFailure f P meo cost N x₀ ω' k := by
  rwa [IsOracleFailure, ← run_congr fun i hi => h i hi.le, ← h k le_rfl]

/-- Whether iteration $k$ ends with a false certificate depends only on the seeds
$\omega_0, \dots, \omega_k$. -/
theorem isFalseCertificate_congr {ω' : ℕ → S} (h : ∀ i ≤ k, ω i = ω' i)
    (hω : IsFalseCertificate f P meo x₀ ω k) : IsFalseCertificate f P meo x₀ ω' k := by
  rwa [isFalseCertificate_iff, ← run_congr fun i hi => h i hi.le, ← h k le_rfl,
    ← isFalseCertificate_iff]

section Measure

open MeasureTheory
open scoped ENNReal

variable [MeasurableSpace S] {ν : Measure S} {cost : (E →L[ℝ] E) → S → ℕ} {N : ℕ} {δ : ℝ}

/-- The per-iteration failure bound. Under the standing assumptions, let every output of the
oracle be a unit vector of curvature at most $-\varepsilon_H/2$, and let the oracle fail at every
point $x$ of the level set with $\|\nabla f(x)\| \le \varepsilon_g$ on a set of seeds of
$\nu$-outer measure at most $\delta$. Then for every seed sequence $\omega$ and every $k$, the
seeds $s$ for which iteration $k$ of the run with seeds $\omega[k \mapsto s]$ is an oracle failure
have $\nu$-outer measure at most $\delta$. -/
theorem measure_update_isOracleFailure_le (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    (hfail : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      ν {s | (meo (Optimization.hessianOperator f x) s = none ∧
          minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH) ∨
        N < cost (Optimization.hessianOperator f x) s} ≤ ENNReal.ofReal δ)
    (ω : ℕ → S) (k : ℕ) :
    ν {s | IsOracleFailure f P meo cost N x₀ (Function.update ω k s) k} ≤ ENNReal.ofReal δ := by
  have hrun : ∀ s, run f P meo x₀ (Function.update ω k s) k = run f P meo x₀ ω k :=
    fun s => run_congr fun i hi => Function.update_of_ne hi.ne _ _
  cases hr : run f P meo x₀ ω k with
  | none =>
    refine (measure_mono (t := ∅) fun s hs => ?_).trans (by simp)
    obtain ⟨x, hx, -⟩ := hs
    rw [hrun, hr] at hx
    exact Option.some_ne_none _ hx.symm
  | some x =>
    by_cases hg : ‖gradient f x‖ ≤ P.εg
    · refine (measure_mono fun s hs => ?_).trans
        (hfail x (run_mem_levelSet hA hmeo hr).1 hg)
      obtain ⟨y, hy, -, hfy⟩ := hs
      rw [hrun, hr] at hy
      obtain rfl := Option.some_injective _ hy
      simpa using hfy
    · refine (measure_mono (t := ∅) fun s hs => ?_).trans (by simp)
      obtain ⟨y, hy, hgy, -⟩ := hs
      rw [hrun, hr] at hy
      obtain rfl := Option.some_injective _ hy
      exact absurd hgy hg

/-- The false-certificate version of `NewtonCG.measure_update_isOracleFailure_le`. -/
theorem measure_update_isFalseCertificate_le (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    (hfail : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      ν {s | (meo (Optimization.hessianOperator f x) s = none ∧
          minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH) ∨
        N < cost (Optimization.hessianOperator f x) s} ≤ ENNReal.ofReal δ)
    (ω : ℕ → S) (k : ℕ) :
    ν {s | IsFalseCertificate f P meo x₀ (Function.update ω k s) k} ≤ ENNReal.ofReal δ :=
  (measure_mono fun _ hs => IsFalseCertificate.isOracleFailure (cost := cost) (N := N) hs).trans
    (measure_update_isOracleFailure_le hA hmeo hfail ω k)

variable [IsProbabilityMeasure ν]

/-- Theorem 4 of [royer2020newton] with the oracle hypotheses unpacked: under the hypotheses of
`NewtonCG.measure_update_isOracleFailure_le`, the run terminates within $\bar K_2$ iterations at an
$(\varepsilon_g, \varepsilon_H)$-approximate second-order point with outer probability at least
$(1 - \delta)^{\bar K_2}$. -/
theorem measure_terminatesAt_ge_of_le (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    (hfail : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      ν {s | (meo (Optimization.hessianOperator f x) s = none ∧
          minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH) ∨
        N < cost (Optimization.hessianOperator f x) s} ≤ ENNReal.ofReal δ) :
    (1 - ENNReal.ofReal δ) ^ kBar2 P L (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < kBar2 P L (f x₀ - flow), ∃ x,
        TerminatesAt f P meo x₀ ω k x ∧ Optimization.IsApproxSecondOrder f x P.εg P.εH} := by
  refine (ProbabilityTheory.measure_iInter_compl_ge_pow
    (B := fun k => {ω | IsFalseCertificate f P meo x₀ ω k})
    (fun k _ ω ω' h hω => isFalseCertificate_congr h hω)
    (fun k _ ω => measure_update_isFalseCertificate_le hA hmeo hfail ω k)).trans
    (measure_mono fun ω hω => ?_)
  simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq] at hω
  exact exists_terminatesAt_of_forall_not_isFalseCertificate hA hmeo hω

/-- The complement in Theorem 4 of [royer2020newton] with the oracle hypotheses unpacked: under the
hypotheses of `NewtonCG.measure_terminatesAt_ge_of_le`, if the good event is measurable, its
complement has probability at most $1 - (1 - \delta)^{\bar K_2}$. -/
theorem measure_not_terminatesAt_le_of_le (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    (hfail : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      ν {s | (meo (Optimization.hessianOperator f x) s = none ∧
          minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH) ∨
        N < cost (Optimization.hessianOperator f x) s} ≤ ENNReal.ofReal δ)
    (hmeas : MeasurableSet {ω | ∃ k < kBar2 P L (f x₀ - flow), ∃ x,
        TerminatesAt f P meo x₀ ω k x ∧ Optimization.IsApproxSecondOrder f x P.εg P.εH}) :
    Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < kBar2 P L (f x₀ - flow), ∃ x,
        TerminatesAt f P meo x₀ ω k x ∧ Optimization.IsApproxSecondOrder f x P.εg P.εH}ᶜ ≤
      1 - (1 - ENNReal.ofReal δ) ^ kBar2 P L (f x₀ - flow) := by
  refine ProbabilityTheory.measure_le_one_sub_pow_of_subset_biUnion
    (B := fun k => {ω | IsFalseCertificate f P meo x₀ ω k})
    (fun k _ ω ω' h hω => isFalseCertificate_congr h hω)
    (fun k _ ω => measure_update_isFalseCertificate_le hA hmeo hfail ω k) hmeas.compl
    fun ω hω => ?_
  by_contra hne
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hne
  exact hω (exists_terminatesAt_of_forall_not_isFalseCertificate hA hmeo fun k hk => hne k hk)

/-- The second-order cost bound with the oracle hypotheses unpacked: under the hypotheses of
`NewtonCG.measure_update_isOracleFailure_le` and $M_0 \le U_H$, with outer probability at least
$(1 - \delta)^{\bar K_2}$ the run terminates at some $k < \bar K_2$ at an
$(\varepsilon_g, \varepsilon_H)$-approximate second-order point after at most
$\max\{2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2, N\}\,\bar K_2$ gradient evaluations and
Hessian-vector products. This is Corollary 2 of [royer2020newton]. -/
theorem measure_cost_le_ge_of_le (hA : Assumptions f x₀ P flow Ug UH L C) (hM₀ : P.M₀ ≤ UH)
    (hmeo : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v →
      ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(P.εH / 2))
    (hfail : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      ν {s | (meo (Optimization.hessianOperator f x) s = none ∧
          minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH) ∨
        N < cost (Optimization.hessianOperator f x) s} ≤ ENNReal.ofReal δ) :
    (1 - ENNReal.ofReal δ) ^ kBar2 P L (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < kBar2 P L (f x₀ - flow), ∃ x,
        TerminatesAt f P meo x₀ ω k x ∧ Optimization.IsApproxSecondOrder f x P.εg P.εH ∧
        runCost f P meo cost x₀ ω (k + 1) ≤
          max (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2) N *
            kBar2 P L (f x₀ - flow)} := by
  refine (ProbabilityTheory.measure_iInter_compl_ge_pow
    (B := fun k => {ω | IsOracleFailure f P meo cost N x₀ ω k})
    (fun k _ ω ω' h hω => isOracleFailure_congr h hω)
    (fun k _ ω => measure_update_isOracleFailure_le hA hmeo hfail ω k)).trans
    (measure_mono fun ω hω => ?_)
  simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq] at hω
  exact cost_le_of_forall_not_isOracleFailure hA hM₀ hmeo hω

omit [IsProbabilityMeasure ν] in
/-- The oracle hypotheses of `NewtonCG.measure_update_isOracleFailure_le` from
`NewtonCG.IsMinEigOracle`: at a point $x$ of the level set with $\|\nabla f(x)\| \le
\varepsilon_g$, the Hessian is symmetric with $\|\nabla^2 f(x)\| \le U_H$, and
$\lambda_{\min}(\nabla^2 f(x))$ is the least Rayleigh quotient, so (ii) bounds the failures. -/
theorem IsMinEigOracle.measure_fail_le_of_assumptions (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : IsMinEigOracle ν meo cost P.εH δ N UH) {x : E} (hx : f x ≤ f x₀) :
    ν {s | (meo (Optimization.hessianOperator f x) s = none ∧
        minCurvature (iteratedFDeriv ℝ 2 f x) < -P.εH) ∨
      N < cost (Optimization.hessianOperator f x) s} ≤ ENNReal.ofReal δ := by
  have hfx := hA.contDiffAt_of_le hx
  rw [Optimization.minCurvature_iteratedFDeriv_two_eq_iInf_rayleigh hfx]
  exact hmeo.measure_fail_le (Optimization.hessianOperator_isSymmetric hfx)
    (hA.norm_hessian_le x hx)

/-- **Theorem 4 of [royer2020newton].** Under the standing assumptions (`NewtonCG.Assumptions`),
let $\nu$ be a probability measure on the seed space $S$ and let `meo` be a minimum eigenvalue
oracle with tolerance $\varepsilon_H$, failure probability $\delta$, cost bound $N$ and norm bound
$U_H$ (`NewtonCG.IsMinEigOracle ν meo cost P.εH δ N UH`). Then, with seeds
$\omega = (\omega_k)$ drawn independently from $\nu$, Algorithm 3 terminates at some iteration
$k < \bar K_2$ at a point $x$ with $\|\nabla f(x)\| \le \varepsilon_g$ and
$\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H$ with probability at least
$(1 - \delta)^{\bar K_2}$:
$$\mu\{\omega \mid \exists k < \bar K_2, \exists x, \text{the run terminates at } k \text{ at } x
\text{ and } x \text{ is an } (\varepsilon_g, \varepsilon_H)\text{-approximate second-order
point}\} \ge (1 - \delta)^{\bar K_2},$$
where $\mu$ = `MeasureTheory.Measure.infinitePi (fun _ => ν)` and
$\bar K_2$ = `NewtonCG.kBar2 P L (f x₀ - flow)`.

No measurability is assumed: the left side is the outer measure of the event, and its usual
probability when the event is measurable. The power is computed in `ℝ≥0∞` with truncated
subtraction, $(1 - \delta)^{\bar K_2}$ for $\delta \in [0, 1]$. The bad events are the false
certificates `NewtonCG.IsFalseCertificate`, and the proof applies
`ProbabilityTheory.measure_iInter_compl_ge_pow` to them. -/
theorem measure_terminatesAt_ge (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : IsMinEigOracle ν meo cost P.εH δ N UH) :
    (1 - ENNReal.ofReal δ) ^ kBar2 P L (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < kBar2 P L (f x₀ - flow), ∃ x,
        TerminatesAt f P meo x₀ ω k x ∧ Optimization.IsApproxSecondOrder f x P.εg P.εH} :=
  measure_terminatesAt_ge_of_le hA (fun hv => ⟨hmeo.norm_eq_one hv, hmeo.inner_le hv⟩)
    fun _ hx _ => hmeo.measure_fail_le_of_assumptions hA hx

/-- **Theorem 4 of [royer2020newton]**, incorrect termination. Under the hypotheses of
`NewtonCG.measure_terminatesAt_ge`, if the good event is measurable, then the probability that
Algorithm 3 does not terminate within $\bar K_2$ iterations at an
$(\varepsilon_g, \varepsilon_H)$-approximate second-order point (in particular, that it terminates
at a point with $\lambda_{\min}(\nabla^2 f(x)) < -\varepsilon_H$) is at most
$1 - (1 - \delta)^{\bar K_2}$.

The proof applies `ProbabilityTheory.measure_le_one_sub_pow_of_subset_biUnion` to the false
certificates. -/
theorem measure_not_terminatesAt_le (hA : Assumptions f x₀ P flow Ug UH L C)
    (hmeo : IsMinEigOracle ν meo cost P.εH δ N UH)
    (hmeas : MeasurableSet {ω | ∃ k < kBar2 P L (f x₀ - flow), ∃ x,
        TerminatesAt f P meo x₀ ω k x ∧ Optimization.IsApproxSecondOrder f x P.εg P.εH}) :
    Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < kBar2 P L (f x₀ - flow), ∃ x,
        TerminatesAt f P meo x₀ ω k x ∧ Optimization.IsApproxSecondOrder f x P.εg P.εH}ᶜ ≤
      1 - (1 - ENNReal.ofReal δ) ^ kBar2 P L (f x₀ - flow) :=
  measure_not_terminatesAt_le_of_le hA (fun hv => ⟨hmeo.norm_eq_one hv, hmeo.inner_le hv⟩)
    (fun _ hx _ => hmeo.measure_fail_le_of_assumptions hA hx) hmeas

/-- **Second-order cost bound.** Under the hypotheses of `NewtonCG.measure_terminatesAt_ge` and
$M_0 \le U_H$, with probability at least $(1 - \delta)^{\bar K_2}$ (outer
measure, as there) Algorithm 3 terminates at some iteration $k < \bar K_2$ at an
$(\varepsilon_g, \varepsilon_H)$-approximate second-order point after at most
$$\max\{2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2, N\}\,\bar K_2$$
gradient evaluations and Hessian-vector products in the iterations $0, \dots, k$, where
$n = \dim E$ and $J$ = `CappedCG.capIndex`. With $N = N_{meo}$ this is the bound printed in
[royer2020newton]. This is Corollary 2 of [royer2020newton].

The bad events are the oracle failures `NewtonCG.IsOracleFailure`, and the count is
`NewtonCG.cost_le_of_forall_not_isOracleFailure`. -/
theorem measure_cost_le_ge (hA : Assumptions f x₀ P flow Ug UH L C) (hM₀ : P.M₀ ≤ UH)
    (hmeo : IsMinEigOracle ν meo cost P.εH δ N UH) :
    (1 - ENNReal.ofReal δ) ^ kBar2 P L (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < kBar2 P L (f x₀ - flow), ∃ x,
        TerminatesAt f P meo x₀ ω k x ∧ Optimization.IsApproxSecondOrder f x P.εg P.εH ∧
        runCost f P meo cost x₀ ω (k + 1) ≤
          max (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2) N *
            kBar2 P L (f x₀ - flow)} :=
  measure_cost_le_ge_of_le hA hM₀ (fun hv => ⟨hmeo.norm_eq_one hv, hmeo.inner_le hv⟩)
    fun _ hx _ => hmeo.measure_fail_le_of_assumptions hA hx

end Measure

end NewtonCG
