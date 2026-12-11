/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.NewtonCG.Complexity
import NumlibSurface.Papers.RoyerONeillWright.Section03

/-!
# Royer, O'Neill and Wright, Section 4: Complexity analysis

This module formalizes Section 4 of [royer2020newton]. Section 4.1 proves the properties of
Capped CG: when its residual decays too slowly, it has met a direction of curvature less than
$\varepsilon$ (Theorem 2, proved in Appendix C), and its outputs satisfy (13) or (15) (Lemma 3).
Section 4.2 bounds the decrease of $f$ per iteration of Algorithm 3 (Lemmas 4–6) and the number
of iterations and operations until $\|\nabla f(x_k)\| \le \varepsilon_g$ (Theorem 3,
Corollary 1). Section 4.3 states the requirement on the minimum eigenvalue oracle (Assumption 3)
and bounds, with high probability, the iterations and operations until Algorithm 3 terminates at a
point satisfying (2) (Theorem 4, Corollary 2).

The results specialize `Numlib.NumericalLinearAlgebra.Krylov.CappedCG`,
`Numlib.Optimization.NewtonCG` and `Numlib.Optimization.NewtonCG.Complexity`.

## Main definitions

* `RoyerONeillWright.StandingHypotheses`: Assumptions 1 and 2, the bounds (3), valid parameters
  and the neighbourhood of the level set containing the trial points.
* Display (27), `RoyerONeillWright.equation_27`: the operation bound $N_{meo}$.
* Assumption 3, `RoyerONeillWright.Assumption3`: the minimum eigenvalue oracle succeeds within
  $N_{meo}$ Hessian-vector products with probability at least $1 - \delta$.

## Main results

* Theorem 2, `RoyerONeillWright.theorem_2`: slow residual decay in Capped CG certifies a
  direction $y_{\hat J+1} - y_i$ of curvature less than $\varepsilon$.
* Lemma 3, `RoyerONeillWright.lemma_3`: the direction of Algorithm 3 satisfies (13) or (15).
* Lemmas 4–6, `RoyerONeillWright.lemma_4`, `RoyerONeillWright.lemma_5`,
  `RoyerONeillWright.lemma_6`: the backtracking index and the decrease of $f$ per iteration, for
  Newton directions and for negative curvature directions from Algorithm 1 or Procedure 2.
* Theorem 3, `RoyerONeillWright.theorem_3`, and Corollary 1, `RoyerONeillWright.corollary_1`:
  iterations and operations until $\|\nabla f(x_k)\| \le \varepsilon_g$.
* Remark after Assumption 3, `RoyerONeillWright.assumption_3_remark`: the Lanczos and CG oracles
  satisfy Assumption 3 with $\mathcal{C}_{meo} = \ln(2.75n/\delta^2)\sqrt{U_H}/2$.
* Theorem 4, `RoyerONeillWright.theorem_4`, and Corollary 2, `RoyerONeillWright.corollary_2`:
  with probability at least $(1 - \delta)^{\bar K_2}$, termination at a point satisfying (2)
  within $\bar K_2$ iterations and the stated number of operations.

## Conventions

* The sequences and outputs of Algorithm 1 are those of
  `NumlibSurface.Papers.RoyerONeillWright.Section03`: the damped operator $\bar H$ is
  `CappedCG.damped H ε`, the iterates $y_j$ are `CappedCG.y` and the termination index $\hat J$ is
  `CappedCG.termIndex`.
* The parameters $\varepsilon_g, \varepsilon_H, \theta, \zeta, \eta, M$ of Algorithm 3 are the
  fields of `NewtonCG.Params`, with $M$ the field `M₀`. The constants $c_{sol}$, $c_{nc}$,
  $\bar K_1$ and $\bar K_2$ are `NewtonCG.cSol`, `NewtonCG.cNc`, `NewtonCG.kBar1` and
  `NewtonCG.kBar2`.
* The step $x_k + \theta^{j_k} d_k$ is `NewtonCG.step f P x_k d_k`, and the operation counts are
  `NewtonCG.runCost`.

## Deviations from the source

* **Corollaries 1 and 2** (reading). The condition $M \le U_H$ on the values of $M$ used or
  calculated by Algorithm 1 is imposed on the input $M$. See `RoyerONeillWright.corollary_1` and
  `RoyerONeillWright.corollary_2`.
* **Theorem 2** (generalization). The setting of Lemma 1 is not needed. See
  `RoyerONeillWright.theorem_2`.
* **Lemma 3** (generalization). Only twice continuous differentiability at $x_k$ is needed. See
  `RoyerONeillWright.lemma_3`.
* **Lemmas 4 and 5** (reading). $[\,\cdot\,]_+$ in $j_{sol}$ and $j_{nc}$ is
  $\lceil\cdot\rceil_+$, and $x_k$ is any point of the level set. See
  `RoyerONeillWright.lemma_4` and `RoyerONeillWright.lemma_5`.
* **Assumption 3** (reading). For every symmetric $H$ with $\|H\| \le U_H$, the seeds giving a
  false certificate or more than $N_{meo}$ products have outer probability at most $\delta$; the
  constant $\mathcal{C}_{meo} \ge 0$ is arbitrary. See `RoyerONeillWright.Assumption3`.
* **Theorem 4** (reading). The probability is the outer measure of the product measure of the
  seeds, and the bound on incorrect termination is stated for a measurable event. See
  `RoyerONeillWright.theorem_4`.
* **Remark after Assumption 3** (reading). $\delta \in (0, 1)$. See
  `RoyerONeillWright.assumption_3_remark`.
* **Corollary 2** (reading). The probability bound is on the outer measure, as in Theorem 4. See
  `RoyerONeillWright.corollary_2`.

## Not formalized

* **The $\tilde{\mathcal{O}}$ bounds after Corollaries 1 and 2.** They are asymptotic readings of
  the formalized bounds, with logarithmic factors omitted. (The remark after Corollary 2 prints
  "with probability at most $1 - \bar K_2\delta$" for "at least".)
* **The remark after Theorem 4.** $(1 - \delta)^{\bar K_2} \ge 1 - \delta\bar K_2$ for
  $\delta < 1/\bar K_2$ is Bernoulli's inequality, not a result of the paper.
-/

open MeasureTheory Metric Real
open scoped RealInnerProductSpace

namespace RoyerONeillWright

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 2** of [royer2020newton]. Let $H$ be a symmetric operator on $E$, $g \in E$,
$\varepsilon > 0$, $\zeta \in \mathbb{R}$ and $M_0 \ge 0$, and suppose that the main loop of
Algorithm 1 terminates at $\hat J$ because the fourth test holds and the first three do not:
$\hat J \ge 1$, $y_{\hat J}^\top \bar H y_{\hat J} \ge \varepsilon\|y_{\hat J}\|^2$,
$p_{\hat J}^\top \bar H p_{\hat J} \ge \varepsilon\|p_{\hat J}\|^2$ and
$$\|r_{\hat J}\| > \max\{\hat\zeta, \sqrt T \tau^{\hat J/2}\} \|r_0\|, \tag{11}$$
where $M$, $T$, $\hat\zeta$ and $\tau$ are the values returned. Then for some
$i \in \{0, \dots, \hat J - 1\}$,
$$(y_{\hat J+1} - y_i)^\top \bar H (y_{\hat J+1} - y_i) < \varepsilon \|y_{\hat J+1} - y_i\|^2.
  \tag{12}$$

**Generalization.** The source states Theorem 2 within Lemma 1's setting ($g \ne 0$,
$\zeta \in (0, 1)$, $\hat J \le \min\{n, J\}$); none of these is needed.

The termination by the fourth test is the outcome `CappedCG.Outcome.slow`; its conditions are
`CappedCG.test_eq_some_slow`. (12) is stated in the multiplied form, which also gives
$y_{\hat J+1} \ne y_i$. The proof, by contradiction through (57)–(77) of Appendix C
(`NumlibSurface.Papers.RoyerONeillWright.AppendixC`), specializes
`CappedCG.exists_slow_direction`. -/
theorem theorem_2 {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {g : E} {ε ζ M₀ : ℝ}
    (hε : 0 < ε) (hM₀ : 0 ≤ M₀) (ho : CappedCG.outcome H g ε ζ M₀ = .slow) :
    ∃ i < CappedCG.termIndex H g ε ζ M₀,
      ⟪CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) - CappedCG.y H g ε i,
          CappedCG.damped H ε
            (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) - CappedCG.y H g ε i)⟫ <
        ε * ‖CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) - CappedCG.y H g ε i‖ ^ 2 := by
  obtain ⟨i, hi, h⟩ := CappedCG.exists_slow_direction hH hε hM₀ ho
  exact ⟨i, hi, by rw [real_inner_comm]; exact h⟩

/-! ### The standing hypotheses -/

section Complexity

variable [FiniteDimensional ℝ E] {S : Type*}

/-- The **standing hypotheses** of Section 4 of [royer2020newton]. For $f : E \to \mathbb{R}$, a
starting point $x_0$, the parameters $P$ of Algorithm 3, constants $f_{low}, U_g, U_H, L_H$ and a
set $C \subseteq E$:

* Assumption 1 holds (`RoyerONeillWright.Assumption1`);
* Assumption 2 holds on $C$ with constant $L_H$ (`RoyerONeillWright.Assumption2`);
* the bounds (3) hold on the level set $\mathcal{L}_f(x_0)$ with $f_{low}$, $U_g$ and $U_H$;
* the parameters are valid: $\varepsilon_g, \varepsilon_H > 0$, $\theta, \zeta \in (0, 1)$,
  $\eta > 0$, $M \ge 0$;
* the closed $R$-neighbourhood of $\mathcal{L}_f(x_0)$, $R = \max\{1.1U_g/\varepsilon_H, U_H\}$,
  lies in $C$.

The last item is the reading of "the neighbourhood includes the trial points" of Assumption 2
fixed in Section 1: every search direction at a point of the level set has length at most $R$
(`NewtonCG.norm_direction_le`). The constants of (3) are those given by Assumptions 1 and 2
(`RoyerONeillWright.equation_3`); the proofs use Assumption 1 only through them. The condition
$M \le U_H$ of Corollaries 1 and 2 is not part of the standing hypotheses; those corollaries
assume it separately. -/
structure StandingHypotheses (f : E → ℝ) (x₀ : E) (P : NewtonCG.Params) (flow Ug UH LH : ℝ)
    (C : Set E) : Prop where
  /-- Assumption 1. -/
  assumption1 : Assumption1 f x₀
  /-- Assumption 2 on $C$. -/
  assumption2 : Assumption2 f x₀ C LH
  /-- The bounds (3) on the level set. -/
  equation_3 : ∀ x, f x ≤ f x₀ →
    flow ≤ f x ∧ ‖gradient f x‖ ≤ Ug ∧ ‖Optimization.hessianOperator f x‖ ≤ UH
  /-- The parameters are valid. -/
  valid : P.Valid
  /-- The closed $R$-neighbourhood of the level set lies in $C$. -/
  cthickening_subset :
    cthickening (NewtonCG.trialRadius Ug UH P.εH) {x | f x ≤ f x₀} ⊆ C

variable {f : E → ℝ} {x₀ : E} {P : NewtonCG.Params} {flow Ug UH LH : ℝ} {C : Set E}

/-- The standing hypotheses give the standing assumptions of the backbone. -/
theorem StandingHypotheses.toAssumptions (h : StandingHypotheses f x₀ P flow Ug UH LH C) :
    NewtonCG.Assumptions f x₀ P flow Ug UH LH C where
  valid := h.valid
  flow_le x hx := (h.equation_3 x hx).1
  norm_gradient_le x hx := (h.equation_3 x hx).2.1
  norm_hessian_le x hx := (h.equation_3 x hx).2.2
  cthickening_subset := h.cthickening_subset
  contDiffAt := h.assumption2.contDiffAt
  lipschitz := h.assumption2.lipschitz
  L_nonneg := h.assumption2.nonneg

omit [FiniteDimensional ℝ E] in
/-- Algorithm 1 returns d_type = NC exactly when it does not stop with the outcome `sol`. -/
private theorem algorithm_1_fst_eq_NC_iff (H : E →L[ℝ] E) (g : E) (ε ζ M : ℝ) :
    (algorithm_1 H g ε ζ M).1 = .NC ↔ CappedCG.outcome H g ε ζ M ≠ .sol := by
  unfold algorithm_1
  cases CappedCG.outcome H g ε ζ M <;> simp

/-! ### Lemmas 3–6 -/

/-- **Lemma 3** of [royer2020newton]. Let the parameters of Algorithm 3 be valid, let $f$ be
twice continuously differentiable at $x_k$ with $\|\nabla f(x_k)\| > \varepsilon_g$, and let
$d_k$ be the direction of Algorithm 3 at $x_k$ (with any oracle and seed). Then $d_k$ is defined
and either

* d_type = SOL and, with $H = \nabla^2 f(x_k)$ and $\hat r_k = (H + 2\varepsilon_H I)d_k +
  \nabla f(x_k)$ (14),
  $$d_k^\top (H + 2\varepsilon_H I) d_k \ge \varepsilon_H\|d_k\|^2, \quad
    \|d_k\| \le 1.1\varepsilon_H^{-1}\|\nabla f(x_k)\|, \quad
    \|\hat r_k\| \le \tfrac12\varepsilon_H\zeta\|d_k\|; \tag{13}$$
* or d_type = NC and
  $$d_k^\top \nabla f(x_k) \le 0, \qquad \frac{d_k^\top H d_k}{\|d_k\|^2} = -\|d_k\| \le
    -\varepsilon_H. \tag{15}$$

**Generalization.** The source assumes Assumptions 1 and 2; only twice continuous
differentiability at $x_k$ is needed.

The proof specializes `NewtonCG.direction_capped_spec`. -/
theorem lemma_3 (hP : P.Valid) {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : P.εg < ‖gradient f x‖) (meo : (E →L[ℝ] E) → S → Option E) (s : S) :
    ∃ d, NewtonCG.direction f P meo x s = some d ∧
      (((algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀).1 = .SOL ∧
          P.εH * ‖d‖ ^ 2 ≤ ⟪d, Optimization.hessianOperator f x d + (2 * P.εH) • d⟫ ∧
          ‖d‖ ≤ 1.1 / P.εH * ‖gradient f x‖ ∧
          ‖Optimization.hessianOperator f x d + (2 * P.εH) • d + gradient f x‖ ≤
            1 / 2 * P.εH * P.ζ * ‖d‖) ∨
        ((algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀).1 = .NC ∧
          ⟪d, gradient f x⟫ ≤ 0 ∧
          ⟪d, Optimization.hessianOperator f x d⟫ / ‖d‖ ^ 2 = -‖d‖ ∧ -‖d‖ ≤ -P.εH)) := by
  obtain ⟨d, hd, hcase⟩ := NewtonCG.direction_capped_spec hP hf hg meo s
  refine ⟨d, hd, ?_⟩
  rcases hcase with ⟨hsol, h13a, h13b, h13c⟩ | ⟨hnc, hgd, hHd, hdε⟩
  · refine Or.inl ⟨(algorithm_1_fst_eq_SOL_iff _ _ _ _ _).2 hsol, ?_, h13b, ?_⟩
    · rw [real_inner_comm]; exact h13a
    · calc _ ≤ P.εH * P.ζ / 2 * ‖d‖ := h13c
        _ = _ := by ring
  · have hd0 : ‖d‖ ≠ 0 := (hP.εH_pos.trans_le hdε).ne'
    refine Or.inr ⟨(algorithm_1_fst_eq_NC_iff _ _ _ _ _).2 hnc, ?_, ?_, by linarith⟩
    · rw [real_inner_comm]; exact hgd
    · rw [real_inner_comm, hHd]
      field_simp

/-- The common setting of Lemmas 4–6: on the closed ball of radius $R$ around a point of the
level set, $f$ is smooth with Lipschitz Hessian, and it contains the trial point. -/
private theorem ball_setup (hS : StandingHypotheses f x₀ P flow Ug UH LH C) {x d : E}
    (hx : f x ≤ f x₀) {meo : (E →L[ℝ] E) → S → Option E} {s : S}
    (hd : NewtonCG.direction f P meo x s = some d) :
    x ∈ closedBall x (NewtonCG.trialRadius Ug UH P.εH) ∧
      x + d ∈ closedBall x (NewtonCG.trialRadius Ug UH P.εH) ∧
      (∀ y ∈ closedBall x (NewtonCG.trialRadius Ug UH P.εH), ContDiffAt ℝ 2 f y) ∧
      IteratedFDerivLipschitzOn f 2 LH (closedBall x (NewtonCG.trialRadius Ug UH P.εH)) := by
  have hA := hS.toAssumptions
  obtain ⟨-, hxB, hxdB⟩ := hA.ball_spec hx hd
  have hBC := hA.closedBall_subset hx
  exact ⟨hxB, hxdB, fun y hy => hA.contDiffAt y (hBC hy), hA.lipschitz.mono hBC⟩

/-- **Lemma 4** of [royer2020newton]. Under the standing hypotheses
(`RoyerONeillWright.StandingHypotheses`), let $x_k$ be a point of the level set with
$\|\nabla f(x_k)\| > \varepsilon_g$ at which Algorithm 1 returns d_type = SOL, let $d_k$ be the
direction of Algorithm 3, $j_k$ the backtracking index of (10) and
$x_{k+1} = x_k + \theta^{j_k} d_k$. Then
$$j_k \le j_{sol} + 1, \qquad j_{sol} = \Big\lceil \frac12 \log_\theta\Big(\frac{3(1 - \zeta)}
  {L_H + \eta}\,\frac{\varepsilon_H^2}{1.1\,U_g}\Big) \Big\rceil_+, \tag{18}$$
and
$$f(x_k) - f(x_{k+1}) \ge c_{sol}\min\big\{\|\nabla f(x_{k+1})\|^3\varepsilon_H^{-3},
  \varepsilon_H^3\big\}, \tag{19}$$
with $c_{sol}$ = `NewtonCG.cSol L_H θ ζ η`.

**Reading.** $\lceil\cdot\rceil_+$ is `Nat.ceil`. The iterate $x_k$ is any point of the level set;
every iterate of Algorithm 3 lies there (`NewtonCG.run_mem_levelSet`).

The proof specializes `NewtonCG.decrease_sol` on the closed ball of radius $R$ around $x_k$. -/
theorem lemma_4 (hS : StandingHypotheses f x₀ P flow Ug UH LH C) {x : E} (hx : f x ≤ f x₀)
    (hg : P.εg < ‖gradient f x‖)
    (hsol : (algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀).1 =
      .SOL)
    {meo : (E →L[ℝ] E) → S → Option E} {s : S} {d : E}
    (hd : NewtonCG.direction f P meo x s = some d) :
    LineSearch.cubicBacktrackingIndex f P.η P.θ x d ≤
        ⌈logb P.θ (3 * (1 - P.ζ) / (LH + P.η) * (P.εH ^ 2 / (1.1 * Ug))) / 2⌉₊ + 1 ∧
      NewtonCG.cSol LH P.θ P.ζ P.η *
          min (‖gradient f (NewtonCG.step f P x d)‖ ^ 3 / P.εH ^ 3) (P.εH ^ 3) ≤
        f x - f (NewtonCG.step f P x d) := by
  have hA := hS.toAssumptions
  have hP := hA.valid
  obtain ⟨hxB, hxdB, hfB, hLB⟩ := ball_setup hS hx hd
  obtain ⟨d', hd', hcase⟩ := NewtonCG.direction_capped_spec hP (hA.contDiffAt_of_le hx) hg meo s
  obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
  have hg0 : gradient f x ≠ 0 := norm_pos_iff.1 (hP.εg_pos.trans hg)
  rw [algorithm_1_fst_eq_SOL_iff] at hsol
  rcases hcase with ⟨-, h13a, h13b, h13c⟩ | ⟨hns, -⟩
  · rw [NewtonCG.step_def]
    exact NewtonCG.decrease_sol (convex_closedBall _ _) hfB hLB hA.L_nonneg hP.εH_pos hP.ζ_pos
      hP.ζ_lt_one hP.η_pos hP.θ_pos hP.θ_lt_one hxB hxdB hg0 (hA.norm_gradient_le x hx) h13a
      h13b h13c
  · exact absurd hsol hns

/-- **Lemma 5** of [royer2020newton]. Under the standing hypotheses, let $x_k$ be a point of the
level set with $\|\nabla f(x_k)\| > \varepsilon_g$ at which Algorithm 1 returns d_type = NC, let
$d_k$ be the (rescaled) direction of Algorithm 3, $j_k$ the backtracking index of (10) and
$x_{k+1} = x_k + \theta^{j_k} d_k$. Then
$$j_k \le j_{nc} + 1, \qquad j_{nc} = \Big\lceil \log_\theta\frac{3}{L_H + \eta}
  \Big\rceil_+, \tag{20}$$
and
$$f(x_k) - f(x_{k+1}) \ge c_{nc}\varepsilon_H^3, \tag{21}$$
with $c_{nc}$ = `NewtonCG.cNc L_H θ η`.

**Reading.** $\lceil\cdot\rceil_+$ is `Nat.ceil`, and $x_k$ is any point of the level set, as in
`RoyerONeillWright.lemma_4`.

The proof specializes `NewtonCG.decrease_nc` with $\gamma = \varepsilon_H$. -/
theorem lemma_5 (hS : StandingHypotheses f x₀ P flow Ug UH LH C) {x : E} (hx : f x ≤ f x₀)
    (hg : P.εg < ‖gradient f x‖)
    (hnc : (algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀).1 =
      .NC)
    {meo : (E →L[ℝ] E) → S → Option E} {s : S} {d : E}
    (hd : NewtonCG.direction f P meo x s = some d) :
    LineSearch.cubicBacktrackingIndex f P.η P.θ x d ≤ ⌈logb P.θ (3 / (LH + P.η))⌉₊ + 1 ∧
      NewtonCG.cNc LH P.θ P.η * P.εH ^ 3 ≤ f x - f (NewtonCG.step f P x d) := by
  have hA := hS.toAssumptions
  have hP := hA.valid
  obtain ⟨hxB, hxdB, hfB, hLB⟩ := ball_setup hS hx hd
  obtain ⟨d', hd', hcase⟩ := NewtonCG.direction_capped_spec hP (hA.contDiffAt_of_le hx) hg meo s
  obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
  rw [algorithm_1_fst_eq_NC_iff] at hnc
  rcases hcase with ⟨hsol, -⟩ | ⟨-, hgd, hHd, hdε⟩
  · exact absurd hsol hnc
  · rw [NewtonCG.step_def]
    exact NewtonCG.decrease_nc (convex_closedBall _ _) hfB hLB hA.L_nonneg hP.η_pos hP.θ_pos
      hP.θ_lt_one hP.εH_pos hxB hxdB hgd hHd hdε

/-- **Lemma 6** of [royer2020newton]. Under the standing hypotheses, let $x_k$ be a point of the
level set and let the direction $d_k$ of Algorithm 3 at $x_k$ be of negative curvature type:
either

* $\|\nabla f(x_k)\| \le \varepsilon_g$, $d_k$ is obtained from Procedure 2, and the oracle with
  seed $s$ returns only unit vectors $v$ with $v^\top \nabla^2 f(x_k) v \le -\varepsilon_H/2$
  (Assumption 3 (i)); or
* $\|\nabla f(x_k)\| > \varepsilon_g$ and Algorithm 1 returns d_type = NC.

Let $j_k$ be the backtracking index of (10) and $x_{k+1} = x_k + \theta^{j_k} d_k$. Then
$$d_k^\top \nabla^2 f(x_k) d_k = -\|d_k\|^3 \le -\tfrac12\varepsilon_H\|d_k\|^2, \tag{29}$$
$j_k \le j_{nc} + 1$ with $j_{nc}$ as in (20), and
$$f(x_k) - f(x_{k+1}) \ge \frac{c_{nc}}{8}\varepsilon_H^3. \tag{28}$$

The source states (29) in the proof, for a direction from Procedure 2; it also holds for a direction
from Algorithm 1 by (15). The proof specializes `NewtonCG.direction_oracle_spec` and
`NewtonCG.decrease_nc` with $\gamma = \varepsilon_H/2$ for a direction from Procedure 2, and
`RoyerONeillWright.lemma_5` with $c_{nc}/8 \le c_{nc}$ for a direction from Algorithm 1. -/
theorem lemma_6 (hS : StandingHypotheses f x₀ P flow Ug UH LH C) {x : E} (hx : f x ≤ f x₀)
    {meo : (E →L[ℝ] E) → S → Option E} {s : S}
    (hcase : (‖gradient f x‖ ≤ P.εg ∧ ∀ v, meo (Optimization.hessianOperator f x) s = some v →
        ‖v‖ = 1 ∧ ⟪Optimization.hessianOperator f x v, v⟫ ≤ -(P.εH / 2)) ∨
      (P.εg < ‖gradient f x‖ ∧
        (algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀).1 = .NC))
    {d : E} (hd : NewtonCG.direction f P meo x s = some d) :
    ⟪d, Optimization.hessianOperator f x d⟫ = -‖d‖ ^ 3 ∧
      -‖d‖ ^ 3 ≤ -(1 / 2 * P.εH * ‖d‖ ^ 2) ∧
      LineSearch.cubicBacktrackingIndex f P.η P.θ x d ≤ ⌈logb P.θ (3 / (LH + P.η))⌉₊ + 1 ∧
      NewtonCG.cNc LH P.θ P.η / 8 * P.εH ^ 3 ≤ f x - f (NewtonCG.step f P x d) := by
  have hA := hS.toAssumptions
  have hP := hA.valid
  have hεH := hP.εH_pos
  have hn : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
  rcases hcase with ⟨hg, hmeo⟩ | ⟨hg, hnc⟩
  · obtain ⟨hxB, hxdB, hfB, hLB⟩ := ball_setup hS hx hd
    have hd2 := hd
    rw [NewtonCG.direction_of_le hg, Option.map_eq_some_iff] at hd2
    obtain ⟨v, hv, -⟩ := hd2
    obtain ⟨d', hd', hgd, hHd, hdε⟩ :=
      NewtonCG.direction_oracle_spec hP.εH_pos hg hv (hmeo v hv).1 (hmeo v hv).2
    obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
    have hdec := NewtonCG.decrease_nc (convex_closedBall _ _) hfB hLB hA.L_nonneg hP.η_pos
      hP.θ_pos hP.θ_lt_one (half_pos hP.εH_pos) hxB hxdB hgd hHd hdε
    refine ⟨by rw [real_inner_comm]; exact hHd, by nlinarith, hdec.1, ?_⟩
    rw [NewtonCG.step_def]
    calc NewtonCG.cNc LH P.θ P.η / 8 * P.εH ^ 3 = NewtonCG.cNc LH P.θ P.η * (P.εH / 2) ^ 3 := by
          ring
      _ ≤ _ := hdec.2
  · obtain ⟨d', hd', hcase⟩ :=
      NewtonCG.direction_capped_spec hP (hA.contDiffAt_of_le hx) hg meo s
    obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
    have hnc' := hnc
    rw [algorithm_1_fst_eq_NC_iff] at hnc'
    rcases hcase with ⟨hsol, -⟩ | ⟨-, -, hHd, hdε⟩
    · exact absurd hsol hnc'
    obtain ⟨hj, hdec⟩ := lemma_5 hS hx hg hnc hd
    have hc := (NewtonCG.cNc_pos hA.L_nonneg hP.η_pos hP.θ_pos).le
    refine ⟨by rw [real_inner_comm]; exact hHd, by nlinarith, hj, le_trans ?_ hdec⟩
    have : 0 ≤ P.εH ^ 3 := by positivity
    nlinarith

/-! ### First-order complexity -/

/-- **Theorem 3** of [royer2020newton]. Under the standing hypotheses, for every oracle and every
sequence of seeds, some iterate $x_k$ of Algorithm 3 with
$$k \le \bar K_1 + 1, \qquad \bar K_1 = \Big\lceil \frac{f(x_0) - f_{low}}{\min\{c_{sol},
  c_{nc}\}} \max\{\varepsilon_g^{-3}\varepsilon_H^3, \varepsilon_H^{-3}\} \Big\rceil, \tag{22}$$
satisfies
$$\|\nabla f(x_k)\| \le \varepsilon_g. \tag{23}$$

$\bar K_1$ is `NewtonCG.kBar1 P L_H (f x₀ - f_low)`. The proof specializes
`NewtonCG.exists_norm_gradient_le`. -/
theorem theorem_3 (hS : StandingHypotheses f x₀ P flow Ug UH LH C)
    (meo : (E →L[ℝ] E) → S → Option E) (ω : ℕ → S) :
    ∃ k ≤ NewtonCG.kBar1 P LH (f x₀ - flow) + 1, ∃ x, algorithm_3 f P meo x₀ ω k = some x ∧
      ‖gradient f x‖ ≤ P.εg :=
  NewtonCG.exists_norm_gradient_le hS.toAssumptions meo ω

/-- **Corollary 1** of [royer2020newton]. Under the hypotheses of Theorem 3, and if the bound $M$
passed to Algorithm 1 satisfies $M \le U_H$, for every oracle
with cost function `cost` and every sequence of seeds, Algorithm 3 reaches an iterate $x_k$ with
$\|\nabla f(x_k)\| \le \varepsilon_g$, $k \le \bar K_1 + 1$, the earlier iterates having
$\|\nabla f\| > \varepsilon_g$, after at most
$$\big(2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2\big)(\bar K_1 + 1)$$
gradient evaluations and Hessian-vector products.

**Reading.** The source assumes that the values of $M$ used or calculated by Algorithm 1 satisfy
$M \le U_H$. Here the input $M$ satisfies $M \le U_H$; every value calculated at an iterate of the
level set is then at most $\max\{M, \|\nabla^2 f(x_k)\|\} \le U_H$ (`CappedCG.finalBound_le`).

The operations of the iterations $0, \dots, k - 1$ are counted by `NewtonCG.runCost`: each costs
one gradient evaluation and the Hessian-vector products of Algorithm 1 without stored iterates.
The proof specializes `NewtonCG.cost_le_of_norm_gradient_le`. -/
theorem corollary_1 (hS : StandingHypotheses f x₀ P flow Ug UH LH C) (hM : P.M₀ ≤ UH)
    (meo : (E →L[ℝ] E) → S → Option E) (cost : (E →L[ℝ] E) → S → ℕ) (ω : ℕ → S) :
    ∃ k x, algorithm_3 f P meo x₀ ω k = some x ∧ ‖gradient f x‖ ≤ P.εg ∧
      (∀ l < k, ∀ y, algorithm_3 f P meo x₀ ω l = some y → P.εg < ‖gradient f y‖) ∧
      k ≤ NewtonCG.kBar1 P LH (f x₀ - flow) + 1 ∧
      NewtonCG.runCost f P meo cost x₀ ω k ≤
        (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2) *
          (NewtonCG.kBar1 P LH (f x₀ - flow) + 1) :=
  NewtonCG.cost_le_of_norm_gradient_le hS.toAssumptions hM meo cost ω

/-! ### Second-order complexity -/

/-- **Display (27)** of [royer2020newton]: the operation bound of the minimum eigenvalue oracle,
$$N_{meo} = \min\Big\{n, 1 + \Big\lceil \mathcal{C}_{meo}\varepsilon_H^{-1/2} \Big\rceil\Big\},$$
for $n \in \mathbb{N}$ and $\mathcal{C}_{meo}, \varepsilon_H \in \mathbb{R}$. The ceiling is
`Nat.ceil`, and $\varepsilon_H^{-1/2} = 1/\sqrt{\varepsilon_H}$. -/
noncomputable def equation_27 (n : ℕ) (Cmeo εH : ℝ) : ℕ :=
  min n (1 + ⌈Cmeo / √εH⌉₊)

/-- **Assumption 3** of [royer2020newton]. Let $S$ be a measurable space of seeds with law $\nu$,
`meo` a randomized procedure with seeds in $S$ and `cost` its number of Hessian-vector products.
For every symmetric $H$ with $\|H\| \le U_H$, Procedure 2 with this procedure either certifies
$\lambda_{\min}(H) \ge -\varepsilon_H$ or finds a unit vector $v$ with
$v^\top H v \le -\varepsilon_H/2$, in at most $N_{meo}$ Hessian-vector products (27), with
probability at least $1 - \delta$, for a constant $\mathcal{C}_{meo} \ge 0$.

**Reading.** The source asks this at every iterate where Algorithm 3 calls Procedure 2; here it is
asked for every symmetric $H$ with $\|H\| \le U_H$, which covers these Hessians by (3). "With
probability $1 - \delta$" covers both the correctness of the certificate and the operation count:
the seeds giving a false certificate or more than $N_{meo}$ products have outer probability at most
$\delta$. Returned vectors always satisfy the conditions. The source asks that
$\mathcal{C}_{meo}$ depend at most logarithmically on $\delta$ and $\varepsilon_H$; this
informal condition is not formalized, and $\mathcal{C}_{meo}$ is any nonnegative constant.

The definition is `NewtonCG.IsMinEigOracle` with the cost bound (27). -/
def Assumption3 [MeasurableSpace S] (ν : Measure S) (meo : (E →L[ℝ] E) → S → Option E)
    (cost : (E →L[ℝ] E) → S → ℕ) (εH δ UH Cmeo : ℝ) : Prop :=
  0 ≤ Cmeo ∧
    NewtonCG.IsMinEigOracle ν meo cost εH δ (equation_27 (Module.finrank ℝ E) Cmeo εH) UH

section Remark

variable [MeasurableSpace E] [BorelSpace E]

/-- **Remark after Assumption 3** of [royer2020newton]. Let $E$ have dimension $n$,
$\varepsilon_H > 0$, $\delta \in (0, 1)$ and $U_H \in \mathbb{R}$, and let
$$\mathcal{C}_{meo} = \frac{\ln(2.75n/\delta^2)\sqrt{U_H}}{2}.$$
Then the Lanczos method with a random starting vector, run for $N_{meo}$ iterations (27), and
CG with a random right-hand side, run for at most $N_{meo}$ iterations, satisfy Assumption 3 with
this constant, for seeds uniformly distributed on the unit sphere.

**Reading.** The source allows $\delta = 0$, where $\ln(2.75n/\delta^2)$ is undefined; here
$\delta \in (0, 1)$. The Lanczos method uses exactly $N_{meo}$ products, and CG uses
`NewtonCG.cgCost` products.

The procedures are `NewtonCG.lanczosOracle` and `NewtonCG.cgOracle`. The proof specializes
`NewtonCG.isMinEigOracle_lanczosOracle` and `NewtonCG.isMinEigOracle_cgOracle`. -/
theorem assumption_3_remark {εH δ UH : ℝ} (hε : 0 < εH) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Assumption3 (Measure.uniformSphere E)
        (NewtonCG.lanczosOracle εH
          (equation_27 (Module.finrank ℝ E) (log (2.75 * Module.finrank ℝ E / δ ^ 2) * √UH / 2)
            εH))
        (fun _ _ => equation_27 (Module.finrank ℝ E)
          (log (2.75 * Module.finrank ℝ E / δ ^ 2) * √UH / 2) εH)
        εH δ UH (log (2.75 * Module.finrank ℝ E / δ ^ 2) * √UH / 2) ∧
      Assumption3 (Measure.uniformSphere E)
        (NewtonCG.cgOracle εH
          (equation_27 (Module.finrank ℝ E) (log (2.75 * Module.finrank ℝ E / δ ^ 2) * √UH / 2)
            εH))
        (NewtonCG.cgCost εH
          (equation_27 (Module.finrank ℝ E) (log (2.75 * Module.finrank ℝ E / δ ^ 2) * √UH / 2)
            εH))
        εH δ UH (log (2.75 * Module.finrank ℝ E / δ ^ 2) * √UH / 2) := by
  have hC : 0 ≤ log (2.75 * Module.finrank ℝ E / δ ^ 2) * √UH / 2 := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn | hn
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ 2.75 * Module.finrank ℝ E / δ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
        nlinarith
      have := Real.log_nonneg h1
      positivity
  have hk : min (Module.finrank ℝ E)
      (1 + ⌈1 / 2 * log (2.75 * Module.finrank ℝ E / δ ^ 2) * √(UH / εH)⌉₊) ≤
      equation_27 (Module.finrank ℝ E) (log (2.75 * Module.finrank ℝ E / δ ^ 2) * √UH / 2) εH :=
    le_of_eq (by
      rw [equation_27, Real.sqrt_div' _ hε.le]
      congr 3
      ring)
  exact ⟨⟨hC, NewtonCG.isMinEigOracle_lanczosOracle (M := UH) hε hδ0 hδ1 hk⟩,
    ⟨hC, NewtonCG.isMinEigOracle_cgOracle (M := UH) hε hδ0 hδ1 hk⟩⟩

end Remark

variable [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  {meo : (E →L[ℝ] E) → S → Option E} {cost : (E →L[ℝ] E) → S → ℕ} {δ Cmeo : ℝ}

/-- **Theorem 4** of [royer2020newton]. Under the standing hypotheses and Assumption 3 for
$\varepsilon_H$, $\delta$ and $U_H$, let the seeds $\omega_0, \omega_1, \dots$ be independent with
law $\nu$, and let
$$\bar K_2 = \Big\lceil \frac{3(f(x_0) - f_{low})}{\min\{c_{sol}, c_{nc}/8\}}
  \max\{\varepsilon_g^{-3}\varepsilon_H^3, \varepsilon_H^{-3}\} \Big\rceil + 2. \tag{30}$$
Then

* with probability at least $(1 - \delta)^{\bar K_2}$, Algorithm 3 terminates at an iteration
  $k < \bar K_2$ at a point $x$ satisfying (2);
* for every sequence of seeds for which no iteration $k < \bar K_2$ ends with a false certificate
  (`NewtonCG.IsFalseCertificate`), Algorithm 3 terminates at some $k < \bar K_2$ at a point
  satisfying (2);
* if the event of the first item is measurable, its complement, which contains termination at a
  point that fails (2), has probability at most $1 - (1 - \delta)^{\bar K_2}$.

**Reading.** The probability is the product measure `MeasureTheory.Measure.infinitePi` of the
seed law. The source does not discuss measurability; the first item bounds the outer measure, which
is the probability whenever the event is measurable, and the third item assumes measurability.
$(1 - \delta)^{\bar K_2}$ is computed in `ℝ≥0∞`.

$\bar K_2$ is `NewtonCG.kBar2 P L_H (f x₀ - f_low)`. The proof specializes
`NewtonCG.measure_terminatesAt_ge`,
`NewtonCG.exists_terminatesAt_of_forall_not_isFalseCertificate` and
`NewtonCG.measure_not_terminatesAt_le`. -/
theorem theorem_4 (hS : StandingHypotheses f x₀ P flow Ug UH LH C)
    (h3 : Assumption3 ν meo cost P.εH δ UH Cmeo) :
    (1 - ENNReal.ofReal δ) ^ NewtonCG.kBar2 P LH (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < NewtonCG.kBar2 P LH (f x₀ - flow), ∃ x,
        NewtonCG.TerminatesAt f P meo x₀ ω k x ∧ equation_2 f x P.εg P.εH} ∧
    (∀ ω : ℕ → S, (∀ k < NewtonCG.kBar2 P LH (f x₀ - flow),
        ¬NewtonCG.IsFalseCertificate f P meo x₀ ω k) →
      ∃ k < NewtonCG.kBar2 P LH (f x₀ - flow), ∃ x,
        NewtonCG.TerminatesAt f P meo x₀ ω k x ∧ equation_2 f x P.εg P.εH) ∧
    (MeasurableSet {ω | ∃ k < NewtonCG.kBar2 P LH (f x₀ - flow), ∃ x,
        NewtonCG.TerminatesAt f P meo x₀ ω k x ∧ equation_2 f x P.εg P.εH} →
      Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < NewtonCG.kBar2 P LH (f x₀ - flow), ∃ x,
          NewtonCG.TerminatesAt f P meo x₀ ω k x ∧ equation_2 f x P.εg P.εH}ᶜ ≤
        1 - (1 - ENNReal.ofReal δ) ^ NewtonCG.kBar2 P LH (f x₀ - flow)) :=
  ⟨NewtonCG.measure_terminatesAt_ge hS.toAssumptions h3.2,
    fun _ h => NewtonCG.exists_terminatesAt_of_forall_not_isFalseCertificate hS.toAssumptions
      (fun hv => ⟨h3.2.norm_eq_one hv, h3.2.inner_le hv⟩) h,
    fun hmeas => NewtonCG.measure_not_terminatesAt_le hS.toAssumptions h3.2 hmeas⟩

/-- **Corollary 2** of [royer2020newton]. Under the hypotheses of Theorem 4, with probability at
least $(1 - \delta)^{\bar K_2}$, Algorithm 3 terminates at an iteration $k < \bar K_2$ at a point
satisfying (2) after at most
$$\max\big\{2\min\{n, J(U_H, \varepsilon_H, \zeta)\} + 2, N_{meo}\big\}\,\bar K_2$$
gradient evaluations and Hessian-vector products. Deterministically, the same holds for every
sequence of seeds for which no iteration $k < \bar K_2$ calls the oracle and gets a false
certificate or more than $N_{meo}$ products (`NewtonCG.IsOracleFailure`).

**Reading.** The source assumes that the values of $M$ used or calculated by Algorithm 1 satisfy
$M \le U_H$. Here the input $M$ satisfies $M \le U_H$; every value calculated at an iterate of the
level set is then at most $\max\{M, \|\nabla^2 f(x_k)\|\} \le U_H$ (`CappedCG.finalBound_le`). As
in Theorem 4, the probability is the product measure
`MeasureTheory.Measure.infinitePi` of the seed law, and the bound is on the outer measure of the
event, with no measurability hypothesis.

The printed proof multiplies the iteration bound by the largest cost of one iteration, but an
iteration that calls the oracle also evaluates $\nabla f(x_k)$ and costs up to $N_{meo} + 1$; the
printed bound holds by a finer count. The operations of the iterations $0, \dots, k$ are counted
by `NewtonCG.runCost`. The proof specializes `NewtonCG.measure_cost_le_ge` and
`NewtonCG.cost_le_of_forall_not_isOracleFailure`. -/
theorem corollary_2 (hS : StandingHypotheses f x₀ P flow Ug UH LH C) (hM : P.M₀ ≤ UH)
    (h3 : Assumption3 ν meo cost P.εH δ UH Cmeo) :
    (1 - ENNReal.ofReal δ) ^ NewtonCG.kBar2 P LH (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => ν) {ω | ∃ k < NewtonCG.kBar2 P LH (f x₀ - flow), ∃ x,
        NewtonCG.TerminatesAt f P meo x₀ ω k x ∧ equation_2 f x P.εg P.εH ∧
        NewtonCG.runCost f P meo cost x₀ ω (k + 1) ≤
          max (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2)
            (equation_27 (Module.finrank ℝ E) Cmeo P.εH) *
            NewtonCG.kBar2 P LH (f x₀ - flow)} ∧
    ∀ ω : ℕ → S, (∀ k < NewtonCG.kBar2 P LH (f x₀ - flow),
        ¬NewtonCG.IsOracleFailure f P meo cost (equation_27 (Module.finrank ℝ E) Cmeo P.εH)
          x₀ ω k) →
      ∃ k < NewtonCG.kBar2 P LH (f x₀ - flow), ∃ x,
        NewtonCG.TerminatesAt f P meo x₀ ω k x ∧ equation_2 f x P.εg P.εH ∧
        NewtonCG.runCost f P meo cost x₀ ω (k + 1) ≤
          max (2 * min (Module.finrank ℝ E) (CappedCG.capIndex UH P.εH P.ζ) + 2)
            (equation_27 (Module.finrank ℝ E) Cmeo P.εH) *
            NewtonCG.kBar2 P LH (f x₀ - flow) :=
  ⟨NewtonCG.measure_cost_le_ge hS.toAssumptions hM h3.2,
    fun _ h => NewtonCG.cost_le_of_forall_not_isOracleFailure hS.toAssumptions hM
      (fun hv => ⟨h3.2.norm_eq_one hv, h3.2.inner_le hv⟩) h⟩

end Complexity

end RoyerONeillWright
