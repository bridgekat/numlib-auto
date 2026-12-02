/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.HighOrder.DynamicAccuracy.ImplicitTrustRegion

/-!
# The trust-region method TRqEDA with explicit dynamic accuracy

The trust-region method TRqEDA of [cartis2022evaluation], Algorithm 13.3.1, uses inexact derivatives
and inexact function values. The derivatives satisfy $\|\overline{\nabla}^i f(x_k) - \nabla^i
f(x_k)\| \le h_{k,i}$ for the requested accuracies $h_{k,i}$, with the error constants normalized to
$1$, (13.3.3)–(13.3.4). At a trial iteration, Step 3 computes values $\overline{f}(x_k)$ and
$\overline{f}(x_k + s_k)$ with the accuracy $h_{k,0} \le \kappa_s \overline{\Delta T}_{f,j_k}(x_k,
s_k)$ (`Optimization.EDAStep3`). The method stops when a certified termination test holds
(`Optimization.edaStopTR`). The iterations before termination are TRqIDA iterations
(`Optimization.TRqDAStep`) with the ratio `Optimization.edaRatio` of inexact function values.

The analysis holds for runs on a feasible set $X$, as in §14.2 of the source: the displacements of
Step 1 and the trial points lie in $\{e : x_k + e \in X\}$. The smoothness hypothesis is
`LipschitzDerivsAnchored f C A 0 q L` with normalized constants $L_j \ge 1$, $X \subseteq C$, and a
set of anchors $A \supseteq \{y \in X : f(y) \le f(x_0)\}$. The objective does not increase along a
run, so the iterates are anchors. The derivatives are estimated at the iterates, and Taylor's
theorem anchored at the iterate relates the trial points to them. The unconstrained methods of
Chapter 13 are the case $X = C = A = E$. With inexact values a successful iteration still decreases
$f$, because $\kappa_s \le \eta_1 / 4$.

## Main definitions

* `Optimization.edaRatio`: the ratio of Step 3 with inexact function values, shared with ARqpEDA.
* `Optimization.EDAStep3`: Step 3 of the methods with explicit dynamic accuracy, shared with
  ARqpEDA.
* `Optimization.edaFunEvalCount`: the number of inexact function evaluations, shared with ARqpEDA.
* `Optimization.edaStopTR`: the termination test of TRqEDA.
* `Optimization.IsTRqEDARun`: a run of TRqEDA on a feasible set.

## Main results

* `Optimization.IsTRqEDARun.ratio_ge`: Lemma 13.3.1, very successful iterations.
* `Optimization.IsTRqEDARun.delta_ge`: the radius stays bounded below.
* `Optimization.IsTRqEDARun.decrease_ge`: Lemma 13.3.2, sufficient decrease.
* `Optimization.IsTRqEDARun.isEpsDeltaApprox_of_stop`: Lemma 13.3.3(i), termination certifies
  approximate optimality.
* `Optimization.IsTRqEDARun.stop_of_pass`: Lemma 13.3.3(ii), accurate data give termination.
* `Optimization.IsTRqEDARun.card_acc_le`: the number of accuracy-improving iterations.
* `Optimization.IsTRqEDARun.complexity`: Theorem 13.3.4, the evaluation complexity of TRqEDA.
* `Optimization.IsTRqEDARun.le_card_succ`: Lemma 14.2.3 for TRqEDA, the number of iterations.
-/

open Set Metric Finset
open scoped Nat

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Step 3 with inexact function values -/

/-- The ratio (13.3.10), (13.3.19) with inexact function values:
$$\rho_k = \frac{\overline{f}(x_k) - \overline{f}(x_k + s_k)}{\overline{\Delta T}_k},$$
where $\overline{\Delta T}_k$ is the predicted decrease. -/
noncomputable def edaRatio (fx fxs pred : ℕ → ℝ) (k : ℕ) : ℝ := (fx k - fxs k) / pred k

/-- **Step 3 of TRqEDA and ARqpEDA**, (13.3.1)–(13.3.2), (13.3.9) and (13.3.18) of
[cartis2022evaluation], at a trial iteration $k$ with the predicted decrease
$\overline{\Delta T}$. The requested value accuracy satisfies
$0 < h_{k,0} \le \kappa_s \overline{\Delta T}$, and the values satisfy
$$|\overline{f}(x_k) - f(x_k)| \le h_{k,0}, \qquad |\overline{f}(x_k + s_k) - f(x_k + s_k)| \le
  h_{k,0}.$$
If $\overline{f}(x_k)$ is not recomputed, then it is the trial value $\overline{f}(x_i + s_i)$
of an earlier trial iteration $i < k$ with $x_i + s_i = x_k$.

The flag `R k` states that $\overline{f}(x_k)$ is recomputed at iteration $k$. -/
structure EDAStep3 (f : E → ℝ) (κs ΔTb : ℝ) (x s : ℕ → E) (acc : ℕ → Prop)
    (fx fxs h₀ : ℕ → ℝ) (R : ℕ → Prop) (k : ℕ) : Prop where
  /-- The value accuracy is positive: $h_{k,0} > 0$. -/
  h₀_pos : 0 < h₀ k
  /-- The bound (13.3.9), (13.3.18) on the value accuracy:
  $h_{k,0} \le \kappa_s \overline{\Delta T}$. -/
  h₀_le : h₀ k ≤ κs * ΔTb
  /-- The bound (13.3.2): $|\overline{f}(x_k + s_k) - f(x_k + s_k)| \le h_{k,0}$. -/
  fxs_err : |fxs k - f (x k + s k)| ≤ h₀ k
  /-- The bound (13.3.1): $|\overline{f}(x_k) - f(x_k)| \le h_{k,0}$. -/
  fx_err : |fx k - f (x k)| ≤ h₀ k
  /-- If $\overline{f}(x_k)$ is not recomputed, it is the value $\overline{f}(x_i + s_i)$ of an
  earlier trial iteration $i < k$ with $x_i + s_i = x_k$. -/
  reuse : ¬ R k → ∃ i < k, ¬ acc i ∧ x i + s i = x k ∧ fx k = fxs i

open Classical in
/-- The number of inexact function evaluations of a method with explicit dynamic accuracy before
iteration $k$: one for each trial iteration $i < k$, and one more for each trial iteration
$i < k$ at which $\overline{f}(x_i)$ is recomputed. -/
noncomputable def edaFunEvalCount (acc R : ℕ → Prop) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => ¬ acc i).card +
    ((Finset.range k).filter fun i => ¬ acc i ∧ R i).card

/-- There are at most two function evaluations per trial iteration: the number of evaluations before
iteration $k$ is at most $2 |\{i < k : i \text{ is a trial iteration}\}|$.

The right side is written as $2 (n - 1)$ with $n$ = `Optimization.derivEvalCount (fun i => ¬ acc
i) k`. -/
theorem edaFunEvalCount_le (acc R : ℕ → Prop) (k : ℕ) :
    (edaFunEvalCount acc R k : ℝ) ≤ 2 * ((derivEvalCount (fun i => ¬ acc i) k : ℝ) - 1) := by
  classical
  have h1 : ((Finset.range k).filter fun i => ¬ acc i ∧ R i).card ≤
      ((Finset.range k).filter fun i => ¬ acc i).card :=
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩
  have h2 : derivEvalCount (fun i => ¬ acc i) k =
      ((Finset.range k).filter fun i => ¬ acc i).card + 1 := by
    rw [derivEvalCount]; congr 2; ext i; simp
  rw [edaFunEvalCount, h2]
  push_cast
  have : (((Finset.range k).filter fun i => ¬ acc i ∧ R i).card : ℝ) ≤
      ((Finset.range k).filter fun i => ¬ acc i).card := by exact_mod_cast h1
  linarith

/-! ### TRqEDA -/

/-- The **termination test** of TRqEDA, [cartis2022evaluation], Algorithm 13.3.1, Steps 1.4–1.4.1.
The test holds at iteration $k$ if the inequality (13.3.7) holds at no order, that is,
$\overline{\Delta T}_{f,j}(x_k, d_{k,j}) \le \varsigma \varepsilon_j \delta_k^j / (2 \, j!)$ for
$1 \le j \le q$, and
$$\sum_{i=1}^{q} \frac{h_{k,i} \delta_k^i}{i!} \le \frac{\varsigma \varepsilon_{\min}
  \delta_k^q}{2 \, q!}. \qquad (13.3.8)$$
-/
def edaStopTR (P : TRqIDAParams) (ε : ℕ → ℝ) (D : ℕ → FormalMultilinearSeries ℝ E ℝ)
    (Δ : ℕ → ℝ) (h : ℕ → ℕ → ℝ) (dd : ℕ → ℕ → E) (k : ℕ) : Prop :=
  (∀ j ∈ Finset.Icc 1 P.q, ¬ trqDAFail P ε D Δ dd k j) ∧
    ∑ i ∈ Finset.Icc 1 P.q, h k i * trqDARadius P Δ k ^ i / i ! ≤
      P.ς * epsMin P.q ε * trqDARadius P Δ k ^ P.q / P.q ! / 2

/-- **TRqEDA with a feasible set**, [cartis2022evaluation], Algorithm 13.3.1, and TRqEDA-SC of
§14.2, as a run predicate. The data are the objective $f$, the feasible set $X$, TRqIDA
constants $P$, tolerances $\varepsilon_j$, a starting point $x_0$, the sequences of TRqIDA,
inexact values $\overline{f}(x_k)$ and $\overline{f}(x_k + s_k)$ with accuracies $h_{k,0}$, and
recomputation flags. These data form a run if:
* $\kappa_s \le \min(\eta_1, 1 - \eta_2) / 4$, (13.3.5);
* $\varepsilon_j \in (0, 1]$ for $1 \le j \le q$, and $\varepsilon_{\min} \le \vartheta$;
* $x_0 \in X$, and the sequences start at $x_0$, $\Delta_0$ and $h_0$;
* at every iteration up to and including termination, the derivatives satisfy (13.3.4),
  $\|\overline{\nabla}^i f(x_k) - \nabla^i f(x_k)\| \le h_{k,i}$ for $1 \le i \le q$, and the
  displacements of Step 1 are feasible approximate optimality displacements, (13.3.6);
* at every iteration before termination (`Optimization.edaStopTR`), the step
  `Optimization.TRqDAStep` on $X$ holds with the ratio (13.3.10) of inexact values, and on a
  trial iteration Step 3 (`Optimization.EDAStep3`) holds.

At termination the method returns $x_\varepsilon = x_k$ and
$\delta_\varepsilon = \min(\Delta_k, \vartheta)$. The unconstrained method is the case $X = E$. -/
structure IsTRqEDARun (f : E → ℝ) (X : Set E) (P : TRqIDAParams) (ε : ℕ → ℝ)
    (x₀ : E) (x : ℕ → E) (Δ : ℕ → ℝ) (h : ℕ → ℕ → ℝ) (D : ℕ → FormalMultilinearSeries ℝ E ℝ)
    (dd : ℕ → ℕ → E) (jk : ℕ → ℕ) (s : ℕ → E) (acc : ℕ → Prop) (fx fxs h₀ : ℕ → ℝ)
    (R : ℕ → Prop) : Prop where
  /-- The condition (13.3.5): $\kappa_s \le \min(\eta_1, 1 - \eta_2) / 4$. -/
  κs_le : P.κs ≤ min P.η₁ (1 - P.η₂) / 4
  /-- The tolerances satisfy $\varepsilon_j \in (0, 1]$ for $1 \le j \le q$. -/
  eps_mem : ∀ j ∈ Finset.Icc 1 P.q, ε j ∈ Set.Ioc 0 1
  /-- The threshold satisfies $\vartheta \ge \varepsilon_{\min}$. -/
  epsMin_le_ϑ : epsMin P.q ε ≤ P.ϑ
  /-- The first iterate is the starting point $x_0$. -/
  x_zero : x 0 = x₀
  /-- The starting point is feasible: $x_0 \in X$. -/
  x₀_mem : x₀ ∈ X
  /-- The first radius is the initial radius $\Delta_0$ of the constants. -/
  Δ_zero : Δ 0 = P.Δ₀
  /-- The first accuracies are the initial accuracies $h_{0,i}$ of the constants. -/
  h_zero : h 0 = P.h₀
  /-- The bound (13.3.4) at every iteration up to and including termination:
  $\|D_{k,i} - \nabla^i f(x_k)\| \le h_{k,i}$ for $1 \le i \le q$. -/
  oracle : ∀ k, (∀ j < k, ¬ edaStopTR P ε D Δ h dd j) →
    JetApprox (ftaylorSeries ℝ f (x k)) (D k) P.q (fun i => h k i)
  /-- The condition (13.3.6) at every iteration up to and including termination: for
  $1 \le j \le q$, $d_{k,j}$ is an approximate optimality displacement with the fraction
  $\varsigma$ for $\overline{\Delta T}_{f,j}(x_k, \cdot)$, the radius $\delta_k$ and the
  feasible displacements $\{e : x_k + e \in X\}$. -/
  witness : ∀ k, (∀ j < k, ¬ edaStopTR P ε D Δ h dd j) → ∀ j ∈ Finset.Icc 1 P.q,
    IsApproxMeasureStep ((D k).taylorDecrement j) (trqDARadius P Δ k) {e | x k + e ∈ X} P.ς (dd k j)
  /-- Steps 1–5 at every iteration before termination: the step `Optimization.TRqDAStep` with the
  ratio of inexact values, and Step 3 on a trial iteration. -/
  run : UntilHit (edaStopTR P ε D Δ h dd) fun k =>
    TRqDAStep X P ε x Δ h D dd jk s acc
        (edaRatio fx fxs fun i => (D i).taylorDecrement (jk i) (s i)) k ∧
      (¬ acc k → EDAStep3 f P.κs ((D k).taylorDecrement (jk k) (s k)) x s acc fx fxs h₀ R k)

namespace IsTRqEDARun

variable {f : E → ℝ} {X : Set E} {P : TRqIDAParams} {ε : ℕ → ℝ} {x₀ : E} {x : ℕ → E} {Δ : ℕ → ℝ}
  {h : ℕ → ℕ → ℝ} {D : ℕ → FormalMultilinearSeries ℝ E ℝ} {dd : ℕ → ℕ → E} {jk : ℕ → ℕ}
  {s : ℕ → E} {acc : ℕ → Prop} {fx fxs h₀ : ℕ → ℝ} {R : ℕ → Prop}
  (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R)
include hrun

/-- At an iteration $k$ before termination, the step `Optimization.TRqDAStep` holds with the ratio
of inexact values. -/
theorem step {k : ℕ} (hk : ∀ j ≤ k, ¬ edaStopTR P ε D Δ h dd j) :
    TRqDAStep X P ε x Δ h D dd jk s acc
      (edaRatio fx fxs fun i => (D i).taylorDecrement (jk i) (s i)) k :=
  (hrun.run k hk).1

/-- At a trial iteration $k$ before termination, Step 3 holds with the predicted decrease
$\overline{\Delta T}_{f,j_k}(x_k, s_k)$. -/
theorem step3 {k : ℕ} (hk : ∀ j ≤ k, ¬ edaStopTR P ε D Δ h dd j) (ha : ¬ acc k) :
    EDAStep3 f P.κs ((D k).taylorDecrement (jk k) (s k)) x s acc fx fxs h₀ R k :=
  (hrun.run k hk).2 ha

/-- If the method has not terminated before iteration $k$, then the step `Optimization.TRqDAStep`
holds at every iteration $i < k$. -/
theorem steps_lt {k : ℕ} (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j) :
    ∀ i < k, TRqDAStep X P ε x Δ h D dd jk s acc
      (edaRatio fx fxs fun i => (D i).taylorDecrement (jk i) (s i)) i :=
  fun _ hi => hrun.step fun j hj => hk j (hj.trans_lt hi)

/-- At every iteration $k$ up to and including termination, $0 < \Delta_k \le \Delta_{\max}$ and
$0 < h_{k,i} \le \kappa_h$ for $1 \le i \le q$. -/
theorem invariants {k : ℕ} (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j) :
    (0 < Δ k ∧ Δ k ≤ P.Δmax) ∧ ∀ i ∈ Finset.Icc 1 P.q, 0 < h k i ∧ h k i ≤ P.κh :=
  trqDA_invariants (hrun.steps_lt hk) hrun.Δ_zero hrun.h_zero

/-- The smallest tolerance of a TRqEDA run is positive: $\varepsilon_{\min} > 0$. -/
theorem epsMin_pos : 0 < epsMin P.q ε :=
  Optimization.epsMin_pos P.one_le_q fun j hj => (hrun.eps_mem j hj).1

/-- The smallest tolerance of a TRqEDA run is at most one: $\varepsilon_{\min} \le 1$. -/
theorem epsMin_le_one : epsMin P.q ε ≤ 1 :=
  Optimization.epsMin_le_one P.one_le_q fun j hj => (hrun.eps_mem j hj).2

/-- In a TRqEDA run, $\kappa_s \le \eta_1 / 4$. -/
theorem kappaS_le_eta₁ : P.κs ≤ P.η₁ / 4 :=
  hrun.κs_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))

/-- In a TRqEDA run, $\kappa_s \le (1 - \eta_2) / 4$. -/
theorem kappaS_le_eta₂ : P.κs ≤ (1 - P.η₂) / 4 :=
  hrun.κs_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))

/-- The iterates of a TRqEDA run up to and including termination are feasible: $x_k \in X$. -/
theorem mem {k : ℕ} (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j) : x k ∈ X :=
  trqDA_mem (hrun.steps_lt hk) (hrun.x_zero ▸ hrun.x₀_mem)

/-- The objective does not increase along a TRqEDA run with a feasible set: $f(x_k) \le f(x_0)$ at
every iteration $k$ up to and including termination.

On a successful iteration the inexact values are within $h_{k,0} \le \kappa_s \overline{\Delta
T}_k \le \frac{\eta_1}{4} \overline{\Delta T}_k$ of $f$, by (13.3.5) and (13.3.9), so $f(x_k) -
f(x_{k+1}) \ge \frac{\eta_1}{2} \overline{\Delta T}_k > 0$. -/
theorem objective_le {k : ℕ} (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j) : f (x k) ≤ f x₀ := by
  rw [← hrun.x_zero]
  refine le_zero_of_forall_succ_le (u := fun i => f (x i)) fun i hi => ?_
  have hki : ∀ j ≤ i, ¬ edaStopTR P ε D Δ h dd j := fun j hj => hk j (hj.trans_lt hi)
  have hs := hrun.step hki
  by_cases hc : ¬ acc i ∧
      P.η₁ ≤ edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i)) i
  · have h3 := hrun.step3 hki hc.1
    have hpos := hs.taylorDecrement_pos hc.1
      (hrun.invariants fun j hj => hk j (hj.trans hi)).1.1 hrun.epsMin_pos
    have hdec := sub_ge_of_inexact_ratio hpos (h3.fx_err.trans h3.h₀_le)
      (h3.fxs_err.trans h3.h₀_le) hc.2 hrun.kappaS_le_eta₁
    have := mul_pos (half_pos P.η₁_pos) hpos
    rw [hs.iterate_succ_eq_add hc.1 hc.2]
    linarith
  · rw [hs.iterate_succ_eq hc]

/-- The iterates of a TRqEDA run up to and including termination lie in every set $A$ that contains
the sublevel set $\{y \in X : f(y) \le f(x_0)\}$. -/
theorem mem_anchor {A : Set E} (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A) {k : ℕ}
    (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j) : x k ∈ A :=
  hAX _ (hrun.mem hk) (hrun.objective_le hk)

/-- The bound (13.1.24) with $\kappa_{\nabla,\max} = 1$. Under the smoothness hypothesis
`LipschitzDerivsAnchored f C A 0 q L` with $L_j \ge 1$ for $j \le q$, and with $A$ containing
the sublevel set $\{y \in X : f(y) \le f(x_0)\}$, the iterates of a TRqEDA run up to and
including termination satisfy $\|\overline{\nabla}^i f(x_k)\| \le L_f + \kappa_h$ for
$1 \le i \le q$. -/
theorem norm_D_le {C A : Set E} {L : ℕ → ℝ} (hf : LipschitzDerivsAnchored f C A 0 P.q L)
    (hL : ∀ j ≤ P.q, 1 ≤ L j)
    (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A) {k : ℕ} (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 P.q) : ‖D k i‖ ≤ lipMax L P.q + P.κh := by
  have h' : ‖D k i‖ ≤ ‖iteratedFDeriv ℝ i f (x k)‖ + h k i :=
    norm_le_of_jetApprox (hrun.oracle k hk) hi
  have := hf.norm_iteratedFDeriv_le_lipMax hL hi (hrun.mem_anchor hAX hk)
  have := ((hrun.invariants hk).2 i hi).2
  linarith

end IsTRqEDARun

section TRqEDA

variable {X C A : Set E} {f : E → ℝ} {P : TRqIDAParams} {ε : ℕ → ℝ} {x₀ : E} {x : ℕ → E}
  {Δ : ℕ → ℝ}
  {h : ℕ → ℕ → ℝ} {D : ℕ → FormalMultilinearSeries ℝ E ℝ} {dd : ℕ → ℕ → E} {jk : ℕ → ℕ}
  {s : ℕ → E} {acc : ℕ → Prop} {fx fxs h₀ : ℕ → ℝ} {R : ℕ → Prop} {L : ℕ → ℝ} {k : ℕ}

/-- **Lemma 13.3.1** of [cartis2022evaluation], very successful iterations. Assume the smoothness
hypothesis `LipschitzDerivsAnchored f C A 0 q L` with $L_j \ge 1$ for $j \le q$,
$X \subseteq C$, and $A \supseteq \{y \in X : f(y) \le f(x_0)\}$. Let $k$ be a trial iteration
of a TRqEDA run before termination with
$$\Delta_k \le \min\Big(\vartheta, \frac{1 - \eta_2}{L_f + 4 (q+1)! \, \kappa_s}
  \hat\phi_{f,k}\Big),$$
which is (13.1.28) with $\kappa_{\nabla,\max} = 1$. Then the iteration is very successful,
$\rho_k \ge \eta_2$, and $\Delta_{k+1} \ge \Delta_k$.

The ratio $\rho_k$ is `Optimization.edaRatio` of the inexact values. -/
theorem IsTRqEDARun.ratio_ge (hf : LipschitzDerivsAnchored f C A 0 P.q L)
    (hL : ∀ j ≤ P.q, 1 ≤ L j)
    (hXC : X ⊆ C) (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A)
    (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R)
    (hk : ∀ j ≤ k, ¬ edaStopTR P ε D Δ h dd j) (ha : ¬ acc k)
    (hΔ : Δ k ≤ min P.ϑ ((1 - P.η₂) / (lipMax L P.q + 4 * (P.q + 1)! * P.κs) *
      trPhiHat P Δ D dd jk k)) :
    P.η₂ ≤ edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i)) k ∧
      Δ k ≤ Δ (k + 1) := by
  have hs := hrun.step hk
  have h3 := hrun.step3 hk ha
  have h2 := hs.step2_of_not_acc ha
  have hklt : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j := fun j hj => hk j hj.le
  have hΔpos := (hrun.invariants hklt).1.1
  obtain ⟨hφ, hdec⟩ := TRqDAStep.trqGap_ge hs ha hΔpos
  obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.1 h2.jk_mem
  have hδeq : trqDARadius P Δ k = Δ k := min_eq_left (hΔ.trans (min_le_left _ _))
  set j := jk k
  set δ := trqDARadius P Δ k
  set ph := trPhiHat P Δ D dd jk k
  set Lf := lipMax L P.q
  set C := Lf + 4 * (P.q + 1)! * P.κs
  have hLf : 1 ≤ Lf := one_le_lipMax hL
  have hκs := P.κs_pos
  have hC : 0 < C := by positivity
  have hδ0 : 0 < δ := (trqDARadius_mem (P := P) hΔpos).1
  have hδ1 : δ ≤ 1 := (trqDARadius_mem (P := P) hΔpos).2
  have hφ0 : 0 < ph := lt_of_lt_of_le (by have := P.ς_pos; have := hrun.epsMin_pos; positivity) hφ
  have hfj : (0 : ℝ) < j ! := by positivity
  set ΔTb := (D k).taylorDecrement j (s k)
  have hΔTb : ph * δ ^ j / j ! ≤ ΔTb := hdec
  have hΔTb0 : 0 < ΔTb := lt_of_lt_of_le (by positivity) hΔTb
  have hsδ : ‖s k‖ ≤ δ := hδeq ▸ h2.norm_le
  have hacc : ∀ i ∈ Finset.Icc 1 P.q, h k i ≤ 1 * P.κs * ‖s k‖ ^ (P.q - i + 1) := by
    intro i hi
    rw [one_mul]
    by_contra hc
    exact ha (h2.acc_iff.2 ⟨i, hi, not_le.1 hc⟩)
  have hE := abs_taylorDecrement_sub_le_of_stepAccuracy zero_le_one hκs.le (hrun.oracle k hklt)
    hacc hjq
  have hR := hf.abs_sub_taylorDecrement_le_of_le hjq (hrun.mem_anchor hAX hklt) (hXC h2.mem)
  have hLj : L j ≤ Lf := le_lipMax hjq
  have hs0 := norm_nonneg (s k)
  have hpow1 : ‖s k‖ ^ (j + 1) ≤ δ ^ (j + 1) := pow_le_pow_left₀ hs0 hsδ _
  have hpow2 : ‖s k‖ ^ (P.q + 1) ≤ δ ^ (j + 1) :=
    (pow_le_pow_of_le_one hs0 (hsδ.trans hδ1) (by omega)).trans hpow1
  have hfact1 : (2 : ℝ) * j ! ≤ (j + 1)! := by
    rw [Nat.factorial_succ]; push_cast
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    nlinarith
  have hfact2 : (4 : ℝ) * j ! ≤ 4 * (P.q + 1)! := by
    have : (j ! : ℝ) ≤ (P.q + 1)! := by exact_mod_cast Nat.factorial_le (by omega)
    linarith
  have hδC : δ * C ≤ (1 - P.η₂) * ph := by
    have := hΔ.trans (min_le_right _ _)
    rw [← hδeq] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hC] at this
    linarith
  have hκs4 := hrun.kappaS_le_eta₂
  have herr : |fx k - f (x k)| + |f (x k + s k) - (f (x k) -
      (ftaylorSeries ℝ f (x k)).taylorDecrement j (s k))| +
      |(ftaylorSeries ℝ f (x k)).taylorDecrement j (s k) - ΔTb| +
      |fxs k - f (x k + s k)| ≤ (1 - P.η₂) * ΔTb := by
    have hRb : L j / ((j + 1)! : ℝ) * ‖s k‖ ^ (j + 1) ≤ Lf / (2 * j !) * δ ^ (j + 1) := by
      gcongr
    have hEb : 2 * P.κs * 1 * ‖s k‖ ^ (P.q + 1) ≤
        4 * (P.q + 1)! * P.κs / (2 * j !) * δ ^ (j + 1) := by
      have : 2 * P.κs * 1 ≤ 4 * (P.q + 1)! * P.κs / (2 * j !) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact mul_le_mul this hpow2 (by positivity) (by positivity)
    have hval := h3.fx_err.trans h3.h₀_le
    have hval' := h3.fxs_err.trans h3.h₀_le
    have hmid : |f (x k + s k) - (f (x k) - (ftaylorSeries ℝ f (x k)).taylorDecrement j (s k))| +
        |(ftaylorSeries ℝ f (x k)).taylorDecrement j (s k) - ΔTb| ≤
          (1 - P.η₂) / 2 * ΔTb := by
      calc _ ≤ L j / ((j + 1)! : ℝ) * ‖s k‖ ^ (j + 1) + 2 * P.κs * 1 * ‖s k‖ ^ (P.q + 1) :=
            add_le_add hR (by rw [abs_sub_comm]; exact hE)
        _ ≤ Lf / (2 * j !) * δ ^ (j + 1) + 4 * (P.q + 1)! * P.κs / (2 * j !) * δ ^ (j + 1) :=
            add_le_add hRb hEb
        _ = δ ^ j / j ! * (δ * C) / 2 := by rw [pow_succ]; field_simp; ring
        _ ≤ δ ^ j / j ! * ((1 - P.η₂) * ph) / 2 := by gcongr
        _ = (1 - P.η₂) / 2 * (ph * δ ^ j / j !) := by ring
        _ ≤ (1 - P.η₂) / 2 * ΔTb :=
            mul_le_mul_of_nonneg_left hΔTb (by linarith [P.one_sub_η₂_pos])
    nlinarith
  have hρ : P.η₂ ≤ edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i)) k := by
    rw [edaRatio]
    exact le_div_of_inexact_error_le hΔTb0 herr
  exact ⟨hρ, (hs.update ha).le_of_very_successful hρ⟩

/-- **The radius stays bounded below**. Assume the smoothness hypothesis of
`Optimization.IsTRqEDARun.ratio_ge`, and let $\kappa_\Delta$ be admissible
(`Optimization.IsTRKappaDelta`) with $\kappa_{\nabla,\max} = 1$. Then at every iteration $k$ of
a TRqEDA run up to and including termination,
$$\delta_k \ge \varsigma \kappa_\delta \varepsilon_{\min}, \qquad \kappa_\delta = \kappa_\Delta
  / 2. \qquad (13.1.32)$$
-/
theorem IsTRqEDARun.delta_ge (hf : LipschitzDerivsAnchored f C A 0 P.q L)
    (hL : ∀ j ≤ P.q, 1 ≤ L j)
    (hXC : X ⊆ C) (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A)
    (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R) {κΔ : ℝ}
    (hκΔ : IsTRKappaDelta P (lipMax L P.q) 1 κΔ)
    (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j) :
    P.ς * (κΔ / 2) * epsMin P.q ε ≤ trqDARadius P Δ k := by
  obtain ⟨hκΔ0, hκΔ1, hκΔ'⟩ := hκΔ
  rw [mul_one] at hκΔ'
  set a := (1 - P.η₂) / (lipMax L P.q + 4 * (P.q + 1)! * P.κs) with ha_def
  have hLf := one_le_lipMax hL
  have hC : 1 ≤ lipMax L P.q + 4 * (P.q + 1)! * P.κs := by
    have := P.κs_pos; nlinarith [show (0 : ℝ) ≤ 4 * (P.q + 1)! * P.κs by positivity]
  have ha0 : 0 ≤ a := div_nonneg P.one_sub_η₂_pos.le (zero_le_one.trans hC)
  have ha1 : a ≤ 1 := by
    rw [ha_def, div_le_one (zero_lt_one.trans_le hC)]
    linarith [P.η₂_pos]
  have hεmin := hrun.epsMin_pos
  have hc := trqDA_delta_ge (hrun.steps_lt hk) hrun.Δ_zero ha0 hκΔ0.le hκΔ'
    (c := P.ς * epsMin P.q ε / 2)
    (fun i hi hai hΔ =>
      (IsTRqEDARun.ratio_ge hf hL hXC hAX hrun (fun j hj => hk j (by omega)) hai hΔ).1)
    (fun i hi hai => (TRqDAStep.trqGap_ge (hrun.steps_lt hk i hi) hai
      (hrun.invariants fun j hj => hk j (hj.trans hi)).1.1).1)
  have hκγ : κΔ ≤ P.γ₁ := hκΔ'.trans (mul_le_of_le_one_right P.γ₁_pos.le ha1)
  have hς := P.ς_pos
  have hς1 := P.ς_le_one
  have h1 : P.ς * (κΔ / 2) * epsMin P.q ε ≤ epsMin P.q ε := by
    have : P.ς * (κΔ / 2) ≤ 1 := by nlinarith
    nlinarith
  refine le_min (le_trans ?_ hc) (h1.trans hrun.epsMin_le_ϑ)
  refine le_min ?_ (le_of_eq (by ring))
  calc P.ς * (κΔ / 2) * epsMin P.q ε ≤ P.γ₁ * epsMin P.q ε := by
        have : P.ς * (κΔ / 2) ≤ P.γ₁ := by nlinarith
        exact mul_le_mul_of_nonneg_right this hεmin.le
    _ ≤ P.γ₁ * P.ϑ := mul_le_mul_of_nonneg_left hrun.epsMin_le_ϑ P.γ₁_pos.le

/-- **Lemma 13.3.2** of [cartis2022evaluation], sufficient decrease. Assume the smoothness
hypothesis of `Optimization.IsTRqEDARun.ratio_ge`, let $\kappa_\Delta$ be admissible with
$\kappa_{\nabla,\max} = 1$, and let $\kappa_\delta = \kappa_\Delta / 2$. Then every trial
iteration $k$ of a TRqEDA run before termination satisfies
$$\overline{\Delta T}_{f,j_k}(x_k, s_k) \ge \frac{(\varsigma \kappa_\delta)^{q+1}}{q!}
  \varepsilon_{\min}^{q+1}, \qquad (13.1.34)$$
and if moreover $k$ is successful, $\rho_k \ge \eta_1$, then
$$f(x_k) - f(x_{k+1}) \ge \eta_1 \frac{(\varsigma \kappa_\delta)^{q+1}}{2 \, q!}
  \varepsilon_{\min}^{q+1}. \qquad (13.1.35)$$
-/
theorem IsTRqEDARun.decrease_ge (hf : LipschitzDerivsAnchored f C A 0 P.q L)
    (hL : ∀ j ≤ P.q, 1 ≤ L j)
    (hXC : X ⊆ C) (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A)
    (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R) {κΔ : ℝ}
    (hκΔ : IsTRKappaDelta P (lipMax L P.q) 1 κΔ)
    (hk : ∀ j ≤ k, ¬ edaStopTR P ε D Δ h dd j) (ha : ¬ acc k) :
    (P.ς * (κΔ / 2)) ^ (P.q + 1) / P.q ! * epsMin P.q ε ^ (P.q + 1) ≤
        (D k).taylorDecrement (jk k) (s k) ∧
      (P.η₁ ≤ edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i)) k →
        P.η₁ * (P.ς * (κΔ / 2)) ^ (P.q + 1) / (2 * P.q !) * epsMin P.q ε ^ (P.q + 1) ≤
          f (x k) - f (x (k + 1))) := by
  have hklt : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j := fun j hj => hk j hj.le
  have hκΔ0 := hκΔ.1
  have h1 := (hrun.step hk).taylorDecrement_ge ha (hrun.invariants hklt).1.1 (by positivity)
    (by linarith [hκΔ.2.1]) hrun.epsMin_pos hrun.epsMin_le_one
    (IsTRqEDARun.delta_ge hf hL hXC hAX hrun hκΔ hklt)
  refine ⟨h1, fun hρ => ?_⟩
  have h3 := hrun.step3 hk ha
  have hpos : 0 < (D k).taylorDecrement (jk k) (s k) :=
    lt_of_lt_of_le (by have := P.ς_pos; have := hrun.epsMin_pos; positivity) h1
  have h2 := sub_ge_of_inexact_ratio hpos (h3.fx_err.trans h3.h₀_le)
    (h3.fxs_err.trans h3.h₀_le) hρ hrun.kappaS_le_eta₁
  rw [((hrun.step hk).accept ha).eq_add hρ]
  have hη := P.η₁_pos
  calc P.η₁ * (P.ς * (κΔ / 2)) ^ (P.q + 1) / (2 * P.q !) * epsMin P.q ε ^ (P.q + 1)
      = P.η₁ / 2 * ((P.ς * (κΔ / 2)) ^ (P.q + 1) / P.q ! * epsMin P.q ε ^ (P.q + 1)) := by
        field_simp
    _ ≤ P.η₁ / 2 * (D k).taylorDecrement (jk k) (s k) := by gcongr
    _ ≤ f (x k) - f (x k + s k) := h2

/-- **Lemma 13.3.3(i)** of [cartis2022evaluation], termination certifies approximate optimality. If
TRqEDA terminates at iteration $k$ (Step 1.4.1: the inequality (13.3.7) holds at no order and
(13.3.8) holds), then $x_k$ is an $(\varepsilon, \delta_k)$-approximate $q$-th order minimizer
of $f$ on $X$, with $\delta_k = \min(\Delta_k, \vartheta)$ at all orders: for $1 \le j \le q$,
the criticality measure of the exact Taylor polynomial of order $j$ at $x_k$ over
$\{e : x_k + e \in X\}$ is at most $\varepsilon_j \delta_k^j / j!$.

No smoothness hypothesis is needed. The radius $\delta_k$ lies in $(0, 1]$, by
`Optimization.trqDARadius_mem`. -/
theorem IsTRqEDARun.isEpsDeltaApprox_of_stop
    (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R)
    (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j) (hstop : edaStopTR P ε D Δ h dd k) :
    IsEpsDeltaApprox (ftaylorSeries ℝ f (x k)) {e | x k + e ∈ X} P.q ε
      (fun _ => trqDARadius P Δ k) := by
  have hΔ := (hrun.invariants hk).1.1
  obtain ⟨hδ0, hδ1⟩ := trqDARadius_mem (P := P) hΔ
  have hor := hrun.oracle k hk
  intro j hj
  obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.1 hj
  set δ := trqDARadius P Δ k
  have hεmin := hrun.epsMin_pos
  have hς := P.ς_pos
  have hs : ∑ i ∈ Finset.Icc 1 j, h k i * δ ^ i / i ! ≤ ε j * δ ^ j / j ! / 2 := by
    have hsub : ∑ i ∈ Finset.Icc 1 j, h k i * δ ^ i / i ! ≤
        ∑ i ∈ Finset.Icc 1 P.q, h k i * δ ^ i / i ! :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hjq) fun i hi _ =>
        div_nonneg (mul_nonneg (hor.nonneg hi) (pow_nonneg hδ0.le _)) (by positivity)
    refine hsub.trans (hstop.2.trans ?_)
    have hfact : (j ! : ℝ) ≤ P.q ! := by exact_mod_cast Nat.factorial_le hjq
    have hεj : P.ς * epsMin P.q ε ≤ ε j :=
      (mul_le_of_le_one_left hεmin.le P.ς_le_one).trans (epsMin_le hj)
    have hδq : δ ^ P.q ≤ δ ^ j := pow_le_pow_of_le_one hδ0.le hδ1 hjq
    calc P.ς * epsMin P.q ε * δ ^ P.q / P.q ! / 2 ≤ ε j * δ ^ j / P.q ! / 2 := by
          gcongr
          exact (hrun.eps_mem j hj).1.le
      _ ≤ ε j * δ ^ j / j ! / 2 := by
          gcongr
          exact mul_nonneg (hrun.eps_mem j hj).1.le (pow_nonneg hδ0.le _)
  exact taylorMeasure_le_of_inexact_certificate hor hjq (by simpa using hrun.mem hk) hδ0.le hς
    (hrun.witness k hk j hj).2 (not_lt.1 (hstop.1 j hj)) hs

/-- **Lemma 13.3.3(ii)** of [cartis2022evaluation], accurate data give termination. Assume the
smoothness hypothesis of `Optimization.IsTRqEDARun.ratio_ge`, let $\kappa_\Delta$ be admissible
with $\kappa_{\nabla,\max} = 1$, and let $\kappa_\delta = \kappa_\Delta / 2$. Let $k$ be an
iteration of a TRqEDA run up to and including termination at which (13.3.7) holds at no order.
If
$$h_{k,i} \le \frac{\varsigma^{q+1} \kappa_\delta^q}{4 \, q!} \varepsilon_{\min}^{q+1} \qquad (1
  \le i \le q), \qquad (13.1.37)$$
then (13.3.8) holds, so the method terminates at $k$ (Step 1.4.1) and does not branch to Step 5. -/
theorem IsTRqEDARun.stop_of_pass (hf : LipschitzDerivsAnchored f C A 0 P.q L)
    (hL : ∀ j ≤ P.q, 1 ≤ L j)
    (hXC : X ⊆ C) (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A)
    (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R) {κΔ : ℝ}
    (hκΔ : IsTRKappaDelta P (lipMax L P.q) 1 κΔ)
    (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j)
    (hpass : ∀ j ∈ Finset.Icc 1 P.q, ¬ trqDAFail P ε D Δ dd k j)
    (hh : ∀ i ∈ Finset.Icc 1 P.q, h k i ≤
      P.ς ^ (P.q + 1) * (κΔ / 2) ^ P.q / (4 * P.q !) * epsMin P.q ε ^ (P.q + 1)) :
    edaStopTR P ε D Δ h dd k := by
  refine ⟨hpass, ?_⟩
  have hΔ := (hrun.invariants hk).1.1
  obtain ⟨hδ0, hδ1⟩ := trqDARadius_mem (P := P) hΔ
  have hδm := IsTRqEDARun.delta_ge hf hL hXC hAX hrun hκΔ hk
  set δ := trqDARadius P Δ k
  set em := epsMin P.q ε
  have hεmin := hrun.epsMin_pos
  have hεmin1 := hrun.epsMin_le_one
  have hς := P.ς_pos
  have hς1 := P.ς_le_one
  have hκΔ0 := hκΔ.1
  have hκΔ1 := hκΔ.2.1
  set e := P.ς ^ (P.q + 1) * (κΔ / 2) ^ P.q / (4 * P.q !) * em ^ (P.q + 1)
  have he0 : 0 ≤ e := by positivity
  set m := P.ς * (κΔ / 2) * em
  have hm0 : 0 ≤ m := by positivity
  calc ∑ i ∈ Finset.Icc 1 P.q, h k i * δ ^ i / i ! ≤ ∑ i ∈ Finset.Icc 1 P.q, e * (δ ^ i / i !) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (hh i hi) (by positivity)
    _ = e * ∑ i ∈ Finset.Icc 1 P.q, δ ^ i / i ! := by rw [Finset.mul_sum]
    _ ≤ e * 2 := mul_le_mul_of_nonneg_left
        ((sum_pow_div_factorial_le_two_mul hδ0.le hδ1 _).trans (by linarith)) he0
    _ = P.ς * em * m ^ P.q / (2 * P.q !) := by simp only [e, m]; ring
    _ ≤ P.ς * em * δ ^ P.q / (2 * P.q !) := by gcongr
    _ = P.ς * em * δ ^ P.q / P.q ! / 2 := by ring

/-- **The number of accuracy-improving iterations of TRqEDA with a feasible set**, from the proof of
Theorem 13.3.4 of [cartis2022evaluation]. Assume the smoothness hypothesis of
`Optimization.IsTRqEDARun.ratio_ge` and let $\kappa_\Delta$ be admissible with
$\kappa_{\nabla,\max} = 1$. If the run has not terminated at any iteration $j \le k$, then
$$|\mathcal{A}_k| \le \frac{q(q+1)}{|\log \gamma_h|} |\log \varepsilon_{\min}| +
  \frac{|\log(\kappa_{\mathrm{acc}} / \kappa_h)|}{|\log \gamma_h|} + 1,$$
where $\mathcal{A}_k$ is the set of accuracy-improving iterations among $0, \dots, k$ and
$\kappa_{\mathrm{acc}}$ is `Optimization.trKappaAcc` with $\bar L_f = L_f + \kappa_h$ and
$\kappa_{\nabla,\max} = 1$. -/
theorem IsTRqEDARun.card_acc_le (hf : LipschitzDerivsAnchored f C A 0 P.q L)
    (hL : ∀ j ≤ P.q, 1 ≤ L j)
    (hXC : X ⊆ C) (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A)
    (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R) {κΔ : ℝ}
    (hκΔ : IsTRKappaDelta P (lipMax L P.q) 1 κΔ) {k : ℕ}
    (hk : ∀ j ≤ k, ¬ edaStopTR P ε D Δ h dd j) :
    ((successSet acc k).card : ℝ) ≤
      P.q * (P.q + 1) / |Real.log P.γh| * |Real.log (epsMin P.q ε)| +
        |Real.log (trKappaAcc P κΔ (lipMax L P.q + P.κh) 1 / P.κh)| / |Real.log P.γh| + 1 := by
  have hκΔ'' := hκΔ
  have hκΔ0 := hκΔ.1
  have hκΔ1 := hκΔ.2.1
  have hq := P.one_le_q
  set stop := edaStopTR P ε D Δ h dd
  set em := epsMin P.q ε with hem
  have hεmin : 0 < em := hrun.epsMin_pos
  have hεmin1 : em ≤ 1 := hrun.epsMin_le_one
  have hς := P.ς_pos
  set Lf := lipMax L P.q
  set Lb := Lf + P.κh
  have hLb1 : 1 ≤ Lb := by have := one_le_lipMax hL; have := P.kappaH_pos; linarith
  have hLb : 0 < Lb := by linarith
  set κacc := trKappaAcc P κΔ Lb 1
  have hκacc : 0 < κacc := trKappaAcc_pos hκΔ0 hLb zero_le_one
  have hlogh : 0 < |Real.log P.γh| := abs_pos.2 (Real.log_neg P.γh_pos P.γh_lt_one).ne
  set NA := P.q * (P.q + 1) / |Real.log P.γh| * |Real.log em| +
    |Real.log (κacc / P.κh)| / |Real.log P.γh| + 1 with hNA_def
  have hNA0 : 0 ≤ NA := by positivity
  have hpowq : em ^ (P.q * (P.q + 1)) ≤ em ^ (P.q + 1) :=
    pow_le_pow_of_le_one hεmin.le hεmin1 (by nlinarith)
  have h := card_accuracyImproving_le_of_pow (acc := acc) (hmax := fun j => ordMax P.q (h j))
    (N := P.q * (P.q + 1)) (k := k) P.γh_pos P.γh_lt_one P.kappaH_pos hκacc hεmin
    ((ordMax_le_iff hq).2 fun i hi => by rw [hrun.h_zero]; exact P.h₀_le i hi)
    (fun j hj ha => by
      rw [show h (j + 1) = fun i => P.γh * h j i from
        funext ((hrun.step fun i hi => hk i (hi.trans hj)).h_acc ha),
        ordMax_mul hq P.γh_pos.le])
    (fun j hj ha => by rw [(hrun.step fun i hi => hk i (hi.trans hj)).h_trial ha])
    (fun j hj ha => by
      have hjs : ∀ i ≤ j, ¬ stop i := fun i hi => hk i (hi.trans hj)
      have hjlt : ∀ i < j, ¬ stop i := fun i hi => hjs i hi.le
      by_contra hcon
      push Not at hcon
      have hhi : ∀ i ∈ Finset.Icc 1 P.q, h j i ≤ κacc * em ^ (P.q * (P.q + 1)) :=
        fun i hi => (le_ordMax hi).trans hcon
      by_cases hfail : ∃ i ∈ Finset.Icc 1 P.q, trqDAFail P ε D Δ dd j i
      · refine (((hrun.step hjs).step2 hfail).not_acc_of_le (Lb := Lb)
          (hrun.invariants hjlt).1.1 hLb1 (fun i hi => hrun.norm_D_le hf hL hAX hjlt hi)
          (by positivity) (by linarith) hrun.eps_mem
          (IsTRqEDARun.delta_ge hf hL hXC hAX hrun hκΔ'' hjlt)
          fun i hi => (hhi i hi).trans ?_) ha
        exact mul_le_mul_of_nonneg_right trKappaAcc_le (by positivity)
      · push Not at hfail
        refine hjs j le_rfl
          (IsTRqEDARun.stop_of_pass hf hL hXC hAX hrun hκΔ'' hjlt hfail fun i hi => ?_)
        calc h j i ≤ κacc * em ^ (P.q * (P.q + 1)) := hhi i hi
          _ = 1 * κacc * em ^ (P.q * (P.q + 1)) := by ring
          _ ≤ P.ς ^ (P.q + 1) * (κΔ / 2) ^ P.q / (4 * P.q !) * em ^ (P.q + 1) :=
              mul_le_mul (mul_trKappaAcc_le hκΔ0 zero_le_one) hpowq (by positivity)
                (by positivity))
  calc ((successSet acc k).card : ℝ)
      ≤ (((P.q * (P.q + 1) : ℕ) : ℝ) * |Real.log em| + |Real.log (κacc / P.κh)|) /
          |Real.log P.γh| + 1 := h
    _ = NA := by rw [hNA_def]; push_cast; ring

/-- **Theorem 13.3.4** of [cartis2022evaluation], the evaluation complexity of TRqEDA. Assume the
smoothness hypothesis of `Optimization.IsTRqEDARun.ratio_ge` and assumption f.Bb,
$f(y) \ge f_{\mathrm{low}}$ for $y \in X$. Let $\kappa_\Delta$ be admissible with
$\kappa_{\nabla,\max} = 1$, and $\kappa_\delta = \kappa_\Delta / 2$. Then every TRqEDA run
terminates at some first iteration $k_\varepsilon$, and $x_{k_\varepsilon}$ is an
$(\varepsilon, \delta_\varepsilon)$-approximate $q$-th order minimizer on $X$ with
$\delta_\varepsilon = \min(\Delta_{k_\varepsilon}, \vartheta) \in (0, 1]$. Up to $k_\varepsilon$
the method makes at most
$$2 \kappa^A \frac{f(x_0) - f_{\mathrm{low}}}{\varepsilon_{\min}^{q+1}} + 2 \kappa^B |\log
  \varepsilon_{\min}| + 2 \kappa^C$$
inexact function evaluations and at most
$$\kappa^A \frac{f(x_0) - f_{\mathrm{low}}}{\varepsilon_{\min}^{q+1}} + \kappa^E |\log
  \varepsilon_{\min}| + \kappa^F + 2$$
derivative estimates, with the constants of Theorem 13.1.8
(`Optimization.IsTRqIDARun.complexity`) for $\kappa_{\nabla,\max} = 1$, and
$\kappa_{\mathrm{acc}}$ is `Optimization.trKappaAcc` with $\bar L_f = L_f + \kappa_h$ and
$\kappa_{\nabla,\max} = 1$.

The function evaluations are counted by `Optimization.edaFunEvalCount`, and the derivative
estimates by `Optimization.derivEvalCount` of the successful and the accuracy-improving
iterations. -/
theorem IsTRqEDARun.complexity (hf : LipschitzDerivsAnchored f C A 0 P.q L)
    (hL : ∀ j ≤ P.q, 1 ≤ L j)
    (hXC : X ⊆ C) (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A) {flow : ℝ}
    (hb : ∀ y ∈ X, flow ≤ f y)
    (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R) {κΔ : ℝ}
    (hκΔ : IsTRKappaDelta P (lipMax L P.q) 1 κΔ) :
    ∃ kε, IsFirstHit (edaStopTR P ε D Δ h dd) kε ∧
      IsEpsDeltaApprox (ftaylorSeries ℝ f (x kε)) {e | x kε + e ∈ X} P.q ε
        (fun _ => trqDARadius P Δ kε) ∧
      0 < trqDARadius P Δ kε ∧ trqDARadius P Δ kε ≤ 1 ∧
      (edaFunEvalCount acc R kε : ℝ) ≤
        2 * (trKappaS P κΔ * (1 + Real.log P.γ₃ / |Real.log P.γ₂|) * (f x₀ - flow) /
            epsMin P.q ε ^ (P.q + 1)) +
          2 * (1 / |Real.log P.γ₂| * |Real.log (epsMin P.q ε)|) +
          2 * (|Real.log (P.ς * (κΔ / 2) / P.Δ₀)| / |Real.log P.γ₂| + 1) ∧
      (derivEvalCount (fun i => acc i ∨ (¬ acc i ∧
          P.η₁ ≤ edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i)) i)) kε : ℝ) ≤
        trKappaS P κΔ * (1 + Real.log P.γ₃ / |Real.log P.γ₂|) * (f x₀ - flow) /
            epsMin P.q ε ^ (P.q + 1) +
          P.q * (P.q + 1) / |Real.log P.γh| * |Real.log (epsMin P.q ε)| +
          |Real.log (trKappaAcc P κΔ (lipMax L P.q + P.κh) 1 / P.κh)| /
            |Real.log P.γh| + 2 := by
  have hκΔ'' := hκΔ
  obtain ⟨hκΔ0, hκΔ1, hκΔ'⟩ := hκΔ
  have hq := P.one_le_q
  set stop := edaStopTR P ε D Δ h dd
  set ρ := edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i))
  set em := epsMin P.q ε with hem
  have hεmin : 0 < em := hrun.epsMin_pos
  have hεmin1 : em ≤ 1 := hrun.epsMin_le_one
  have hς := P.ς_pos
  have hη := P.η₁_pos
  set Lf := lipMax L P.q
  set Lb := Lf + P.κh
  have hLb1 : 1 ≤ Lb := by have := one_le_lipMax hL; have := P.kappaH_pos; linarith
  have hLb : 0 < Lb := by linarith
  have hf0 : 0 ≤ f x₀ - flow := sub_nonneg.2 (hb x₀ hrun.x₀_mem)
  -- successful iterations
  set c := P.η₁ * (P.ς * (κΔ / 2)) ^ (P.q + 1) / (2 * P.q !) * em ^ (P.q + 1) with hc_def
  have hc : 0 < c := by positivity
  set NS := trKappaS P κΔ * (f x₀ - flow) / em ^ (P.q + 1) with hNS_def
  have hNS : NS = (f x₀ - flow) / c := by
    rw [hNS_def, hc_def, trKappaS, eq_div_iff (by positivity)]
    field_simp
  have hNS0 : 0 ≤ NS := by rw [hNS]; positivity
  have hSk : ∀ k, (∀ j ≤ k, ¬ stop j) →
      ((successSet (fun i => ¬ acc i ∧ P.η₁ ≤ ρ i) k).card : ℝ) ≤ NS := by
    intro k hk
    rw [hNS, ← hrun.x_zero]
    exact card_successSet_le_div_of_decrease («φ» := fun i => f (x i)) hc
      (fun j hj hs => by rw [(hrun.step fun i hi => hk i (hi.trans hj)).iterate_succ_eq hs])
      (fun j hj hs =>
        (IsTRqEDARun.decrease_ge hf hL hXC hAX hrun hκΔ'' (fun i hi => hk i (hi.trans hj))
          hs.1).2 hs.2)
      (hb _ (hrun.mem fun j hj => hk j (Nat.lt_succ_iff.1 hj)))
  -- trial iterations
  have hlog2 : 0 < |Real.log P.γ₂| := abs_pos.2 (Real.log_neg P.γ₂_pos P.γ₂_lt_one).ne
  set A' := 1 + Real.log P.γ₃ / |Real.log P.γ₂| with hA'
  have hA'1 : 1 ≤ A' := by
    have := Real.log_nonneg P.one_le_γ₃; rw [hA']; have := div_nonneg this hlog2.le; linarith
  set NT := trKappaS P κΔ * A' * (f x₀ - flow) / em ^ (P.q + 1) +
    1 / |Real.log P.γ₂| * |Real.log em| + |Real.log (P.ς * (κΔ / 2) / P.Δ₀)| /
      |Real.log P.γ₂| with hNT_def
  have hNT0 : 0 ≤ NT := by
    have : 0 ≤ trKappaS P κΔ := by unfold trKappaS; positivity
    positivity
  have hTk : ∀ k, (∀ j ≤ k, ¬ stop j) → ((successSet (fun i => ¬ acc i) k).card : ℝ) ≤ NT := by
    intro k hk
    have hΔmin : P.ς * (κΔ / 2) * em ≤ Δ (k + 1) :=
      (IsTRqEDARun.delta_ge hf hL hXC hAX hrun hκΔ'' fun j hj => hk j (Nat.lt_succ_iff.1 hj)).trans
        (min_le_left _ _)
    have h1 := trqDA_card_trial_le (fun i hi => hrun.step fun j hj => hk j (hj.trans hi))
      hrun.Δ_zero (by positivity) hΔmin
    have hlog : |Real.log (P.ς * (κΔ / 2) * em / P.Δ₀)| ≤
        |Real.log em| + |Real.log (P.ς * (κΔ / 2) / P.Δ₀)| := by
      have hpos : 0 < P.ς * (κΔ / 2) / P.Δ₀ := by have := P.Δ₀_pos; positivity
      rw [show P.ς * (κΔ / 2) * em / P.Δ₀ = em * (P.ς * (κΔ / 2) / P.Δ₀) by ring,
        Real.log_mul hεmin.ne' hpos.ne']
      exact abs_add_le _ _
    have h2 := mul_le_mul_of_nonneg_right (hSk k hk) (zero_le_one.trans hA'1)
    calc ((successSet (fun i => ¬ acc i) k).card : ℝ)
        ≤ _ := h1
      _ ≤ NS * A' + (|Real.log em| + |Real.log (P.ς * (κΔ / 2) / P.Δ₀)|) /
            |Real.log P.γ₂| := add_le_add h2 (div_le_div_of_nonneg_right hlog hlog2.le)
      _ = NT := by rw [hNT_def, hNS_def]; ring
  -- accuracy-improving iterations
  set κacc := trKappaAcc P κΔ Lb 1
  set NA := P.q * (P.q + 1) / |Real.log P.γh| * |Real.log em| +
    |Real.log (κacc / P.κh)| / |Real.log P.γh| + 1 with hNA_def
  have hNA0 : 0 ≤ NA := by positivity
  have hAk : ∀ k, (∀ j ≤ k, ¬ stop j) → ((successSet acc k).card : ℝ) ≤ NA :=
    fun k hk => IsTRqEDARun.card_acc_le hf hL hXC hAX hrun hκΔ'' hk
  -- conclusion
  obtain ⟨kε, hkε, -, hT, hA⟩ := exists_firstHit_le_of_dynamicAccuracy hNT0 hNA0 hTk hAk
  have hS := derivEvalCount_le_of_isFirstHit hNS0 hkε hSk
  have hor : (derivEvalCount (fun i => acc i ∨ (¬ acc i ∧ P.η₁ ≤ ρ i)) kε : ℝ) + 1 ≤
      derivEvalCount acc kε + derivEvalCount (fun i => ¬ acc i ∧ P.η₁ ≤ ρ i) kε := by
    exact_mod_cast derivEvalCount_or_add_one_le _ _ kε
  have hNSA : NS ≤ trKappaS P κΔ * A' * (f x₀ - flow) / em ^ (P.q + 1) := by
    have : trKappaS P κΔ * A' * (f x₀ - flow) / em ^ (P.q + 1) = A' * NS := by
      rw [hNS_def]; ring
    rw [this]
    exact le_mul_of_one_le_left hNS0 hA'1
  have hklt : ∀ j < kε, ¬ stop j := fun j hj => hkε.not_test_of_lt hj
  have hΔ := (hrun.invariants hklt).1.1
  refine ⟨kε, hkε, IsTRqEDARun.isEpsDeltaApprox_of_stop hrun hklt hkε.test, (trqDARadius_mem hΔ).1,
    (trqDARadius_mem hΔ).2,
    ?_, ?_⟩
  · have := edaFunEvalCount_le acc R kε
    calc (edaFunEvalCount acc R kε : ℝ) ≤ 2 * ((derivEvalCount (fun i => ¬ acc i) kε : ℝ) - 1) :=
          this
      _ ≤ 2 * NT := by linarith
      _ ≤ _ := by rw [hNT_def]; nlinarith
  · calc _ ≤ (NA + 1) + (NS + 1) - 1 := by linarith
      _ ≤ trKappaS P κΔ * A' * (f x₀ - flow) / em ^ (P.q + 1) + NA + 1 := by linarith
      _ = _ := by rw [hNA_def]; ring

end TRqEDA

section Iterations

variable {f : E → ℝ} {X C A X₀ : Set E} {P : TRqIDAParams} {ε : ℕ → ℝ} {x₀ : E} {x : ℕ → E}
  {Δ : ℕ → ℝ} {h : ℕ → ℕ → ℝ} {D : ℕ → FormalMultilinearSeries ℝ E ℝ} {dd : ℕ → ℕ → E}
  {jk : ℕ → ℕ} {s : ℕ → E} {acc : ℕ → Prop} {fx fxs h₀ : ℕ → ℝ} {R : ℕ → Prop}
  {L B : ℕ → ℝ} {κΔ : ℝ}

/-- **Lemma 14.2.3** of [cartis2022evaluation] for TRqEDA, counting the iterations of a run. Assume
the smoothness hypothesis of `Optimization.IsTRqEDARun.ratio_ge` and let $\kappa_\Delta$ be
admissible with $\kappa_{\nabla,\max} = 1$. Then every iteration $k$ of a TRqEDA run up to and
including termination satisfies
$$k \le \kappa_{\mathrm{uns}} |\mathcal{S}_k| + \kappa_{\mathrm{unc}}, \qquad (14.2.13)$$
where $\mathcal{S}_k$ is the set of successful iterations among $0, \dots, k$,
$\kappa_{\mathrm{uns}} = 1 + \log \gamma_3 / |\log \gamma_2|$, and $\kappa_{\mathrm{unc}} =
|\log(\varsigma \kappa_\delta \varepsilon_{\min} / \Delta_0)| / |\log \gamma_2| +
N_{\mathcal{A}}$ with
$$N_{\mathcal{A}} = \frac{q(q+1)}{|\log \gamma_h|} |\log \varepsilon_{\min}| +
  \frac{|\log(\kappa_{\mathrm{acc}} / \kappa_h)|}{|\log \gamma_h|} + 1.$$
-/
theorem IsTRqEDARun.le_card_succ (hf : LipschitzDerivsAnchored f C A 0 P.q L)
    (hL : ∀ j ≤ P.q, 1 ≤ L j)
    (hXC : X ⊆ C) (hAX : ∀ y ∈ X, f y ≤ f x₀ → y ∈ A)
    (hrun : IsTRqEDARun f X P ε x₀ x Δ h D dd jk s acc fx fxs h₀ R)
    (hκΔ : IsTRKappaDelta P (lipMax L P.q) 1 κΔ) {k : ℕ}
    (hk : ∀ j < k, ¬ edaStopTR P ε D Δ h dd j) :
    (k : ℝ) ≤ (successSet (fun i => ¬ acc i ∧
          P.η₁ ≤ edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i)) i) k).card *
        (1 + Real.log P.γ₃ / |Real.log P.γ₂|) +
      (|Real.log (P.ς * (κΔ / 2) * epsMin P.q ε / P.Δ₀)| / |Real.log P.γ₂| +
        (P.q * (P.q + 1) / |Real.log P.γh| * |Real.log (epsMin P.q ε)| +
          |Real.log (trKappaAcc P κΔ (lipMax L P.q + P.κh) 1 / P.κh)| / |Real.log P.γh| + 1)) := by
  have hc : 0 ≤ 1 + Real.log P.γ₃ / |Real.log P.γ₂| :=
    add_nonneg zero_le_one (div_nonneg (Real.log_nonneg P.one_le_γ₃) (abs_nonneg _))
  rcases k with _ | k
  · rw [Nat.cast_zero]; positivity
  have hk' : ∀ j ≤ k, ¬ edaStopTR P ε D Δ h dd j := fun j hj => hk j (Nat.lt_succ_of_le hj)
  have hΔmin : P.ς * (κΔ / 2) * epsMin P.q ε ≤ Δ (k + 1) :=
    (IsTRqEDARun.delta_ge hf hL hXC hAX hrun hκΔ hk).trans (min_le_left _ _)
  have hT := trqDA_card_trial_le (fun i hi => hrun.step fun j hj => hk' j (hj.trans hi)) hrun.Δ_zero
    (mul_pos (mul_pos P.ς_pos (half_pos hκΔ.1)) hrun.epsMin_pos) hΔmin
  have hA := IsTRqEDARun.card_acc_le hf hL hXC hAX hrun hκΔ hk'
  have hsum : ((successSet (fun i => ¬ acc i) k).card : ℝ) + (successSet acc k).card = k + 1 := by
    exact_mod_cast card_trial_add_card_acc acc k
  have hmono : ((successSet (fun i => ¬ acc i ∧
        P.η₁ ≤ edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i)) i) k).card : ℝ) ≤
      (successSet (fun i => ¬ acc i ∧
        P.η₁ ≤ edaRatio fx fxs (fun i => (D i).taylorDecrement (jk i) (s i)) i) (k + 1)).card := by
    exact_mod_cast card_successSet_mono k.le_succ
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hmono hc]

end Iterations

end Optimization
