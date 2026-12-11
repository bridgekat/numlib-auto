/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.MultivariateTaylor.Remainder
import Numlib.Optimization.ModelBased.PreRejection
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section03

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, §4.4–§4.5: rejecting directionally transient minimizers

§4.4 of [cartis2026efficient] classifies a trial step $s_k$ of AR$p$ by the Taylor expansion along
the ray through it, $t_\to(\alpha) = t^p_{x_k}(\alpha s_k / \|s_k\|)$ ((5),
`CartisHauserLiuWelzelZhu.eq_5`): the step is directionally persistent if $\|s_k\|$ is a persistent
regularized minimizer of $t_\to$ (Definition 3), and directionally transient otherwise.
Procedure 4.1 rejects a step without evaluating $f$ when $\nabla f(x_k)^\top s_k \ge 0$ or when
$\|s_k\|$ exceeds the smallest positive root $\bar\alpha$ of two polynomials built from $t_\to$ and
a relaxation $\xi \ge 0$ of the stationarity condition ((26)–(28)). This module states the procedure
and its properties, the variants AR$p$-Simple$^+$ and AR$p$-Interp$^+$ of Table 1 with Remark 3,
Remarks 4 and 5, and the example of Figure 8b. The proofs specialize
`Numlib.Optimization.ModelBased.PreRejection` and
`Numlib.Optimization.Subproblem.MinimizerCurve.Univariate`.

## Main definitions

* §4.4, `CartisHauserLiuWelzelZhu.directionally_persistent`: directional persistence of a step.
* §4.4 as printed, `CartisHauserLiuWelzelZhu.transient_of_not_descent_printed`: every
  non-descent step is directionally transient (false).
* Procedure 4.1, `CartisHauserLiuWelzelZhu.procedure_4_1`: the pre-rejection update around an
  inner updating strategy, with the relaxation $\xi$ of line 5
  (`CartisHauserLiuWelzelZhu.procedure_4_1_xi`) and the bound $\bar\alpha$ of line 7
  (`CartisHauserLiuWelzelZhu.procedure_4_1_bound`).
* Table 1, `CartisHauserLiuWelzelZhu.ARpSimplePlus`: AR$p$-Simple$^+$.
* Remark 3, `CartisHauserLiuWelzelZhu.remark_3`: Procedure 4.1 around Procedure 3.2 with the
  constraint $\alpha \le \bar\alpha$.
* Table 1, `CartisHauserLiuWelzelZhu.ARpInterpPlus`: AR$p$-Interp$^+$.

## Main results

* §4.4, `CartisHauserLiuWelzelZhu.transient_of_not_descent_counterexample`: the printed claim
  fails for $f(x) = -x^2/2$, $x_k = 0$, $p = 3$, $s_k = 1$.
* §4.4, `CartisHauserLiuWelzelZhu.transient_of_ascent`: a step with
  $\nabla f(x_k)^\top s_k > 0$ is directionally transient.
* (26)–(27), `CartisHauserLiuWelzelZhu.eq_26_27`: the relaxed conditions on $(\alpha, \sigma)$;
  `CartisHauserLiuWelzelZhu.eq_27_of_accepts`: they hold along an accepted step.
* (28), `CartisHauserLiuWelzelZhu.eq_28`: $m_{\to,\sigma_k}'(\|s_k\|) = \nabla m_k(s_k)^\top
  (s_k/\|s_k\|) \le \|\nabla m_k(s_k)\|$, so $\xi \le \varepsilon_{\mathrm{sub}}$ under (TC.a)
  and $\xi \le \theta\|s_k\|^p$ under (TC.r).
* §4.4, `CartisHauserLiuWelzelZhu.procedure_4_1_exact`: with $\xi = 0$ the test agrees with
  directional persistence away from $\bar\alpha$.
* Figure 8, `CartisHauserLiuWelzelZhu.procedure_4_1_mono`: a larger $\xi$ accepts more steps.
* Figure 8b, `CartisHauserLiuWelzelZhu.figure_8b`: for $t_\to = -5\alpha + 12\alpha^2 -
  10\alpha^3$ and $p = 3$, the relaxed conditions (27) hold for every $\alpha > 0$ iff
  $\xi \ge 7/5$; the bound of line 7 is $\bar\alpha = \infty$ iff $\xi > 7/5$, and
  $\bar\alpha = 4/5$ at $\xi = 7/5$.
* Remark 4, `CartisHauserLiuWelzelZhu.remark_4`: a model decrease implies
  $\delta^{\mathrm{pred}}_k > \frac{\sigma_k}{p+1}\|s_k\|^{p+1}$.
* Remark 5, `CartisHauserLiuWelzelZhu.remark_5`: the model overestimates $f$ for
  $\sigma \ge L_p/p!$.

## Conventions

* An updating strategy is a relation `U x σ s x' σ'` between the data $(x_k, \sigma_k, s_k)$ of an
  iteration and $(x_{k+1}, \sigma_{k+1})$, as in `CartisHauserLiuWelzelZhu.algorithm_1_1`.
* The bound $\bar\alpha$ is an element of `WithTop ℝ`, with `⊤` for $\bar\alpha = \infty$.

## Deviations from the source

* **§4.4, directional transience of non-descent steps** (correction). The text calls every step
  with $\nabla f(x_k)^\top s_k \ge 0$ directionally transient. This holds for $> 0$ and fails for
  $= 0$, so line 1 of Procedure 4.1 can reject directionally persistent steps. See
  `CartisHauserLiuWelzelZhu.transient_of_not_descent_counterexample` and
  `CartisHauserLiuWelzelZhu.transient_of_ascent`.
* **Procedure 4.1** (reading). Lines 1–3 end the procedure, and the factor $\gamma_2$ is a
  parameter; AR$p$-Simple$^+$ and AR$p$-Interp$^+$ use the $\gamma_2$ of the inner update. See
  `CartisHauserLiuWelzelZhu.procedure_4_1`.
* **Figure 8b** (reading). "At $\xi = 1.4$, $\bar\alpha$ becomes $+\infty$" is read as: the
  relaxed conditions (27) hold on all of $(0, \infty)$ for $\xi \ge 1.4$, which is true. At
  $\xi = 1.4$ the second polynomial $30(\alpha - 4/5)^2$ has the double root $4/5$, so the smallest
  positive root of line 6 of Procedure 4.1, taken literally, gives $\bar\alpha = 4/5$ there, and
  $\bar\alpha = \infty$ only for $\xi > 1.4$. See `CartisHauserLiuWelzelZhu.figure_8b`.
* **Remark 5** (generalization). The model overestimates $f$ already for $\sigma \ge L_p/p!$; the
  printed threshold $\frac{p+1}{p!}L_p$ is larger when $L_p \ge 0$. See
  `CartisHauserLiuWelzelZhu.remark_5`.

## Not formalized

* **§4.5, Figures 9–10 and the performance statements of Remarks 4 and 5.** Numerical
  observations.
* **Figures 8a, 8c and 8d.** Illustrations without a precise claim; the polynomial of 8c–8d is
  not specified.
* **Remark 5, "selecting any local minimizer retains the optimal complexity".** A result of
  another paper.
-/

open Set Polynomial
open scoped Nat ContDiff

noncomputable section

namespace CartisHauserLiuWelzelZhu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {p : ℕ} {x s : E} {σ : ℝ}

/-! ### Directional persistence -/

/-- **§4.4** of [cartis2026efficient], directional persistence. Let $f : E \to \mathbb{R}$,
$p \in \mathbb{N}$ and $x_k, s_k \in E$ with $s_k \ne 0$. The step $s_k$ is **directionally
persistent** if $\alpha = \|s_k\|$ is a persistent regularized minimizer (Definition 3) of the
Taylor expansion along the ray
$$t_\to(\alpha) = t^p_{x_k}(\alpha s_k / \|s_k\|)$$
of (5), and **directionally transient** otherwise.

It is `Optimization.IsDirectionallyPersistent` for the jet `ftaylorSeries ℝ f x_k`; the polynomial
$t_\to$ is `CartisHauserLiuWelzelZhu.eq_5 f p x_k s_k`
(`CartisHauserLiuWelzelZhu.directionally_persistent_iff`). -/
def directionally_persistent (f : E → ℝ) (p : ℕ) (x s : E) : Prop :=
  Optimization.IsDirectionallyPersistent (ftaylorSeries ℝ f x) p s

/-- Directional persistence of $s$ means that $\|s\|$ is a persistent regularized minimizer of
$t_\to$ = `CartisHauserLiuWelzelZhu.eq_5 f p x s`. -/
theorem directionally_persistent_iff :
    directionally_persistent f p x s ↔
      Subproblem.IsPersistentRegularizedMinimizer (fun α => (eq_5 f p x s).eval α) p ‖s‖ :=
  Iff.rfl

/-- The first-order term of the jet of $f$ at $x$ is the derivative:
$\nabla^1 f(x)[s] = \nabla f(x)^\top s$. -/
theorem ftaylorSeries_one_apply (f : E → ℝ) (x s : E) :
    ftaylorSeries ℝ f x 1 (fun _ => s) = fderiv ℝ f x s :=
  iteratedFDeriv_one_apply _

/-- Let $p \ge 1$ and $s \ne 0$ with $\nabla f(x)^\top s < 0$. Then the Taylor expansion along the
ray has $t_\to'(0) = \nabla f(x)^\top s / \|s\| < 0$. -/
theorem eval_derivative_eq_5_zero_neg (hp : 1 ≤ p) (hs : s ≠ 0) (h : fderiv ℝ f x s < 0) :
    (derivative (eq_5 f p x s)).eval 0 < 0 :=
  Optimization.eval_derivative_taylorRayPoly_inv_smul_zero_neg _ hp hs
    (by rwa [ftaylorSeries_one_apply])

/-- **§4.4** of [cartis2026efficient], as printed: "a step is automatically directionally
transient if it is not a descent direction". For every $f : E \to \mathbb{R}$ of class
$C^\infty$, $p \ge 1$, $x_k \in E$ and $s_k \ne 0$ with $\nabla f(x_k)^\top s_k \ge 0$, the step
$s_k$ is directionally transient.

**Correction.** This proposition is false for $E = \mathbb{R}$
(`CartisHauserLiuWelzelZhu.transient_of_not_descent_counterexample`): the case
$\nabla f(x_k)^\top s_k = 0$ fails. The case $\nabla f(x_k)^\top s_k > 0$ holds,
`CartisHauserLiuWelzelZhu.transient_of_ascent`. -/
def transient_of_not_descent_printed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Prop :=
  ∀ (f : E → ℝ) (p : ℕ) (x s : E), ContDiff ℝ ∞ f → 1 ≤ p → s ≠ 0 → 0 ≤ fderiv ℝ f x s →
    ¬ directionally_persistent f p x s

/-- The derivative of $-x^2/2$. -/
private theorem deriv_negHalfSq : deriv (fun x : ℝ => -x ^ 2 / 2) = fun x => -x := by
  funext x
  have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    convert (hasDerivAt_pow 2 x).neg.div_const 2 using 1
    norm_num
    ring
  exact h.deriv

/-- The iterated derivatives of $-x^2/2$ at $0$. -/
private theorem iteratedDeriv_negHalfSq :
    iteratedDeriv 1 (fun x : ℝ => -x ^ 2 / 2) 0 = 0 ∧
      iteratedDeriv 2 (fun x : ℝ => -x ^ 2 / 2) 0 = -1 ∧
      iteratedDeriv 3 (fun x : ℝ => -x ^ 2 / 2) 0 = 0 := by
  have h2 : iteratedDeriv 2 (fun x : ℝ => -x ^ 2 / 2) = fun _ => -1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_negHalfSq]
    funext x
    simp
  refine ⟨by simp, by rw [h2], ?_⟩
  rw [iteratedDeriv_succ, h2]
  simp

/-- The Taylor expansion of order $3$ of $-x^2/2$ at $0$ is $-s^2/2$. -/
private theorem eq_1_negHalfSq : eq_1 (fun x : ℝ => -x ^ 2 / 2) 3 0 = fun s => -s ^ 2 / 2 := by
  obtain ⟨h1, h2, h3⟩ := iteratedDeriv_negHalfSq
  funext s
  simp only [eq_1, FormalMultilinearSeries.taylorSum_def, Finset.sum_range_succ,
    Finset.sum_range_zero, ftaylorSeries, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, iteratedDeriv_zero, h1, h2, h3,
    smul_eq_mul]
  norm_num
  ring

/-- For $\sigma > 0$ the point $\sigma^{-1/2}$ is a global minimizer of
$-\alpha^2/2 + \frac{\sigma}{4}|\alpha|^4$. -/
private theorem isMinOn_regularized_negHalfSq (hσ : 0 < σ) :
    IsMinOn (Subproblem.regularized (fun α : ℝ => -α ^ 2 / 2) 3 σ) univ (√σ)⁻¹ := by
  intro α _
  simp only [mem_ofPred_eq, Subproblem.regularized_def, Real.norm_eq_abs]
  have h4 : ∀ a : ℝ, |a| ^ (3 + 1) = (a ^ 2) ^ 2 := fun a => by
    rw [show (3 + 1 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
  rw [h4, h4, inv_pow, Real.sq_sqrt hσ.le]
  have key : (-α ^ 2 / 2 + σ / (3 + 1) * (α ^ 2) ^ 2) - (-σ⁻¹ / 2 + σ / (3 + 1) * σ⁻¹ ^ 2) =
      (σ * α ^ 2 - 1) ^ 2 / (4 * σ) := by
    field_simp
    ring
  have : 0 ≤ (σ * α ^ 2 - 1) ^ 2 / (4 * σ) := by positivity
  push_cast at key ⊢
  linarith

/-- **§4.4** of [cartis2026efficient], the example refuting the printed claim. Let
$f(x) = -x^2/2$ on $\mathbb{R}$, $x_k = 0$, $p = 3$ and $s_k = 1$. Then
$\nabla f(x_k)^\top s_k = 0$, the step $s_k$ is directionally persistent, and $s_k$ is a global
minimizer of the model $m^3_{0,1}(s) = -s^2/2 + |s|^4/4$.

Here $t_\to(\alpha) = -\alpha^2/2$, and for every $\sigma > 0$ the point $\sigma^{-1/2}$ is a global
minimizer of $-\alpha^2/2 + \frac{\sigma}{4}|\alpha|^4$, since the difference of the values is
$\frac{\sigma}{4}(\alpha^2 - 1/\sigma)^2$. So $\sigma \mapsto \sigma^{-1/2}$ on $(0, \infty)$ is a
persistent minimizer curve through $\alpha = 1$
(`Subproblem.isPersistentRegularizedMinimizer_of_mem_image`). -/
theorem transient_of_not_descent_example :
    fderiv ℝ (fun x : ℝ => -x ^ 2 / 2) 0 1 = 0 ∧
      directionally_persistent (fun x : ℝ => -x ^ 2 / 2) 3 0 1 ∧
      IsMinOn (eq_2 (fun x : ℝ => -x ^ 2 / 2) 3 0 1) univ 1 := by
  have hmin : IsMinOn (eq_2 (fun x : ℝ => -x ^ 2 / 2) 3 0 1) univ 1 := by
    have := isMinOn_regularized_negHalfSq (σ := 1) one_pos
    rwa [Real.sqrt_one, inv_one, ← eq_1_negHalfSq] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_apply_one_eq_deriv, deriv_negHalfSq]
    simp
  · rw [directionally_persistent_iff]
    have hT : (fun α => (eq_5 (fun x : ℝ => -x ^ 2 / 2) 3 0 1).eval α) = fun α => -α ^ 2 / 2 := by
      funext α
      rw [eq_5, FormalMultilinearSeries.eval_taylorRayPoly, norm_one, inv_one, one_smul,
        smul_eq_mul, mul_one, ← eq_1, eq_1_negHalfSq]
    rw [hT, norm_one]
    have hcurve : Subproblem.IsMinimizerCurve (fun α : ℝ => -α ^ 2 / 2) 3 (Ioi 0)
        (fun σ => (√σ)⁻¹) :=
      { nonempty := nonempty_Ioi
        ordConnected := ordConnected_Ioi
        subset_Ici := Ioi_subset_Ici_self
        continuousOn := Real.continuous_sqrt.continuousOn.inv₀
          fun σ hσ => (Real.sqrt_pos.2 hσ).ne'
        isLocalMin := fun σ hσ =>
          (isMinOn_regularized_negHalfSq hσ).isLocalMin Filter.univ_mem }
    have := Subproblem.isPersistentRegularizedMinimizer_of_mem_image hcurve ⟨0, subset_rfl⟩
      (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.2 one_pos) one_pos
    simpa using this
  · exact hmin

/-- **§4.4** of [cartis2026efficient], the printed claim
`CartisHauserLiuWelzelZhu.transient_of_not_descent_printed` is false on $\mathbb{R}$: for
$f(x) = -x^2/2$, $x_k = 0$, $p = 3$ and $s_k = 1$ the step is not a descent direction
($\nabla f(0)s_k = 0$) and is directionally persistent
(`CartisHauserLiuWelzelZhu.transient_of_not_descent_example`). -/
theorem transient_of_not_descent_counterexample : ¬ transient_of_not_descent_printed ℝ := by
  intro h
  obtain ⟨hd, hP, -⟩ := transient_of_not_descent_example
  exact h _ 3 0 1 ((contDiff_id.pow 2).neg.div_const 2) (by norm_num) one_ne_zero hd.ge hP

/-- **§4.4** of [cartis2026efficient], corrected: an ascent step is directionally transient. Let
$f : E \to \mathbb{R}$, $p \ge 1$ and $x_k, s_k \in E$ with $\nabla f(x_k)^\top s_k > 0$. Then $s_k$
is directionally transient.

**Correction.** The source claims this for $\nabla f(x_k)^\top s_k \ge 0$, which is false
(`CartisHauserLiuWelzelZhu.transient_of_not_descent_counterexample`).

No smoothness of $f$ is needed: the jet is `ftaylorSeries ℝ f x_k`, and its first term is
`fderiv ℝ f x_k`. The hypothesis forces $s_k \ne 0$. The proof is
`Optimization.not_isDirectionallyPersistent_of_pos`: with $t_\to'(0) > 0$ every persistent
regularized minimizer of $t_\to$ is negative (Remark 2). -/
theorem transient_of_ascent (hp : 1 ≤ p) (h : 0 < fderiv ℝ f x s) :
    ¬ directionally_persistent f p x s :=
  Optimization.not_isDirectionallyPersistent_of_pos _ hp (by rwa [ftaylorSeries_one_apply])

/-! ### Procedure 4.1 -/

/-- **Procedure 4.1** of [cartis2026efficient], line 5: the relaxation
$$\xi = \max\{0, m_{\to,\sigma_k}'(\|s_k\|)\},$$
where $m_{\to,\sigma}$ is the model along the ray (5), `CartisHauserLiuWelzelZhu.eq_5_model`. -/
def procedure_4_1_xi (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) : ℝ :=
  max 0 ((derivative (eq_5_model f p x s σ)).eval ‖s‖)

/-- **Procedure 4.1** of [cartis2026efficient], line 7: the smallest positive root $\bar\alpha$ of
the root set
$$\mathscr{R} = \{\xi - t_\to'(\alpha) = 0\} \cup
  \{t_\to''(\alpha)\alpha + p(\xi - t_\to'(\alpha)) = 0\}$$
of line 6, with $\xi$ = `CartisHauserLiuWelzelZhu.procedure_4_1_xi`, or $\bar\alpha = \infty$ if
there is no positive root.

The bound is `Optimization.preRejectionBound` for the polynomial $t_\to$, with values in
`WithTop ℝ`, and the root set is `Optimization.relaxedRoots`. If $\mathscr{R}$ has positive
roots but no least one, the value is their infimum; this does not happen when $t_\to'(0) < 0$
(`Optimization.exists_isLeast_relaxedRoots`). -/
def procedure_4_1_bound (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) : WithTop ℝ :=
  Optimization.preRejectionBound (eq_5 f p x s) p (procedure_4_1_xi f p x σ s)

open Classical in
/-- **Procedure 4.1** of [cartis2026efficient] (transient minimizer pre-rejection update), as a
relation between the data $(x_k, \sigma_k, s_k)$ of an iteration and $(x_{k+1}, \sigma_{k+1})$,
with the parameter $\gamma_2$ and an inner updating strategy `U` (line 9):
* if $\nabla f(x_k)^\top s_k \ge 0$, then $x_{k+1} = x_k$ and $\sigma_{k+1} = \gamma_2\sigma_k$;
* otherwise, if $\|s_k\| \le \bar\alpha$ with $\bar\alpha$ of line 7
  (`CartisHauserLiuWelzelZhu.procedure_4_1_bound`), then $(x_{k+1}, \sigma_{k+1})$ is given by
  `U`;
* otherwise $x_{k+1} = x_k$ and $\sigma_{k+1} = \gamma_2\sigma_k$.

**Reading.** In the printed procedure lines 4–12 follow the `if` of lines 1–3 without an `else`;
the step is rejected in lines 1–3 and nothing else is computed. The parameter is any real
$\gamma_2$ here (the source asks $\gamma_2 > 0$, with default $3$).

The case analysis is `CartisHauserLiuWelzelZhu.procedure_4_1_iff`. -/
def procedure_4_1 (γ₂ : ℝ) (U : E → ℝ → E → E → ℝ → Prop) (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ)
    (s x' : E) (σ' : ℝ) : Prop :=
  if 0 ≤ fderiv ℝ f x s then x' = x ∧ σ' = γ₂ * σ
  else if (‖s‖ : WithTop ℝ) ≤ procedure_4_1_bound f p x σ s then U x σ s x' σ'
  else x' = x ∧ σ' = γ₂ * σ

/-- The test $\|s_k\| \le \bar\alpha$ of line 8 of Procedure 4.1 is
`Optimization.PreRejectionAccepts` of $t_\to$ with the relaxation of line 5. -/
theorem le_procedure_4_1_bound_iff :
    (‖s‖ : WithTop ℝ) ≤ procedure_4_1_bound f p x σ s ↔
      Optimization.PreRejectionAccepts (eq_5 f p x s) p (procedure_4_1_xi f p x σ s) ‖s‖ :=
  Iff.rfl

/-- The two outcomes of Procedure 4.1: either $\nabla f(x_k)^\top s_k < 0$, the test of line 8
accepts $\|s_k\|$ and the inner update `U` gives $(x_{k+1}, \sigma_{k+1})$; or
$\nabla f(x_k)^\top s_k \ge 0$ or the test rejects $\|s_k\|$, and $x_{k+1} = x_k$,
$\sigma_{k+1} = \gamma_2\sigma_k$. -/
theorem procedure_4_1_iff {γ₂ : ℝ} {U : E → ℝ → E → E → ℝ → Prop} {x' : E} {σ' : ℝ} :
    procedure_4_1 γ₂ U f p x σ s x' σ' ↔
      (fderiv ℝ f x s < 0 ∧
          Optimization.PreRejectionAccepts (eq_5 f p x s) p (procedure_4_1_xi f p x σ s) ‖s‖ ∧
          U x σ s x' σ') ∨
        ((0 ≤ fderiv ℝ f x s ∨
            ¬ Optimization.PreRejectionAccepts (eq_5 f p x s) p (procedure_4_1_xi f p x σ s)
              ‖s‖) ∧
          x' = x ∧ σ' = γ₂ * σ) := by
  rw [← le_procedure_4_1_bound_iff, procedure_4_1]
  split_ifs with h₁ h₂
  · exact ⟨fun h => Or.inr ⟨Or.inl h₁, h⟩, fun h => h.elim (fun h => absurd h₁ (not_le.2 h.1))
      fun h => h.2⟩
  · exact ⟨fun h => Or.inl ⟨not_le.1 h₁, h₂, h⟩, fun h => h.elim (fun h => h.2.2)
      fun h => absurd h₂ (h.1.resolve_left h₁)⟩
  · exact ⟨fun h => Or.inr ⟨Or.inr h₂, h⟩, fun h => h.elim (fun h => absurd h.2.1 h₂)
      fun h => h.2⟩

/-- Procedure 4.1 is well posed: if the inner update has an outcome for $(x_k, \sigma_k, s_k)$, so
does Procedure 4.1. -/
theorem exists_procedure_4_1 (γ₂ : ℝ) {U : E → ℝ → E → E → ℝ → Prop}
    (hU : ∃ x' σ', U x σ s x' σ') : ∃ x' σ', procedure_4_1 γ₂ U f p x σ s x' σ' := by
  unfold procedure_4_1
  split_ifs
  · exact ⟨x, γ₂ * σ, rfl, rfl⟩
  · exact hU
  · exact ⟨x, γ₂ * σ, rfl, rfl⟩

/-- Line 5 of Procedure 4.1: the relaxation is nonnegative, $\xi \ge 0$. -/
theorem procedure_4_1_xi_nonneg : 0 ≤ procedure_4_1_xi f p x σ s := le_max_left _ _

/-- Line 5 of Procedure 4.1: the relaxed stationarity condition
$m_{\to,\sigma_k}'(\alpha) \le \xi$ holds at $\alpha = \|s_k\|$. -/
theorem le_procedure_4_1_xi :
    (derivative (eq_5_model f p x s σ)).eval ‖s‖ ≤ procedure_4_1_xi f p x σ s :=
  le_max_right _ _

/-- **Equations (26)–(27)** of [cartis2026efficient]. Let $p \ge 1$, $\alpha > 0$, $\sigma \ge 0$
and $\xi \in \mathbb{R}$, and let the model along the ray satisfy the relaxed stationarity
condition $m_{\to,\sigma}'(\alpha) \le \xi$ and the curvature condition
$m_{\to,\sigma}''(\alpha) \ge 0$. Then
$$\sigma \le \frac{\xi - t_\to'(\alpha)}{\alpha^p}, \qquad \xi - t_\to'(\alpha) \ge 0, \qquad
  t_\to''(\alpha)\alpha + p(\xi - t_\to'(\alpha)) \ge 0.$$

The proof is `Optimization.relaxed_conditions_of_deriv_rayModelPoly_le`. -/
theorem eq_26_27 (hp : 1 ≤ p) {α ξ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ)
    (h₁ : (derivative (eq_5_model f p x s σ)).eval α ≤ ξ)
    (h₂ : 0 ≤ (derivative (derivative (eq_5_model f p x s σ))).eval α) :
    σ ≤ (ξ - (derivative (eq_5 f p x s)).eval α) / α ^ p ∧
      0 ≤ ξ - (derivative (eq_5 f p x s)).eval α ∧
      0 ≤ (derivative (derivative (eq_5 f p x s))).eval α * α +
        p * (ξ - (derivative (eq_5 f p x s)).eval α) :=
  Optimization.relaxed_conditions_of_deriv_rayModelPoly_le hp hα hσ h₁ h₂

/-- The relaxed conditions (27) of [cartis2026efficient] along a step accepted by line 8 of
Procedure 4.1. Let $p \ge 1$, $s_k \ne 0$ and $\nabla f(x_k)^\top s_k < 0$, and let
$\|s_k\| \le \bar\alpha$. Then with $\xi$ of line 5 every $\alpha \in (0, \|s_k\|)$ satisfies
$$\xi - t_\to'(\alpha) > 0 \quad\text{and}\quad
  t_\to''(\alpha)\alpha + p(\xi - t_\to'(\alpha)) > 0,$$
and $\alpha = \|s_k\|$ satisfies both with $\ge$.

The proof is `Optimization.relaxed_conditions_of_accepts`. -/
theorem eq_27_of_accepts (hp : 1 ≤ p) (hs : s ≠ 0) (hdesc : fderiv ℝ f x s < 0)
    (h : (‖s‖ : WithTop ℝ) ≤ procedure_4_1_bound f p x σ s) :
    (∀ α ∈ Ioo 0 ‖s‖, 0 < procedure_4_1_xi f p x σ s - (derivative (eq_5 f p x s)).eval α ∧
      0 < (derivative (derivative (eq_5 f p x s))).eval α * α +
        p * (procedure_4_1_xi f p x σ s - (derivative (eq_5 f p x s)).eval α)) ∧
    0 ≤ procedure_4_1_xi f p x σ s - (derivative (eq_5 f p x s)).eval ‖s‖ ∧
      0 ≤ (derivative (derivative (eq_5 f p x s))).eval ‖s‖ * ‖s‖ +
        p * (procedure_4_1_xi f p x σ s - (derivative (eq_5 f p x s)).eval ‖s‖) :=
  ⟨fun _ hα => Optimization.relaxed_conditions_of_accepts hp procedure_4_1_xi_nonneg
      (eval_derivative_eq_5_zero_neg hp hs hdesc) h hα.1 hα.2,
    Optimization.relaxed_conditions_of_accepts_self hp procedure_4_1_xi_nonneg
      (eval_derivative_eq_5_zero_neg hp hs hdesc) h (norm_pos_iff.2 hs)⟩

/-- **Equation (28)** of [cartis2026efficient]. Let $p \ge 1$, $\sigma \in \mathbb{R}$ and
$s_k \ne 0$. Then
$$m_{\to,\sigma}'(\|s_k\|) = \nabla m_k(s_k)^\top (s_k / \|s_k\|) \le \|\nabla m_k(s_k)\|,$$
where $m_k$ is the model (2) with weight $\sigma$.

The proof is `Optimization.eval_derivative_rayModelPoly_taylorRayPoly` and
`Optimization.eval_derivative_rayModelPoly_taylorRayPoly_le`. -/
theorem eq_28 (hp : 1 ≤ p) (σ : ℝ) (hs : s ≠ 0) :
    (derivative (eq_5_model f p x s σ)).eval ‖s‖ = fderiv ℝ (eq_2 f p x σ) s (‖s‖⁻¹ • s) ∧
      (derivative (eq_5_model f p x s σ)).eval ‖s‖ ≤ ‖fderiv ℝ (eq_2 f p x σ) s‖ :=
  ⟨Optimization.eval_derivative_rayModelPoly_taylorRayPoly _ hp σ hs,
    Optimization.eval_derivative_rayModelPoly_taylorRayPoly_le _ hp σ hs⟩

/-- **Equation (28)** of [cartis2026efficient], consequence for (TC.a): let $p \ge 1$ and
$s_k \ne 0$ satisfy $\|\nabla m_k(s_k)\| \le \varepsilon_{\mathrm{sub}}$. Then the relaxation of
line 5 of Procedure 4.1 satisfies $\xi \le \varepsilon_{\mathrm{sub}}$. -/
theorem procedure_4_1_xi_le_of_tc_a (hp : 1 ≤ p) (hs : s ≠ 0) {εsub : ℝ}
    (h : tc_a f p x σ εsub s) : procedure_4_1_xi f p x σ s ≤ εsub :=
  max_le ((norm_nonneg _).trans h) ((eq_28 hp σ hs).2.trans h)

/-- **Equation (28)** of [cartis2026efficient], consequence for (TC.r): let $p \ge 1$ and
$s_k \ne 0$ satisfy $\|\nabla m_k(s_k)\| \le \theta\|s_k\|^p$. Then the relaxation of line 5 of
Procedure 4.1 satisfies $\xi \le \theta\|s_k\|^p$. -/
theorem procedure_4_1_xi_le_of_tc_r (hp : 1 ≤ p) (hs : s ≠ 0) {θ : ℝ}
    (h : tc_r f p x σ θ s) : procedure_4_1_xi f p x σ s ≤ θ * ‖s‖ ^ p :=
  max_le ((norm_nonneg _).trans h) ((eq_28 hp σ hs).2.trans h)

/-- **§4.4** of [cartis2026efficient], exactness of the test of Procedure 4.1 for $\xi = 0$
(Theorem 3 along the ray). Let $p \ge 1$, $s_k \ne 0$ and $\nabla f(x_k)^\top s_k < 0$, and let
$\bar\alpha_0$ be the bound of line 7 with $\xi = 0$.
1. If $\|s_k\| < \bar\alpha_0$, then $s_k$ is directionally persistent, and line 8 of Procedure 4.1
   accepts it (for the relaxation $\xi \ge 0$ of line 5 at any $\sigma_k$).
2. If $\bar\alpha_0$ is the least element of $\mathcal{R}_+$ (`Subproblem.criticalRoots`), a root
   of odd multiplicity of $t_\to'$ or of $q = X t_\to'' - p\,t_\to'$, and $\|s_k\| > \bar\alpha_0$,
   then $s_k$ is directionally transient, and the test with $\xi = 0$ rejects it.

So for an exactly stationary step along the ray ($\xi = 0$), Procedure 4.1 accepts exactly the
directionally persistent steps, except possibly at $\|s_k\| = \bar\alpha_0$. For $\xi > 0$ it may
accept directionally transient steps. -/
theorem procedure_4_1_exact (hp : 1 ≤ p) (hs : s ≠ 0) (hdesc : fderiv ℝ f x s < 0) :
    ((‖s‖ : WithTop ℝ) < Optimization.preRejectionBound (eq_5 f p x s) p 0 →
        directionally_persistent f p x s ∧
          (‖s‖ : WithTop ℝ) ≤ procedure_4_1_bound f p x σ s) ∧
      ∀ αbar : ℝ, IsLeast (Subproblem.criticalRoots (eq_5 f p x s) p) αbar →
        (Odd ((derivative (eq_5 f p x s)).rootMultiplicity αbar) ∨
          Odd ((Subproblem.persistenceTest (eq_5 f p x s) p).rootMultiplicity αbar)) →
        αbar < ‖s‖ →
        ¬ directionally_persistent f p x s ∧
          ¬ Optimization.PreRejectionAccepts (eq_5 f p x s) p 0 ‖s‖ := by
  have h₀ : ftaylorSeries ℝ f x 1 (fun _ => s) < 0 := by rwa [ftaylorSeries_one_apply]
  refine ⟨fun h => ⟨Optimization.isDirectionallyPersistent_of_lt_preRejectionBound _ hp hs h₀ h,
      Optimization.preRejectionAccepts_of_zero hp procedure_4_1_xi_nonneg
        (eval_derivative_eq_5_zero_neg hp hs hdesc) h.le⟩, fun αbar hbar hodd hgt => ⟨?_, ?_⟩⟩
  · exact Optimization.not_isDirectionallyPersistent_of_lt _ hp hs h₀ hbar hodd hgt
  · rw [Optimization.preRejectionAccepts_iff, Optimization.relaxedRoots_zero]
    exact fun h => (h αbar hbar.1).not_gt hgt

/-- **§4.4** of [cartis2026efficient] (Figure 8: "increasing $\xi$ relaxes the requirements on
$\alpha$"). Let $p \ge 1$, $s_k \ne 0$, $\nabla f(x_k)^\top s_k < 0$ and $0 \le \xi \le \xi'$. If
the test $\|s_k\| \le \bar\alpha$ of Procedure 4.1 holds with $\xi$, it holds with $\xi'$.

The proof is `Optimization.preRejectionAccepts_mono`. -/
theorem procedure_4_1_mono (hp : 1 ≤ p) (hs : s ≠ 0) (hdesc : fderiv ℝ f x s < 0) {ξ ξ' : ℝ}
    (hξ : 0 ≤ ξ) (hξξ' : ξ ≤ ξ')
    (h : Optimization.PreRejectionAccepts (eq_5 f p x s) p ξ ‖s‖) :
    Optimization.PreRejectionAccepts (eq_5 f p x s) p ξ' ‖s‖ :=
  Optimization.preRejectionAccepts_mono hp hξ hξξ' (eval_derivative_eq_5_zero_neg hp hs hdesc) h

/-- Let $p \ge 1$, $s_k \ne 0$ and $\nabla f(x_k)^\top s_k < 0$. Every step length accepted by the
test with $\xi = 0$ is accepted by line 8 of Procedure 4.1. -/
theorem procedure_4_1_accepts_of_zero (hp : 1 ≤ p) (hs : s ≠ 0) (hdesc : fderiv ℝ f x s < 0)
    (h : Optimization.PreRejectionAccepts (eq_5 f p x s) p 0 ‖s‖) :
    (‖s‖ : WithTop ℝ) ≤ procedure_4_1_bound f p x σ s :=
  procedure_4_1_mono hp hs hdesc le_rfl procedure_4_1_xi_nonneg h

/-! ### The variants with pre-rejection -/

/-- **Table 1** of [cartis2026efficient], AR$p$-Simple$^+$: Algorithm 1.1 with Procedure 4.1
around Procedure 1.2, for a termination condition `TC`.

**Reading.** The factor $\gamma_2$ of Procedure 4.1 is the $\gamma_2$ of Procedure 1.2 (both have
the default $3$). -/
def ARpSimplePlus (P : SimpleParams) (f : E → ℝ) (p : ℕ) (ε : ℝ) (x₀ : E) (σ₀ : ℝ)
    (TC : E → ℝ → E → Prop) (x : ℕ → E) (σ : ℕ → ℝ) (s : ℕ → E) : Prop :=
  algorithm_1_1 f p ε x₀ σ₀ TC (procedure_4_1 P.γ₂ (procedure_1_2 P f p) f p) x σ s

/-- **Remark 3** of [cartis2026efficient]: the updating strategy of AR$p$-Interp$^+$. It is
Procedure 4.1 around Procedure 3.2, where the interpolation problems (14) of Procedure 3.2 get the
extra constraint $\alpha \le \bar\alpha$, for $\bar\alpha$ of line 7 of Procedure 4.1
(`CartisHauserLiuWelzelZhu.procedure_4_1_bound`).

**Reading.** The factor $\gamma_2$ of Procedure 4.1 is the $\gamma_2$ of Procedure 3.2. The bound
$\bar\alpha$ is computed with the relaxation $\xi$ of line 5 for the current $\sigma_k$. The
constrained Procedure 3.2 is `CartisHauserLiuWelzelZhu.procedure_3_2_bounded`. -/
def remark_3 (P : Optimization.InterpParams) (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s x' : E)
    (σ' : ℝ) : Prop :=
  procedure_4_1 P.γ₂ (procedure_3_2_bounded P (procedure_4_1_bound f p x σ s) f p) f p x σ s x' σ'

/-- **Table 1** of [cartis2026efficient], AR$p$-Interp$^+$: Algorithm 1.1 with the updating
strategy of Remark 3 (Procedure 3.2, Procedure 4.1 and the constraint $\alpha \le \bar\alpha$), for
a termination condition `TC`. -/
def ARpInterpPlus (P : Optimization.InterpParams) (f : E → ℝ) (p : ℕ) (ε : ℝ) (x₀ : E) (σ₀ : ℝ)
    (TC : E → ℝ → E → Prop) (x : ℕ → E) (σ : ℕ → ℝ) (s : ℕ → E) : Prop :=
  algorithm_1_1 f p ε x₀ σ₀ TC (remark_3 P f p) x σ s

/-! ### Remarks 4 and 5 -/

/-- **Remark 4** of [cartis2026efficient]. Let $f : E \to \mathbb{R}$, $p \in \mathbb{N}$,
$x_k, s_k \in E$ and $\sigma_k \in \mathbb{R}$. If the step decreases the model (2),
$m_k(s_k) < m_k(0)$, then
$$\delta^{\mathrm{pred}}_k = t_k(0) - t_k(s_k) > \frac{\sigma_k}{p+1}\|s_k\|^{p+1}.$$
For $p = 3$ this is the printed bound $\sigma_k\|s_k\|^4/4$.

The remark's conclusions about $\eta_1$ and performance are not formal statements. -/
theorem remark_4 (h : eq_2 f p x σ s < eq_2 f p x σ 0) :
    σ / (p + 1) * ‖s‖ ^ (p + 1) < eq_1 f p x 0 - eq_1 f p x s := by
  rw [eq_2, Subproblem.regularized_zero_right, Subproblem.regularized_def] at h
  linarith

/-- **Remark 5** of [cartis2026efficient]. Let $C \subseteq E$ be convex, let
$f : E \to \mathbb{R}$ be of class $C^p$ at every point of $C$, let $\nabla^p f$ be
$L_p$-Lipschitz on $C$, and let $x, x + s \in C$. If $\sigma \ge L_p/p!$, then the model
overestimates $f$:
$$m^p_{x,\sigma}(s) \ge f(x + s).$$

**Generalization.** The source asks $\sigma \ge \frac{p+1}{p!}L_p$, which implies
$\sigma \ge L_p/p!$ when $L_p \ge 0$.

The proof is `le_taylorPolynomial_add_of_lipschitz` with the weight $p!\,\sigma$ of the model of
[cartis2022evaluation]. -/
theorem remark_5 {L : ℝ} {C : Set E} (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ p f y)
    (hL : IteratedFDerivLipschitzOn f p L C) (hx : x ∈ C) (hxs : x + s ∈ C)
    (hσ : L / p ! ≤ σ) : f (x + s) ≤ eq_2 f p x σ s := by
  have hp! : (0 : ℝ) < p ! := by positivity
  have h := le_taylorPolynomial_add_of_lipschitz hC hf hL hx hxs (σ := p ! * σ)
    (by rwa [div_le_iff₀ hp!, mul_comm] at hσ)
  have heq : (p ! * σ) / ((p + 1)! : ℝ) = σ / (p + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [heq] at h
  exact h

/-! ### Figure 8b -/

/-- The Taylor expansion of Figure 8b of [cartis2026efficient]: $t_\to(\alpha) = -5\alpha +
12\alpha^2 - 10\alpha^3$, the expansion of order $3$ at $0$ of
$f(x) = 3x^4 - 10x^3 + 12x^2 - 5x$ (the example of §4.3). -/
def figure_8b_t : ℝ[X] := C (-5) * X + C 12 * X ^ 2 + C (-10) * X ^ 3

/-- The polynomial of Figure 8b has $t_\to'(\alpha) = -5 + 24\alpha - 30\alpha^2$. -/
private theorem eval_derivative_figure_8b_t (α : ℝ) :
    (derivative figure_8b_t).eval α = -5 + 24 * α - 30 * α ^ 2 := by
  simp [figure_8b_t]
  ring

/-- The polynomial of Figure 8b has $t_\to''(\alpha) = 24 - 60\alpha$. -/
private theorem eval_derivative_derivative_figure_8b_t (α : ℝ) :
    (derivative (derivative figure_8b_t)).eval α = 24 - 60 * α := by
  simp [figure_8b_t]
  ring

/-- For $\xi \ge 0$ the root set of Procedure 4.1 for the polynomial of Figure 8b and $p = 3$
consists of the $\alpha > 0$ with $30(\alpha - 4/5)^2 + 3(\xi - 7/5) = 0$: the first polynomial
$\xi - t_\to' = 30(\alpha - 2/5)^2 + 1/5 + \xi$ has no root. -/
private theorem mem_relaxedRoots_figure_8b_t {ξ α : ℝ} (hξ : 0 ≤ ξ) :
    α ∈ Optimization.relaxedRoots figure_8b_t 3 ξ ↔
      0 < α ∧ 30 * (α - 4 / 5) ^ 2 + 3 * (ξ - 7 / 5) = 0 := by
  rw [Optimization.mem_relaxedRoots, eval_derivative_figure_8b_t,
    eval_derivative_derivative_figure_8b_t]
  refine and_congr Iff.rfl ⟨fun h => h.elim (fun h => ?_) fun h => ?_, fun h => Or.inr ?_⟩
  · nlinarith [sq_nonneg (α - 2 / 5)]
  · push_cast at h
    linear_combination h
  · push_cast
    linear_combination h

/-- **Figure 8b** of [cartis2026efficient]. Let $t_\to(\alpha) = -5\alpha + 12\alpha^2 -
10\alpha^3$ and $p = 3$. Then
1. for $\xi \ge 0$, the bound $\bar\alpha$ of line 7 of Procedure 4.1 is $\infty$ if and only if
   $\xi > 7/5$;
2. for $\xi = 7/5$ the root set of line 6 is $\{4/5\}$, so $\bar\alpha = 4/5$;
3. for $\xi \ge 0$, the relaxed conditions (27),
   $\xi - t_\to'(\alpha) \ge 0$ and $t_\to''(\alpha)\alpha + 3(\xi - t_\to'(\alpha)) \ge 0$, hold
   for every $\alpha > 0$ if and only if $\xi \ge 7/5$.

**Reading.** The text says that "at $\xi = 1.4$, $\bar\alpha$ becomes $+\infty$", that is, the
region of $\alpha$ allowed by (27) becomes unbounded. This is true: the first polynomial is
$\xi - t_\to'(\alpha) = 30(\alpha - 2/5)^2 + 1/5 + \xi > 0$, and the second is
$t_\to''(\alpha)\alpha + 3(\xi - t_\to'(\alpha)) = 30(\alpha - 4/5)^2 + 3(\xi - 7/5)$, which at
$\xi = 7/5$ is $30(\alpha - 4/5)^2 \ge 0$, with a root of even multiplicity at $4/5$. Only
the literal rule of line 7, the smallest positive root of either polynomial, gives
$\bar\alpha = 4/5$ at $\xi = 7/5$; it gives $\bar\alpha = \infty$ for every $\xi > 7/5$. -/
theorem figure_8b :
    (∀ ξ : ℝ, 0 ≤ ξ → (Optimization.preRejectionBound figure_8b_t 3 ξ = ⊤ ↔ 7 / 5 < ξ)) ∧
      Optimization.relaxedRoots figure_8b_t 3 (7 / 5) = {4 / 5} ∧
      Optimization.preRejectionBound figure_8b_t 3 (7 / 5) = ((4 / 5 : ℝ) : WithTop ℝ) ∧
      ∀ ξ : ℝ, 0 ≤ ξ → ((∀ α : ℝ, 0 < α → 0 ≤ ξ - (derivative figure_8b_t).eval α ∧
        0 ≤ (derivative (derivative figure_8b_t)).eval α * α +
          3 * (ξ - (derivative figure_8b_t).eval α)) ↔ 7 / 5 ≤ ξ) := by
  have hR : Optimization.relaxedRoots figure_8b_t 3 (7 / 5) = {4 / 5} := by
    ext α
    rw [mem_relaxedRoots_figure_8b_t (by norm_num), mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩
      nlinarith [sq_nonneg (α - 4 / 5)]
    · rintro rfl
      norm_num
  refine ⟨fun ξ hξ => ?_, hR, ?_, fun ξ hξ => ?_⟩
  · rw [Optimization.preRejectionBound_eq_top_iff, eq_empty_iff_forall_notMem]
    constructor
    · intro h
      by_contra hle
      rw [not_lt] at hle
      refine h (4 / 5 + √((7 / 5 - ξ) / 10))
        ((mem_relaxedRoots_figure_8b_t hξ).2 ⟨by positivity, ?_⟩)
      rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)]
      ring
    · intro hlt α hα
      rw [mem_relaxedRoots_figure_8b_t hξ] at hα
      nlinarith [sq_nonneg (α - 4 / 5)]
  · rw [Optimization.preRejectionBound_eq_of_isLeast (hR ▸ isLeast_singleton)]
  · simp only [eval_derivative_figure_8b_t, eval_derivative_derivative_figure_8b_t]
    constructor
    · intro h
      have := (h (4 / 5) (by norm_num)).2
      linarith
    · intro h α _
      constructor
      · nlinarith [sq_nonneg (α - 2 / 5)]
      · nlinarith [sq_nonneg (α - 4 / 5)]

end CartisHauserLiuWelzelZhu

end
