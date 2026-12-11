/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Polynomial.Basic
import Numlib.Optimization.Optimality.Unconstrained
import Numlib.Optimization.Subproblem.MinimizerCurve

/-!
# Minimizer curves of univariate regularized polynomials

Let $t \in \mathbb{R}[X]$ with $\deg t \le p$, $p \ge 1$, and consider the univariate regularized
model $m_\sigma(\alpha) = t(\alpha) + \frac{\sigma}{p+1} |\alpha|^{p+1}$, which is
`Subproblem.regularized (fun α => t.eval α) p σ` on $\mathbb{R}$. This file decides which
$\alpha$ are persistent regularized minimizers of $t$, following §4.3 of [cartis2026efficient].

For $\alpha \ne 0$ a local minimizer of $m_\sigma$ satisfies
$\sigma = -t'(\alpha)/(|\alpha|^{p-1}\alpha)$ (the **stationary weight**),
$t''(\alpha) - p\, t'(\alpha)/\alpha \ge 0$ and $-t'(\alpha)/\alpha \ge 0$. For $\alpha > 0$ the
last two are $-t'(\alpha) \ge 0$ and $q(\alpha) \ge 0$, where
$$q = X t'' - p\, t'$$
is the **persistence test**. Let
$\mathcal{R}_+ = \{\alpha > 0 \mid t'(\alpha) = 0 \text{ or } q(\alpha) = 0\}$.

**Theorem 3** of [cartis2026efficient]: if $t'(0) < 0$ and $\mathcal{R}_+ = \emptyset$, the
persistent regularized minimizers are exactly the $\alpha > 0$; if $\bar\alpha$ is the least
element of $\mathcal{R}_+$, every point of $(0, \bar\alpha)$ is a persistent regularized minimizer,
and, if $\bar\alpha$ is a root of odd multiplicity of $t'$ or of $q$, every persistent regularized
minimizer lies in $(0, \bar\alpha]$.

## Main definitions

* `Subproblem.persistenceTest`: the polynomial $q = X t'' - p\, t'$.
* `Subproblem.criticalRoots`: the set $\mathcal{R}_+$ of (19) of [cartis2026efficient].
* `Subproblem.stationaryWeight`: the weight $-t'(\alpha)/(|\alpha|^{p-1}\alpha)$.

## Main results

* `Subproblem.conditions_of_isLocalMin_regularized`: the necessary conditions (20)–(23).
* `Subproblem.isStrictLocalMin_regularized_of_pos`: if $t'(\alpha) < 0$ and $q(\alpha) > 0$ at
  $\alpha > 0$, then $\alpha$ is a strict local minimizer of $m_{\sigma(\alpha)}$.
* `Subproblem.hasDerivAt_stationaryWeight`: the derivative $-q(\alpha)/\alpha^{p+1}$ of the
  stationary weight, (25).
* `Subproblem.IsMinimizerCurve.tendsto_zero_of_isPersistent`,
  `Subproblem.IsMinimizerCurve.pos_of_isPersistent`: a persistent minimizer curve tends to $0$ and
  stays in $(0, \infty)$ when $t'(0) < 0$.
* `Subproblem.IsMinimizerCurve.le_of_isPersistent`: it stays in $(0, \bar\alpha]$.
* `Subproblem.isMinimizerCurve_invFunOn_stationaryWeight`: the inverse of the stationary weight on
  an interval where $t' < 0$ and $q > 0$ is a minimizer curve.
* `Subproblem.isPersistentRegularizedMinimizer_of_lt_criticalRoots`,
  `Subproblem.le_of_isPersistentRegularizedMinimizer`: Theorem 3.
* `Subproblem.exists_bounded_globallyPersistent_iff`: Corollary 1.
* `Subproblem.existsUnique_isMaximalMinimizerCurve_isPersistent`: the persistent maximal minimizer
  curve is unique.
* `Subproblem.subsingleton_isLocalMin_regularized_of_natDegree_le_two`,
  `Subproblem.exists_isLocalMin_regularized_of_natDegree_le_two`: footnote 10.

## Proof outline

A persistent minimizer curve tends to $0$ by Theorem 1 of [cartis2026efficient]
(`Subproblem.IsMinimizerCurve.tfae_isPersistent`), never passes through $0$ (where
$m_\sigma'(0) = t'(0) \ne 0$), and is connected; near $0$ the condition (22c) forces positive
values, so by the intermediate value theorem the whole curve is positive. If $\bar\alpha$ is a root
of odd multiplicity, $t'$ or $q$ changes sign at $\bar\alpha$, so there is a gap
$(\bar\alpha, \beta)$ without local minimizers, which a connected curve tending to $0$ cannot
cross. Conversely, on $(0, \bar\alpha)$ the stationary weight is continuous, strictly decreasing
and tends to $\infty$ at $0$, and its inverse is a minimizer curve. Every persistent curve takes
values in $(0, \bar\alpha]$, where the stationary weight is injective, so it is a restriction of
this inverse; this gives the uniqueness of the persistent maximal curve.

## Implementation notes

* The inverse of the stationary weight on a set $S$ is `Function.invFunOn (stationaryWeight t p) S`.
* The persistent maximal curve has the domain $(\sigma(\bar\alpha), \infty)$ or
  $[\sigma(\bar\alpha), \infty)$: the second case occurs when $\bar\alpha$ is itself a local
  minimizer of $m_{\sigma(\bar\alpha)}$.
-/

open Set Filter Topology Polynomial

noncomputable section

namespace Subproblem

variable {t : ℝ[X]} {p : ℕ} {σ α : ℝ}

/-! ### Definitions -/

/-- The **persistence test** polynomial $q = X t'' - p\, t'$ of $t \in \mathbb{R}[X]$ (the
left-hand side of (23c) of [cartis2026efficient]). -/
def persistenceTest (t : ℝ[X]) (p : ℕ) : ℝ[X] :=
  X * derivative (derivative t) - (p : ℝ[X]) * derivative t

/-- The set (19) of [cartis2026efficient]:
$\mathcal{R}_+ = \{\alpha > 0 \mid t'(\alpha) = 0 \lor q(\alpha) = 0\}$. -/
def criticalRoots (t : ℝ[X]) (p : ℕ) : Set ℝ :=
  {α | 0 < α ∧ ((derivative t).eval α = 0 ∨ (persistenceTest t p).eval α = 0)}

/-- The **stationary weight** $\sigma(\alpha) = -t'(\alpha) / (|\alpha|^{p-1} \alpha)$ of (21) and
(24) of [cartis2026efficient]: the unique $\sigma$ for which $\alpha \ne 0$ is a stationary point
of $m_\sigma$. At $\alpha = 0$ its value is $0$. -/
def stationaryWeight (t : ℝ[X]) (p : ℕ) (α : ℝ) : ℝ :=
  -(derivative t).eval α / (|α| ^ (p - 1) * α)

/-- For $\alpha > 0$ the stationary weight is $-t'(\alpha)/\alpha^p$ ((13) and (24) of
[cartis2026efficient]). -/
theorem stationaryWeight_of_pos (hp : 1 ≤ p) (hα : 0 < α) :
    stationaryWeight t p α = -(derivative t).eval α / α ^ p := by
  rw [stationaryWeight, abs_of_pos hα, ← pow_succ, Nat.sub_add_cancel hp]

/-- The value of the persistence test: $q(x) = x\, t''(x) - p\, t'(x)$. -/
@[simp]
theorem eval_persistenceTest (x : ℝ) :
    (persistenceTest t p).eval x =
      x * (derivative (derivative t)).eval x - p * (derivative t).eval x := by
  simp [persistenceTest]

/-- At $0$ the persistence test is $q(0) = -p\, t'(0)$. -/
theorem eval_zero_persistenceTest :
    (persistenceTest t p).eval 0 = -(p * (derivative t).eval 0) := by
  simp

/-- The derivative of the univariate regularized model:
$m_\sigma'(x) = t'(x) + \sigma |x|^{p-1} x$ for $p \ge 1$ and every $x$. -/
theorem hasDerivAt_regularized_eval (hp : 1 ≤ p) (σ x : ℝ) :
    HasDerivAt (regularized (fun α => t.eval α) p σ)
      ((derivative t).eval x + σ * (|x| ^ (p - 1) * x)) x := by
  have h := (hasFDerivAt_regularized hp σ (t.hasDerivAt x).hasFDerivAt).hasDerivAt
  convert h using 1
  simp [Real.norm_eq_abs]
  ring

/-- For $x \ne 0$, the function $y \mapsto |y|^k y$ has the derivative $(k + 1) |x|^k$ at $x$. -/
private theorem hasDerivAt_abs_pow_mul {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    HasDerivAt (fun y : ℝ => |y| ^ k * y) ((k + 1) * |x| ^ k) x := by
  convert ((hasDerivAt_abs hx).fun_pow k).fun_mul (hasDerivAt_id' x) using 1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (SignType.sign x : ℝ) * x = |x| := sign_mul_self x
    calc ((k : ℝ) + 1) * |x| ^ k = k * |x| ^ (k - 1) * |x| + |x| ^ k := by
          rw [mul_assoc, pow_sub_one_mul hk.ne']; ring
      _ = _ := by rw [← this]; ring

/-! ### Necessary and sufficient conditions -/

/-- The derivative of the univariate regularized model as a function:
$m_\sigma' = t' + \sigma |\cdot|^{p-1} (\cdot)$. -/
theorem deriv_regularized_eval (hp : 1 ≤ p) (σ : ℝ) :
    deriv (regularized (fun α => t.eval α) p σ) =
      fun x => (derivative t).eval x + σ * (|x| ^ (p - 1) * x) :=
  funext fun x => (hasDerivAt_regularized_eval hp σ x).deriv

/-- For $x \ne 0$, the derivative $m_\sigma'$ has the derivative
$m_\sigma''(x) = t''(x) + p \sigma |x|^{p-1}$ at $x$. -/
theorem hasDerivAt_deriv_regularized_eval (hp : 1 ≤ p) (σ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (regularized (fun α => t.eval α) p σ))
      ((derivative (derivative t)).eval x + p * σ * |x| ^ (p - 1)) x := by
  rw [deriv_regularized_eval hp]
  convert ((derivative t).hasDerivAt x).add ((hasDerivAt_abs_pow_mul hx (p - 1)).const_mul σ)
    using 1
  rw [Nat.cast_sub hp]
  ring

/-- A univariate second-order sufficient condition: if $f$ has the derivative $f'(y)$ at every
$y$, $f'(x) = 0$ and $f'$ has a positive derivative at $x$, then $x$ is a strict local minimizer
of $f$. -/
private theorem isStrictLocalMin_of_hasDerivAt {f f' : ℝ → ℝ} {x c : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' c x) (hc : 0 < c) (hx : f' x = 0) :
    Optimization.IsStrictLocalMin f x := by
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := f') (x₀ := x)
    (by rw [hf'.deriv]; exact hc) hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hs
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  change Optimization.IsStrictLocalMinOn f univ x
  rw [Optimization.isStrictLocalMinOn_iff_eventually]
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy _ hyx
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rcases lt_or_gt_of_ne hyx with hlt | hlt
  · obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont.continuousOn
      fun z _ => hf z
    have hzb : z ∈ Metric.ball x ε := by
      rw [abs_lt] at hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have hneg : f' z < 0 := by
      have := hball z hzb
      rw [sign_neg (sub_neg.2 hz.2)] at this
      exact sign_eq_neg_one_iff.1 this
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hz'
    nlinarith
  · obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont.continuousOn
      fun z _ => hf z
    have hzb : z ∈ Metric.ball x ε := by
      rw [abs_lt] at hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have hpos : 0 < f' z := by
      have := hball z hzb
      rw [sign_pos (sub_pos.2 hz.1)] at this
      exact sign_eq_one_iff.1 this
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hz'
    nlinarith

/-- The necessary conditions (20)–(22) of [cartis2026efficient]: if $p \ge 1$, $\sigma \ge 0$,
$\alpha \ne 0$ and $\alpha$ is a local minimizer of $m_\sigma$, then
$\sigma = -t'(\alpha)/(|\alpha|^{p-1}\alpha)$, $t''(\alpha) - p\, t'(\alpha)/\alpha \ge 0$ and
$-t'(\alpha)/\alpha \ge 0$. -/
theorem conditions_of_isLocalMin_regularized (hp : 1 ≤ p) (hσ : 0 ≤ σ) (hα : α ≠ 0)
    (hmin : IsLocalMin (regularized (fun α => t.eval α) p σ) α) :
    σ = stationaryWeight t p α ∧
      0 ≤ (derivative (derivative t)).eval α - p * (derivative t).eval α / α ∧
      0 ≤ -(derivative t).eval α / α := by
  have hd := hasDerivAt_regularized_eval (t := t) hp σ α
  have h1 := hmin.hasDerivAt_eq_zero hd
  have h2 := hmin.deriv_deriv_nonneg hd.continuousAt
  rw [(hasDerivAt_deriv_regularized_eval hp σ hα).deriv] at h2
  have hA : 0 < |α| ^ (p - 1) := pow_pos (abs_pos.2 hα) _
  have hdiv : (derivative t).eval α / α = -(σ * |α| ^ (p - 1)) := by
    rw [div_eq_iff hα]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [stationaryWeight, eq_div_iff (mul_ne_zero hA.ne' hα)]; linarith
  · rw [mul_div_assoc, hdiv]; linarith
  · rw [neg_div, hdiv, neg_neg]; positivity

/-- The conditions (23) of [cartis2026efficient]: if $p \ge 1$, $\sigma \ge 0$, $\alpha > 0$ and
$\alpha$ is a local minimizer of $m_\sigma$, then $\sigma = -t'(\alpha)/\alpha^p$,
$t'(\alpha) \le 0$ and $q(\alpha) \ge 0$. -/
theorem conditions_of_isLocalMin_regularized_of_pos (hp : 1 ≤ p) (hσ : 0 ≤ σ) (hα : 0 < α)
    (hmin : IsLocalMin (regularized (fun α => t.eval α) p σ) α) :
    σ = -(derivative t).eval α / α ^ p ∧ (derivative t).eval α ≤ 0 ∧
      0 ≤ (persistenceTest t p).eval α := by
  obtain ⟨h1, h2, h3⟩ := conditions_of_isLocalMin_regularized hp hσ hα.ne' hmin
  refine ⟨h1.trans (stationaryWeight_of_pos hp hα), ?_, ?_⟩
  · have := mul_nonneg h3 hα.le
    rw [div_mul_cancel₀ _ hα.ne'] at this
    linarith
  · have := mul_nonneg h2 hα.le
    rw [sub_mul, mul_div_assoc, mul_assoc, div_mul_cancel₀ _ hα.ne'] at this
    rw [eval_persistenceTest]
    linarith

/-- If $p \ge 1$ and $t'(0) \ne 0$, every local minimizer of $m_\sigma$ is nonzero. -/
theorem ne_zero_of_isLocalMin_regularized_eval (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 ≠ 0)
    (hmin : IsLocalMin (regularized (fun α => t.eval α) p σ) α) : α ≠ 0 := by
  rintro rfl
  have := hmin.hasDerivAt_eq_zero (hasDerivAt_regularized_eval (t := t) hp σ 0)
  rw [mul_zero, mul_zero, add_zero] at this
  exact h₀ this

/-- Sufficiency: if $p \ge 1$, $\alpha > 0$, $t'(\alpha) < 0$ and $q(\alpha) > 0$, then the
stationary weight $\sigma(\alpha)$ is positive and $\alpha$ is a strict local minimizer of
$m_{\sigma(\alpha)}$. -/
theorem isStrictLocalMin_regularized_of_pos (hp : 1 ≤ p) (hα : 0 < α)
    (h₁ : (derivative t).eval α < 0) (h₂ : 0 < (persistenceTest t p).eval α) :
    0 < stationaryWeight t p α ∧
      Optimization.IsStrictLocalMin
        (regularized (fun α => t.eval α) p (stationaryWeight t p α)) α := by
  have hαp : 0 < α ^ p := pow_pos hα p
  have hσ : 0 < stationaryWeight t p α := by
    rw [stationaryWeight_of_pos hp hα]; exact div_pos (neg_pos.2 h₁) hαp
  have hσα : stationaryWeight t p α * α ^ p = -(derivative t).eval α := by
    rw [stationaryWeight_of_pos hp hα, div_mul_cancel₀ _ hαp.ne']
  have hpow : α ^ (p - 1) * α = α ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have h2 := hasDerivAt_deriv_regularized_eval (t := t) hp (stationaryWeight t p α) hα.ne'
  rw [deriv_regularized_eval hp] at h2
  refine ⟨hσ, isStrictLocalMin_of_hasDerivAt (hasDerivAt_regularized_eval hp _) h2 ?_ ?_⟩
  · rw [eval_persistenceTest] at h₂
    rw [abs_of_pos hα]
    refine pos_of_mul_pos_left (b := α) ?_ hα.le
    have : ((derivative (derivative t)).eval α + p * stationaryWeight t p α * α ^ (p - 1)) * α
        = α * (derivative (derivative t)).eval α - p * (derivative t).eval α := by
      rw [add_mul, mul_assoc, mul_assoc, hpow, ← mul_assoc, mul_assoc _ _ (α ^ p), hσα]
      ring
    rw [this]; exact h₂
  · rw [abs_of_pos hα, ← mul_assoc, mul_assoc _ _ α, hpow, hσα]
    ring

/-! ### The stationary weight -/

/-- The derivative (25) of [cartis2026efficient] (also (18)): for $\alpha > 0$ the stationary
weight has the derivative $-q(\alpha)/\alpha^{p+1}$. -/
theorem hasDerivAt_stationaryWeight (hp : 1 ≤ p) (hα : 0 < α) :
    HasDerivAt (stationaryWeight t p) (-(persistenceTest t p).eval α / α ^ (p + 1)) α := by
  have hev : stationaryWeight t p =ᶠ[𝓝 α] fun x => -(derivative t).eval x / x ^ p := by
    filter_upwards [eventually_gt_nhds hα] with x hx using stationaryWeight_of_pos hp hx
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert ((derivative t).hasDerivAt α).neg.div (hasDerivAt_pow p α) (pow_ne_zero p hα.ne')
    using 1
  rw [eval_persistenceTest]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast
  simp only [Pi.neg_apply]
  ring

/-- The stationary weight is continuous on $(0, \infty)$. -/
theorem continuousOn_stationaryWeight (hp : 1 ≤ p) :
    ContinuousOn (stationaryWeight t p) (Ioi 0) := by
  exact fun _ hx => (hasDerivAt_stationaryWeight hp hx).continuousAt.continuousWithinAt

/-- The stationary weight is strictly decreasing on every interval $S \subseteq (0, \infty)$
on whose interior $q > 0$. -/
theorem strictAntiOn_stationaryWeight_of_interior (hp : 1 ≤ p) {S : Set ℝ} (hS : S.OrdConnected)
    (hS₀ : S ⊆ Ioi 0) (hq : ∀ α ∈ interior S, 0 < (persistenceTest t p).eval α) :
    StrictAntiOn (stationaryWeight t p) S := by
  refine strictAntiOn_of_deriv_neg (convex_iff_ordConnected.2 hS)
    ((continuousOn_stationaryWeight hp).mono hS₀) fun x hx => ?_
  have hx₀ : 0 < x := hS₀ (interior_subset hx)
  rw [(hasDerivAt_stationaryWeight hp hx₀).deriv, neg_div]
  exact neg_neg_of_pos (div_pos (hq x hx) (pow_pos hx₀ _))

/-- The stationary weight is strictly decreasing on every interval $S \subseteq (0, \infty)$
on which $q > 0$. -/
theorem strictAntiOn_stationaryWeight (hp : 1 ≤ p) {S : Set ℝ} (hS : S.OrdConnected)
    (hS₀ : S ⊆ Ioi 0) (hq : ∀ α ∈ S, 0 < (persistenceTest t p).eval α) :
    StrictAntiOn (stationaryWeight t p) S := by
  exact strictAntiOn_stationaryWeight_of_interior hp hS hS₀ fun α hα => hq α (interior_subset hα)

/-- If $p \ge 1$ and $t'(0) < 0$, then $\sigma(\alpha) \to \infty$ as $\alpha \to 0^+$. -/
theorem tendsto_stationaryWeight_nhdsGT_zero (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 < 0) :
    Tendsto (stationaryWeight t p) (𝓝[>] 0) atTop := by
  have hev : (fun x => -(derivative t).eval x * (x ^ p)⁻¹) =ᶠ[𝓝[>] 0] stationaryWeight t p := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [stationaryWeight_of_pos hp hx, div_eq_mul_inv]
  refine Tendsto.congr' hev (Tendsto.pos_mul_atTop (neg_pos.2 h₀) ?_ ?_)
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      ((derivative t).continuous.neg.tendsto' 0 _ (by simp))
  · refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_pow p).tendsto' 0 0 (zero_pow (by omega)))
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using pow_pos hx p

/-- If $p \ge 1$ and $\deg t \le p$, then $\sigma(\alpha) \to 0$ as $\alpha \to \infty$. -/
theorem tendsto_stationaryWeight_atTop (hp : 1 ≤ p) (ht : t.natDegree ≤ p) :
    Tendsto (stationaryWeight t p) atTop (𝓝 0) := by
  have hdeg : (-derivative t).degree < (X ^ p : ℝ[X]).degree := by
    rw [degree_neg, degree_X_pow]
    refine (degree_le_natDegree).trans_lt ?_
    have := natDegree_derivative_le t
    exact_mod_cast (show (derivative t).natDegree < p by omega)
  refine (div_tendsto_atTop_zero_of_degree_lt _ _ hdeg).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [stationaryWeight_of_pos hp hx]
  simp

/-! ### Remark 1 -/

/-- **Remark 1** of [cartis2026efficient]: if $p \ge 1$ and $t'(0) \ne 0$, then $t' \ne 0$ and
$q \ne 0$. -/
theorem persistenceTest_ne_zero (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 ≠ 0) :
    derivative t ≠ 0 ∧ persistenceTest t p ≠ 0 := by
  refine ⟨fun h => h₀ (by rw [h, eval_zero]), fun h => ?_⟩
  have h' := eval_zero_persistenceTest (t := t) (p := p)
  rw [h, eval_zero, zero_eq_neg] at h'
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  exact h₀ ((mul_eq_zero.1 h').resolve_left hp')

/-- If $\deg t \le p$, then $q$ has degree at most $p - 1$. -/
theorem natDegree_persistenceTest_le (ht : t.natDegree ≤ p) :
    (persistenceTest t p).natDegree ≤ p - 1 := by
  have h1 := natDegree_derivative_le t
  have h2 := natDegree_derivative_le (derivative t)
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rcases eq_or_ne (derivative (derivative t)) 0 with h | h
    · simp [h]
    · have h3 : (derivative t).natDegree ≠ 0 := fun h0 => h (by
        rw [derivative_of_natDegree_zero h0])
      have h4 := natDegree_derivative_lt h3
      have h5 : t.natDegree ≠ 0 := fun h0 => h3 (by
        rw [derivative_of_natDegree_zero h0, natDegree_zero])
      have h6 := natDegree_derivative_lt h5
      refine (natDegree_mul_le).trans ?_
      have := natDegree_X_le (R := ℝ)
      omega
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_natCast]
    omega

/-- If $p \ge 1$ and $t'(0) \ne 0$, the set $\mathcal{R}_+$ is finite. -/
theorem criticalRoots_finite (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 ≠ 0) :
    (criticalRoots t p).Finite := by
  obtain ⟨h1, h2⟩ := persistenceTest_ne_zero hp h₀
  refine ((finite_setOfPred_isRoot h1).union (finite_setOfPred_isRoot h2)).subset ?_
  rintro x ⟨-, hx | hx⟩
  · exact Or.inl hx
  · exact Or.inr hx

/-- If $p \ge 1$, $t'(0) \ne 0$ and $\mathcal{R}_+ \ne \emptyset$, then $\mathcal{R}_+$ has a
least element. -/
theorem exists_isLeast_criticalRoots (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 ≠ 0)
    (hne : (criticalRoots t p).Nonempty) : ∃ a, IsLeast (criticalRoots t p) a := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ id (criticalRoots_finite hp h₀) hne
  exact ⟨a, ha, hmin⟩

/-! ### Persistent curves tend to zero -/

/-- A polynomial of degree at most $n$ grows at most like $|x|^n$: there is $C$ with
$|P(x)| \le C (1 + |x|^n)$ for all $x$. -/
theorem exists_abs_eval_le_of_natDegree_le {P : ℝ[X]} {n : ℕ} (hP : P.natDegree ≤ n) :
    ∃ C, ∀ x : ℝ, |P.eval x| ≤ C * (1 + |x| ^ n) := by
  refine ⟨∑ i ∈ Finset.range (n + 1), |P.coeff i|, fun x => ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  gcongr
  rcases le_total |x| 1 with h | h
  · linarith [pow_le_one₀ (abs_nonneg x) h (n := i), pow_nonneg (abs_nonneg x) n]
  · linarith [pow_le_pow_right₀ h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

/-- The derivative of the polynomial function of $t$ as a continuous linear map. -/
private theorem fderiv_eval (x : ℝ) :
    fderiv ℝ (fun α => t.eval α) x =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((derivative t).eval x) :=
  (t.hasDerivAt x).hasFDerivAt.fderiv

/-- **Theorem 1** of [cartis2026efficient] for univariate polynomials: if $p \ge 1$,
$\deg t \le p$ and $t'(0) \ne 0$, then a minimizer curve with persistent domain tends to $0$ as
$\sigma \to \infty$. -/
theorem IsMinimizerCurve.tendsto_zero_of_isPersistent (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 ≠ 0) {I : Set ℝ} {ψ : ℝ → ℝ}
    (h : IsMinimizerCurve (fun α => t.eval α) p I ψ) (hI : IsPersistent I) :
    Tendsto ψ atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_abs_eval_le_of_natDegree_le
    ((natDegree_derivative_le t).trans (Nat.sub_le_sub_right ht 1))
  have hnorm : ∀ x, ‖fderiv ℝ (fun α => t.eval α) x‖ = |(derivative t).eval x| := fun x => by
    rw [fderiv_eval, ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul,
      Real.norm_eq_abs]
  have hne : fderiv ℝ (fun α => t.eval α) 0 ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]; exact abs_ne_zero.2 h₀
  have hsmooth : ContDiff ℝ 1 (fun x : ℝ => t.eval x) := by
    simpa using t.contDiff_aeval (𝕜 := ℝ) 1
  have hcont : ContinuousAt (fderiv ℝ (fun α => t.eval α)) 0 :=
    (hsmooth.continuous_fderiv one_ne_zero).continuousAt
  have hT := h.tfae_isPersistent hp t.differentiable hcont hne (C := C)
    (fun s => by rw [hnorm, ← Real.norm_eq_abs]; exact hC s)
  have h12 : IsPersistent I ↔ IsPersistent I ∧ Tendsto ψ atTop (𝓝 0) := hT.out 1 2
  exact (h12.1 hI).2

/-- A local minimizer $\alpha \ne 0$ of $m_\sigma$, $\sigma \ge 0$, with $t'(\alpha) < 0$ is
positive (by (22c)). -/
theorem pos_of_isLocalMin_regularized_of_eval_neg (hp : 1 ≤ p) (hσ : 0 ≤ σ) (hα : α ≠ 0)
    (hmin : IsLocalMin (regularized (fun α => t.eval α) p σ) α)
    (hneg : (derivative t).eval α < 0) : 0 < α := by
  have h := (conditions_of_isLocalMin_regularized hp hσ hα hmin).2.2
  by_contra hle
  have : -(derivative t).eval α / α < 0 :=
    div_neg_of_pos_of_neg (neg_pos.2 hneg) (lt_of_le_of_ne (not_lt.1 hle) hα)
  linarith

/-! ### Inverting the stationary weight -/

/-- The inverse of a strictly decreasing function on an interval is continuous on the image: if
$S$ is an interval and $f$ is strictly decreasing on $S$, then `Function.invFunOn f S` is
continuous on $f(S)$. No continuity of $f$ is needed. -/
theorem continuousOn_invFunOn_of_strictAntiOn {f : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hf : StrictAntiOn f S) : ContinuousOn (Function.invFunOn f S) (f '' S) := by
  have hinv : ∀ z ∈ S, Function.invFunOn f S (f z) = z := fun z hz =>
    hf.injOn.leftInvOn_invFunOn hz
  rintro _ ⟨a, ha, rfl⟩
  rw [ContinuousWithinAt, hinv a ha]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases hlow : ∃ s ∈ S, s < a
    · obtain ⟨s, hs, hsa⟩ := hlow
      obtain ⟨c, hc₁, hc₂⟩ := exists_between (max_lt hb hsa)
      have hcS : c ∈ S := hS.out hs ha ⟨(le_max_right _ _).trans hc₁.le, hc₂.le⟩
      have hfc : f a < f c := hf hcS ha hc₂
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hfc), self_mem_nhdsWithin]
      rintro _ hy ⟨z, hz, rfl⟩
      rw [hinv z hz]
      by_contra hzc
      exact (hf.antitoneOn hz hcS (le_trans (not_lt.1 hzc) ((le_max_left _ _).trans
        hc₁.le))).not_gt hy |>.elim
    · filter_upwards [self_mem_nhdsWithin]
      rintro _ ⟨z, hz, rfl⟩
      rw [hinv z hz]
      exact hb.trans_le (not_lt.1 fun h => hlow ⟨z, hz, h⟩)
  · by_cases hup : ∃ s ∈ S, a < s
    · obtain ⟨s, hs, has⟩ := hup
      obtain ⟨c, hc₁, hc₂⟩ := exists_between (lt_min hb has)
      have hcS : c ∈ S := hS.out ha hs ⟨hc₁.le, hc₂.le.trans (min_le_right _ _)⟩
      have hfc : f c < f a := hf ha hcS hc₁
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hfc), self_mem_nhdsWithin]
      rintro _ hy ⟨z, hz, rfl⟩
      rw [hinv z hz]
      by_contra hzc
      exact (hf.antitoneOn hcS hz (le_trans (hc₂.le.trans (min_le_left _ _))
        (not_lt.1 hzc))).not_gt hy |>.elim
    · filter_upwards [self_mem_nhdsWithin]
      rintro _ ⟨z, hz, rfl⟩
      rw [hinv z hz]
      exact (not_lt.1 fun h => hup ⟨z, hz, h⟩).trans_lt hb

/-- If a continuous function $P$ has $P(0) < 0$ and no root in $(0, x)$, $x \ge 0$, then
$P(x) \le 0$. -/
private theorem nonpos_of_forall_ne_zero {P : ℝ → ℝ} (hP : Continuous P) (h0 : P 0 < 0) {x : ℝ}
    (hx : 0 ≤ x) (hne : ∀ z ∈ Ioo 0 x, P z ≠ 0) : P x ≤ 0 := by
  by_contra hpos
  obtain ⟨z, hz, hPz⟩ := intermediate_value_Icc hx hP.continuousOn
    ⟨h0.le, (not_le.1 hpos).le⟩
  refine hne z ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩ hPz
  · rintro rfl; exact h0.ne hPz
  · rintro rfl; exact hpos hPz.le

/-- Below every element of $\mathcal{R}_+$, the conditions (23b) and (23c) hold strictly: if
$t'(0) < 0$, $p \ge 1$, $x > 0$ and $x < r$ for every $r \in \mathcal{R}_+$, then
$t'(x) < 0$ and $q(x) > 0$. -/
theorem eval_neg_and_pos_of_lt_criticalRoots (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 < 0)
    {x : ℝ} (hx : 0 < x) (hlt : ∀ r ∈ criticalRoots t p, x < r) :
    (derivative t).eval x < 0 ∧ 0 < (persistenceTest t p).eval x := by
  have hnot : ∀ z, 0 < z → z ≤ x → (derivative t).eval z ≠ 0 ∧ (persistenceTest t p).eval z ≠ 0 :=
    fun z hz hzx => ⟨fun h => (hlt z ⟨hz, Or.inl h⟩).not_ge hzx,
      fun h => (hlt z ⟨hz, Or.inr h⟩).not_ge hzx⟩
  have hq₀ : 0 < (persistenceTest t p).eval 0 := by
    rw [eval_zero_persistenceTest, neg_pos]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < p by omega)) h₀
  refine ⟨lt_of_le_of_ne ?_ (hnot x hx le_rfl).1, lt_of_le_of_ne ?_ (hnot x hx le_rfl).2.symm⟩
  · exact nonpos_of_forall_ne_zero (derivative t).continuous h₀ hx.le
      fun z hz => (hnot z hz.1 hz.2.le).1
  · have := nonpos_of_forall_ne_zero (P := fun z => -(persistenceTest t p).eval z)
      (persistenceTest t p).continuous.neg (neg_neg_of_pos hq₀) hx.le
      fun z hz => neg_ne_zero.2 (hnot z hz.1 hz.2.le).2
    simpa using this

/-- If $t'(0) < 0$ and $\bar\alpha$ is the least element of $\mathcal{R}_+$, then on
$(0, \bar\alpha)$ we have $t' < 0$ and $q > 0$. -/
theorem eval_neg_and_pos_of_isLeast (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 < 0) {αbar : ℝ}
    (hbar : IsLeast (criticalRoots t p) αbar) {x : ℝ} (hx : x ∈ Ioo 0 αbar) :
    (derivative t).eval x < 0 ∧ 0 < (persistenceTest t p).eval x :=
  eval_neg_and_pos_of_lt_criticalRoots hp h₀ hx.1 fun _ hr => hx.2.trans_le (hbar.2 hr)

/-- If $t'(0) < 0$ and $\bar\alpha$ is the least element of $\mathcal{R}_+$, then
$t'(\bar\alpha) \le 0$, so the stationary weight $\sigma(\bar\alpha)$ is nonnegative. -/
theorem stationaryWeight_nonneg_of_isLeast (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 < 0)
    {αbar : ℝ} (hbar : IsLeast (criticalRoots t p) αbar) :
    (derivative t).eval αbar ≤ 0 ∧ 0 ≤ stationaryWeight t p αbar := by
  have hpos : 0 < αbar := hbar.1.1
  have h : (derivative t).eval αbar ≤ 0 :=
    nonpos_of_forall_ne_zero (derivative t).continuous h₀ hpos.le
      fun z hz => (eval_neg_and_pos_of_isLeast hp h₀ hbar hz).1.ne
  refine ⟨h, ?_⟩
  rw [stationaryWeight_of_pos hp hpos]
  exact div_nonneg (neg_nonneg.2 h) (pow_pos hpos p).le

/-- Let $S \subseteq (0, \infty)$ be a nonempty interval on which $t' < 0$ and $q > 0$. Then the
inverse of the stationary weight on $S$ is a minimizer curve of $t$ on $\sigma(S)$, through strict
local minimizers. -/
theorem isMinimizerCurve_invFunOn_stationaryWeight (hp : 1 ≤ p) {S : Set ℝ}
    (hS : S.OrdConnected) (hS₀ : S ⊆ Ioi 0) (hSne : S.Nonempty)
    (hsign : ∀ x ∈ S, (derivative t).eval x < 0 ∧ 0 < (persistenceTest t p).eval x) :
    IsMinimizerCurve (fun α => t.eval α) p (stationaryWeight t p '' S)
      (Function.invFunOn (stationaryWeight t p) S) := by
  have hanti : StrictAntiOn (stationaryWeight t p) S :=
    strictAntiOn_stationaryWeight hp hS hS₀ fun x hx => (hsign x hx).2
  have hcont : ContinuousOn (stationaryWeight t p) S := (continuousOn_stationaryWeight hp).mono hS₀
  refine ⟨hSne.image _, ?_, ?_, continuousOn_invFunOn_of_strictAntiOn hS hanti, ?_⟩
  · exact (hS.isPreconnected.image _ hcont).ordConnected
  · rintro _ ⟨x, hx, rfl⟩
    exact (isStrictLocalMin_regularized_of_pos hp (hS₀ hx) (hsign x hx).1 (hsign x hx).2).1.le
  · rintro _ ⟨x, hx, rfl⟩
    rw [hanti.injOn.leftInvOn_invFunOn hx]
    exact (isStrictLocalMin_regularized_of_pos hp (hS₀ hx) (hsign x hx).1
      (hsign x hx).2).2.isLocalMinOn
      |>.isLocalMin univ_mem

/-- If $t'(0) < 0$ and the stationary weight is strictly decreasing on $(0, a]$, then it maps
$(0, a]$ onto $[\sigma(a), \infty)$. -/
theorem image_Ioc_stationaryWeight (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 < 0) {a : ℝ}
    (ha : 0 < a) (hanti : StrictAntiOn (stationaryWeight t p) (Ioc 0 a)) :
    stationaryWeight t p '' Ioc 0 a = Ici (stationaryWeight t p a) := by
  refine Subset.antisymm ?_ fun σ hσ => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hanti.antitoneOn hx ⟨ha, le_rfl⟩ hx.2
  · obtain ⟨x, hσx, hx⟩ := (((tendsto_stationaryWeight_nhdsGT_zero hp h₀).eventually
      (eventually_ge_atTop σ)).and (Ioc_mem_nhdsGT ha)).exists
    have hsub : Icc x a ⊆ Ioc 0 a := Icc_subset_Ioc_iff hx.2 |>.2 ⟨hx.1, le_rfl⟩
    obtain ⟨z, hz, hzσ⟩ := intermediate_value_Icc' hx.2
      ((continuousOn_stationaryWeight hp).mono (hsub.trans Ioc_subset_Ioi_self)) ⟨hσ, hσx⟩
    exact ⟨z, hsub hz, hzσ⟩

/-- If $t'(0) < 0$, the stationary weight is strictly decreasing on $(0, a]$ and
$\sigma(a) = 0$, then it maps $(0, a)$ onto $(0, \infty)$. -/
theorem image_Ioo_stationaryWeight (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 < 0) {a : ℝ}
    (ha : 0 < a) (hanti : StrictAntiOn (stationaryWeight t p) (Ioc 0 a))
    (ha₀ : stationaryWeight t p a = 0) :
    stationaryWeight t p '' Ioo 0 a = Ioi 0 := by
  refine Subset.antisymm ?_ fun σ (hσ : 0 < σ) => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_Ioi, ← ha₀]
    exact hanti ⟨hx.1, hx.2.le⟩ ⟨ha, le_rfl⟩ hx.2
  · obtain ⟨x, hσx, hx⟩ := (((tendsto_stationaryWeight_nhdsGT_zero hp h₀).eventually
      (eventually_ge_atTop σ)).and (Ioo_mem_nhdsGT ha)).exists
    have hsub : Icc x a ⊆ Ioc 0 a := Icc_subset_Ioc_iff hx.2.le |>.2 ⟨hx.1, le_rfl⟩
    obtain ⟨z, hz, hzσ⟩ := intermediate_value_Icc' hx.2.le
      ((continuousOn_stationaryWeight hp).mono (hsub.trans Ioc_subset_Ioi_self))
      ⟨ha₀ ▸ hσ.le, hσx⟩
    refine ⟨z, ⟨(hsub hz).1, lt_of_le_of_ne hz.2 ?_⟩, hzσ⟩
    rintro rfl
    exact hσ.ne' (hzσ.symm.trans ha₀)

/-- If $p \ge 1$, $\deg t \le p$, $t'(0) < 0$ and $\mathcal{R}_+ = \emptyset$, then the
stationary weight maps $(0, \infty)$ onto $(0, \infty)$. -/
theorem image_Ioi_stationaryWeight (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0) (hR : criticalRoots t p = ∅) :
    stationaryWeight t p '' Ioi 0 = Ioi 0 := by
  refine Subset.antisymm ?_ fun σ (hσ : 0 < σ) => ?_
  · rintro _ ⟨x, (hx : 0 < x), rfl⟩
    rw [mem_Ioi, stationaryWeight_of_pos hp hx]
    exact div_pos (neg_pos.2 (eval_neg_and_pos_of_lt_criticalRoots hp h₀ hx (by simp [hR])).1)
      (pow_pos hx p)
  · obtain ⟨x, hσx, (hx : 0 < x)⟩ := (((tendsto_stationaryWeight_nhdsGT_zero hp h₀).eventually
      (eventually_ge_atTop σ)).and self_mem_nhdsWithin).exists
    obtain ⟨y, (hσy : stationaryWeight t p y ≤ σ), (hy : 0 < y)⟩ :=
      (((tendsto_stationaryWeight_atTop hp ht).eventually (Iic_mem_nhds hσ)).and
        (eventually_gt_atTop 0)).exists
    have hsub : uIcc x y ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset hx hy
    obtain ⟨z, hz, hzσ⟩ := intermediate_value_uIcc ((continuousOn_stationaryWeight hp).mono hsub)
      (mem_uIcc.2 (Or.inr ⟨hσy, hσx⟩))
    exact ⟨z, hsub hz, hzσ⟩

/-- A sign change at a root of odd multiplicity: if $P \ne 0$, $a$ is a root of odd multiplicity
of $P$, and $s P > 0$ on $(b, a)$, then $s P < 0$ on $(a, \beta)$ for some $\beta > a$. -/
theorem exists_sign_change_of_odd_rootMultiplicity {P : ℝ[X]} {a b s : ℝ} (hba : b < a)
    (hP : P ≠ 0) (hodd : Odd (P.rootMultiplicity a)) (hleft : ∀ x ∈ Ioo b a, 0 < s * P.eval x) :
    ∃ β > a, ∀ x ∈ Ioo a β, s * P.eval x < 0 := by
  obtain ⟨g, hPg, hndvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP a
  have hga : g.eval a ≠ 0 := fun h => hndvd (dvd_iff_isRoot.2 h)
  have heval : ∀ x, s * P.eval x = (x - a) ^ P.rootMultiplicity a * (s * g.eval x) := fun x => by
    conv_lhs => rw [hPg]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hba
    simpa using hleft x hx
  have hcont : Continuous fun x => s * g.eval x := continuous_const.mul g.continuous
  have hsg : s * g.eval a < 0 := by
    by_contra hnn
    have hpos : 0 < s * g.eval a := lt_of_le_of_ne (not_lt.1 hnn) (mul_ne_zero hs hga).symm
    have hev : ∀ᶠ x in 𝓝[<] a, 0 < s * g.eval x :=
      nhdsWithin_le_nhds ((hcont.tendsto a).eventually (lt_mem_nhds hpos))
    obtain ⟨x, hx, hxS⟩ := (hev.and (Ioo_mem_nhdsLT hba)).exists
    have h1 := hleft x hxS
    have h2 : (x - a) ^ P.rootMultiplicity a < 0 := hodd.pow_neg (sub_neg.2 hxS.2)
    rw [heval] at h1
    nlinarith
  obtain ⟨β, hβ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (nhdsWithin_le_nhds ((hcont.tendsto a).eventually (gt_mem_nhds hsg)) : _ ∈ 𝓝[>] a)
  refine ⟨β, hβ, fun x hx => ?_⟩
  rw [heval]
  exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.2 hx.1) _) (hsub hx)

/-- Just to the right of $\bar\alpha$ there are no local minimizers: under the hypotheses of
Theorem 3 of [cartis2026efficient], there is $\beta > \bar\alpha$ such that no
$x \in (\bar\alpha, \beta)$ is a local minimizer of $m_\sigma$ for any $\sigma \ge 0$. -/
theorem exists_not_isLocalMin_of_isLeast (hp : 1 ≤ p) (h₀ : (derivative t).eval 0 < 0)
    {αbar : ℝ} (hbar : IsLeast (criticalRoots t p) αbar)
    (hodd : Odd ((derivative t).rootMultiplicity αbar) ∨
      Odd ((persistenceTest t p).rootMultiplicity αbar)) :
    ∃ β > αbar, ∀ x ∈ Ioo αbar β, ∀ σ, 0 ≤ σ →
      ¬ IsLocalMin (regularized (fun α => t.eval α) p σ) x := by
  obtain ⟨hne₁, hne₂⟩ := persistenceTest_ne_zero hp h₀.ne
  have hpos : 0 < αbar := hbar.1.1
  have hchange : ∃ β > αbar, ∀ x ∈ Ioo αbar β,
      0 < (derivative t).eval x ∨ (persistenceTest t p).eval x < 0 := by
    rcases hodd with hodd | hodd
    · obtain ⟨β, hβ, h⟩ := exists_sign_change_of_odd_rootMultiplicity (s := -1) hpos hne₁ hodd
        fun x hx => by linarith [(eval_neg_and_pos_of_isLeast hp h₀ hbar hx).1]
      exact ⟨β, hβ, fun x hx => Or.inl (by linarith [h x hx])⟩
    · obtain ⟨β, hβ, h⟩ := exists_sign_change_of_odd_rootMultiplicity (s := 1) hpos hne₂ hodd
        fun x hx => by linarith [(eval_neg_and_pos_of_isLeast hp h₀ hbar hx).2]
      exact ⟨β, hβ, fun x hx => Or.inr (by linarith [h x hx])⟩
  obtain ⟨β, hβ, h⟩ := hchange
  refine ⟨β, hβ, fun x hx σ hσ hmin => ?_⟩
  obtain ⟨-, h₁, h₂⟩ := conditions_of_isLocalMin_regularized_of_pos hp hσ (hpos.trans hx.1) hmin
  rcases h x hx with h₃ | h₃ <;> linarith

/-- A persistent minimizer curve stays in $(0, \bar\alpha]$: under the hypotheses of
`Subproblem.le_of_isPersistentRegularizedMinimizer`, if $(I, \psi)$ is a minimizer curve of $t$
with persistent domain and $\sigma \in I$, then $\psi(\sigma) \le \bar\alpha$. -/
theorem IsMinimizerCurve.le_of_isPersistent (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0) {αbar : ℝ} (hbar : IsLeast (criticalRoots t p) αbar)
    (hodd : Odd ((derivative t).rootMultiplicity αbar) ∨
      Odd ((persistenceTest t p).rootMultiplicity αbar))
    {I : Set ℝ} {ψ : ℝ → ℝ} (h : IsMinimizerCurve (fun α => t.eval α) p I ψ)
    (hI : IsPersistent I) (hσ : σ ∈ I) : ψ σ ≤ αbar := by
  obtain ⟨β, hβ, hgap⟩ := exists_not_isLocalMin_of_isLeast hp h₀ hbar hodd
  have hlim := h.tendsto_zero_of_isPersistent hp ht h₀.ne hI
  obtain ⟨c, hc⟩ := hI
  obtain ⟨σ₁, hσ₁c, hσ₁⟩ :=
    ((eventually_gt_atTop c).and (hlim.eventually (gt_mem_nhds hbar.1.1))).exists
  by_contra hgt
  push Not at hgt
  have hmin : αbar < min β (ψ σ) := lt_min hβ hgt
  set x := (αbar + min β (ψ σ)) / 2 with hx
  have hx₁ : αbar < x := by rw [hx]; linarith
  have hx₂ : x < β := by rw [hx]; linarith [min_le_left β (ψ σ)]
  have hx₃ : x < ψ σ := by rw [hx]; linarith [min_le_right β (ψ σ)]
  have hsub : uIcc σ σ₁ ⊆ I := h.ordConnected.uIcc_subset hσ (hc hσ₁c)
  obtain ⟨σ₂, hσ₂, hψ⟩ := intermediate_value_uIcc (h.continuousOn.mono hsub)
    (mem_uIcc.2 (Or.inr ⟨(hσ₁.trans hx₁).le, hx₃.le⟩))
  exact hgap x ⟨hx₁, hx₂⟩ σ₂ (h.subset_Ici (hsub hσ₂)) (hψ ▸ h.isLocalMin σ₂ (hsub hσ₂))

/-! ### Theorem 3 -/

/-- Every point of a persistent minimizer curve is positive: if $p \ge 1$, $\deg t \le p$,
$t'(0) < 0$, $(I, \psi)$ is a minimizer curve of $t$ with persistent domain and $\sigma \in I$,
then $\psi(\sigma) > 0$. -/
theorem IsMinimizerCurve.pos_of_isPersistent (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0) {I : Set ℝ} {ψ : ℝ → ℝ}
    (h : IsMinimizerCurve (fun α => t.eval α) p I ψ) (hI : IsPersistent I) (hσ : σ ∈ I) :
    0 < ψ σ := by
  have hlim := h.tendsto_zero_of_isPersistent hp ht h₀.ne hI
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), (derivative t).eval x < 0 :=
    (derivative t).continuous.continuousAt.eventually (gt_mem_nhds h₀)
  obtain ⟨c, hc⟩ := hI
  obtain ⟨σ₁, hσ₁c, hσ₁⟩ := ((eventually_gt_atTop c).and (hlim.eventually hnear)).exists
  have hσ₁I : σ₁ ∈ I := hc hσ₁c
  have hloc := fun σ (hσ : σ ∈ I) => h.isLocalMin σ hσ
  have hne := fun σ (hσ : σ ∈ I) =>
    ne_zero_of_isLocalMin_regularized_eval hp h₀.ne (hloc σ hσ)
  have hpos₁ : 0 < ψ σ₁ := pos_of_isLocalMin_regularized_of_eval_neg hp (h.subset_Ici hσ₁I)
    (hne σ₁ hσ₁I) (hloc σ₁ hσ₁I) hσ₁
  by_contra hle
  have hsub : uIcc σ σ₁ ⊆ I := h.ordConnected.uIcc_subset hσ hσ₁I
  obtain ⟨σ₂, hσ₂, hψ⟩ := intermediate_value_uIcc (h.continuousOn.mono hsub)
    (mem_uIcc.2 (Or.inl ⟨not_lt.1 hle, hpos₁.le⟩))
  exact hne σ₂ (hsub hσ₂) hψ

/-- If $p \ge 1$, $\deg t \le p$ and $t'(0) < 0$, every persistent regularized minimizer of $t$
is positive. -/
theorem pos_of_isPersistentRegularizedMinimizer (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0)
    (h : IsPersistentRegularizedMinimizer (fun α => t.eval α) p α) : 0 < α := by
  obtain ⟨-, I, ψ, hmax, hI, σ, hσ, rfl⟩ := h
  exact hmax.toIsMinimizerCurve.pos_of_isPersistent hp ht h₀ hI hσ

/-- If $p \ge 1$, $\deg t \le p$ and $t'(0) > 0$, every persistent regularized minimizer of $t$
is negative (by reflection, Remark 2 of [cartis2026efficient]). -/
theorem neg_of_isPersistentRegularizedMinimizer (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : 0 < (derivative t).eval 0)
    (h : IsPersistentRegularizedMinimizer (fun α => t.eval α) p α) : α < 0 := by
  set u := t.comp (-X)
  have hfun : (fun α => t.eval α) ∘ (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) =
      fun α => u.eval α := by
    funext x; simp [u]
  have hu : u.natDegree ≤ p := by
    simp only [u, natDegree_comp, natDegree_neg, natDegree_X, mul_one]; exact ht
  have hu₀ : (derivative u).eval 0 < 0 := by
    simpa [u, derivative_comp] using h₀
  have h' : IsPersistentRegularizedMinimizer (fun α => u.eval α) p (-α) := by
    rw [← hfun, isPersistentRegularizedMinimizer_comp_linearIsometryEquiv_iff]
    simpa using h
  linarith [pos_of_isPersistentRegularizedMinimizer hp hu hu₀ h']

/-- **Theorem 3** of [cartis2026efficient], second part: if $p \ge 1$, $t'(0) < 0$, $\alpha > 0$
and $\alpha < r$ for every $r \in \mathcal{R}_+$, then $\alpha$ is a persistent regularized
minimizer of $t$. The degree bound $\deg t \le p$ of the source is not needed: the curve through
$\alpha$ is the inverse of the stationary weight on $(0, \alpha]$, defined on
$[\sigma(\alpha), \infty)$. -/
theorem isPersistentRegularizedMinimizer_of_lt_criticalRoots (hp : 1 ≤ p)
    (h₀ : (derivative t).eval 0 < 0) (hα : 0 < α) (hlt : ∀ r ∈ criticalRoots t p, α < r) :
    IsPersistentRegularizedMinimizer (fun α => t.eval α) p α := by
  have hsign : ∀ x ∈ Ioc 0 α,
      (derivative t).eval x < 0 ∧ 0 < (persistenceTest t p).eval x := fun x hx =>
    eval_neg_and_pos_of_lt_criticalRoots hp h₀ hx.1 fun r hr => hx.2.trans_lt (hlt r hr)
  have hanti : StrictAntiOn (stationaryWeight t p) (Ioc 0 α) :=
    strictAntiOn_stationaryWeight hp ordConnected_Ioc Ioc_subset_Ioi_self
      fun x hx => (hsign x hx).2
  have hc := isMinimizerCurve_invFunOn_stationaryWeight hp ordConnected_Ioc Ioc_subset_Ioi_self
    ⟨α, hα, le_rfl⟩ hsign
  rw [image_Ioc_stationaryWeight hp h₀ hα hanti] at hc
  have hσ := (isStrictLocalMin_regularized_of_pos hp hα (hsign α ⟨hα, le_rfl⟩).1
    (hsign α ⟨hα, le_rfl⟩).2).1
  have h := isPersistentRegularizedMinimizer_of_mem_image hc
    ⟨stationaryWeight t p α, Ioi_subset_Ici_self⟩ self_mem_Ici hσ
  rwa [hanti.injOn.leftInvOn_invFunOn ⟨hα, le_rfl⟩] at h

/-- **Theorem 3** of [cartis2026efficient], case $\mathcal{R}_+ = \emptyset$: if $p \ge 1$,
$\deg t \le p$, $t'(0) < 0$ and $\mathcal{R}_+ = \emptyset$, then $\alpha$ is a persistent
regularized minimizer of $t$ if and only if $\alpha > 0$. -/
theorem isPersistentRegularizedMinimizer_iff_of_criticalRoots_eq_empty (hp : 1 ≤ p)
    (ht : t.natDegree ≤ p) (h₀ : (derivative t).eval 0 < 0) (hR : criticalRoots t p = ∅) :
    IsPersistentRegularizedMinimizer (fun α => t.eval α) p α ↔ 0 < α := by
  exact ⟨pos_of_isPersistentRegularizedMinimizer hp ht h₀,
    fun hα => isPersistentRegularizedMinimizer_of_lt_criticalRoots hp h₀ hα (by simp [hR])⟩

/-- **Theorem 3** of [cartis2026efficient], first part, generalized: if $p \ge 1$,
$\deg t \le p$, $t'(0) < 0$, $\bar\alpha$ is the least element of $\mathcal{R}_+$, and
$\bar\alpha$ is a root of odd multiplicity of $t'$ or of $q$, then every persistent regularized
minimizer $\alpha$ of $t$ satisfies $0 < \alpha \le \bar\alpha$. -/
theorem le_of_isPersistentRegularizedMinimizer (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0) {αbar : ℝ} (hbar : IsLeast (criticalRoots t p) αbar)
    (hodd : Odd ((derivative t).rootMultiplicity αbar) ∨
      Odd ((persistenceTest t p).rootMultiplicity αbar))
    (h : IsPersistentRegularizedMinimizer (fun α => t.eval α) p α) : 0 < α ∧ α ≤ αbar := by
  obtain ⟨-, I, ψ, hmax, hI, σ, hσ, rfl⟩ := h
  exact ⟨hmax.toIsMinimizerCurve.pos_of_isPersistent hp ht h₀ hI hσ,
    hmax.toIsMinimizerCurve.le_of_isPersistent hp ht h₀ hbar hodd hI hσ⟩

/-- Under the hypotheses of Theorem 3 of [cartis2026efficient] with $\bar\alpha$ the least element
of $\mathcal{R}_+$, the stationary weight is strictly decreasing on $(0, \bar\alpha]$. -/
theorem strictAntiOn_stationaryWeight_Ioc_of_isLeast (hp : 1 ≤ p)
    (h₀ : (derivative t).eval 0 < 0) {αbar : ℝ} (hbar : IsLeast (criticalRoots t p) αbar) :
    StrictAntiOn (stationaryWeight t p) (Ioc 0 αbar) :=
  strictAntiOn_stationaryWeight_of_interior hp ordConnected_Ioc Ioc_subset_Ioi_self
    (by rw [interior_Ioc]; exact fun x hx => (eval_neg_and_pos_of_isLeast hp h₀ hbar hx).2)

/-- A persistent minimizer curve is the inverse of the stationary weight: under the hypotheses of
`Subproblem.le_of_isPersistentRegularizedMinimizer`, if $(I, \psi)$ is a minimizer curve with
persistent domain and $\sigma \in I$, then $\psi(\sigma) \in (0, \bar\alpha]$ and
$\sigma = \sigma(\psi(\sigma))$. -/
theorem IsMinimizerCurve.mem_Ioc_and_stationaryWeight_eq (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0) {αbar : ℝ} (hbar : IsLeast (criticalRoots t p) αbar)
    (hodd : Odd ((derivative t).rootMultiplicity αbar) ∨
      Odd ((persistenceTest t p).rootMultiplicity αbar))
    {I : Set ℝ} {ψ : ℝ → ℝ} (h : IsMinimizerCurve (fun α => t.eval α) p I ψ)
    (hI : IsPersistent I) (hσ : σ ∈ I) :
    ψ σ ∈ Ioc 0 αbar ∧ stationaryWeight t p (ψ σ) = σ := by
  have h₁ := h.pos_of_isPersistent hp ht h₀ hI hσ
  refine ⟨⟨h₁, h.le_of_isPersistent hp ht h₀ hbar hodd hI hσ⟩, ?_⟩
  rw [stationaryWeight_of_pos hp h₁]
  exact (conditions_of_isLocalMin_regularized_of_pos hp (h.subset_Ici hσ) h₁
    (h.isLocalMin σ hσ)).1.symm

/-- **Corollary 1** of [cartis2026efficient], under the hypotheses of
`Subproblem.le_of_isPersistentRegularizedMinimizer`: there is a minimizer curve $(I, \psi)$ of
$t$ that persists from $0$ and has a bounded image if and only if $t'(\bar\alpha) = 0$. -/
theorem exists_bounded_globallyPersistent_iff (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0) {αbar : ℝ} (hbar : IsLeast (criticalRoots t p) αbar)
    (hodd : Odd ((derivative t).rootMultiplicity αbar) ∨
      Odd ((persistenceTest t p).rootMultiplicity αbar)) :
    (∃ (I : Set ℝ) (ψ : ℝ → ℝ), IsMinimizerCurve (fun α => t.eval α) p I ψ ∧ PersistsFrom I 0 ∧
      Bornology.IsBounded (ψ '' I)) ↔ (derivative t).eval αbar = 0 := by
  have hpos : 0 < αbar := hbar.1.1
  have hanti := strictAntiOn_stationaryWeight_Ioc_of_isLeast hp h₀ hbar
  have hw : stationaryWeight t p αbar = 0 ↔ (derivative t).eval αbar = 0 := by
    rw [stationaryWeight_of_pos hp hpos, div_eq_zero_iff, neg_eq_zero]
    exact or_iff_left (pow_ne_zero p hpos.ne')
  rw [← hw]
  constructor
  · rintro ⟨I, ψ, h, hI, -⟩
    have hle : ∀ σ > 0, stationaryWeight t p αbar ≤ σ := fun σ hσ => by
      obtain ⟨hmem, heq⟩ := h.mem_Ioc_and_stationaryWeight_eq hp ht h₀ hbar hodd ⟨0, hI⟩
        (hI hσ)
      rw [← heq]
      exact hanti.antitoneOn hmem ⟨hpos, le_rfl⟩ hmem.2
    refine le_antisymm (not_lt.1 fun hlt => ?_) (stationaryWeight_nonneg_of_isLeast hp h₀ hbar).2
    linarith [hle _ (half_pos hlt)]
  · intro hzero
    have hsign : ∀ x ∈ Ioo 0 αbar,
        (derivative t).eval x < 0 ∧ 0 < (persistenceTest t p).eval x := fun x hx =>
      eval_neg_and_pos_of_isLeast hp h₀ hbar hx
    have hanti' : StrictAntiOn (stationaryWeight t p) (Ioo 0 αbar) :=
      hanti.mono Ioo_subset_Ioc_self
    refine ⟨_, _, isMinimizerCurve_invFunOn_stationaryWeight hp ordConnected_Ioo
      Ioo_subset_Ioi_self (nonempty_Ioo.2 hpos) hsign, ?_, ?_⟩
    · rw [image_Ioo_stationaryWeight hp h₀ hpos hanti hzero]
      exact subset_rfl
    · rw [hanti'.injOn.leftInvOn_invFunOn.image_image]
      exact Metric.isBounded_Ioo 0 αbar

/-- An order-theoretic uniqueness criterion: if $(D, g)$ is a minimizer curve with persistent
domain such that every minimizer curve $(J, \varphi)$ with persistent domain has $J \subseteq D$ and
$\varphi = g$ on $J$, then $(D, g)$ is maximal, and every maximal minimizer curve with persistent
domain is $(D, g)$. -/
private theorem isMaximal_and_unique_of_forall {T : ℝ → ℝ} {D : Set ℝ} {g : ℝ → ℝ}
    (hg : IsMinimizerCurve T p D g) (hD : IsPersistent D)
    (hK : ∀ (J : Set ℝ) (φ : ℝ → ℝ), IsMinimizerCurve T p J φ → IsPersistent J →
      J ⊆ D ∧ EqOn φ g J) :
    IsMaximalMinimizerCurve T p D g ∧
      ∀ (J : Set ℝ) (φ : ℝ → ℝ), IsMaximalMinimizerCurve T p J φ → IsPersistent J →
        J = D ∧ EqOn φ g J := by
  refine ⟨⟨hg, fun J ψ' hJ hDJ _ => ?_⟩, fun J φ hJ hJp => ?_⟩
  · obtain ⟨c, hc⟩ := hD
    exact (hK J ψ' hJ ⟨c, hc.trans hDJ⟩).1.antisymm hDJ
  · obtain ⟨hJD, heq⟩ := hK J φ hJ.toIsMinimizerCurve hJp
    exact ⟨(hJ.eq_of_le D g hg hJD heq.symm).symm, heq⟩

/-- The persistent maximal minimizer curve, existence and uniqueness, in terms of a canonical
curve $(D, g)$. -/
private theorem exists_canonical_curve (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0)
    (hR : criticalRoots t p = ∅ ∨ ∃ αbar, IsLeast (criticalRoots t p) αbar ∧
      (Odd ((derivative t).rootMultiplicity αbar) ∨
        Odd ((persistenceTest t p).rootMultiplicity αbar))) :
    ∃ (D : Set ℝ) (g : ℝ → ℝ), IsMinimizerCurve (fun α => t.eval α) p D g ∧ IsPersistent D ∧
      (∀ (J : Set ℝ) (φ : ℝ → ℝ), IsMinimizerCurve (fun α => t.eval α) p J φ →
        IsPersistent J → J ⊆ D ∧ EqOn φ g J) ∧
      (Bornology.IsBounded (g '' D) ↔ (criticalRoots t p).Nonempty) := by
  set w := stationaryWeight t p
  rcases hR with hR | ⟨αbar, hbar, hodd⟩
  · -- `𝓡₊ = ∅`: the curve is the inverse of `w` on `(0, ∞)`, defined on `(0, ∞)`.
    have hsign : ∀ x ∈ Ioi (0 : ℝ),
        (derivative t).eval x < 0 ∧ 0 < (persistenceTest t p).eval x := fun x hx =>
      eval_neg_and_pos_of_lt_criticalRoots hp h₀ hx (by simp [hR])
    have hanti : StrictAntiOn w (Ioi 0) :=
      strictAntiOn_stationaryWeight hp ordConnected_Ioi subset_rfl fun x hx => (hsign x hx).2
    have himage : w '' Ioi 0 = Ioi 0 := image_Ioi_stationaryWeight hp ht h₀ hR
    refine ⟨w '' Ioi 0, Function.invFunOn w (Ioi 0),
      isMinimizerCurve_invFunOn_stationaryWeight hp ordConnected_Ioi subset_rfl
        nonempty_Ioi hsign, ⟨0, himage.symm.subset⟩, fun J φ hJ hJp => ?_, ?_⟩
    · have hK : ∀ σ ∈ J, σ ∈ w '' Ioi 0 ∧ φ σ = Function.invFunOn w (Ioi 0) σ := fun σ hσ => by
        have h₁ := hJ.pos_of_isPersistent hp ht h₀ hJp hσ
        have h₂ : w (φ σ) = σ := by
          simp only [w]
          rw [stationaryWeight_of_pos hp h₁]
          exact (conditions_of_isLocalMin_regularized_of_pos hp (hJ.subset_Ici hσ) h₁
            (hJ.isLocalMin σ hσ)).1.symm
        refine ⟨⟨φ σ, h₁, h₂⟩, ?_⟩
        have := hanti.injOn.leftInvOn_invFunOn h₁
        rw [h₂] at this
        exact this.symm
      exact ⟨fun σ hσ => (hK σ hσ).1, fun σ hσ => (hK σ hσ).2⟩
    · rw [hanti.injOn.leftInvOn_invFunOn.image_image, hR]
      simp only [Set.not_nonempty_empty, iff_false]
      exact fun hb => not_bddAbove_Ioi 0 hb.bddAbove
  · -- `ᾱ` exists: the curve is the inverse of `w` on `(0, ᾱ]`, restricted to the weights `σ`
    -- for which it is a local minimizer of `m_σ`; this is `(w ᾱ, ∞)` or `[w ᾱ, ∞)`.
    have hpos : 0 < αbar := hbar.1.1
    have hanti : StrictAntiOn w (Ioc 0 αbar) :=
      strictAntiOn_stationaryWeight_Ioc_of_isLeast hp h₀ hbar
    have himage : w '' Ioc 0 αbar = Ici (w αbar) := image_Ioc_stationaryWeight hp h₀ hpos hanti
    have hc₀ : 0 ≤ w αbar := (stationaryWeight_nonneg_of_isLeast hp h₀ hbar).2
    set g := Function.invFunOn w (Ioc 0 αbar)
    have hginv : ∀ x ∈ Ioc 0 αbar, g (w x) = x := fun x hx => hanti.injOn.leftInvOn_invFunOn hx
    have hgmem : ∀ σ, w αbar ≤ σ → g σ ∈ Ioc 0 αbar ∧ w (g σ) = σ := fun σ hσ => by
      have hσ' : σ ∈ Ici (w αbar) := hσ
      rw [← himage] at hσ'
      obtain ⟨x, hx, rfl⟩ := hσ'
      rw [hginv x hx]
      exact ⟨hx, rfl⟩
    set D := {σ | w αbar ≤ σ ∧ IsLocalMin (regularized (fun α => t.eval α) p σ) (g σ)}
    have hIoi : Ioi (w αbar) ⊆ D := fun σ (hσ : w αbar < σ) => by
      obtain ⟨hmem, heq⟩ := hgmem σ hσ.le
      have hlt : g σ < αbar := lt_of_le_of_ne hmem.2 fun h => by
        rw [h] at heq; exact hσ.ne heq
      have hs := eval_neg_and_pos_of_isLeast hp h₀ hbar ⟨hmem.1, hlt⟩
      have hmin := (isStrictLocalMin_regularized_of_pos hp hmem.1 hs.1 hs.2).2.isLocalMinOn
        |>.isLocalMin univ_mem
      rw [show stationaryWeight t p (g σ) = σ from heq] at hmin
      exact ⟨hσ.le, hmin⟩
    have hcurve : IsMinimizerCurve (fun α => t.eval α) p D g := by
      refine ⟨⟨w αbar + 1, hIoi (show w αbar < w αbar + 1 from lt_add_one _)⟩,
        ⟨fun x hx y _ z hz => ?_⟩,
        fun σ hσ => hc₀.trans hσ.1, ?_, fun σ hσ => hσ.2⟩
      · rcases eq_or_lt_of_le hz.1 with rfl | hxz
        · exact hx
        · exact hIoi (hx.1.trans_lt hxz)
      · refine ((continuousOn_invFunOn_of_strictAntiOn ordConnected_Ioc hanti).mono ?_)
        rw [himage]
        exact fun σ hσ => hσ.1
    refine ⟨D, g, hcurve, ⟨w αbar, hIoi⟩, fun J φ hJ hJp => ?_, ?_⟩
    · have hK : ∀ σ ∈ J, σ ∈ D ∧ φ σ = g σ := fun σ hσ => by
        obtain ⟨hmem, heq⟩ := hJ.mem_Ioc_and_stationaryWeight_eq hp ht h₀ hbar hodd hJp hσ
        have hφg : φ σ = g σ := by
          have := hginv _ hmem
          rw [show w (φ σ) = σ from heq] at this
          exact this.symm
        refine ⟨⟨?_, hφg ▸ hJ.isLocalMin σ hσ⟩, hφg⟩
        rw [← heq]
        exact hanti.antitoneOn hmem ⟨hpos, le_rfl⟩ hmem.2
      exact ⟨fun σ hσ => (hK σ hσ).1, fun σ hσ => (hK σ hσ).2⟩
    · refine iff_of_true ((Metric.isBounded_Ioc 0 αbar).subset ?_) ⟨αbar, hbar.1⟩
      rintro _ ⟨σ, hσ, rfl⟩
      exact (hgmem σ hσ.1).1

/-- The persistent maximal minimizer curve is unique (§4.3 of [cartis2026efficient], before
Theorem 3). Let $p \ge 1$, $\deg t \le p$ and $t'(0) < 0$, and suppose that either
$\mathcal{R}_+ = \emptyset$ or its least element is a root of odd multiplicity of $t'$ or of $q$.
Then $t$ has a maximal minimizer curve with persistent domain; any two such curves have the same
domain and agree on it; and such a curve has a bounded image if and only if
$\mathcal{R}_+ \ne \emptyset$.

The curve is the inverse of the stationary weight on $(0, \bar\alpha]$ (on $(0, \infty)$ if
$\mathcal{R}_+ = \emptyset$). Its domain is $(0, \infty)$ if $\mathcal{R}_+ = \emptyset$; otherwise
it is $(\sigma(\bar\alpha), \infty)$, together with $\sigma(\bar\alpha) \ge 0$ exactly when
$\bar\alpha$ is a local minimizer of $m_{\sigma(\bar\alpha)}$. -/
theorem existsUnique_isMaximalMinimizerCurve_isPersistent (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0)
    (hR : criticalRoots t p = ∅ ∨ ∃ αbar, IsLeast (criticalRoots t p) αbar ∧
      (Odd ((derivative t).rootMultiplicity αbar) ∨
        Odd ((persistenceTest t p).rootMultiplicity αbar))) :
    (∃ (I : Set ℝ) (ψ : ℝ → ℝ), IsMaximalMinimizerCurve (fun α => t.eval α) p I ψ ∧
      IsPersistent I) ∧
    (∀ (I J : Set ℝ) (ψ φ : ℝ → ℝ), IsMaximalMinimizerCurve (fun α => t.eval α) p I ψ →
      IsPersistent I → IsMaximalMinimizerCurve (fun α => t.eval α) p J φ → IsPersistent J →
      I = J ∧ EqOn ψ φ I) ∧
    (∀ (I : Set ℝ) (ψ : ℝ → ℝ), IsMaximalMinimizerCurve (fun α => t.eval α) p I ψ →
      IsPersistent I → (Bornology.IsBounded (ψ '' I) ↔ (criticalRoots t p).Nonempty)) := by
  obtain ⟨D, g, hg, hD, hK, hb⟩ := exists_canonical_curve hp ht h₀ hR
  obtain ⟨hmax, huniq⟩ := isMaximal_and_unique_of_forall hg hD hK
  refine ⟨⟨D, g, hmax, hD⟩, fun I J ψ φ hI hIp hJ hJp => ?_, fun I ψ hI hIp => ?_⟩
  · obtain ⟨rfl, h₁⟩ := huniq I ψ hI hIp
    obtain ⟨rfl, h₂⟩ := huniq J φ hJ hJp
    exact ⟨rfl, h₁.trans h₂.symm⟩
  · obtain ⟨rfl, h₁⟩ := huniq I ψ hI hIp
    rw [h₁.image_eq]
    exact hb

/-! ### Relaxed conditions and the quadratic case -/

/-- The relaxed conditions (26)–(27) of [cartis2026efficient]: let $p \ge 1$, $\alpha > 0$,
$\sigma \ge 0$ and $\xi \in \mathbb{R}$ with $t'(\alpha) + \sigma\alpha^p \le \xi$ and
$t''(\alpha) + p\sigma\alpha^{p-1} \ge 0$. Then $\sigma \le (\xi - t'(\alpha))/\alpha^p$,
$\xi - t'(\alpha) \ge 0$ and $t''(\alpha)\alpha + p(\xi - t'(\alpha)) \ge 0$. -/
theorem relaxed_conditions_of_deriv_le (hp : 1 ≤ p) (hα : 0 < α) (hσ : 0 ≤ σ) {ξ : ℝ}
    (h₁ : (derivative t).eval α + σ * α ^ p ≤ ξ)
    (h₂ : 0 ≤ (derivative (derivative t)).eval α + p * σ * α ^ (p - 1)) :
    σ ≤ (ξ - (derivative t).eval α) / α ^ p ∧ 0 ≤ ξ - (derivative t).eval α ∧
      0 ≤ (derivative (derivative t)).eval α * α + p * (ξ - (derivative t).eval α) := by
  have hαp : 0 < α ^ p := pow_pos hα p
  have hpow : α ^ (p - 1) * α = α ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have h₃ : 0 ≤ σ * α ^ p := mul_nonneg hσ hαp.le
  refine ⟨(le_div_iff₀ hαp).2 (by linarith), by linarith, ?_⟩
  have h₄ := mul_nonneg h₂ hα.le
  have e : ((derivative (derivative t)).eval α + p * σ * α ^ (p - 1)) * α =
      (derivative (derivative t)).eval α * α + p * (σ * α ^ p) := by rw [← hpow]; ring
  rw [e] at h₄
  nlinarith [mul_le_mul_of_nonneg_left (show σ * α ^ p ≤ ξ - (derivative t).eval α by linarith)
    (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-- For $\deg t \le 2$ the derivatives are affine and constant:
$t'(x) = t'_1 x + t'_0$ and $t''(x) = t'_1$, with $t'_i$ the coefficients of $t'$. -/
private theorem eval_derivative_of_natDegree_le_two (ht : t.natDegree ≤ 2) (x : ℝ) :
    (derivative t).eval x = (derivative t).coeff 1 * x + (derivative t).coeff 0 ∧
      (derivative (derivative t)).eval x = (derivative t).coeff 1 := by
  have hdeg : (derivative t).natDegree ≤ 1 := (natDegree_derivative_le t).trans (by omega)
  have h := eq_X_add_C_of_natDegree_le_one hdeg
  constructor
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

/-- Footnote 10 of [cartis2026efficient]: if $\deg t \le 2$ and $\sigma > 0$, then $m_\sigma$ (with
$p = 2$) has at most one local minimizer in $(0, \infty)$. -/
theorem subsingleton_isLocalMin_regularized_of_natDegree_le_two (ht : t.natDegree ≤ 2)
    (hσ : 0 < σ) :
    {α | 0 < α ∧ IsLocalMin (regularized (fun α => t.eval α) 2 σ) α}.Subsingleton := by
  set a := (derivative t).coeff 1
  set b := (derivative t).coeff 0
  have key : ∀ x, 0 < x → IsLocalMin (regularized (fun α => t.eval α) 2 σ) x →
      σ * x ^ 2 + a * x + b = 0 ∧ 0 ≤ a + 2 * σ * x := fun x hx hmin => by
    obtain ⟨h₁, -, h₃⟩ := conditions_of_isLocalMin_regularized_of_pos (le_refl 1 |>.trans
      (by norm_num)) hσ.le hx hmin
    obtain ⟨e₁, e₂⟩ := eval_derivative_of_natDegree_le_two ht x
    rw [e₁, eq_div_iff (pow_ne_zero 2 hx.ne')] at h₁
    rw [eval_persistenceTest, e₁, e₂] at h₃
    push_cast at h₃
    refine ⟨by linarith, (mul_nonneg_iff_of_pos_left hx).1 (by nlinarith)⟩
  rintro α ⟨hα, hαmin⟩ β ⟨hβ, hβmin⟩
  obtain ⟨h₁, h₂⟩ := key α hα hαmin
  obtain ⟨h₃, h₄⟩ := key β hβ hβmin
  have h₅ : (α - β) * (σ * (α + β) + a) = 0 := by linear_combination h₁ - h₃
  rcases mul_eq_zero.1 h₅ with h | h
  · linarith
  · have : σ * (α - β) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hσ.ne'
    · linarith

/-- Footnote 10 of [cartis2026efficient]: if $\deg t \le 2$, $\sigma > 0$ and $t'(0) < 0$, then
$m_\sigma$ (with $p = 2$) has a local minimizer in $(0, \infty)$. -/
theorem exists_isLocalMin_regularized_of_natDegree_le_two (ht : t.natDegree ≤ 2) (hσ : 0 < σ)
    (h₀ : (derivative t).eval 0 < 0) :
    ∃ α, 0 < α ∧ IsLocalMin (regularized (fun α => t.eval α) 2 σ) α := by
  set a := (derivative t).coeff 1
  set b := (derivative t).coeff 0
  have hb : b < 0 := by
    have := (eval_derivative_of_natDegree_le_two ht 0).1
    rw [mul_zero, zero_add] at this
    rw [this] at h₀; exact h₀
  set r := Real.sqrt (a ^ 2 - 4 * σ * b)
  have hr2 : r ^ 2 = a ^ 2 - 4 * σ * b := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hra : a < r := by
    by_contra h
    nlinarith
  have hrpos : 0 < r := lt_of_le_of_ne hr0 fun h => by
    rw [← h] at hr2
    nlinarith [mul_pos hσ (neg_pos.2 hb), sq_nonneg a]
  set α := (r - a) / (2 * σ)
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have hroot : σ * α ^ 2 + a * α + b = 0 := by
    simp only [α]
    field_simp
    linear_combination hr2
  have hslope : a + 2 * σ * α = r := by
    simp only [α]
    field_simp
    ring
  obtain ⟨e₁, e₂⟩ := eval_derivative_of_natDegree_le_two ht α
  have h₁ : (derivative t).eval α < 0 := by
    rw [e₁]; nlinarith [pow_pos hα 2]
  have h₂ : 0 < (persistenceTest t 2).eval α := by
    rw [eval_persistenceTest, e₁, e₂]
    push_cast
    nlinarith [mul_pos hα hrpos]
  obtain ⟨-, hmin⟩ := isStrictLocalMin_regularized_of_pos (by norm_num) hα h₁ h₂
  have hw : stationaryWeight t 2 α = σ := by
    rw [stationaryWeight_of_pos (by norm_num) hα, e₁, div_eq_iff (pow_ne_zero 2 hα.ne')]
    linarith
  rw [hw] at hmin
  exact ⟨α, hα, hmin.isLocalMinOn.isLocalMin univ_mem⟩

end Subproblem

end
