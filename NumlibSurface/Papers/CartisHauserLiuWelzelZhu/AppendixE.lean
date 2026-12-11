/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section01

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, Appendix E: the generalized norm termination condition

Appendix E of [cartis2026efficient] studies the subproblem termination condition (TC.g) of
Gratton and Toint [gratton2023adaptive],
$$\|\nabla t^p_{x_k}(s_k)\| \le \theta\sigma_k\|s_k\|^p,$$
which bounds the gradient of the Taylor expansion (1) instead of the gradient of the model (2).
The appendix recalls that an exact subproblem solution satisfies (TC.g) with $\theta = 1$, while
the converse fails, so (TC.g) with $\theta = 1$ is still an inexact condition. The proof uses the
derivative of the regularization term, `Subproblem.hasFDerivAt_regularized`.

## Main definitions

* (TC.g), `CartisHauserLiuWelzelZhu.tc_g`: the generalized norm termination condition.

## Main results

* Appendix E, `CartisHauserLiuWelzelZhu.tc_g_of_stationary`: a stationary point of the model
  satisfies (TC.g) with $\theta = 1$, with equality.
* Appendix E, `CartisHauserLiuWelzelZhu.tc_g_converse_counterexample`: (TC.g) with $\theta = 1$
  does not imply stationarity.

## Not formalized

* The numerical experiments of Appendix E (Figures 36–41).
-/

open scoped Nat

namespace CartisHauserLiuWelzelZhu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **(TC.g)** of [cartis2026efficient], the generalized norm termination condition of
[gratton2023adaptive]: the step $s$ satisfies
$$\|\nabla t^p_x(s)\| \le \theta\sigma\|s\|^p.$$

The paper uses $\theta \ge 1$; the definition allows every $\theta$. -/
def tc_g (f : E → ℝ) (p : ℕ) (x : E) (σ θ : ℝ) (s : E) : Prop :=
  ‖fderiv ℝ (eq_1 f p x) s‖ ≤ θ * σ * ‖s‖ ^ p

/-- **Appendix E** of [cartis2026efficient] (citing [gratton2023adaptive]): an exact subproblem
solution satisfies (TC.g) with $\theta = 1$. Let $p \ge 1$, $\sigma \ge 0$, and let $s$ be a
stationary point of the model (2), $\nabla m^p_{x,\sigma}(s) = 0$ (for instance a local
minimizer). Then
$$\|\nabla t^p_x(s)\| = \sigma\|s\|^p,$$
so (TC.g) holds with $\theta = 1$.

The proof reads off $\nabla t^p_x(s) = -\sigma\|s\|^{p-1}\langle s, \cdot\rangle$ from the
derivative of the model, `Subproblem.hasFDerivAt_regularized`. -/
theorem tc_g_of_stationary {f : E → ℝ} {p : ℕ} {x : E} {σ : ℝ} {s : E} (hp : 1 ≤ p)
    (hσ : 0 ≤ σ) (hs : fderiv ℝ (eq_2 f p x σ) s = 0) :
    ‖fderiv ℝ (eq_1 f p x) s‖ = σ * ‖s‖ ^ p ∧ tc_g f p x σ 1 s := by
  have ht : HasFDerivAt (eq_1 f p x) (fderiv ℝ (eq_1 f p x) s) s :=
    (((ftaylorSeries ℝ f x).contDiff_taylorSum p (n := 1)).differentiable one_ne_zero
      s).hasFDerivAt
  have hm := (Subproblem.hasFDerivAt_regularized hp σ ht).fderiv
  rw [eq_2, hm, add_eq_zero_iff_eq_neg] at hs
  have hn : ‖fderiv ℝ (eq_1 f p x) s‖ = σ * ‖s‖ ^ p := by
    rw [hs, norm_neg, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity),
      mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
  exact ⟨hn, by rw [tc_g, hn, one_mul]⟩

/-- **Appendix E** of [cartis2026efficient]: the converse of
`CartisHauserLiuWelzelZhu.tc_g_of_stationary` fails. For the zero function on $\mathbb{R}$, every
order $p \ge 1$, the weight $\sigma = 1$ and the step $s = 1$, the condition (TC.g) holds with
$\theta = 1$, since $\nabla t^p_0 = 0$, but $s$ is not a stationary point of the model:
$\nabla m^p_{0,1}(1) \ne 0$. -/
theorem tc_g_converse_counterexample {p : ℕ} (hp : 1 ≤ p) :
    tc_g (fun _ : ℝ => (0 : ℝ)) p 0 1 1 1 ∧ fderiv ℝ (eq_2 (fun _ : ℝ => (0 : ℝ)) p 0 1) 1 ≠ 0 := by
  have h0 : eq_1 (fun _ : ℝ => (0 : ℝ)) p 0 = fun _ => 0 :=
    funext fun s => taylorPolynomial_zero_fun p 0 s
  have hm := (Subproblem.hasFDerivAt_regularized hp 1 (s := (1 : ℝ))
    (hasFDerivAt_const (0 : ℝ) 1)).fderiv
  refine ⟨by simp [tc_g, h0], fun h => ?_⟩
  rw [eq_2, h0, hm] at h
  have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  simp at this

end CartisHauserLiuWelzelZhu
