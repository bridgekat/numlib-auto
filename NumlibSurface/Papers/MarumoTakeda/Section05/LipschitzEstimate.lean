/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.MarumoTakeda.Section04

/-!
# Marumo and Takeda, Section 5.1: Upper bound on $L$

This module formalizes Section 5.1 of [marumo2024parameter]. Its main result, Proposition 5.1, says
that the estimate $L$ of Algorithm 4.1 never exceeds $\max\{L_{\rm init}, \alpha L_f\}$. It
follows from Lemma 5.2: in an epoch with $L \ge L_f$ the descent condition (4.3) always holds, so
that $L$ grows only while $L < L_f$. The proof of Lemma 5.2 rests on the potential
$$\Phi_k = f(x_k) + \frac{\theta_k^2}{2}\Bigl(\langle \nabla f(x_{k-1}), x_k - x_{k-1}\rangle
  + \frac{1}{2L}\|\nabla f(x_{k-1})\|^2 + L\|x_k - x_{k-1}\|^2\Bigr)$$
of (5.1), which is nearly decreasing by Lemma 5.3, and on the bound (5.2), which holds because the
epoch did not end at the previous iteration. The proofs specialize
`Numlib.Optimization.AcceleratedGradient.Potential` and
`Numlib.Optimization.AcceleratedGradient.AdaptiveRestart`.

## Main definitions

* (5.1), `MarumoTakeda.Phi`: the potential $\Phi_k$.

## Main results

* Proposition 5.1, `MarumoTakeda.proposition_5_1`: $L \le \max\{L_{\rm init}, \alpha L_f\}$
  throughout Algorithm 4.1.
* Lemma 5.2, `MarumoTakeda.lemma_5_2`: condition (4.3) holds in epochs with $L \ge L_f$.
* Lemma 5.3, `MarumoTakeda.lemma_5_3`: the bound on $\Phi_{k+1} - \Phi_k$.
* (5.2), `MarumoTakeda.equation_5_2`: $M_{k-1}^2 S_{k-1} \le L^2 (1 - \theta_{k-1})^5$ and
  $M_{k-1}^2 S_{k-1} \le L^2/k^5$ in Algorithm 4.1.
* (5.3), `MarumoTakeda.equation_5_3`: $\theta_{k+1}^2 \le \theta_k \le \theta_{k+1}$.
* (5.8) and (5.9), `MarumoTakeda.equation_5_8`: the formulas for $\Phi_k - f(x_k)$ and
  $\Phi_0 - f(x_0)$.

## Conventions

* In the results on Algorithm 4.1, the state after $K$ iterations is $s = (x_0, L, k - 1)$, and
  the iteration run from it has the counter $k$, which is `s.k + 1`.

## Deviations from the source

* **(5.2)** (reading). The printed equality $L^2 (1 - \theta_{k-1})^5 = L^2/k^5$ fails at $k = 1$;
  both inequalities are stated separately. See `MarumoTakeda.equation_5_2`.
* **Proof of Lemma 5.3, term (C)** (typo). The reference "(by (4.8))" should be "(by (4.1))". No
  statement is affected. See `MarumoTakeda.lemma_5_3`.

## Not formalized

* **(5.4)–(5.7) and (5.10).** They are steps of the proofs of Lemmas 5.2 and 5.3; the backbone
  proves them inside `AcceleratedGradient.potential_sub_le` and
  `AcceleratedGradient.sub_le_neg_mul_sqStepSum`.
-/

open scoped RealInnerProductSpace

namespace MarumoTakeda

open AcceleratedGradient AcceleratedGradient.AdaptiveRestart

variable {d : ℕ}

/-- **(5.1)** of [marumo2024parameter]. The **potential** of the epoch with the estimate $L$ and
the start $x_0$:
$$\Phi_k = f(x_k) + \frac{\theta_k^2}{2}\Bigl(\langle \nabla f(x_{k-1}), x_k - x_{k-1}\rangle
  + \frac{1}{2L}\|\nabla f(x_{k-1})\|^2 + L\|x_k - x_{k-1}\|^2\Bigr),$$
with $x_{-1} = x_0$. This is `AcceleratedGradient.potential` with $\theta_k$ of (4.2). -/
noncomputable abbrev Phi (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  potential f L restartMomentum x₀ k

/-- **(5.3)** of [marumo2024parameter]. For every $k \ge 0$,
$$\theta_{k+1}^2 \le \theta_k \le \theta_{k+1},$$
with $\theta_0 = \theta_1^2$. -/
theorem equation_5_3 (k : ℕ) : theta (k + 1) ^ 2 ≤ theta k ∧ theta k ≤ theta (k + 1) :=
  ⟨sq_restartMomentum_succ_le k, restartMomentum_monotone (Nat.le_succ k)⟩

section Epoch

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}

/-- **Lemma 5.3** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ satisfy
Assumption 1.1(a) with the constant $L_f$, let $L \ge L_f$, $x_0 \in \mathbb{R}^d$, $M_0 \ge 0$
and a rule (4.9) or (4.10) for $M_k$. Then for every $k \ge 0$,
$$\Phi_{k+1} - \Phi_k \le \frac{\theta_{k+1}^2 + \theta_k - 2}{4} L\|x_{k+1} - x_k\|^2
  + \frac{7\theta_k^2}{12} M_k \|x_k - x_{k-1}\|^3
  + \frac{\theta_k^3}{4L} M_k^2 \|x_k - x_{k-1}\|^4 - \frac{\theta_k^2}{4L}\|\nabla f(x_k)\|^2.$$

**Typo.** In the proof of the paper, the evaluation of the term (C) cites (4.8) for
$x_{k+1} - y_k = -\frac1L \nabla f(y_k)$; the reference should be (4.1). The statement is not
affected.

The proof is `AcceleratedGradient.potential_sub_le`, which uses only (4.7) and (4.8) at $k$. -/
theorem lemma_5_3 {Lf : ℝ} (hf : Assumption_1_1_a f Lf) (hL : Lf ≤ L) (rule : HessianRule)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (k : ℕ) :
    Phi f L x₀ (k + 1) - Phi f L x₀ k ≤
      (theta (k + 1) ^ 2 + theta k - 2) / 4 * L * ‖x f L x₀ (k + 1) - x f L x₀ k‖ ^ 2 +
        7 * theta k ^ 2 / 12 * M rule M₀ f L x₀ k * ‖x f L x₀ k - x f L x₀ (k - 1)‖ ^ 3 +
        theta k ^ 3 / (4 * L) * M rule M₀ f L x₀ k ^ 2 * ‖x f L x₀ k - x f L x₀ (k - 1)‖ ^ 4 -
        theta k ^ 2 / (4 * L) * ‖gradient f (x f L x₀ k)‖ ^ 2 :=
  potential_sub_le hf.differentiable hf.lipschitz (hf.pos.trans_le hL) hL
    (restartMomentum_nonneg k) (restartMomentum_le_one k) (sq_restartMomentum_succ_le k)
    (hessianFreeBounds_hessEst hM₀ k)

/-- **(5.8)** and **(5.9)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$,
$L > 0$ and $x_0 \in \mathbb{R}^d$. For every $k \ge 0$,
$$\Phi_k - f(x_k) = \frac{\theta_k^2}{2}\Bigl(\frac{1}{2L}\|\nabla f(x_{k-1})
  + L(x_k - x_{k-1})\|^2 + \frac{L}{2}\|x_k - x_{k-1}\|^2\Bigr) \ge 0,$$
and $\Phi_0 - f(x_0) = \frac{\theta_0^2}{4L}\|\nabla f(x_0)\|^2$. -/
theorem equation_5_8 (hL : 0 < L) (k : ℕ) :
    (Phi f L x₀ k - f (x f L x₀ k) = theta k ^ 2 / 2 *
        (1 / (2 * L) * ‖gradient f (x f L x₀ (k - 1)) + L • (x f L x₀ k - x f L x₀ (k - 1))‖ ^ 2 +
          L / 2 * ‖x f L x₀ k - x f L x₀ (k - 1)‖ ^ 2) ∧
      0 ≤ Phi f L x₀ k - f (x f L x₀ k)) ∧
    Phi f L x₀ 0 - f x₀ = theta 0 ^ 2 / (4 * L) * ‖gradient f x₀‖ ^ 2 :=
  ⟨⟨potential_sub_self_eq hL k, sub_nonneg.2 (le_potential hL k)⟩, potential_zero⟩

end Epoch

section Algorithm

variable (p : Params) (rule : HessianRule) {f : EuclideanSpace ℝ (Fin d) → ℝ}
  (xinit : EuclideanSpace ℝ (Fin d))

/-- **(5.2)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$, an input of
Algorithm 4.1, $x_{\rm init} \in \mathbb{R}^d$ and a rule (4.9) or (4.10). Let the state after
$K$ iterations be $s = (x_0, L, k - 1)$, so that the next iteration has the counter $k$. Because
the epoch did not end at the iteration $k - 1$,
$$M_{k-1}^2 S_{k-1} \le L^2 (1 - \theta_{k-1})^5 \quad\text{and}\quad
  M_{k-1}^2 S_{k-1} \le \frac{L^2}{k^5}.$$

**Reading.** The paper prints $M_{k-1}^2 S_{k-1} \le L^2 (1 - \theta_{k-1})^5 = L^2/k^5$. The
equality fails at $k = 1$, where $\theta_0 = 1/4$ by the convention fixed before (5.3); there
$S_0 = 0$, and both inequalities hold. The library states the two inequalities separately, for
every $k \ge 1$.

In Lean $k - 1$ is `s.k`. -/
theorem equation_5_2 {K : ℕ} {s : State (EuclideanSpace ℝ (Fin d))}
    (hs : algorithm_4_1 p rule f xinit K = s) :
    M rule p.M₀ f s.L s.start s.k ^ 2 * S f s.L s.start s.k ≤ s.L ^ 2 * (1 - theta s.k) ^ 5 ∧
      M rule p.M₀ f s.L s.start s.k ^ 2 * S f s.L s.start s.k ≤ s.L ^ 2 / ((s.k : ℝ) + 1) ^ 5 := by
  subst hs
  have h4 := (conditions_of_state p rule f xinit K le_rfl).2
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (state p rule f xinit K).k with h | h
    · rw [h, S, sqStepSum_zero, mul_zero]
      have := restartMomentum_le_one 0
      have : 0 ≤ (1 - theta 0) ^ 5 := pow_nonneg (by linarith) 5
      positivity
    · exact (displacementCondition_iff h).1 h4
  · rw [le_div_iff₀ (by positivity)]
    exact (Iff.of_eq (congrArg (· ≤ _) (by ring))).1 h4

/-- **Lemma 5.2** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ satisfy
Assumption 1.1(a) with the constant $L_f$. In Algorithm 4.1, during epochs with $L \ge L_f$
condition (4.3) always holds: for every input, $x_{\rm init} \in \mathbb{R}^d$, rule (4.9) or
(4.10) and $K$, if the state after $K$ iterations is $s = (x_0, L, k - 1)$ with $L \ge L_f$, then
the iteration $k$ run from it satisfies
$$f(x_k) \le f(x_0) - \frac{L S_k}{2(k+1)}.$$

In Lean $k$ is `s.k + 1`, and the condition is
`AcceleratedGradient.AdaptiveRestart.DescentCondition`. The proof is
`AcceleratedGradient.AdaptiveRestart.descentCondition_of_lipschitz` with (5.2). -/
theorem lemma_5_2 {Lf : ℝ} (hf : Assumption_1_1_a f Lf) {K : ℕ}
    {s : State (EuclideanSpace ℝ (Fin d))} (hs : algorithm_4_1 p rule f xinit K = s)
    (hL : Lf ≤ s.L) :
    DescentCondition f s.L s.start (s.k + 1) := by
  subst hs
  exact descentCondition_of_lipschitz hf.differentiable hf.lipschitz
    (state_L_pos p rule f xinit K) hL p.M₀_pos.le (Nat.le_add_left 1 _)
    (conditions_of_state p rule f xinit K le_rfl).2

/-- **Proposition 5.1** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ satisfy
Assumption 1.1(a) with the constant $L_f$. Throughout Algorithm 4.1,
$$L \le \max\{L_{\rm init}, \alpha L_f\}:$$
for every input, $x_{\rm init} \in \mathbb{R}^d$, rule (4.9) or (4.10) and $K$, the estimate $L$
of the state after $K$ iterations satisfies this bound.

The proof is `AcceleratedGradient.AdaptiveRestart.state_L_le`. -/
theorem proposition_5_1 {Lf : ℝ} (hf : Assumption_1_1_a f Lf) (K : ℕ) :
    (algorithm_4_1 p rule f xinit K).L ≤ max p.Linit (p.α * Lf) :=
  state_L_le p rule f xinit hf.differentiable hf.lipschitz K

end Algorithm

end MarumoTakeda
