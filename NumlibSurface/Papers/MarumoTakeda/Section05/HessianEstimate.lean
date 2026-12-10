/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.MarumoTakeda.Section05.LipschitzEstimate

/-!
# Marumo and Takeda, Section 5.2: Upper bound on $M_k$

This module formalizes Section 5.2 of [marumo2024parameter]. Its main result, Proposition 5.4,
says that the estimate $M_k$ of Algorithm 4.1 never exceeds $\max\{M_0, M_f\}$. By the update
rules (4.9) and (4.10), it suffices that the inequalities (4.7), (4.8) and (4.11) hold with $M_f$
in place of $M_k$. The first is Lemma 3.2; the other two are Lemma 5.5, whose proof uses Lemma 3.1
and the telescoping identity (5.13). The proofs specialize
`Numlib.Optimization.AcceleratedGradient.AveragedGradient` and
`AcceleratedGradient.AdaptiveRestart.hessEst_le_max`.

## Main results

* Proposition 5.4, `MarumoTakeda.proposition_5_4`: $M_k \le \max\{M_0, M_f\}$ throughout
  Algorithm 4.1.
* Lemma 5.5, (5.11), `MarumoTakeda.lemma_5_5_a`: the inequality (4.8) with $M_f$.
* Lemma 5.5, (5.12), `MarumoTakeda.lemma_5_5_b`: the inequality (4.11) with $M_f$, also with
  $S_{k-1}$ in place of $S_k$.
* (5.13), `MarumoTakeda.equation_5_13`:
  $\sum_{i=0}^{k-1} p_{k,i}\nabla f(y_i) = -L p_{k,k-1}(x_k - x_{k-1})$ and $p_{k,k-1} = 1/Z_k$.

## Deviations from the source

* **Lemma 5.5, (5.11)** (generalization). It is stated for every $k \ge 0$. See
  `MarumoTakeda.lemma_5_5_a`.
* **Lemma 5.5, (5.12)** (generalization). The bound also holds with $S_{k-1}$ in place of $S_k$.
  See `MarumoTakeda.lemma_5_5_b`.
* **Proof of (5.12)** (typo). The second line of the bound on $\|y_i - y_j\|$ is an inequality, not
  an equality. No statement is affected. See `MarumoTakeda.lemma_5_5_b`.
* **Proposition 5.4** (generalization). The bound holds for every index $j$ of the current epoch,
  not only for the indices that the algorithm reaches. See
  `MarumoTakeda.proposition_5_4`.

## Not formalized

* **(5.14) and the bound on $\sum_{0 \le i < j < k}\|y_i - y_j\|^2$.** They are steps of the
  proof of (5.12); the backbone proves them in
  `AcceleratedGradient.sum_sum_norm_yIter_sub_sq_le` and
  `AcceleratedGradient.norm_gradient_avgIter_le`.
-/

open Finset

namespace MarumoTakeda

open AcceleratedGradient AcceleratedGradient.AdaptiveRestart

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Mf : ℝ}

/-- **Lemma 5.5**, **(5.11)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$
satisfy Assumption 1.1(b) with the constant $M_f$, and let $L \in \mathbb{R}$ and
$x_0 \in \mathbb{R}^d$. For every $k \ge 0$,
$$\|\nabla f(y_k) + \theta_k \nabla f(x_{k-1}) - (1 + \theta_k)\nabla f(x_k)\|
  \le \theta_k M_f \|x_k - x_{k-1}\|^2.$$

**Generalization.** The paper states the inequality for $k \ge 1$. At $k = 0$ both sides vanish
because $x_{-1} = x_0 = y_0$.

The proof is `AcceleratedGradient.norm_gradient_yIter_add_sub_le`, which uses only
$0 \le \theta_k \le 1$. -/
theorem lemma_5_5_a (hf : Assumption_1_1_b f Mf) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    ‖gradient f (y f L x₀ k) + theta k • gradient f (x f L x₀ (k - 1)) -
        (1 + theta k) • gradient f (x f L x₀ k)‖ ≤
      theta k * Mf * ‖x f L x₀ k - x f L x₀ (k - 1)‖ ^ 2 :=
  norm_gradient_yIter_add_sub_le hf.differentiable_gradient hf.lipschitz L _ x₀
    (restartMomentum_nonneg k) (restartMomentum_le_one k)

/-- **(5.13)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$, $L \ne 0$,
$x_0 \in \mathbb{R}^d$ and $k \ge 1$. Then
$$\sum_{i=0}^{k-1} p_{k,i}\nabla f(y_i) = -L p_{k,k-1}(x_k - x_{k-1}),
  \qquad p_{k,k-1} = \frac{1}{Z_k}.$$ -/
theorem equation_5_13 (f : EuclideanSpace ℝ (Fin d) → ℝ) {L : ℝ} (hL : L ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (_hk : 1 ≤ k) :
    ∑ i ∈ range k, p k i • gradient f (y f L x₀ i) =
        -(L * p k (k - 1)) • (x f L x₀ k - x f L x₀ (k - 1)) ∧
      p k (k - 1) = 1 / Z k := by
  have h := avgWeight_sub_one_self restartMomentum k
  refine ⟨?_, by rw [p, h, one_div]⟩
  rw [p, h, ← div_eq_mul_inv]
  exact sum_avgWeight_smul_gradient f _ x₀ hL k

/-- **Lemma 5.5**, **(5.12)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$
satisfy Assumption 1.1(b) with the constant $M_f$, and let $L > 0$ and $x_0 \in \mathbb{R}^d$.
For every $k \ge 1$,
$$\|\nabla f(\bar y_k)\| \le \frac{L}{Z_k}\|x_k - x_{k-1}\|
  + \frac{(k-1)(k+5)^2}{16 Z_k^2} M_f S_{k-1}
  \le \frac{L}{Z_k}\|x_k - x_{k-1}\| + \frac{(k-1)(k+5)^2}{16 Z_k^2} M_f S_k.$$

**Generalization.** The paper states the weaker bound with $S_k$. Its proof bounds
$\sum_{0 \le i < j < k}\|y_i - y_j\|^2$ by a multiple of $\sum_{l=0}^{k-1}\|x_l - x_{l-1}\|^2$,
which is $S_{k-1}$, so the bound with $S_{k-1}$ holds; the printed bound follows from
$S_{k-1} \le S_k$.

**Typo.** In the proof of the paper, the second line of the bound on $\|y_i - y_j\|$ is printed as
an equality; it is an inequality, because $\|y_i - x_i\| = \theta_i\|x_i - x_{i-1}\|$ and
$\theta_i \le 1$. The statement is not affected.

The first inequality is `AcceleratedGradient.norm_gradient_avgIter_le`. -/
theorem lemma_5_5_b (hf : Assumption_1_1_b f Mf) {L : ℝ} (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    ‖gradient f (ybar f L x₀ k)‖ ≤
        L / Z k * ‖x f L x₀ k - x f L x₀ (k - 1)‖ +
          ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / (16 * Z k ^ 2) * Mf * S f L x₀ (k - 1) ∧
      L / Z k * ‖x f L x₀ k - x f L x₀ (k - 1)‖ +
          ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / (16 * Z k ^ 2) * Mf * S f L x₀ (k - 1) ≤
        L / Z k * ‖x f L x₀ k - x f L x₀ (k - 1)‖ +
          ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / (16 * Z k ^ 2) * Mf * S f L x₀ k := by
  refine ⟨norm_gradient_avgIter_le hf.differentiable_gradient hf.lipschitz hL _ x₀ hk
    (fun j _ => restartMomentum_nonneg j) fun j _ => restartMomentum_le_one j, ?_⟩
  gcongr
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := hf.pos
    have : (1 : ℝ) - 1 ≤ k - 1 := by linarith
    positivity
  · exact sqStepSum_mono _ _ _ _ (Nat.sub_le k 1)

/-- **Proposition 5.4** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ satisfy
Assumption 1.1(b) with the constant $M_f$. Throughout Algorithm 4.1,
$$M_k \le \max\{M_0, M_f\}:$$
for every input, $x_{\rm init} \in \mathbb{R}^d$, rule (4.9) or (4.10) and $K$, if the state after
$K$ iterations is $s = (x_0, L, k')$, then $M_j \le \max\{M_0, M_f\}$ in the epoch with the
estimate $L$ and the start $x_0$, for every $j \ge 0$.

**Generalization.** The algorithm computes $M_j$ only for $j \le k' + 1$; the bound holds for
every $j$. The backbone theorem `AcceleratedGradient.AdaptiveRestart.hessEst_le_max` proves it
for every epoch with $L > 0$. -/
theorem proposition_5_4 (hf : Assumption_1_1_b f Mf) (p : Params) (rule : HessianRule)
    (xinit : EuclideanSpace ℝ (Fin d)) (K j : ℕ) :
    M rule p.M₀ f (algorithm_4_1 p rule f xinit K).L (algorithm_4_1 p rule f xinit K).start j ≤
      max p.M₀ Mf :=
  hessEst_le_max hf.differentiable hf.differentiable_gradient hf.lipschitz p.M₀_pos.le
    (state_L_pos p rule f xinit K) j

end MarumoTakeda
