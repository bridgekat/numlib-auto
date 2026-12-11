/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.MarumoTakeda.Section05.HessianEstimate

/-!
# Marumo and Takeda, Section 5.3: Upper bound on gradient norm

This module formalizes Section 5.3 of [marumo2024parameter]. With the bounds
$\bar L = \max\{L_{\rm init}, \alpha L_f\}$ on $L$ (Proposition 5.1) and
$\bar M = \max\{M_0, M_f\}$ on $M_k$ (Proposition 5.4), Lemma 5.6 bounds the smallest gradient norm
at the averaged solutions of an epoch: at every iteration $k \ge 2$ of Algorithm 4.1,
$$\min_{1 \le i < k}\|\nabla f(\bar y_i)\| \le \frac{4L\bar M}{M_{k-1}}\sqrt{\frac{S_{k-1}}{k^3}}
  \le \frac{4\bar L^2\bar M}{M_0^2 k^4},$$
and, under rule (4.10), the sharper bound (5.16). The proof sums (5.12) or (4.11) with the
weights $Z_i^2$, using the sums (5.17) and (5.18), and closes with (5.2). The proofs specialize
`AcceleratedGradient.AdaptiveRestart.exists_norm_gradient_avgIter_le` and
`AcceleratedGradient.AdaptiveRestart.exists_norm_gradient_avgIter_le_averaged`.

## Main definitions

* Section 5.3, `MarumoTakeda.Lbar`: $\bar L = \max\{L_{\rm init}, \alpha L_f\}$.
* Section 5.3, `MarumoTakeda.Mbar`: $\bar M = \max\{M_0, M_f\}$.

## Main results

* Lemma 5.6, (5.15), `MarumoTakeda.lemma_5_6_a`: the bound on the smallest gradient norm.
* Lemma 5.6, (5.16), `MarumoTakeda.lemma_5_6_b`: the sharper bound under rule (4.10).
* (5.17), `MarumoTakeda.equation_5_17`: the value of
  $\sum_{i=1}^{k-1}\frac{(i-1)(i+5)^2}{16}$ and its upper bound.
* (5.18), `MarumoTakeda.equation_5_18`: the value of $\sum_{i=1}^{k-1} Z_i^2$ and its lower
  bound.

## Conventions

* The minimum $\min_{1 \le i < k}$ over the nonempty range $\{1, \dots, k - 1\}$ is
  `Finset.inf'` over `Finset.Ico 1 k`.

## Deviations from the source

* **Proof of (5.15)** (typo). The factor $\frac{L M_f}{2 M_k}$ should be
  $\frac{L M_f}{2 M_{k-1}}$, and the last display should end with $M_0^2 k^4$, as in the
  statement, not $M_0 k^4$. See `MarumoTakeda.lemma_5_6_a`.
-/

open Finset

namespace MarumoTakeda

open AcceleratedGradient AcceleratedGradient.AdaptiveRestart

variable {d : ℕ}

/-- **Section 5.3** of [marumo2024parameter], definition of $\bar L$. For an input of
Algorithm 4.1 and $L_f \in \mathbb{R}$,
$$\bar L = \max\{L_{\rm init}, \alpha L_f\},$$
the upper bound on $L$ of Proposition 5.1. This is
`AcceleratedGradient.AdaptiveRestart.Params.lbar`. -/
abbrev Lbar (p : Params) (Lf : ℝ) : ℝ := p.lbar Lf

/-- **Section 5.3** of [marumo2024parameter], definition of $\bar M$. For an input of
Algorithm 4.1 and $M_f \in \mathbb{R}$,
$$\bar M = \max\{M_0, M_f\},$$
the upper bound on $M_k$ of Proposition 5.4. This is
`AcceleratedGradient.AdaptiveRestart.Params.mbar`. -/
abbrev Mbar (p : Params) (Mf : ℝ) : ℝ := p.mbar Mf

/-- **(5.17)** of [marumo2024parameter]. For every $k \ge 2$,
$$\sum_{i=1}^{k-1} \frac{(i-1)(i+5)^2}{16} = \frac{(k-2)(k-1)(k^2+13k+50)}{64}
  \le \frac{k^3(k+1)}{24}.$$ -/
theorem equation_5_17 {k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Ico 1 k, ((i : ℝ) - 1) * ((i : ℝ) + 5) ^ 2 / 16 =
        ((k : ℝ) - 2) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 + 13 * k + 50) / 64 ∧
      ((k : ℝ) - 2) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 + 13 * k + 50) / 64 ≤
        (k : ℝ) ^ 3 * ((k : ℝ) + 1) / 24 := by
  have h := sum_Ico_cubic_div_sixteen_eq (k := k) (by omega)
  exact ⟨h, h ▸ sum_Ico_cubic_div_sixteen_le hk⟩

/-- **(5.18)** of [marumo2024parameter]. For every $k \ge 2$,
$$\sum_{i=1}^{k-1} Z_i^2 = \sum_{i=1}^{k-1}\Bigl(\frac{i+1}{2}\Bigr)^2
  = \frac{(k-1)(2k^2+5k+6)}{24} \ge \frac{k^2(k+1)}{12}.$$ -/
theorem equation_5_18 {k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Ico 1 k, Z i ^ 2 = ∑ i ∈ Ico 1 k, (((i : ℝ) + 1) / 2) ^ 2 ∧
      ∑ i ∈ Ico 1 k, Z i ^ 2 = ((k : ℝ) - 1) * (2 * (k : ℝ) ^ 2 + 5 * k + 6) / 24 ∧
      (k : ℝ) ^ 2 * ((k : ℝ) + 1) / 12 ≤ ∑ i ∈ Ico 1 k, Z i ^ 2 :=
  ⟨sum_congr rfl fun _ hi => by rw [Z, avgNormalizer_restartMomentum (mem_Ico.1 hi).1],
    sum_Ico_sq_avgNormalizer_eq (by omega), le_sum_Ico_sq_avgNormalizer hk⟩

section Algorithm

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {Lf Mf : ℝ} (p : Params)
  (xinit : EuclideanSpace ℝ (Fin d))

/-- **Lemma 5.6**, **(5.15)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$
satisfy Assumption 1.1 with the constants $L_f$ and $M_f$. In Algorithm 4.1 with any input,
$x_{\rm init} \in \mathbb{R}^d$ and rule (4.9) or (4.10), let the state after $K$ iterations be
$s = (x_0, L, k - 1)$, so that the next iteration has the counter $k$. If $k \ge 2$, then
$$\min_{1 \le i < k}\|\nabla f(\bar y_i)\| \le \frac{4L\bar M}{M_{k-1}}\sqrt{\frac{S_{k-1}}{k^3}}
  \le \frac{4\bar L^2\bar M}{M_0^2 k^4},$$
where $\bar y_i$, $M_{k-1}$ and $S_{k-1}$ belong to the epoch with the estimate $L$ and the start
$x_0$.

**Typo.** In the proof of the paper, the factor $\frac{L M_f}{2 M_k}$ in the chain of
inequalities should be $\frac{L M_f}{2 M_{k-1}}$, and the last display ends with $M_0 k^4$
instead of $M_0^2 k^4$. The statement is printed correctly.

In Lean $k$ is `s.k + 1` and $k - 1$ is `s.k`. The proof is
`AcceleratedGradient.AdaptiveRestart.exists_norm_gradient_avgIter_le`. -/
theorem lemma_5_6_a (hf : Assumption_1_1 f Lf Mf) (rule : HessianRule) {K : ℕ}
    {s : State (EuclideanSpace ℝ (Fin d))} (hs : algorithm_4_1 p rule f xinit K = s)
    (hk : 2 ≤ s.k + 1) :
    (Ico 1 (s.k + 1)).inf' (nonempty_Ico.2 (by omega))
        (fun i => ‖gradient f (ybar f s.L s.start i)‖) ≤
      4 * s.L * Mbar p Mf / M rule p.M₀ f s.L s.start s.k *
        √(S f s.L s.start s.k / ((s.k + 1 : ℕ) : ℝ) ^ 3) ∧
    4 * s.L * Mbar p Mf / M rule p.M₀ f s.L s.start s.k *
        √(S f s.L s.start s.k / ((s.k + 1 : ℕ) : ℝ) ^ 3) ≤
      4 * Lbar p Lf ^ 2 * Mbar p Mf / (p.M₀ ^ 2 * ((s.k + 1 : ℕ) : ℝ) ^ 4) := by
  subst hs
  obtain ⟨i, hi₁, hik, h₁, h₂⟩ := exists_norm_gradient_avgIter_le hf.b.differentiable
    hf.b.differentiable_gradient hf.b.lipschitz p.M₀_pos (state_L_pos p rule f xinit K)
    (state_L_le p rule f xinit hf.a.differentiable hf.a.lipschitz K) hk
    (by simpa using (conditions_of_state p rule f xinit K le_rfl).2)
  simp only [Nat.add_sub_cancel] at h₁ h₂
  exact ⟨(inf'_le _ (mem_Ico.2 ⟨hi₁, hik⟩)).trans h₁, h₂⟩

/-- **Lemma 5.6**, **(5.16)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$
satisfy Assumption 1.1 with the constants $L_f$ and $M_f$. In Algorithm 4.1 with any input,
$x_{\rm init} \in \mathbb{R}^d$ and rule (4.10), let the state after $K$ iterations be
$s = (x_0, L, k - 1)$. If $k \ge 2$, then
$$\min_{1 \le i < k}\|\nabla f(\bar y_i)\| \le 4L\sqrt{\frac{S_{k-1}}{k^3}}
  \le \frac{4\bar L^2}{M_0 k^4}.$$

In Lean $k$ is `s.k + 1` and $k - 1$ is `s.k`. -/
theorem lemma_5_6_b (hf : Assumption_1_1 f Lf Mf) {K : ℕ}
    {s : State (EuclideanSpace ℝ (Fin d))} (hs : algorithm_4_1 p .averaged f xinit K = s)
    (hk : 2 ≤ s.k + 1) :
    (Ico 1 (s.k + 1)).inf' (nonempty_Ico.2 (by omega))
        (fun i => ‖gradient f (ybar f s.L s.start i)‖) ≤
      4 * s.L * √(S f s.L s.start s.k / ((s.k + 1 : ℕ) : ℝ) ^ 3) ∧
    4 * s.L * √(S f s.L s.start s.k / ((s.k + 1 : ℕ) : ℝ) ^ 3) ≤
      4 * Lbar p Lf ^ 2 / (p.M₀ * ((s.k + 1 : ℕ) : ℝ) ^ 4) := by
  subst hs
  obtain ⟨i, hi₁, hik, h₁, h₂⟩ := exists_norm_gradient_avgIter_le_averaged p.M₀_pos
    (state_L_pos p .averaged f xinit K)
    (state_L_le p .averaged f xinit hf.a.differentiable hf.a.lipschitz K) hk
    (by simpa using (conditions_of_state p .averaged f xinit K le_rfl).2)
  simp only [Nat.add_sub_cancel] at h₁ h₂
  exact ⟨(inf'_le _ (mem_Ico.2 ⟨hi₁, hik⟩)).trans h₁, h₂⟩

end Algorithm

end MarumoTakeda
