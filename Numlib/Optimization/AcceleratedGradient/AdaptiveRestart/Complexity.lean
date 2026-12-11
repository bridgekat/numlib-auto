/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Numlib.Optimization.AcceleratedGradient.AdaptiveRestart

/-!
# Iteration and evaluation complexity of AGD with adaptive restarts

Let $f \colon E \to \mathbb{R}$ have an $L_f$-Lipschitz gradient and an $M_f$-Lipschitz Hessian
operator, and let $f$ be bounded below. Put $\Delta = f(x_{\rm init}) - \inf f$,
$\bar L = \max\{L_{\rm init}, \alpha L_f\}$, $\bar M = \max\{M_0, M_f\}$,
$c_1 = \log_\alpha(1/\beta)$ and $c_2 = \log_\alpha(\bar L / L_{\rm init})$ (5.19). This file
proves Theorem 5.7 of [marumo2024parameter] in a corrected form: if
$0 < \varepsilon \le 4\bar L^2\bar M/M_0^2$, $K \ge 1$ and none of the averaged solutions
$z_1, \dots, z_{K-1}$ of Algorithm 4.1 is $\varepsilon$-stationary, then
$$K \le B_1(\varepsilon) = \Bigl(70 + 108 c_1 \frac{\bar M^{1/4}}{M_0^{1/4}}\Bigr)
  \frac{\bar L^{1/2}\bar M^2 \Delta}{\varepsilon^{7/4} M_0^{7/4}}
  + 2(c_2 + 1)\frac{\bar L^{1/2}\bar M^{1/4}}{\varepsilon^{1/4} M_0^{1/2}}, \tag{5.20}$$
and, for rule (4.10) with $\beta = 1$ and $0 < \varepsilon \le 4\bar L^2/M_0$,
$$K \le B_2(\varepsilon) = 70\frac{\bar L^{1/2}\bar M^{1/4}\Delta}{\varepsilon^{7/4}}
  + 2(c_2 + 1)\frac{\bar L^{1/2}}{M_0^{1/4}\varepsilon^{1/4}}. \tag{5.21}$$
Consequences are Corollary 5.8 ($\min_{i \le K}\|\nabla f(z_i)\| \to 0$) and bounds on the number
of points at which $f$ and $\nabla f$ are evaluated.

## Main definitions

* `AcceleratedGradient.AdaptiveRestart.Params.c₁`, `AcceleratedGradient.AdaptiveRestart.Params.c₂`:
  the constants $c_1$, $c_2$ of (5.19).
* `AcceleratedGradient.AdaptiveRestart.complexityBound`,
  `AcceleratedGradient.AdaptiveRestart.complexityBoundAveraged`: the bounds $B_1$, $B_2$.

## Main results

* `AcceleratedGradient.AdaptiveRestart.successful_decrease_ge`,
  `AcceleratedGradient.AdaptiveRestart.successful_length_le`,
  `AcceleratedGradient.AdaptiveRestart.successful_length_le_averaged`: a successful epoch of
  length $k$ without $\varepsilon$-stationary averaged iterates decreases $f$ by at least a
  constant, and by at least a constant multiple of $k$ (the per-epoch steps (5.22)–(5.25), (5.27),
  (5.28)).
* `AcceleratedGradient.AdaptiveRestart.epoch_length_le`,
  `AcceleratedGradient.AdaptiveRestart.epoch_length_le_averaged`: an epoch of length $k \ge 2$
  without $\varepsilon$-stationary averaged iterates has
  $k^4 < 4\bar L^2\bar M/(\varepsilon M_0^2)$,
  resp. $k^4 < 4\bar L^2/(\varepsilon M_0)$.
* `AcceleratedGradient.AdaptiveRestart.numSuccessful_le`,
  `AcceleratedGradient.AdaptiveRestart.numUnsuccessful_le`: the restart counts (5.25), (5.26).
* `AcceleratedGradient.AdaptiveRestart.le_complexityBound`,
  `AcceleratedGradient.AdaptiveRestart.le_complexityBound_averaged`: Theorem 5.7, corrected.
* `AcceleratedGradient.AdaptiveRestart.tendsto_iInf_norm_gradient_output`: Corollary 5.8.
* `AcceleratedGradient.AdaptiveRestart.evalCount_le_complexityBound`,
  `AcceleratedGradient.AdaptiveRestart.evalCount_le_complexityBoundAveraged`: the length of the list
  of evaluated points.

## Proof outline

The first $K$ iterations split into completed successful epochs, completed unsuccessful epochs
and the current epoch. The lengths of the successful epochs sum to at most
$70\bar L^{1/2}\bar M^2\Delta/(\varepsilon^{7/4}M_0^{7/4})$ by telescoping the decrease of $f$
at the epoch starts. Each other epoch has length at most
$T = (4\bar L^2\bar M/(\varepsilon M_0^2))^{1/4}$, and there are at most
$N_{\rm unsuc} + 1 \le c_1 N_{\rm suc} + c_2 + 1$ of them. Formally, an induction along the run
shows $n \le A(f(x_{\rm init}) - f(x_0^{(n)})) + T N_{\rm unsuc}(n) + k_n$ for the state after
$n$ iterations (`AcceleratedGradient.AdaptiveRestart.natCast_le_run_bound`), and
`AcceleratedGradient.AdaptiveRestart.natCast_add_one_le_of_run` combines it with the bounds on the
epoch lengths and the restart counts, for both rules.

## Implementation notes

* The theorems are stated in the strong form "if none of $z_1, \dots, z_{K-1}$ is
  $\varepsilon$-stationary, then $K \le B$", which implies the first-hit form of the paper.
* The bounds (5.20) and (5.21) as printed in [marumo2024parameter] fail for large
  $\varepsilon$: their second terms tend to $0$ as $\varepsilon \to \infty$, while $K \ge 1$.
  The per-epoch bound $T$ of the paper holds only for epochs of length at least $2$; an epoch of
  length $1$ needs $T \ge 1$. The theorems here therefore assume
  $\varepsilon \le 4\bar L^2\bar M/M_0^2$ for (5.20) and $\varepsilon \le 4\bar L^2/M_0$ for (5.21).
* The logarithm $\log_\alpha$ is `Real.logb`, and real powers are `Real.rpow`.
-/

open Finset Filter Topology

open scoped RealInnerProductSpace

namespace AcceleratedGradient.AdaptiveRestart

/-- The constant $c_1 = \log_\alpha(1/\beta)$ of (5.19) of [marumo2024parameter]; it is
nonnegative since $\beta \le 1 < \alpha$. -/
noncomputable def Params.c₁ (p : Params) : ℝ := Real.logb p.α (1 / p.β)

/-- The constant $c_2 = \log_\alpha(\bar L / L_{\rm init})$ of (5.19) of [marumo2024parameter],
with $\bar L = \max\{L_{\rm init}, \alpha L_f\}$ =
`AcceleratedGradient.AdaptiveRestart.Params.lbar`;
it is nonnegative since $\bar L \ge L_{\rm init}$. -/
noncomputable def Params.c₂ (p : Params) (Lf : ℝ) : ℝ := Real.logb p.α (p.lbar Lf / p.Linit)

/-- $c_1 \ge 0$. -/
theorem Params.c₁_nonneg (p : Params) : 0 ≤ p.c₁ :=
  Real.logb_nonneg p.one_lt_α ((one_le_div p.β_pos).2 p.β_le_one)

/-- $c_2 \ge 0$. -/
theorem Params.c₂_nonneg (p : Params) (Lf : ℝ) : 0 ≤ p.c₂ Lf :=
  Real.logb_nonneg p.one_lt_α ((one_le_div p.Linit_pos).2 (le_max_left _ _))

/-- $c_1 = 0$ when $\beta = 1$. -/
theorem Params.c₁_eq_zero {p : Params} (hβ : p.β = 1) : p.c₁ = 0 := by
  simp [Params.c₁, hβ]

/-- The bound (5.20) of [marumo2024parameter]:
$$B_1 = \Bigl(70 + 108 c_1 \frac{\bar M^{1/4}}{M_0^{1/4}}\Bigr)
  \frac{\bar L^{1/2}\bar M^2 \Delta}{\varepsilon^{7/4} M_0^{7/4}}
  + 2(c_2 + 1)\frac{\bar L^{1/2}\bar M^{1/4}}{\varepsilon^{1/4} M_0^{1/2}},$$
with $\bar L = \max\{L_{\rm init}, \alpha L_f\}$ and $\bar M = \max\{M_0, M_f\}$. -/
noncomputable def complexityBound (p : Params) (Lf Mf Δ ε : ℝ) : ℝ :=
  (70 + 108 * p.c₁ * p.mbar Mf ^ (1 / 4 : ℝ) / p.M₀ ^ (1 / 4 : ℝ)) *
      (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ 2 * Δ / (ε ^ (7 / 4 : ℝ) * p.M₀ ^ (7 / 4 : ℝ))) +
    2 * (p.c₂ Lf + 1) *
      (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ (1 / 4 : ℝ) / (ε ^ (1 / 4 : ℝ) * p.M₀ ^ (1 / 2 : ℝ)))

/-- The bound (5.21) of [marumo2024parameter]:
$$B_2 = 70\frac{\bar L^{1/2}\bar M^{1/4}\Delta}{\varepsilon^{7/4}}
  + 2(c_2 + 1)\frac{\bar L^{1/2}}{M_0^{1/4}\varepsilon^{1/4}},$$
with $\bar L = \max\{L_{\rm init}, \alpha L_f\}$ and $\bar M = \max\{M_0, M_f\}$. -/
noncomputable def complexityBoundAveraged (p : Params) (Lf Mf Δ ε : ℝ) : ℝ :=
  70 * (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ (1 / 4 : ℝ) * Δ / ε ^ (7 / 4 : ℝ)) +
    2 * (p.c₂ Lf + 1) * (p.lbar Lf ^ (1 / 2 : ℝ) / (p.M₀ ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "θ" => restartMomentum

/-! ### Elementary inequalities -/

/-- For $x \ge 0$ and $rn = m$, $(x^r)^n = x^m$. -/
private lemma rpow_pow_of_mul_eq {x : ℝ} (hx : 0 ≤ x) {r : ℝ} {n m : ℕ} (h : r * n = m) :
    (x ^ r) ^ n = x ^ m := by
  rw [← Real.rpow_mul_natCast hx, h, Real.rpow_natCast]

/-- $2^{25/4} \cdot 4^{1/4} \le 108$. -/
private lemma two_rpow_mul_four_rpow_le : (2 : ℝ) ^ (25 / 4 : ℝ) * 4 ^ (1 / 4 : ℝ) ≤ 108 := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  rw [mul_pow, rpow_pow_of_mul_eq (m := 25) (by norm_num) (by norm_num),
    rpow_pow_of_mul_eq (m := 1) (by norm_num) (by norm_num)]
  norm_num

/-- $4^{1/4} \le 2$. -/
private lemma four_rpow_le_two : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  rw [rpow_pow_of_mul_eq (m := 1) (by norm_num) (by norm_num)]
  norm_num

/-- The algebra behind (5.24) and (5.25): from $b^2k^3 < L^2 S$, $L^2 < (k+1)^5 M^2 S$ and
$LS/(2(k+1)) \le D$. -/
private lemma successful_aux {L M b S D k : ℝ} (hL : 0 < L) (hb : 0 < b) (hk : 1 ≤ k)
    (hS : (b / L) ^ 2 * k ^ 3 < S) (hdisp : L ^ 2 < (k + 1) ^ 5 * M ^ 2 * S)
    (hD : L * S / (2 * (k + 1)) ≤ D) :
    b ^ 6 ≤ 2 ^ 13 * M ^ 2 * D ^ 4 ∧ b ^ 14 * k ^ 8 ≤ 2 ^ 21 * L ^ 4 * M ^ 2 * D ^ 8 := by
  have hk0 : 0 < k := by linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) hS.le
  have hS' : b ^ 2 * k ^ 3 ≤ L ^ 2 * S := by
    calc b ^ 2 * k ^ 3 = L ^ 2 * ((b / L) ^ 2 * k ^ 3) := by field_simp
      _ ≤ L ^ 2 * S := by gcongr
  have hD' : L * S ≤ 2 * (k + 1) * D := by
    rw [div_le_iff₀ (by positivity)] at hD; linarith
  have hk2 : k + 1 ≤ 2 * k := by linarith
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  have hdisp' : L ^ 2 ≤ (k + 1) ^ 5 * M ^ 2 * S := hdisp.le
  constructor
  · have key : b ^ 6 * (k ^ 9 * L ^ 2) ≤ 2 ^ 13 * M ^ 2 * D ^ 4 * (k ^ 9 * L ^ 2) := by
      calc b ^ 6 * (k ^ 9 * L ^ 2) = (b ^ 2 * k ^ 3) ^ 3 * L ^ 2 := by ring
        _ ≤ (L ^ 2 * S) ^ 3 * ((k + 1) ^ 5 * M ^ 2 * S) := by gcongr
        _ = (L * S) ^ 4 * ((k + 1) ^ 5 * M ^ 2 * L ^ 2) := by ring
        _ ≤ (2 * (k + 1) * D) ^ 4 * ((k + 1) ^ 5 * M ^ 2 * L ^ 2) := by gcongr
        _ = 2 ^ 4 * (k + 1) ^ 9 * (M ^ 2 * D ^ 4 * L ^ 2) := by ring
        _ ≤ 2 ^ 4 * (2 * k) ^ 9 * (M ^ 2 * D ^ 4 * L ^ 2) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right key (by positivity)
  · have key : b ^ 14 * k ^ 8 * (k ^ 13 * L ^ 2) ≤
        2 ^ 21 * L ^ 4 * M ^ 2 * D ^ 8 * (k ^ 13 * L ^ 2) := by
      calc b ^ 14 * k ^ 8 * (k ^ 13 * L ^ 2) = (b ^ 2 * k ^ 3) ^ 7 * L ^ 2 := by ring
        _ ≤ (L ^ 2 * S) ^ 7 * ((k + 1) ^ 5 * M ^ 2 * S) := by gcongr
        _ = (L * S) ^ 8 * ((k + 1) ^ 5 * M ^ 2 * L ^ 6) := by ring
        _ ≤ (2 * (k + 1) * D) ^ 8 * ((k + 1) ^ 5 * M ^ 2 * L ^ 6) := by gcongr
        _ = 2 ^ 8 * (k + 1) ^ 13 * (M ^ 2 * D ^ 8 * L ^ 6) := by ring
        _ ≤ 2 ^ 8 * (2 * k) ^ 13 * (M ^ 2 * D ^ 8 * L ^ 6) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right key (by positivity)

/-- Let $L, \varepsilon > 0$, $c \ge 1$ and $k \ge 1$ with
$\varepsilon < \|\nabla f(\bar y_i)\|$ for $1 \le i \le k$, and suppose that for $k \ge 2$ some
$1 \le i < k$ has $\|\nabla f(\bar y_i)\| \le c L \sqrt{S_{k-1}/k^3}$. Then
$(\varepsilon/(cL))^2 k^3 < S_k$. This is the common form of (5.23) and (5.27) of
[marumo2024parameter]. -/
theorem lt_sqStepSum_of_exists {f : E → ℝ} {L ε c : ℝ} {x₀ : E} (hL : 0 < L) (hε : 0 < ε)
    (hc : 1 ≤ c) {k : ℕ} (hk : 1 ≤ k)
    (hε' : ∀ i, 1 ≤ i → i ≤ k → ε < ‖gradient f (avgIter f L θ x₀ i)‖)
    (hex : 2 ≤ k → ∃ i, 1 ≤ i ∧ i < k ∧
      ‖gradient f (avgIter f L θ x₀ i)‖ ≤ c * L * √(sqStepSum f L θ x₀ (k - 1) / (k : ℝ) ^ 3)) :
    (ε / (c * L)) ^ 2 * (k : ℝ) ^ 3 < sqStepSum f L θ x₀ k := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · have h := hε' 1 le_rfl le_rfl
    have h1 := sq_mul_sqStepSum_one f L θ x₀ hL.ne'
    have h2 : (ε / (c * L)) ^ 2 ≤ (ε / L) ^ 2 := by
      gcongr
      exact le_mul_of_one_le_left hL.le hc
    have h3 : ε ^ 2 < L ^ 2 * sqStepSum f L θ x₀ 1 := by
      rw [h1]; gcongr
    have h4 : (ε / L) ^ 2 < sqStepSum f L θ x₀ 1 := by
      rw [div_pow, div_lt_iff₀ (by positivity)]; linarith
    simpa using h2.trans_lt h4
  · obtain ⟨i, hi1, hik, hi⟩ := hex hk2
    have h2 : sqStepSum f L θ x₀ (k - 1) ≤ sqStepSum f L θ x₀ k :=
      sqStepSum_mono _ _ _ _ (Nat.sub_le k 1)
    have h3 : ε < c * L * √(sqStepSum f L θ x₀ k / (k : ℝ) ^ 3) :=
      (hε' i hi1 hik.le).trans_le (hi.trans (by gcongr))
    have h4 : ε / (c * L) < √(sqStepSum f L θ x₀ k / (k : ℝ) ^ 3) := by
      rwa [div_lt_iff₀' (by positivity)]
    have h5 := (Real.lt_sqrt (by positivity)).1 h4
    rwa [lt_div_iff₀ (by positivity)] at h5

/-! ### A single epoch -/

section Epoch

variable {rule : HessianRule} {M₀ L Mf ε : ℝ} {f : E → ℝ} {x₀ : E}

/-- Let $f$ and $\nabla f$ be differentiable with $M_f$-Lipschitz Hessian operator, let
$M_0, L, b > 0$, $x_0 \in E$, either rule, and $k \ge 1$ such that
$(b/L)^2 k^3 < S_k$, (4.3) holds at $k$ and (4.4) fails at $k$. Then, with
$\bar M = \max\{M_0, M_f\}$ and $D = f(x_0) - f(x_k)$,
$b^6 \le 2^{13}\bar M^2 D^4$ and $b^{14} k^8 \le 2^{21} L^4 \bar M^2 D^8$. -/
theorem successful_bounds {b : ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 < M₀) (hL : 0 < L) (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k)
    (hS : (b / L) ^ 2 * (k : ℝ) ^ 3 < sqStepSum f L θ x₀ k)
    (h₂ : DescentCondition f L x₀ k) (h₃ : ¬ DisplacementCondition rule M₀ f L x₀ k) :
    b ^ 6 ≤ 2 ^ 13 * max M₀ Mf ^ 2 * (f x₀ - f (xIter f L θ x₀ k)) ^ 4 ∧
      b ^ 14 * (k : ℝ) ^ 8 ≤
        2 ^ 21 * L ^ 4 * max M₀ Mf ^ 2 * (f x₀ - f (xIter f L θ x₀ k)) ^ 8 := by
  refine successful_aux hL hb (by exact_mod_cast hk) hS ?_ ?_
  · unfold DisplacementCondition at h₃
    have h0 : 0 ≤ hessEst rule M₀ f L x₀ k := hM₀.le.trans (le_hessEst k)
    have hM : hessEst rule M₀ f L x₀ k ≤ max M₀ Mf := hessEst_le_max hf hg hMf hM₀.le hL k
    refine (not_le.1 h₃).trans_le ?_
    have := sqStepSum_nonneg f L θ x₀ k
    gcongr
  · unfold DescentCondition at h₂
    linarith

/-- The decrease of $f$ over a successful epoch. Let $f$ be differentiable with differentiable
gradient and $M_f$-Lipschitz Hessian operator, let $M_0, \varepsilon, L > 0$, $x_0 \in E$,
$k \ge 1$ and $\bar M = \max\{M_0, M_f\}$. Suppose that the displacement condition (4.4) holds
at $k - 1$, the descent condition (4.3) holds at $k$, (4.4) fails at $k$ (the epoch ends with a
successful restart at iteration $k$), and $\varepsilon < \|\nabla f(\bar y_i)\|$ for
$1 \le i \le k$. Then
$$S_k > \Bigl(\frac{\varepsilon M_0}{4 L \bar M}\Bigr)^2 k^3 \quad\text{and}\quad
  f(x_0) - f(x_k) \ge \frac{\varepsilon^{3/2} M_0^{3/2}}{2^{25/4}\bar M^2}.$$
These are (5.23) and the per-epoch decrease behind (5.25) in the proof of Theorem 5.7 of
[marumo2024parameter], obtained from (5.22) and (5.23). -/
theorem successful_decrease_ge (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 < M₀) (hε : 0 < ε) (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k)
    (h₁ : DisplacementCondition rule M₀ f L x₀ (k - 1)) (h₂ : DescentCondition f L x₀ k)
    (h₃ : ¬ DisplacementCondition rule M₀ f L x₀ k)
    (hε' : ∀ i, 1 ≤ i → i ≤ k → ε < ‖gradient f (avgIter f L θ x₀ i)‖) :
    (ε * M₀ / (4 * L * max M₀ Mf)) ^ 2 * (k : ℝ) ^ 3 < sqStepSum f L θ x₀ k ∧
      ε ^ (3 / 2 : ℝ) * M₀ ^ (3 / 2 : ℝ) / (2 ^ (25 / 4 : ℝ) * max M₀ Mf ^ 2) ≤
        f x₀ - f (xIter f L θ x₀ k) := by
  have hMb : M₀ ≤ max M₀ Mf := le_max_left _ _
  have hMb0 : 0 < max M₀ Mf := hM₀.trans_le hMb
  have hS : (ε * M₀ / (4 * max M₀ Mf) / L) ^ 2 * (k : ℝ) ^ 3 < sqStepSum f L θ x₀ k := by
    have := lt_sqStepSum_of_exists (c := 4 * max M₀ Mf / M₀) hL hε
      (by rw [le_div_iff₀ hM₀]; linarith) hk hε' fun hk2 => ?_
    · convert this using 3; field_simp
    · obtain ⟨i, hi1, hik, hi, -⟩ :=
        exists_norm_gradient_avgIter_le hf hg hMf hM₀ hL le_rfl hk2 h₁
      refine ⟨i, hi1, hik, hi.trans ?_⟩
      gcongr ?_ * _
      calc 4 * L * max M₀ Mf / hessEst rule M₀ f L x₀ (k - 1)
          ≤ 4 * L * max M₀ Mf / M₀ := div_le_div_of_nonneg_left (by positivity) hM₀ (le_hessEst _)
        _ = 4 * max M₀ Mf / M₀ * L := by ring
  refine ⟨by convert hS using 3; field_simp, ?_⟩
  have hD := (successful_bounds (rule := rule) hf hg hMf hM₀ hL (by positivity) hk hS h₂ h₃).1
  have hD0 := sub_nonneg.2 (h₂.apply_xIter_le hL.le)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hD0 ?_
  rw [div_pow, mul_pow, mul_pow, rpow_pow_of_mul_eq (m := 6) hε.le (by norm_num),
    rpow_pow_of_mul_eq (m := 6) hM₀.le (by norm_num),
    rpow_pow_of_mul_eq (m := 25) (by norm_num) (by norm_num), div_le_iff₀ (by positivity)]
  calc ε ^ 6 * M₀ ^ 6 = (ε * M₀ / (4 * max M₀ Mf)) ^ 6 * (2 ^ 12 * max M₀ Mf ^ 6) := by
        field_simp; ring
    _ ≤ 2 ^ 13 * max M₀ Mf ^ 2 * (f x₀ - f (xIter f L θ x₀ k)) ^ 4 * (2 ^ 12 * max M₀ Mf ^ 6) := by
        gcongr
    _ = _ := by ring

/-- The length of a successful epoch. Under the hypotheses of
`AcceleratedGradient.AdaptiveRestart.successful_decrease_ge`, and $L \le \bar L'$ for some
$\bar L' \in \mathbb{R}$,
$$k \le 70\,\frac{\bar L'^{1/2}\bar M^2}{\varepsilon^{7/4} M_0^{7/4}}
  \bigl(f(x_0) - f(x_k)\bigr).$$
This is the per-epoch bound behind (5.24) in the proof of Theorem 5.7 of [marumo2024parameter],
where $\bar L' = \bar L$. -/
theorem successful_length_le {Lb : ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 < M₀) (hε : 0 < ε) (hL : 0 < L) (hLb : L ≤ Lb) {k : ℕ}
    (hk : 1 ≤ k) (h₁ : DisplacementCondition rule M₀ f L x₀ (k - 1))
    (h₂ : DescentCondition f L x₀ k) (h₃ : ¬ DisplacementCondition rule M₀ f L x₀ k)
    (hε' : ∀ i, 1 ≤ i → i ≤ k → ε < ‖gradient f (avgIter f L θ x₀ i)‖) :
    (k : ℝ) ≤ 70 * (Lb ^ (1 / 2 : ℝ) * max M₀ Mf ^ 2 / (ε ^ (7 / 4 : ℝ) * M₀ ^ (7 / 4 : ℝ))) *
      (f x₀ - f (xIter f L θ x₀ k)) := by
  obtain ⟨hS, hdec⟩ := successful_decrease_ge hf hg hMf hM₀ hε hL hk h₁ h₂ h₃ hε'
  set Mb := max M₀ Mf
  set D := f x₀ - f (xIter f L θ x₀ k)
  have hMb0 : 0 < Mb := hM₀.trans_le (le_max_left _ _)
  have hLb0 : 0 < Lb := hL.trans_le hLb
  have hD0 : 0 ≤ D := sub_nonneg.2 (h₂.apply_xIter_le hL.le)
  have hS' : (ε * M₀ / (4 * Mb) / L) ^ 2 * (k : ℝ) ^ 3 < sqStepSum f L θ x₀ k := by
    convert hS using 3; field_simp
  have h := (successful_bounds (rule := rule) hf hg hMf hM₀ hL (by positivity) hk hS' h₂ h₃).2
  have key : (k : ℝ) ^ 8 * (ε ^ 14 * M₀ ^ 14) ≤ 70 ^ 8 * (Lb ^ 4 * (Mb ^ 2) ^ 8) * D ^ 8 := by
    calc (k : ℝ) ^ 8 * (ε ^ 14 * M₀ ^ 14)
        = (ε * M₀ / (4 * Mb)) ^ 14 * (k : ℝ) ^ 8 * (2 ^ 28 * Mb ^ 14) := by field_simp; ring
      _ ≤ 2 ^ 21 * L ^ 4 * Mb ^ 2 * D ^ 8 * (2 ^ 28 * Mb ^ 14) := by gcongr
      _ = 2 ^ 49 * L ^ 4 * (Mb ^ 2) ^ 8 * D ^ 8 := by ring
      _ ≤ 70 ^ 8 * Lb ^ 4 * (Mb ^ 2) ^ 8 * D ^ 8 := by gcongr; norm_num
      _ = _ := by ring
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
  rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
    rpow_pow_of_mul_eq (m := 4) hLb0.le (by norm_num),
    rpow_pow_of_mul_eq (m := 14) hε.le (by norm_num),
    rpow_pow_of_mul_eq (m := 14) hM₀.le (by norm_num)]
  calc (k : ℝ) ^ 8 = (k : ℝ) ^ 8 * (ε ^ 14 * M₀ ^ 14) / (ε ^ 14 * M₀ ^ 14) := by field_simp
    _ ≤ 70 ^ 8 * (Lb ^ 4 * (Mb ^ 2) ^ 8) * D ^ 8 / (ε ^ 14 * M₀ ^ 14) := by gcongr
    _ = _ := by ring

/-- The length of a successful epoch for rule (4.10). Under the hypotheses of
`AcceleratedGradient.AdaptiveRestart.successful_decrease_ge` with rule (4.10), and $L \le \bar L'$
for some $\bar L' \in \mathbb{R}$,
$$S_k > \Bigl(\frac{\varepsilon}{4L}\Bigr)^2 k^3 \quad\text{and}\quad
  k \le 70\,\frac{\bar L'^{1/2}\bar M^{1/4}}{\varepsilon^{7/4}}\bigl(f(x_0) - f(x_k)\bigr).$$
These are (5.27) and the per-epoch bound behind (5.28) in the proof of Theorem 5.7 of
[marumo2024parameter], where $\bar L' = \bar L$. -/
theorem successful_length_le_averaged {Lb : ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 < M₀) (hε : 0 < ε) (hL : 0 < L) (hLb : L ≤ Lb) {k : ℕ}
    (hk : 1 ≤ k) (h₁ : DisplacementCondition .averaged M₀ f L x₀ (k - 1))
    (h₂ : DescentCondition f L x₀ k) (h₃ : ¬ DisplacementCondition .averaged M₀ f L x₀ k)
    (hε' : ∀ i, 1 ≤ i → i ≤ k → ε < ‖gradient f (avgIter f L θ x₀ i)‖) :
    (ε / (4 * L)) ^ 2 * (k : ℝ) ^ 3 < sqStepSum f L θ x₀ k ∧
      (k : ℝ) ≤ 70 * (Lb ^ (1 / 2 : ℝ) * max M₀ Mf ^ (1 / 4 : ℝ) / ε ^ (7 / 4 : ℝ)) *
        (f x₀ - f (xIter f L θ x₀ k)) := by
  have hS : (ε / (4 * L)) ^ 2 * (k : ℝ) ^ 3 < sqStepSum f L θ x₀ k := by
    refine lt_sqStepSum_of_exists hL hε (by norm_num) hk hε' fun hk2 => ?_
    obtain ⟨i, hi1, hik, hi, -⟩ := exists_norm_gradient_avgIter_le_averaged hM₀ hL le_rfl hk2 h₁
    exact ⟨i, hi1, hik, hi⟩
  refine ⟨hS, ?_⟩
  set Mb := max M₀ Mf
  set D := f x₀ - f (xIter f L θ x₀ k)
  have hMb0 : 0 < Mb := hM₀.trans_le (le_max_left _ _)
  have hLb0 : 0 < Lb := hL.trans_le hLb
  have h := successful_bounds hf hg hMf hM₀ hL (b := ε / 4) (by positivity) hk
    (by convert hS using 3; field_simp) h₂ h₃
  have hD0 : 0 ≤ D := sub_nonneg.2 (h₂.apply_xIter_le hL.le)
  have key : (k : ℝ) ^ 8 * ε ^ 14 ≤ 70 ^ 8 * (Lb ^ 4 * Mb ^ 2) * D ^ 8 := by
    calc (k : ℝ) ^ 8 * ε ^ 14 = (ε / 4) ^ 14 * (k : ℝ) ^ 8 * 2 ^ 28 := by field_simp; ring
      _ ≤ 2 ^ 21 * L ^ 4 * Mb ^ 2 * D ^ 8 * 2 ^ 28 := by gcongr ?_ * _; exact h.2
      _ = 2 ^ 49 * L ^ 4 * Mb ^ 2 * D ^ 8 := by ring
      _ ≤ 70 ^ 8 * Lb ^ 4 * Mb ^ 2 * D ^ 8 := by gcongr; norm_num
      _ = _ := by ring
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
  rw [mul_pow, mul_pow, div_pow, mul_pow, rpow_pow_of_mul_eq (m := 4) hLb0.le (by norm_num),
    rpow_pow_of_mul_eq (m := 2) hMb0.le (by norm_num),
    rpow_pow_of_mul_eq (m := 14) hε.le (by norm_num)]
  calc (k : ℝ) ^ 8 = (k : ℝ) ^ 8 * ε ^ 14 / ε ^ 14 := by field_simp
    _ ≤ 70 ^ 8 * (Lb ^ 4 * Mb ^ 2) * D ^ 8 / ε ^ 14 := by gcongr
    _ = _ := by ring

/-- The length of an epoch without $\varepsilon$-stationary averaged iterates. Let $f$ be
differentiable with differentiable gradient and $M_f$-Lipschitz Hessian operator, let
$M_0, \varepsilon > 0$, $0 < L \le \bar L'$, $x_0 \in E$ and $k \ge 2$ such that (4.4) holds at
$k - 1$ and $\varepsilon < \|\nabla f(\bar y_i)\|$ for $1 \le i < k$. Then
$$k^4 < \frac{4\bar L'^2 \max\{M_0, M_f\}}{\varepsilon M_0^2}.$$
This is the bound on the other epochs in the proof of Theorem 5.7 of [marumo2024parameter], where
$\bar L' = \bar L$; the proof is (5.15). -/
theorem epoch_length_le {Lb : ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hM₀ : 0 < M₀) (hε : 0 < ε) (hL : 0 < L) (hLb : L ≤ Lb) {k : ℕ}
    (hk : 2 ≤ k) (h : DisplacementCondition rule M₀ f L x₀ (k - 1))
    (hε' : ∀ i, 1 ≤ i → i < k → ε < ‖gradient f (avgIter f L θ x₀ i)‖) :
    (k : ℝ) ^ 4 < 4 * Lb ^ 2 * max M₀ Mf / (ε * M₀ ^ 2) := by
  obtain ⟨i, hi1, hik, hi, hi'⟩ := exists_norm_gradient_avgIter_le hf hg hMf hM₀ hL hLb hk h
  have h1 := ((hε' i hi1 hik).trans_le hi).trans_le hi'
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- The length of an epoch without $\varepsilon$-stationary averaged iterates, for rule (4.10). Let
$M_0, \varepsilon > 0$, $0 < L \le \bar L'$, $x_0 \in E$ and $k \ge 2$ such that (4.4) with
rule (4.10) holds at $k - 1$ and $\varepsilon < \|\nabla f(\bar y_i)\|$ for $1 \le i < k$. Then
$k^4 < 4\bar L'^2/(\varepsilon M_0)$. This is the bound on the other epochs in the proof of (5.21)
of [marumo2024parameter], where $\bar L' = \bar L$. -/
theorem epoch_length_le_averaged {Lb : ℝ} (hM₀ : 0 < M₀) (hε : 0 < ε) (hL : 0 < L)
    (hLb : L ≤ Lb) {k : ℕ} (hk : 2 ≤ k) (h : DisplacementCondition .averaged M₀ f L x₀ (k - 1))
    (hε' : ∀ i, 1 ≤ i → i < k → ε < ‖gradient f (avgIter f L θ x₀ i)‖) :
    (k : ℝ) ^ 4 < 4 * Lb ^ 2 / (ε * M₀) := by
  obtain ⟨i, hi1, hik, hi, hi'⟩ := exists_norm_gradient_avgIter_le_averaged hM₀ hL hLb hk h
  have h1 := ((hε' i hi1 hik).trans_le hi).trans_le hi'
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ (by positivity)]
  linarith

end Epoch

/-! ### The run of Algorithm 4.1 -/

section Run

variable (p : Params) (rule : HessianRule) {f : E → ℝ} (xinit : E) {Lf Mf ε : ℝ}

/-- Let $R \ge 1$, let none of $z_1, \dots, z_n$ be $\varepsilon$-stationary, and let $(x_0, L, k)$
be the state after $n$ iterations. If every iteration count $k' \ge 2$ of the epoch $(x_0, L)$
with (4.4) at $k' - 1$ and $\varepsilon < \|\nabla f(\bar y_i)\|$ for $1 \le i < k'$ has
$k'^4 < R$, then $(k + 1)^4 \le R$. -/
theorem state_k_add_one_pow_four_le {R : ℝ} (hR : 1 ≤ R) {n : ℕ}
    (hnot : ∀ i, 1 ≤ i → i ≤ n → ε < ‖gradient f (output p rule f xinit i)‖)
    (hlen : ∀ k : ℕ, 2 ≤ k →
      DisplacementCondition rule p.M₀ f (state p rule f xinit n).L
        (state p rule f xinit n).start (k - 1) →
      (∀ i, 1 ≤ i → i < k → ε < ‖gradient f
        (avgIter f (state p rule f xinit n).L θ (state p rule f xinit n).start i)‖) →
      (k : ℝ) ^ 4 < R) :
    ((state p rule f xinit n).k + 1 : ℝ) ^ 4 ≤ R := by
  rcases Nat.eq_zero_or_pos (state p rule f xinit n).k with h0 | hpos
  · simpa [h0] using hR
  have hk := state_k_le p rule f xinit n
  have := hlen ((state p rule f xinit n).k + 1) (by omega)
    (by simpa using (conditions_of_state p rule f xinit n le_rfl).2)
    (fun i hi₁ hi₂ => lt_norm_gradient_avgIter p rule xinit hnot hi₁ hi₂.le (by omega))
  push_cast at this
  exact this.le

/-- Let $c \in \mathbb{R}$ and $m \in \mathbb{N}$ such that every successful restart at an iteration
$n < m$ decreases $f$ at the epoch start by at least $c$. Then for every $n \le m$,
$c N_{\rm suc}(n) \le f(x_{\rm init}) - f(x_0^{(n)})$, where $x_0^{(n)}$ is the epoch start after
$n$ iterations. -/
theorem mul_numSuccessful_le {c : ℝ} {m : ℕ}
    (hsucc : ∀ n, n + 1 ≤ m → outcome p rule f (state p rule f xinit n) = .successful →
      c ≤ f (state p rule f xinit n).start - f (state p rule f xinit (n + 1)).start) :
    ∀ n ≤ m, c * numSuccessful p rule f xinit n ≤ f xinit - f (state p rule f xinit n).start := by
  intro n
  induction n with
  | zero => intro _; simp [numSuccessful_zero, init]
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    rw [numSuccessful_succ]
    split_ifs with h
    · have := hsucc n hn h
      push_cast; linarith
    · have := start_antitone p rule f xinit (Nat.le_succ n)
      simp only [add_zero]; linarith

/-- The decomposition of the run into epochs. Let $A \ge 0$, $T \in \mathbb{R}$ and
$m \in \mathbb{N}$ such that a
successful restart at an iteration $n < m$ from the state $(x_0, L, k)$ has
$k + 1 \le A(f(x_0) - f(x_0'))$ for the next epoch start $x_0'$, and every state $(x_0, L, k)$
after $n \le m$ iterations has $k + 1 \le T$. Then for every $n \le m$,
$$n \le A\bigl(f(x_{\rm init}) - f(x_0^{(n)})\bigr) + T N_{\rm unsuc}(n) + k_n,$$
where $(x_0^{(n)}, L_n, k_n)$ is the state after $n$ iterations. -/
theorem natCast_le_run_bound {A T : ℝ} {m : ℕ} (hA : 0 ≤ A)
    (hsucc : ∀ n, n + 1 ≤ m → outcome p rule f (state p rule f xinit n) = .successful →
      ((state p rule f xinit n).k : ℝ) + 1 ≤
        A * (f (state p rule f xinit n).start - f (state p rule f xinit (n + 1)).start))
    (hepoch : ∀ n ≤ m, ((state p rule f xinit n).k : ℝ) + 1 ≤ T) :
    ∀ n ≤ m, (n : ℝ) ≤ A * (f xinit - f (state p rule f xinit n).start) +
      T * numUnsuccessful p rule f xinit n + (state p rule f xinit n).k := by
  intro n
  induction n with
  | zero => intro _; simp [numUnsuccessful_zero, init]
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    rw [numUnsuccessful_succ]
    have e : ∀ a b c : ℝ, A * (a - b) + A * (b - c) = A * (a - c) := fun a b c => by ring
    cases h : outcome p rule f (state p rule f xinit n) with
    | «continue» =>
      rw [state_succ_of_continue p rule xinit h]
      simp only [reduceCtorEq, ite_false, add_zero]
      push_cast; linarith
    | successful =>
      have := hsucc n hn h
      rw [state_succ_of_successful p rule xinit h] at this ⊢
      simp only [reduceCtorEq, ite_false, add_zero, CharP.cast_eq_zero]
      push_cast
      linarith [e (f xinit) (f (state p rule f xinit n).start)
        (f (xIter f (state p rule f xinit n).L θ (state p rule f xinit n).start
          ((state p rule f xinit n).k + 1)))]
    | unsuccessful =>
      have hT := hepoch n (by omega)
      have hmono := start_antitone p rule f xinit (Nat.le_succ n)
      have hle : A * (f xinit - f (state p rule f xinit n).start) ≤
          A * (f xinit - f (state p rule f xinit (n + 1)).start) := by gcongr
      rw [state_succ_of_unsuccessful p rule xinit h] at hle ⊢
      simp only [ite_true, CharP.cast_eq_zero]
      push_cast
      linarith

/-- The number of successful restarts. Let $f$ be differentiable with differentiable gradient
and $M_f$-Lipschitz Hessian operator, and bounded below, let $\varepsilon > 0$ and let
$\varepsilon < \|\nabla f(z_i)\|$ for $1 \le i \le K$. Then the number of successful restarts
among the first $K$ iterations satisfies
$$N_{\rm suc}(K) \le 2^{25/4}\frac{\bar M^2\Delta}{\varepsilon^{3/2}M_0^{3/2}},$$
with $\Delta = f(x_{\rm init}) - \inf f$. This is (5.25) of [marumo2024parameter]. -/
theorem numSuccessful_le (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hbdd : BddBelow (Set.range f)) (hε : 0 < ε) {K : ℕ}
    (hnot : ∀ i, 1 ≤ i → i ≤ K → ε < ‖gradient f (output p rule f xinit i)‖) :
    (numSuccessful p rule f xinit K : ℝ) ≤
      2 ^ (25 / 4 : ℝ) * p.mbar Mf ^ 2 * (f xinit - ⨅ x, f x) /
        (ε ^ (3 / 2 : ℝ) * p.M₀ ^ (3 / 2 : ℝ)) := by
  have hmbar : p.mbar Mf = max p.M₀ Mf := rfl
  have hM₀ := p.M₀_pos
  have hMb0 : 0 < max p.M₀ Mf := hM₀.trans_le (le_max_left _ _)
  set c := ε ^ (3 / 2 : ℝ) * p.M₀ ^ (3 / 2 : ℝ) / (2 ^ (25 / 4 : ℝ) * max p.M₀ Mf ^ 2)
  have h := mul_numSuccessful_le p rule xinit (f := f) (c := c) (m := K)
    (fun n hn hs => ?_) K le_rfl
  · have hinf : ⨅ x, f x ≤ f (state p rule f xinit K).start := ciInf_le hbdd _
    rw [hmbar, le_div_iff₀ (by positivity)]
    have e : c * numSuccessful p rule f xinit K * (2 ^ (25 / 4 : ℝ) * max p.M₀ Mf ^ 2) =
        numSuccessful p rule f xinit K * (ε ^ (3 / 2 : ℝ) * p.M₀ ^ (3 / 2 : ℝ)) := by
      simp only [c]; field_simp
    rw [← e, mul_comm (2 ^ (25 / 4 : ℝ) * max p.M₀ Mf ^ 2)]
    gcongr
    linarith
  · obtain ⟨h₁, h₂, h₃, hε'⟩ :=
      successful_epoch p rule xinit (fun i hi₁ hi₂ => hnot i hi₁ (by omega)) hs
    rw [state_succ_of_successful p rule xinit hs]
    exact (successful_decrease_ge hf hg hMf hM₀ hε (state_L_pos p rule f xinit n)
      (by omega) h₁ h₂ h₃ hε').2

/-- The number of unsuccessful restarts. Let $f$ be differentiable with $L_f$-Lipschitz gradient.
For every $K$,
the numbers of unsuccessful and successful restarts among the first $K$ iterations satisfy
$N_{\rm unsuc}(K) \le c_1 N_{\rm suc}(K) + c_2$. This is (5.26) of [marumo2024parameter]. -/
theorem numUnsuccessful_le (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) (K : ℕ) :
    (numUnsuccessful p rule f xinit K : ℝ) ≤ p.c₁ * numSuccessful p rule f xinit K + p.c₂ Lf := by
  have hL := state_L_le p rule f xinit hf hLf K
  rw [state_L_eq] at hL
  have hα := p.one_lt_α
  have hpos : 0 < p.Linit * p.α ^ numUnsuccessful p rule f xinit K *
      p.β ^ numSuccessful p rule f xinit K :=
    mul_pos (mul_pos p.Linit_pos (pow_pos (zero_lt_one.trans hα) _)) (pow_pos p.β_pos _)
  have h := (Real.logb_le_logb hα hpos (hpos.trans_le hL)).2 hL
  rw [Real.logb_mul (mul_pos p.Linit_pos (pow_pos (zero_lt_one.trans hα) _)).ne'
    (pow_pos p.β_pos _).ne', Real.logb_mul p.Linit_pos.ne'
    (pow_pos (zero_lt_one.trans hα) _).ne', Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one hα] at h
  simp only [Params.c₁, Params.c₂]
  rw [one_div, Real.logb_inv, Real.logb_div (hpos.trans_le hL).ne' p.Linit_pos.ne']
  linarith

/-- The counting argument of Theorem 5.7 of [marumo2024parameter]. Let $A \ge 0$, $T$, $c_1 \ge 0$,
$c_2$, $W$, $\Delta \in \mathbb{R}$ and $n \in \mathbb{N}$. Suppose that a successful restart at an
iteration $m < n$ from the state $(x_0, L, k)$ has $k + 1 \le A(f(x_0) - f(x_0'))$ for the next
epoch start $x_0'$, that every state $(x_0, L, k)$ after $m \le n$ iterations has $k + 1 \le T$,
that $f(x_{\rm init}) - f(x_0^{(n)}) \le \Delta$ for the epoch start $x_0^{(n)}$ after $n$
iterations, and that $N_{\rm unsuc}(n) \le c_1 N_{\rm suc}(n) + c_2$ and $N_{\rm suc}(n) \le W$.
Then
$$n + 1 \le A\Delta + T(c_1 W + c_2 + 1).$$ -/
theorem natCast_add_one_le_of_run {A T c₁ c₂ W Δ : ℝ} {n : ℕ} (hA : 0 ≤ A) (hc₁ : 0 ≤ c₁)
    (hsucc : ∀ m, m + 1 ≤ n → outcome p rule f (state p rule f xinit m) = .successful →
      ((state p rule f xinit m).k : ℝ) + 1 ≤
        A * (f (state p rule f xinit m).start - f (state p rule f xinit (m + 1)).start))
    (hepoch : ∀ m ≤ n, ((state p rule f xinit m).k : ℝ) + 1 ≤ T)
    (hΔ : f xinit - f (state p rule f xinit n).start ≤ Δ)
    (hU : (numUnsuccessful p rule f xinit n : ℝ) ≤ c₁ * numSuccessful p rule f xinit n + c₂)
    (hN : (numSuccessful p rule f xinit n : ℝ) ≤ W) :
    (n : ℝ) + 1 ≤ A * Δ + T * (c₁ * W + c₂ + 1) := by
  have hrun := natCast_le_run_bound p rule xinit hA hsucc hepoch n le_rfl
  have hk := hepoch n le_rfl
  have hT : 0 ≤ T := le_trans (by positivity) hk
  have h1 : A * (f xinit - f (state p rule f xinit n).start) ≤ A * Δ := by gcongr
  have h2 : T * numUnsuccessful p rule f xinit n ≤ T * (c₁ * W + c₂) := by
    gcongr; exact hU.trans (by gcongr)
  linarith

/-- The final estimate of the proof of (5.20). -/
private lemma le_complexityBound_of {Lf Mf Δ ε : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    70 * (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ 2 / (ε ^ (7 / 4 : ℝ) * p.M₀ ^ (7 / 4 : ℝ))) * Δ +
        4 ^ (1 / 4 : ℝ) * (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ (1 / 4 : ℝ) /
          (ε ^ (1 / 4 : ℝ) * p.M₀ ^ (1 / 2 : ℝ))) *
        (p.c₁ * (2 ^ (25 / 4 : ℝ) * p.mbar Mf ^ 2 * Δ / (ε ^ (3 / 2 : ℝ) * p.M₀ ^ (3 / 2 : ℝ))) +
          p.c₂ Lf + 1) ≤
      complexityBound p Lf Mf Δ ε := by
  have hM₀ := p.M₀_pos
  have hMb0 : 0 < p.mbar Mf := hM₀.trans_le (le_max_left _ _)
  have hLb0 : 0 < p.lbar Lf := p.Linit_pos.trans_le (le_max_left _ _)
  have hc₁ := p.c₁_nonneg
  have hc₂ := p.c₂_nonneg Lf
  have h1 := two_rpow_mul_four_rpow_le
  have h2 := four_rpow_le_two
  unfold complexityBound
  have hpow {x : ℝ} (hx : 0 ≤ x) {r : ℝ} (n : ℕ) (h : 1 / 4 * (n : ℝ) = r) :
      x ^ r = (x ^ (1 / 4 : ℝ)) ^ n := by
    rw [← Real.rpow_mul_natCast hx, h]
  rw [hpow hM₀.le 2 (by norm_num) (r := 1 / 2), hpow hM₀.le 6 (by norm_num) (r := 3 / 2),
    hpow hM₀.le 7 (by norm_num) (r := 7 / 4), hpow hε.le 6 (by norm_num) (r := 3 / 2),
    hpow hε.le 7 (by norm_num) (r := 7 / 4)]
  set a := p.M₀ ^ (1 / 4 : ℝ)
  set e := ε ^ (1 / 4 : ℝ)
  set l := p.lbar Lf ^ (1 / 2 : ℝ)
  set m := p.mbar Mf ^ (1 / 4 : ℝ)
  have ha : 0 < a := by positivity
  have he : 0 < e := by positivity
  have hl : 0 ≤ l := by positivity
  have hm : 0 ≤ m := by positivity
  set X := l * p.mbar Mf ^ 2 * Δ / (e ^ 7 * a ^ 7)
  set u := l * m / (e * a ^ 2)
  have hX : 0 ≤ X := by positivity
  have hu : 0 ≤ u := by positivity
  calc _ = 70 * X + p.c₁ * (2 ^ (25 / 4 : ℝ) * 4 ^ (1 / 4 : ℝ)) * (m / a * X) +
        4 ^ (1 / 4 : ℝ) * ((p.c₂ Lf + 1) * u) := by
        simp only [X, u]; field_simp; ring
    _ ≤ 70 * X + p.c₁ * 108 * (m / a * X) + 2 * ((p.c₂ Lf + 1) * u) := by gcongr
    _ = _ := by simp only [X, u]; ring

/-- The final estimate of the proof of (5.21). -/
private lemma le_complexityBoundAveraged_of {Lf Mf Δ ε : ℝ} (hε : 0 < ε) :
    70 * (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ (1 / 4 : ℝ) / ε ^ (7 / 4 : ℝ)) * Δ +
        4 ^ (1 / 4 : ℝ) * (p.lbar Lf ^ (1 / 2 : ℝ) / (p.M₀ ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ))) *
          (p.c₂ Lf + 1) ≤
      complexityBoundAveraged p Lf Mf Δ ε := by
  have hc₂ := p.c₂_nonneg Lf
  have h2 := four_rpow_le_two
  have hM₀ := p.M₀_pos
  have hLb0 : 0 < p.lbar Lf := p.Linit_pos.trans_le (le_max_left _ _)
  unfold complexityBoundAveraged
  have : 0 ≤ p.lbar Lf ^ (1 / 2 : ℝ) / (p.M₀ ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ)) := by positivity
  calc _ = 70 * (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ (1 / 4 : ℝ) * Δ / ε ^ (7 / 4 : ℝ)) +
        4 ^ (1 / 4 : ℝ) * ((p.c₂ Lf + 1) *
          (p.lbar Lf ^ (1 / 2 : ℝ) / (p.M₀ ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ)))) := by ring
    _ ≤ _ := by
      rw [mul_assoc 2]; gcongr

/-- The iteration complexity of Algorithm 4.1. Let $f$ be
differentiable with $L_f$-Lipschitz gradient, differentiable gradient and $M_f$-Lipschitz
Hessian operator, and bounded below; put $\Delta = f(x_{\rm init}) - \inf f$. Let
$0 < \varepsilon \le 4\bar L^2\bar M/M_0^2$ and $K \ge 1$. If $\varepsilon < \|\nabla f(z_i)\|$
for all $1 \le i < K$, then $K \le B_1$
(`AcceleratedGradient.AdaptiveRestart.complexityBound`). This is the bound (5.20) of Theorem 5.7
of [marumo2024parameter], corrected.

The paper has no upper bound on $\varepsilon$, and its statement fails without one: for
$f \equiv 0$, $L_{\rm init} = M_0 = 1$, $\alpha = 2$, $\beta = 1$, $L_f = 1/2$, $M_f = 1$ and
$\varepsilon = 81$, one has $K = 1$ but $B_1 = 2/3$. The upper bound makes epochs of length $1$
obey the per-epoch bound $(4\bar L^2\bar M/(\varepsilon M_0^2))^{1/4}$. -/
theorem le_complexityBound (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hbdd : BddBelow (Set.range f)) (hε : 0 < ε)
    (hεle : ε ≤ 4 * p.lbar Lf ^ 2 * p.mbar Mf / p.M₀ ^ 2) {K : ℕ} (hK : 1 ≤ K)
    (hnot : ∀ i, 1 ≤ i → i < K → ε < ‖gradient f (output p rule f xinit i)‖) :
    (K : ℝ) ≤ complexityBound p Lf Mf (f xinit - ⨅ x, f x) ε := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hnot' : ∀ i, 1 ≤ i → i ≤ n → ε < ‖gradient f (output p rule f xinit i)‖ :=
    fun i h₁ h₂ => hnot i h₁ (by omega)
  have hM₀ := p.M₀_pos
  have hLb0 : 0 < p.lbar Lf := p.Linit_pos.trans_le (le_max_left _ _)
  have hMb0 : 0 < p.mbar Mf := hM₀.trans_le (le_max_left _ _)
  have hT4 : (4 ^ (1 / 4 : ℝ) * (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ (1 / 4 : ℝ) /
      (ε ^ (1 / 4 : ℝ) * p.M₀ ^ (1 / 2 : ℝ)))) ^ 4 =
        4 * p.lbar Lf ^ 2 * p.mbar Mf / (ε * p.M₀ ^ 2) := by
    rw [mul_pow, div_pow, mul_pow, mul_pow,
      rpow_pow_of_mul_eq (m := 1) (by norm_num) (by norm_num),
      rpow_pow_of_mul_eq (m := 2) hLb0.le (by norm_num),
      rpow_pow_of_mul_eq (m := 1) hMb0.le (by norm_num),
      rpow_pow_of_mul_eq (m := 1) hε.le (by norm_num),
      rpow_pow_of_mul_eq (m := 2) hM₀.le (by norm_num)]
    ring
  have hepoch : ∀ m ≤ n, ((state p rule f xinit m).k : ℝ) + 1 ≤
      4 ^ (1 / 4 : ℝ) * (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ (1 / 4 : ℝ) /
        (ε ^ (1 / 4 : ℝ) * p.M₀ ^ (1 / 2 : ℝ))) := by
    intro m hm
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [hT4]
    refine state_k_add_one_pow_four_le p rule xinit ?_ (fun i h₁ h₂ => hnot' i h₁ (by omega))
      fun k hk h hε' => ?_
    · rw [le_div_iff₀ (by positivity), one_mul]
      rwa [le_div_iff₀ (by positivity)] at hεle
    · exact epoch_length_le hf hg hMf hM₀ hε (state_L_pos p rule f xinit m)
        (state_L_le p rule f xinit hf hLf m) hk h hε'
  have hinf : ⨅ x, f x ≤ f (state p rule f xinit n).start := ciInf_le hbdd _
  have hinf' : ⨅ x, f x ≤ f xinit := ciInf_le hbdd _
  refine le_trans ?_ (le_complexityBound_of p hε (by linarith))
  push_cast
  refine natCast_add_one_le_of_run p rule xinit (by positivity) p.c₁_nonneg
    (fun m hm hs => ?_) hepoch (by linarith) (numUnsuccessful_le p rule xinit hf hLf n)
    (numSuccessful_le p rule xinit hf hg hMf hbdd hε hnot')
  · obtain ⟨h₁, h₂, h₃, hε'⟩ :=
      successful_epoch p rule xinit (fun i hi₁ hi₂ => hnot i hi₁ (by omega)) hs
    rw [state_succ_of_successful p rule xinit hs]
    have := successful_length_le hf hg hMf hM₀ hε (state_L_pos p rule f xinit m)
      (state_L_le p rule f xinit hf hLf m) (by omega) h₁ h₂ h₃ hε'
    push_cast at this
    exact this

/-- The iteration complexity of Algorithm 4.1 with rule (4.10). Under the hypotheses of
`AcceleratedGradient.AdaptiveRestart.le_complexityBound` with rule (4.10), $\beta = 1$ and
$0 < \varepsilon \le 4\bar L^2/M_0$ in place of the bound on $\varepsilon$: if
$\varepsilon < \|\nabla f(z_i)\|$ for all $1 \le i < K$, then $K \le B_2$
(`AcceleratedGradient.AdaptiveRestart.complexityBoundAveraged`). This is the bound (5.21) of
Theorem 5.7 of [marumo2024parameter], corrected.

The paper has no upper bound on $\varepsilon$; the same example as for
`AcceleratedGradient.AdaptiveRestart.le_complexityBound` gives $B_2 = 2/3 < 1 = K$. -/
theorem le_complexityBound_averaged (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hbdd : BddBelow (Set.range f)) (hβ : p.β = 1) (hε : 0 < ε)
    (hεle : ε ≤ 4 * p.lbar Lf ^ 2 / p.M₀) {K : ℕ} (hK : 1 ≤ K)
    (hnot : ∀ i, 1 ≤ i → i < K → ε < ‖gradient f (output p .averaged f xinit i)‖) :
    (K : ℝ) ≤ complexityBoundAveraged p Lf Mf (f xinit - ⨅ x, f x) ε := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hnot' : ∀ i, 1 ≤ i → i ≤ n → ε < ‖gradient f (output p .averaged f xinit i)‖ :=
    fun i h₁ h₂ => hnot i h₁ (by omega)
  have hM₀ := p.M₀_pos
  have hLb0 : 0 < p.lbar Lf := p.Linit_pos.trans_le (le_max_left _ _)
  have hMb0 : 0 < p.mbar Mf := hM₀.trans_le (le_max_left _ _)
  have hT4 : (4 ^ (1 / 4 : ℝ) * (p.lbar Lf ^ (1 / 2 : ℝ) /
      (p.M₀ ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ)))) ^ 4 = 4 * p.lbar Lf ^ 2 / (ε * p.M₀) := by
    rw [mul_pow, div_pow, mul_pow,
      rpow_pow_of_mul_eq (m := 1) (by norm_num) (by norm_num),
      rpow_pow_of_mul_eq (m := 2) hLb0.le (by norm_num),
      rpow_pow_of_mul_eq (m := 1) hM₀.le (by norm_num),
      rpow_pow_of_mul_eq (m := 1) hε.le (by norm_num)]
    ring
  have hepoch : ∀ m ≤ n, ((state p .averaged f xinit m).k : ℝ) + 1 ≤
      4 ^ (1 / 4 : ℝ) * (p.lbar Lf ^ (1 / 2 : ℝ) / (p.M₀ ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ))) := by
    intro m hm
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [hT4]
    refine state_k_add_one_pow_four_le p .averaged xinit ?_ (fun i h₁ h₂ => hnot' i h₁ (by omega))
      fun k hk h hε' => ?_
    · rw [le_div_iff₀ (by positivity), one_mul]
      rw [le_div_iff₀ hM₀] at hεle
      linarith
    · exact epoch_length_le_averaged hM₀ hε (state_L_pos p .averaged f xinit m)
        (state_L_le p .averaged f xinit hf hLf m) hk h hε'
  have hsucc : ∀ m, m + 1 ≤ n → outcome p .averaged f (state p .averaged f xinit m) = .successful →
      ((state p .averaged f xinit m).k : ℝ) + 1 ≤
        70 * (p.lbar Lf ^ (1 / 2 : ℝ) * p.mbar Mf ^ (1 / 4 : ℝ) / ε ^ (7 / 4 : ℝ)) *
          (f (state p .averaged f xinit m).start -
            f (state p .averaged f xinit (m + 1)).start) := fun m hm hs => by
    obtain ⟨h₁, h₂, h₃, hε'⟩ :=
      successful_epoch p .averaged xinit (fun i hi₁ hi₂ => hnot i hi₁ (by omega)) hs
    rw [state_succ_of_successful p .averaged xinit hs]
    have := (successful_length_le_averaged hf hg hMf hM₀ hε (state_L_pos p .averaged f xinit m)
      (state_L_le p .averaged f xinit hf hLf m) (by omega) h₁ h₂ h₃ hε').2
    push_cast at this
    exact this
  have hinf : ⨅ x, f x ≤ f (state p .averaged f xinit n).start := ciInf_le hbdd _
  have hU := numUnsuccessful_le p .averaged xinit hf hLf n
  rw [Params.c₁_eq_zero hβ] at hU
  have h := natCast_add_one_le_of_run p .averaged xinit (by positivity) le_rfl hsucc hepoch
    (Δ := f xinit - ⨅ x, f x) (by linarith) hU le_rfl
  rw [zero_mul, zero_add] at h
  refine le_trans ?_ (le_complexityBoundAveraged_of p (Mf := Mf) hε)
  push_cast
  exact h

/-- The global convergence of Algorithm 4.1. Let $f$ be differentiable with $L_f$-Lipschitz
gradient, differentiable gradient and $M_f$-Lipschitz Hessian operator, and bounded below. Then
for every rule and $x_{\rm init}$,
$$\lim_{K\to\infty} \min_{1 \le i \le K} \|\nabla f(z_i)\| = 0.$$
This is Corollary 5.8 of [marumo2024parameter].

The minimum is an infimum over the subtype of `Finset.Icc 1 K`; at $K = 0$ it is $0$. -/
theorem tendsto_iInf_norm_gradient_output (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hbdd : BddBelow (Set.range f)) :
    Tendsto (fun K : ℕ => ⨅ i : Finset.Icc 1 K, ‖gradient f (output p rule f xinit i)‖) atTop
      (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun K =>
    ha.trans_le (Real.iInf_nonneg fun _ => norm_nonneg _), fun a ha => ?_⟩
  set ε := min (a / 2) (4 * p.lbar Lf ^ 2 * p.mbar Mf / p.M₀ ^ 2)
  have hLb0 : 0 < p.lbar Lf := p.Linit_pos.trans_le (le_max_left _ _)
  have hMb0 : 0 < p.mbar Mf := p.M₀_pos.trans_le (le_max_left _ _)
  have hε : 0 < ε := lt_min (by linarith) (by have := p.M₀_pos; positivity)
  have hεa : ε < a := (min_le_left _ _).trans_lt (by linarith)
  refine eventually_atTop.2 ⟨⌈complexityBound p Lf Mf (f xinit - ⨅ x, f x) ε⌉₊ + 1,
    fun K hK => ?_⟩
  refine lt_of_le_of_lt ?_ hεa
  by_contra hlt
  push Not at hlt
  have hnot : ∀ i, 1 ≤ i → i < K → ε < ‖gradient f (output p rule f xinit i)‖ :=
    fun i h₁ h₂ => hlt.trans_le
      (ciInf_le (Set.finite_range _).bddBelow (⟨i, Finset.mem_Icc.2 ⟨h₁, h₂.le⟩⟩ : Icc 1 K))
  have := le_complexityBound p rule xinit hf hLf hg hMf hbdd hε (min_le_right _ _) (by omega)
    hnot
  have h2 := Nat.lt_of_ceil_lt (Nat.lt_of_succ_le hK)
  linarith

/-- The evaluation complexity of Algorithm 4.1. Under the hypotheses of
`AcceleratedGradient.AdaptiveRestart.le_complexityBound`, the list
`AcceleratedGradient.AdaptiveRestart.evalPointsUpTo` of the points evaluated by the first $K$
iterations has length at most $1 + rB_1$, where $r = 2$ for rule (4.9) and $r = 3$ for rule (4.10)
(`AcceleratedGradient.AdaptiveRestart.HessianRule.numEvals`). By
`AcceleratedGradient.AdaptiveRestart.state_congr` these are the only points at which the first $K$
iterations use $f$ and $\nabla f$. This is the remark after Theorem 5.7 of [marumo2024parameter].
-/
theorem evalCount_le_complexityBound (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hbdd : BddBelow (Set.range f)) (hε : 0 < ε)
    (hεle : ε ≤ 4 * p.lbar Lf ^ 2 * p.mbar Mf / p.M₀ ^ 2) {K : ℕ} (hK : 1 ≤ K)
    (hnot : ∀ i, 1 ≤ i → i < K → ε < ‖gradient f (output p rule f xinit i)‖) :
    ((evalPointsUpTo p rule f xinit K).length : ℝ) ≤
      1 + rule.numEvals * complexityBound p Lf Mf (f xinit - ⨅ x, f x) ε := by
  rw [length_evalPointsUpTo]
  push_cast
  gcongr
  exact le_complexityBound p rule xinit hf hLf hg hMf hbdd hε hεle hK hnot

/-- The evaluation complexity of Algorithm 4.1 with rule (4.10). Under the hypotheses of
`AcceleratedGradient.AdaptiveRestart.le_complexityBound_averaged`, the list
`AcceleratedGradient.AdaptiveRestart.evalPointsUpTo` of the points evaluated by the first $K$
iterations has length at most $1 + 3B_2$. By `AcceleratedGradient.AdaptiveRestart.state_congr`
these are the only points at which the first $K$ iterations use $f$ and $\nabla f$. This is the
remark after Theorem 5.7 of [marumo2024parameter]. -/
theorem evalCount_le_complexityBoundAveraged (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖)
    (hg : Differentiable ℝ (gradient f))
    (hMf : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (hbdd : BddBelow (Set.range f)) (hβ : p.β = 1) (hε : 0 < ε)
    (hεle : ε ≤ 4 * p.lbar Lf ^ 2 / p.M₀) {K : ℕ} (hK : 1 ≤ K)
    (hnot : ∀ i, 1 ≤ i → i < K → ε < ‖gradient f (output p .averaged f xinit i)‖) :
    ((evalPointsUpTo p .averaged f xinit K).length : ℝ) ≤
      1 + 3 * complexityBoundAveraged p Lf Mf (f xinit - ⨅ x, f x) ε := by
  rw [length_evalPointsUpTo]
  push_cast
  have : ((HessianRule.averaged.numEvals : ℕ) : ℝ) = 3 := by simp [HessianRule.numEvals]
  rw [this]
  gcongr
  exact le_complexityBound_averaged p xinit hf hLf hg hMf hbdd hβ hε hεle hK hnot

end Run

end AcceleratedGradient.AdaptiveRestart
