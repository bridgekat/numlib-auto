/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.LocalConvergence.ModelMinimizer
import Numlib.Optimization.ModelBased.LocalConvergence.Rates

/-!
# ARp iterates near a uniformly convex minimizer

Let $E$ be a real inner product space and $f \colon E \to \mathbb{R}$ a $C^p$ function, $p \ge 1$,
whose $p$-th derivative is $L$-Lipschitz. Let $x_*$ be a critical point of $f$ at which $f$ is
uniformly convex of degree $q > 1$ with constant $\mu > 0$ on the ball $\bar B(x_*, r_q)$,
$r_q > 0$, and let $q - 1 < p$. Consider a first-order ARp run $(x_k, s_k, \sigma_k)$
(`Optimization.IsFirstOrderARpRun`) with constants $P$ and step tolerance $\theta$, and write
$g_k = \|\nabla f(x_k)\|$. The rates of `Numlib.Optimization.ModelBased.LocalConvergence.Rates`
assume that all iterates stay in $\bar B(x_*, r_q)$. This module proves when that assumption holds,
following Section 3 of [welzel2025local].

By Theorem 3.8 of [welzel2025local], if $x_0$ is close enough to $x_*$, either all iterates stay in
the ball or the first iterate outside it has a value below $f(x_*)$. By Theorem 3.13, if every trial
point is chosen close to $x_*$ (in a ball $\bar B(x_*, r_y)$ with the success property of
Lemma 3.11, or in the connected component of Lemma 3.12), then for $x_0$ close enough to $x_*$ every
iteration is successful, $g_k \to 0$ and $f(x_k) \to f(x_*)$ with Q-order $p/(q-1)$, and
$x_k \to x_*$ with R-order $p/(q-1)$.

## Main results

* `Optimization.IsFirstOrderARpRun.mem_closedBall_or_lt`: Theorem 3.8, the iterates stay in
  $\bar B(x_*, r_q)$ unless the first one to leave it has $f(x_k) < f(x_*)$.
* `Optimization.IsFirstOrderARpRun.rates_of_success_of_mem_closedBall`: if every iteration from an
  iterate in $\bar B(x_*, r)$ is successful with trial point in $\bar B(x_*, r_q)$, then all
  iterations are successful and the rates of order $p/(q-1)$ hold.
* `Optimization.IsFirstOrderARpRun.rates_of_mem_closedBall`: Theorem 3.13 for trial points in
  $\bar B(x_*, r_y)$.
* `Optimization.IsFirstOrderARpRun.rates_of_mem_connectedComponentIn`: Theorem 3.13 for trial steps
  in the connected component of $\{m_k \le m_k(0)\}$ that contains $0$.

## Proof outline

Let $n_k$ be the number of successful iterations before $k$, so that
$\sigma_k \ge \sigma_0 \gamma_1^{n_k}$. While the iterates stay in the ball and $g_0$ is small, the
estimate (3.9) gives $g_{k+1} \le \gamma_1^{(q-1)/q} g_k$ at every successful iteration, hence
$g_k^{q/(q-1)} \le \gamma_1^{n_k} g_0^{q/(q-1)}$. At a successful iteration with
$f(x_{k+1}) \ge f(x_*)$, the decrease condition and the gradient domination (3.5) give
$$\frac{\eta_1 \sigma_k}{(p+1)!} \|s_k\|^{p+1} \le f(x_k) - f(x_*)
  \le \frac{q-1}{q} \mu^{-1/(q-1)} g_k^{q/(q-1)},$$
so the factors $\gamma_1^{n_k}$ cancel and $\|s_k\|$ is bounded in terms of $g_0$ alone. With
$\|x_k - x_*\| \le (g_k/\mu)^{1/(q-1)}$ from (3.4), the new iterate stays in the ball (3.16). For
Theorem 3.13, an induction shows that $x_k$ stays in the small ball and $g_k \le g_0$, so every
iteration is successful, and Theorem 3.5 along the successful iterations gives the rates along all
iterations.

## Implementation notes

* The standing hypotheses are those of
  `Numlib.Optimization.ModelBased.LocalConvergence.ModelMinimizer`: `ContDiff ℝ p f`, $1 \le p$,
  `IteratedFDerivLipschitzOn f p L univ`, `IsUniformConvexMinOn f (closedBall xs rq) xs q μ`,
  $0 < r_q$ and $q - 1 < p$. The balls of the source are closed balls `Metric.closedBall`.
* The radius $\delta$ of "close enough" is existential and depends on the constants $P$ and on
  $\theta$. The source notes the dependence on $\sigma_0$.
* The radii $r_x \le r_y$ of `Optimization.IsFirstOrderARpRun.rates_of_mem_closedBall` are
  hypotheses, as in the source; `Optimization.exists_radii_isLocalMin_regularizedModel` supplies
  them. The component $\mathcal{C}_k$ of Lemma 3.12 is written in step coordinates:
  $s_k \in$ `connectedComponentIn {t | m_k t ≤ m_k 0} 0`, with
  $m_k = $ `Optimization.regularizedModel (ftaylorSeries ℝ f (x k)) p (σ k)`.
* Both alternatives of Theorem 3.13 are derived from
  `Optimization.IsFirstOrderARpRun.rates_of_success_of_mem_closedBall`, and its rates come from
  `Optimization.IsFirstOrderARpRun.success_rates`: when every iteration is successful,
  `Nat.nth` of the success predicate is the identity.
-/

open Set Metric Filter Topology
open scoped Nat

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {p : ℕ} {L q μ rq : ℝ} {xs : E}

namespace IsFirstOrderARpRun

variable {θ : ℝ} {P : ARParams} {x s : ℕ → E} {σ : ℕ → ℝ}

/-- Let $(x_k, s_k, \sigma_k)$ be a first-order ARp run with constants $P$ and tolerance $\theta$,
for a $C^p$ function $f$, $p \ge 1$, with $L$-Lipschitz $p$-th derivative. Let $f$ satisfy the
first-order uniform convexity inequality with modulus $\frac{\mu}{q} r^q$ on $K$
(`UniformConvexFDerivOn`), where $\mu > 0$, $q > 1$ and $q - 1 \le p$. Let $k$ be a successful
iteration with $x_k, x_{k+1} \in K$, and let $g_0$ and $c$ satisfy $\|\nabla f(x_k)\| \le g_0$ and
$$\max\{C, 0\} \, g_0^{p/(q-1) - 1} \le c, \qquad
  C = \left(\frac{L}{p!} + \theta + \frac{\sigma_{\max}}{p!}\right)
    \left(\frac{q}{\mu}\right)^{p/(q-1)},$$
with $\sigma_{\max}$ = `Optimization.arSigmaMax P L`. Then
$\|\nabla f(x_{k+1})\| \le c \, \|\nabla f(x_k)\|$. This is (3.9) of [welzel2025local]
(`Optimization.IsFirstOrderARpRun.norm_fderiv_succ_le`) for small gradients. -/
theorem norm_fderiv_succ_le_mul (h : IsFirstOrderARpRun f p θ P x s σ) (hf : ContDiff ℝ p f)
    (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L univ) {K : Set E}
    (hK : UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f) (hμ : 0 < μ) (hq : 1 < q)
    (hqp : q - 1 ≤ p) {k : ℕ} (hxk : x k ∈ K) (hxk1 : x (k + 1) ∈ K)
    (hk : P.η₁ ≤ taylorRatio f p x s k) {g₀ c : ℝ} (hg : ‖fderiv ℝ f (x k)‖ ≤ g₀)
    (hc : max ((L / p ! + θ + arSigmaMax P L / p !) * (q / μ) ^ ((p : ℝ) / (q - 1))) 0 *
      g₀ ^ ((p : ℝ) / (q - 1) - 1) ≤ c) :
    ‖fderiv ℝ f (x (k + 1))‖ ≤ c * ‖fderiv ℝ f (x k)‖ := by
  set C := (L / p ! + θ + arSigmaMax P L / p !) * (q / μ) ^ ((p : ℝ) / (q - 1))
  set g := ‖fderiv ℝ f (x k)‖
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have he : 0 ≤ (p : ℝ) / (q - 1) - 1 := by
    rw [sub_nonneg, le_div_iff₀ hq1]; linarith
  have hg0 : 0 ≤ g := norm_nonneg _
  calc ‖fderiv ℝ f (x (k + 1))‖ ≤ C * g ^ ((p : ℝ) / (q - 1)) :=
        h.norm_fderiv_succ_le hf hp hL hK hμ hq hxk hxk1 hk
    _ = C * (g ^ ((p : ℝ) / (q - 1) - 1) * g) := by
        rw [← Real.rpow_add_one' hg0 (by linarith), sub_add_cancel]
    _ ≤ max C 0 * (g₀ ^ ((p : ℝ) / (q - 1) - 1) * g) := by
        gcongr
        exact le_max_left _ _
    _ = (max C 0 * g₀ ^ ((p : ℝ) / (q - 1) - 1)) * g := by ring
    _ ≤ c * g := by gcongr

/-- The step bound (3.16) of [welzel2025local]. Let $(x_k, s_k, \sigma_k)$ be a first-order ARp
run with constants $P$, let $K$ be convex, and let $f$ be uniformly convex of degree $q$ with
constant $\mu$ at the critical point $x_*$ on $K$ (`IsUniformConvexMinOn`). Let $k$ be a successful
iteration with $x_k \in K$ and $f(x_{k+1}) \ge f(x_*)$, and let $n_k$ be the number of successful
iterations before $k$. If $\|\nabla f(x_k)\|^{q/(q-1)} \le \gamma_1^{n_k} G$, then
$$\|s_k\|^{p+1} \le \frac{(p+1)!}{\eta_1 \sigma_0} \cdot \frac{q-1}{q}
  \left(\frac{1}{\mu}\right)^{1/(q-1)} G.$$ -/
theorem norm_step_pow_le (h : IsFirstOrderARpRun f p θ P x s σ) {K : Set E}
    (hxs : IsUniformConvexMinOn f K xs q μ) (hK : Convex ℝ K) {k : ℕ} (hxk : x k ∈ K)
    (hk : P.η₁ ≤ taylorRatio f p x s k) (hfx : f xs ≤ f (x (k + 1))) {G : ℝ}
    (hg : ‖fderiv ℝ f (x k)‖ ^ (q / (q - 1)) ≤
      P.γ₁ ^ Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k * G) :
    ‖s k‖ ^ (p + 1) ≤
      ((p + 1)! : ℝ) * ((q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * G) / (P.η₁ * P.σ₀) := by
  set n := Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j) k
  have hγ : 0 < P.γ₁ ^ n := pow_pos P.γ₁_pos n
  have hC5 : 0 ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) := by
    have := hxs.one_lt; have := hxs.pos
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
  have h1 := (h.sub_ge_of_success hk).2
  have h2 := hxs.sub_le_rpow_norm_fderiv hK hxk
  have h3 := h.pow_mul_le_sigma k
  have hfac : (0 : ℝ) < ((p + 1)! : ℝ) := by positivity
  have key : P.γ₁ ^ n * (P.η₁ * P.σ₀ * ‖s k‖ ^ (p + 1)) ≤
      P.γ₁ ^ n * (((p + 1)! : ℝ) * ((q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * G)) := by
    have h4 : P.η₁ * (P.σ₀ * P.γ₁ ^ n / ((p + 1)! : ℝ) * ‖s k‖ ^ (p + 1)) ≤
        (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * (P.γ₁ ^ n * G) := by
      calc _ ≤ P.η₁ * (σ k / ((p + 1)! : ℝ) * ‖s k‖ ^ (p + 1)) := by
            gcongr; exact P.η₁_pos.le
        _ ≤ f (x k) - f xs := by linarith
        _ ≤ _ := h2.trans (by gcongr)
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hfac] at h4
    nlinarith
  rw [le_div_iff₀ (mul_pos P.η₁_pos P.σ₀_pos)]
  linarith [le_of_mul_le_mul_left key hγ]

/-- If $f$ is $C^p$ with $p \ge 1$ and $\nabla f(x_*) = 0$, then $\|\nabla f(y)\| \to 0$ as
$y \to x_*$. -/
private theorem tendsto_norm_fderiv (hf : ContDiff ℝ p f) (hp : 1 ≤ p) (hxs : fderiv ℝ f xs = 0) :
    Tendsto (fun y => ‖fderiv ℝ f y‖) (𝓝 xs) (𝓝 0) := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp; omega)
  simpa [hxs] using (hc.tendsto xs).norm

/-- **Theorem 3.8** of [welzel2025local]. Let $E$ be a real inner product space, $p \ge 1$, and
let $f \colon E \to \mathbb{R}$ be $p$ times continuously differentiable with $L$-Lipschitz $p$-th
derivative on $E$. Let $r_q > 0$, let $q - 1 < p$, and let $f$ be uniformly convex of degree $q$
with constant $\mu$ at the critical point $x_*$ on $\bar B(x_*, r_q)$. For all AR constants $P$
and every $\theta \in \mathbb{R}$ there is $\delta > 0$ with the following property. Every
first-order ARp run $(x_k, s_k, \sigma_k)$ with constants $P$, tolerance $\theta$ and
$\|x_0 - x_*\| \le \delta$ satisfies one of:
* $x_k \in \bar B(x_*, r_q)$ for all $k$;
* there is $k$ such that $x_k \notin \bar B(x_*, r_q)$, $f(x_k) < f(x_*)$, and
  $x_j \in \bar B(x_*, r_q)$ for all $j < k$.

The run is `Optimization.IsFirstOrderARpRun f p θ P x s σ`, and the uniform convexity is
`IsUniformConvexMinOn f (closedBall xs rq) xs q μ`. The radius $\delta$ depends on $P$; the source
notes its dependence on $\sigma_0$. The proof bounds each successful step by (3.16), using
`Optimization.IsFirstOrderARpRun.norm_step_pow_le` and the decrease of the gradient norms by the
factor $\gamma_1^{(q-1)/q}$ from `Optimization.IsFirstOrderARpRun.norm_fderiv_succ_le_mul`. -/
theorem mem_closedBall_or_lt (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hrq : 0 < rq) (hqp : q - 1 < p)
    (P : ARParams) (θ : ℝ) :
    ∃ δ > 0, ∀ (x s : ℕ → E) (σ : ℕ → ℝ), IsFirstOrderARpRun f p θ P x s σ →
      ‖x 0 - xs‖ ≤ δ →
      (∀ k, x k ∈ closedBall xs rq) ∨
        ∃ k, x k ∉ closedBall xs rq ∧ f (x k) < f xs ∧ ∀ j < k, x j ∈ closedBall xs rq := by
  set K := closedBall xs rq
  have hKc : Convex ℝ K := convex_closedBall xs rq
  have hu := hxs.uniformConvexFDerivOn hKc
  have hq := hxs.one_lt
  have hμ := hxs.pos
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have ha : 0 < q / (q - 1) := div_pos (by linarith) hq1
  have he : 0 < (p : ℝ) / (q - 1) - 1 := by
    rw [sub_pos, one_lt_div hq1]; exact hqp
  set C := (L / p ! + θ + arSigmaMax P L / p !) * (q / μ) ^ ((p : ℝ) / (q - 1))
  set C5 := (q - 1) / q * (1 / μ) ^ (1 / (q - 1))
  have hC5 : 0 ≤ C5 := mul_nonneg (div_nonneg hq1.le (by linarith)) (by positivity)
  set c := P.γ₁ ^ (q / (q - 1))⁻¹
  have hc0 : 0 < c := Real.rpow_pos_of_pos P.γ₁_pos _
  have hc1 : c ≤ 1 := Real.rpow_le_one P.γ₁_pos.le P.γ₁_le_one (by positivity)
  have hca : c ^ (q / (q - 1)) = P.γ₁ := Real.rpow_inv_rpow P.γ₁_pos.le ha.ne'
  have hlim := tendsto_norm_fderiv hf hp hxs.fderiv_eq_zero
  have hA : ∀ᶠ y in 𝓝 xs,
      (((p + 1)! : ℝ) * (C5 * ‖fderiv ℝ f y‖ ^ (q / (q - 1))) / (P.η₁ * P.σ₀)) ^
          ((p + 1 : ℕ) : ℝ)⁻¹ + (‖fderiv ℝ f y‖ / μ) ^ (q - 1)⁻¹ < rq := by
    have t1 := ((((hlim.rpow_const (Or.inr ha.le)).const_mul C5).const_mul
      ((p + 1)! : ℝ)).div_const (P.η₁ * P.σ₀)).rpow_const
      (p := ((p + 1 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
    have t2 := (hlim.div_const μ).rpow_const (p := (q - 1)⁻¹) (Or.inr (by positivity))
    have t := t1.add t2
    rw [Real.zero_rpow ha.ne', mul_zero, mul_zero, zero_div,
      Real.zero_rpow (by positivity), zero_div, Real.zero_rpow (by positivity), add_zero] at t
    exact t.eventually (gt_mem_nhds hrq)
  have hB : ∀ᶠ y in 𝓝 xs, max C 0 * ‖fderiv ℝ f y‖ ^ ((p : ℝ) / (q - 1) - 1) < c := by
    have t := (hlim.rpow_const (Or.inr he.le)).const_mul (max C 0)
    rw [Real.zero_rpow he.ne', mul_zero] at t
    exact t.eventually (gt_mem_nhds hc0)
  obtain ⟨δ, hδ, hδP⟩ := nhds_basis_closedBall.eventually_iff.1
    (hA.and (hB.and (closedBall_mem_nhds xs hrq)))
  refine ⟨δ, hδ, fun x s σ h hx0 => ?_⟩
  obtain ⟨hA0, hB0, hK0⟩ := hδP (mem_closedBall_iff_norm.2 hx0)
  set g₀ := ‖fderiv ℝ f (x 0)‖
  have hg₀ : 0 ≤ g₀ := norm_nonneg _
  set n := Nat.count (fun j => P.η₁ ≤ taylorRatio f p x s j)
  -- The gradient decreases by the factor `c` at every successful iteration inside the ball.
  have inv : ∀ k, (∀ j ≤ k, x j ∈ K) → ‖fderiv ℝ f (x k)‖ ≤ c ^ n k * g₀ := by
    intro k
    induction k with
    | zero => intro _; rw [show n 0 = 0 from Nat.count_zero _, pow_zero, one_mul]
    | succ k ih =>
      intro hj
      have hk := ih fun j hj' => hj j (by omega)
      by_cases hs : P.η₁ ≤ taylorRatio f p x s k
      · rw [show n (k + 1) = n k + 1 by simp [n, Nat.count_succ, hs], pow_succ]
        have hgk : ‖fderiv ℝ f (x k)‖ ≤ g₀ :=
          hk.trans (mul_le_of_le_one_left hg₀ (pow_le_one₀ hc0.le hc1))
        calc ‖fderiv ℝ f (x (k + 1))‖ ≤ c * ‖fderiv ℝ f (x k)‖ :=
              h.norm_fderiv_succ_le_mul hf hp hL hu hμ hq hqp.le (hj k (by omega))
                (hj (k + 1) le_rfl) hs hgk hB0.le
          _ ≤ c * (c ^ n k * g₀) := by gcongr
          _ = c ^ n k * c * g₀ := by ring
      · rw [show n (k + 1) = n k by simp [n, Nat.count_succ, hs],
          h.eq_of_not_success (not_le.1 hs)]
        exact hk
  -- (3.16): a successful step from inside the ball that does not pass below `f xs` stays inside.
  have mem : ∀ k, (∀ j ≤ k, x j ∈ K) → f xs ≤ f (x (k + 1)) → x (k + 1) ∈ K := by
    intro k hj hfk
    have hxk := hj k le_rfl
    by_cases hs : P.η₁ ≤ taylorRatio f p x s k
    · have hgk := inv k hj
      have hgk' : ‖fderiv ℝ f (x k)‖ ≤ g₀ :=
        hgk.trans (mul_le_of_le_one_left hg₀ (pow_le_one₀ hc0.le hc1))
      have hpow : ‖fderiv ℝ f (x k)‖ ^ (q / (q - 1)) ≤ P.γ₁ ^ n k * g₀ ^ (q / (q - 1)) := by
        calc ‖fderiv ℝ f (x k)‖ ^ (q / (q - 1)) ≤ (c ^ n k * g₀) ^ (q / (q - 1)) := by gcongr
          _ = P.γ₁ ^ n k * g₀ ^ (q / (q - 1)) := by
            rw [Real.mul_rpow (by positivity) hg₀, ← Real.rpow_pow_comm hc0.le, hca]
      have hstep := h.norm_step_pow_le hxs hKc hxk hs hfk hpow
      have hs_le : ‖s k‖ ≤ (((p + 1)! : ℝ) * (C5 * g₀ ^ (q / (q - 1))) / (P.η₁ * P.σ₀)) ^
          ((p + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.pow_rpow_inv_natCast (norm_nonneg (s k)) (Nat.succ_ne_zero p)]
        gcongr
      have hx_le : ‖x k - xs‖ ≤ (g₀ / μ) ^ (q - 1)⁻¹ :=
        (hxs.norm_sub_le_rpow_norm_fderiv hxk).trans (by gcongr)
      rw [h.eq_add_of_success hs, mem_closedBall_iff_norm]
      calc ‖x k + s k - xs‖ ≤ ‖s k‖ + ‖x k - xs‖ := by
            rw [add_sub_right_comm]; exact norm_add_le _ _ |>.trans_eq (add_comm _ _)
        _ ≤ rq := (add_le_add hs_le hx_le).trans hA0.le
    · rw [h.eq_of_not_success (not_le.1 hs)]
      exact hxk
  by_cases hall : ∀ k, x k ∈ K
  · exact Or.inl hall
  · right
    classical
    simp only [not_forall] at hall
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hall = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => (h0 ▸ Nat.find_spec hall) hK0
    have hmin : ∀ j < m + 1, x j ∈ K := fun j hj =>
      not_not.1 (Nat.find_min hall (hm ▸ hj))
    refine ⟨m + 1, hm ▸ Nat.find_spec hall, ?_, hmin⟩
    by_contra hlt
    exact (hm ▸ Nat.find_spec hall) (mem m (fun j hj => hmin j (by omega)) (not_lt.1 hlt))

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space, $p \ge 1$, and let
$f \colon E \to \mathbb{R}$ be $p$ times continuously differentiable with $L$-Lipschitz $p$-th
derivative on $E$. Let $q - 1 < p$, let $f$ be uniformly convex of degree $q$ with constant $\mu$ at
the critical point $x_*$ on $\bar B(x_*, r_q)$, and let $0 < r \le r_q$. For all AR constants $P$
and every $\theta \in \mathbb{R}$ there is $\delta > 0$ with the following property. Let
$(x_k, s_k, \sigma_k)$ be a first-order ARp run with constants $P$, tolerance $\theta$ and
$\|x_0 - x_*\| \le \delta$, such that for every $k$ with $x_k \in \bar B(x_*, r)$ the iteration
$k$ is successful ($\rho_k \ge \eta_1$) and $x_k + s_k \in \bar B(x_*, r_q)$. Then every iteration
is successful, $\|\nabla f(x_k)\| \to 0$ and $f(x_k) \to f(x_*)$ with Q-order $p/(q-1)$, and
$x_k \to x_*$ with R-order $p/(q-1)$.

This is the common part of both alternatives of Theorem 3.13 of [welzel2025local]. The Q-order is
`ConvergesWithOrder` and the R-order is `ConvergesWithROrder`. The rates come from
`Optimization.IsFirstOrderARpRun.success_rates`. -/
theorem rates_of_success_of_mem_closedBall (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hqp : q - 1 < p) (P : ARParams)
    (θ : ℝ) {r : ℝ} (hr : 0 < r) (hrq : r ≤ rq) :
    ∃ δ > 0, ∀ (x s : ℕ → E) (σ : ℕ → ℝ), IsFirstOrderARpRun f p θ P x s σ →
      ‖x 0 - xs‖ ≤ δ →
      (∀ k, x k ∈ closedBall xs r →
        P.η₁ ≤ taylorRatio f p x s k ∧ x k + s k ∈ closedBall xs rq) →
      (∀ k, P.η₁ ≤ taylorRatio f p x s k) ∧
        ConvergesWithOrder (fun k => ‖fderiv ℝ f (x k)‖) 0 (p / (q - 1)) ∧
        ConvergesWithOrder (fun k => f (x k)) (f xs) (p / (q - 1)) ∧
        ConvergesWithROrder x xs (p / (q - 1)) := by
  have hu := hxs.uniformConvexFDerivOn (convex_closedBall xs rq)
  have hq := hxs.one_lt
  have hμ := hxs.pos
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have he : 0 < (p : ℝ) / (q - 1) - 1 := by
    rw [sub_pos, one_lt_div hq1]; exact hqp
  set C := (L / p ! + θ + arSigmaMax P L / p !) * (q / μ) ^ ((p : ℝ) / (q - 1))
  have hlim := tendsto_norm_fderiv hf hp hxs.fderiv_eq_zero
  have hA : ∀ᶠ y in 𝓝 xs, (‖fderiv ℝ f y‖ / μ) ^ (q - 1)⁻¹ < r := by
    have t := (hlim.div_const μ).rpow_const (p := (q - 1)⁻¹) (Or.inr (by positivity))
    rw [zero_div, Real.zero_rpow (by positivity)] at t
    exact t.eventually (gt_mem_nhds hr)
  have hB : ∀ᶠ y in 𝓝 xs, max C 0 * ‖fderiv ℝ f y‖ ^ ((p : ℝ) / (q - 1) - 1) < 1 := by
    have t := (hlim.rpow_const (Or.inr he.le)).const_mul (max C 0)
    rw [Real.zero_rpow he.ne', mul_zero] at t
    exact t.eventually (gt_mem_nhds one_pos)
  obtain ⟨δ₁, hδ₁, hrates⟩ := success_rates hf hp hL hxs hqp P θ
  obtain ⟨δ₂, hδ₂, hδP⟩ := nhds_basis_closedBall.eventually_iff.1
    (hA.and (hB.and (closedBall_mem_nhds xs hr)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x s σ h hx0 hsucc => ?_⟩
  obtain ⟨hA0, hB0, hK0⟩ := hδP (mem_closedBall_iff_norm.2 (hx0.trans (min_le_right _ _)))
  set g₀ := ‖fderiv ℝ f (x 0)‖
  -- All iterates stay in the ball of radius `r`, and the gradient norms do not increase.
  have inv : ∀ k, x k ∈ closedBall xs r ∧ ‖fderiv ℝ f (x k)‖ ≤ g₀ := by
    intro k
    induction k with
    | zero => exact ⟨hK0, le_rfl⟩
    | succ k ih =>
      obtain ⟨hs, hmem⟩ := hsucc k ih.1
      have hxk1 : x (k + 1) ∈ closedBall xs rq := by rw [h.eq_add_of_success hs]; exact hmem
      have hg : ‖fderiv ℝ f (x (k + 1))‖ ≤ g₀ :=
        (h.norm_fderiv_succ_le_mul hf hp hL hu hμ hq hqp.le
          (closedBall_subset_closedBall hrq ih.1) hxk1 hs ih.2 hB0.le).trans
          ((one_mul _).trans_le ih.2)
      refine ⟨mem_closedBall_iff_norm.2 ?_, hg⟩
      calc ‖x (k + 1) - xs‖ ≤ (‖fderiv ℝ f (x (k + 1))‖ / μ) ^ (q - 1)⁻¹ :=
            hxs.norm_sub_le_rpow_norm_fderiv hxk1
        _ ≤ (g₀ / μ) ^ (q - 1)⁻¹ := by gcongr
        _ ≤ r := hA0.le
  have hs : ∀ k, P.η₁ ≤ taylorRatio f p x s k := fun k => (hsucc k (inv k).1).1
  have hnth : Nat.nth (fun k => P.η₁ ≤ taylorRatio f p x s k) = id :=
    funext fun i => Nat.nth_of_forall fun j _ => hs j
  obtain ⟨h1, h2, h3⟩ := hrates x s σ h (hx0.trans (min_le_left _ _))
    fun k => closedBall_subset_closedBall hrq (inv k).1
  rw [hnth] at h1 h2 h3
  exact ⟨hs, h1, h2, h3⟩

omit [FiniteDimensional ℝ E] in
/-- **Theorem 3.13** of [welzel2025local], first alternative. Let $E$ be a real inner product
space, $p \ge 1$, and let $f \colon E \to \mathbb{R}$ be $p$ times continuously
differentiable with $L$-Lipschitz $p$-th derivative on $E$. Let $q - 1 < p$ and let $f$ be uniformly
convex of degree $q$ with constant $\mu$ at the critical point $x_*$ on $\bar B(x_*, r_q)$. Let $P$
be AR constants, $\theta \in \mathbb{R}$, and $0 < r_x \le r_y \le r_q$ radii with the success
property of Lemma 3.11: for every $x \in \bar B(x_*, r_x)$, $\sigma \ge 0$ and first-order step $s$
at $x$ with weight $\sigma$ and tolerance $\theta$ (`Optimization.IsFirstOrderARpStep`) with
$x + s \in \bar B(x_*, r_y)$, the reduction ratio of $s$ is at least $\eta_1$. Then there is
$\delta > 0$ such that every first-order ARp run $(x_k, s_k, \sigma_k)$ with constants $P$,
tolerance $\theta$, $\|x_0 - x_*\| \le \delta$ and $x_k + s_k \in \bar B(x_*, r_y)$ for all $k$
has all iterations successful, and
$$\|\nabla f(x_k)\| \to 0, \qquad f(x_k) \to f(x_*)$$
with Q-order $p/(q-1)$, and $x_k \to x_*$ with R-order $p/(q-1)$.

The radii are hypotheses, as in the source ("$r_x$ and $r_y$ having the properties described in
Lemma 3.11"); `Optimization.exists_radii_isLocalMin_regularizedModel` supplies them. The reduction
ratio is `Optimization.reductionRatio` with the Taylor decrement as predicted decrease, so that
iteration $k$ is successful if $\eta_1 \le$ `Optimization.taylorRatio f p x s k`. The proof
specializes `Optimization.IsFirstOrderARpRun.rates_of_success_of_mem_closedBall` with $r = r_x$. -/
theorem rates_of_mem_closedBall (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hqp : q - 1 < p) (P : ARParams)
    (θ : ℝ) {rx ry : ℝ} (hrx : 0 < rx) (hrxy : rx ≤ ry) (hry : ry ≤ rq)
    (hsucc : ∀ x' ∈ closedBall xs rx, ∀ σ' : ℝ, 0 ≤ σ' → ∀ s' : E,
      IsFirstOrderARpStep f p θ x' σ' s' → x' + s' ∈ closedBall xs ry →
      P.η₁ ≤ reductionRatio f x' s' ((ftaylorSeries ℝ f x').taylorDecrement p s')) :
    ∃ δ > 0, ∀ (x s : ℕ → E) (σ : ℕ → ℝ), IsFirstOrderARpRun f p θ P x s σ →
      ‖x 0 - xs‖ ≤ δ → (∀ k, x k + s k ∈ closedBall xs ry) →
      (∀ k, P.η₁ ≤ taylorRatio f p x s k) ∧
        ConvergesWithOrder (fun k => ‖fderiv ℝ f (x k)‖) 0 (p / (q - 1)) ∧
        ConvergesWithOrder (fun k => f (x k)) (f xs) (p / (q - 1)) ∧
        ConvergesWithROrder x xs (p / (q - 1)) := by
  obtain ⟨δ, hδ, H⟩ :=
    rates_of_success_of_mem_closedBall hf hp hL hxs hqp P θ hrx (hrxy.trans hry)
  refine ⟨δ, hδ, fun x s σ h hx0 hy => H x s σ h hx0 fun k hk => ⟨?_, ?_⟩⟩
  · exact hsucc (x k) hk (σ k) (h.sigma_pos k).le (s k) (h.step k) (hy k)
  · exact closedBall_subset_closedBall hry (hy k)

/-- **Theorem 3.13** of [welzel2025local], second alternative. Let $E$ be a finite-dimensional real
inner product space, $p \ge 1$, and let $f \colon E \to \mathbb{R}$ be $p$ times continuously
differentiable with $L$-Lipschitz $p$-th derivative on $E$. Let $r_q > 0$, let $q - 1 < p$, and
let $f$ be uniformly convex of degree $q$ with constant $\mu$ at the critical point $x_*$ on
$\bar B(x_*, r_q)$. For all AR constants $P$ and every $\theta \ge 0$ there is $\delta > 0$ with
the following property. Let $(x_k, s_k, \sigma_k)$ be a first-order ARp run with constants $P$,
tolerance $\theta$ and $\|x_0 - x_*\| \le \delta$, such that for every $k$ the step $s_k$ lies in
the connected component of the sublevel set $\{t : m_k(t) \le m_k(0)\}$ that contains $0$, where
$m_k$ is the regularized Taylor model of $f$ at $x_k$ of degree $p$ with weight $\sigma_k$. Then
all iterations are successful, $\|\nabla f(x_k)\| \to 0$ and $f(x_k) \to f(x_*)$ with Q-order
$p/(q-1)$, and $x_k \to x_*$ with R-order $p/(q-1)$.

The model is `Optimization.regularizedModel (ftaylorSeries ℝ f (x k)) p (σ k)`, and the component
is the set $\mathcal{C}_k - x_k$ of Lemma 3.12 in step coordinates. Following footnote 9 of the
source, the proof runs the argument of the first alternative with the radius $r_c$ of
`Optimization.exists_radius_connectedComponentIn_regularizedModel` in place of $r_x$. -/
theorem rates_of_mem_connectedComponentIn (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hrq : 0 < rq) (hqp : q - 1 < p)
    (P : ARParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ δ > 0, ∀ (x s : ℕ → E) (σ : ℕ → ℝ), IsFirstOrderARpRun f p θ P x s σ →
      ‖x 0 - xs‖ ≤ δ →
      (∀ k, s k ∈ connectedComponentIn
        {t | regularizedModel (ftaylorSeries ℝ f (x k)) p (σ k) t ≤
          regularizedModel (ftaylorSeries ℝ f (x k)) p (σ k) 0} 0) →
      (∀ k, P.η₁ ≤ taylorRatio f p x s k) ∧
        ConvergesWithOrder (fun k => ‖fderiv ℝ f (x k)‖) 0 (p / (q - 1)) ∧
        ConvergesWithOrder (fun k => f (x k)) (f xs) (p / (q - 1)) ∧
        ConvergesWithROrder x xs (p / (q - 1)) := by
  obtain ⟨rc, ry, hrc, -, hry, Hc⟩ := exists_radius_connectedComponentIn_regularizedModel hf hp
    hL hxs hrq hqp hθ (P.η₁_le_η₂.trans_lt P.η₂_lt_one)
  obtain ⟨δ, hδ, H⟩ := rates_of_success_of_mem_closedBall hf hp hL hxs hqp P θ
    (lt_min hrc hrq) (min_le_right rc rq)
  refine ⟨δ, hδ, fun x s σ h hx0 hc => H x s σ h hx0 fun k hk => ?_⟩
  obtain ⟨hcomp, -, hsucc⟩ := Hc (x k) (closedBall_subset_closedBall (min_le_left rc rq) hk)
    (σ k) (h.sigma_pos k).le
  exact ⟨hsucc (s k) (hc k) (h.step k), closedBall_subset_closedBall hry (hcomp (s k) (hc k))⟩

end IsFirstOrderARpRun

end Optimization
