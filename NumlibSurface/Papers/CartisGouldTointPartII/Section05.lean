/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.CartisGouldTointPartII.Section03
import NumlibSurface.Papers.CartisGouldTointPartII.Section04

set_option linter.style.longLine false in
/-!
# Cartis, Gould and Toint, Part II, Section 5: Iteration complexity bounds for the $\mathrm{ARC}_{(\mathrm{S})}$ algorithm

This module formalizes Section 5 of [cartis2011adaptiveII]: the worst-case iteration counts of the
second-order variant $\mathrm{ARC}_{(\mathrm{S})}$ (Algorithm 4.1,
`CartisGouldTointPartII.algorithm_4_1`). Under the assumptions AF.3 ($f \in C^2$), AF.6 (the Hessian
$H$ is $L$-Lipschitz along the steps) and AM.4 ($\|(H(x_k) - B_k)s_k\| \le C\|s_k\|^2$), the weights
stay below $L_0 = \max(\sigma_0, \frac32\gamma_2(C + L))$ (Lemma 5.1), and TC.s gives the step bound
$\|s_k\| \ge \kappa_g\sqrt{\|g_{k+1}\|}$ at successful iterations (Lemma 5.2). With the decrease
(4.4), $f(x_k) - m_k(s_k) \ge \frac{\sigma_k}{6}\|s_k\|^3$, this yields at most
$O(\epsilon^{-3/2})$ iterations until $\|g_{k+1}\| \le \epsilon$ (Corollary 5.3),
$O(\epsilon^{-3})$ iterations until $-\lambda_{k+1} \le \epsilon$, where $\lambda_k$ is the least
eigenvalue of $B_k$ on the subspace $\mathcal{L}_k$ of minimization (Corollary 5.4), and
$O(\epsilon^{-3})$ iterations until both hold (Corollary 5.5). The displays (5.35)–(5.37) compare
$\lambda_k$ with the least eigenvalue of $H(x_k)$ on $\mathcal{L}_k$.

The proofs specialize `Optimization.IsARCRun.sigma_le_of_hessian_lipschitzAnchored`,
`Optimization.norm_gradient_le_of_relGradientTest`, `Optimization.IsARCRun.ncard_le_of_decrease`
and `Optimization.card_failureSet_le_of_arcUpdate_of_sigmaMin` of
`Numlib.Optimization.ModelBased.CubicRegularization` and
`Numlib.Optimization.ModelBased.RegularizationUpdate`, the subspace estimates of
`Numlib.Optimization.Subproblem.SubspaceMinimizer` and
`Numlib.Optimization.Subproblem.MinCurvature`, and the counting arguments of
`Numlib.Optimization.Complexity.Basic`.

## Main definitions

* AF.3 (5.1), `CartisGouldTointPartII.AssumptionAF3`: $f$ is twice continuously differentiable.
* AF.6 (5.2), `CartisGouldTointPartII.AssumptionAF6`: $\|H(y) - H(x_k)\| \le L\|y - x_k\|$ on
  $[x_k, x_k + s_k]$, with $L > 0$.
* AM.4 (5.3), `CartisGouldTointPartII.AssumptionAM4`: $\|(H(x_k) - B_k)s_k\| \le C\|s_k\|^2$, with
  $C \ge 0$.
* (5.4), `CartisGouldTointPartII.sigmaL0`: the bound $L_0$ on the weights.
* (5.6), `CartisGouldTointPartII.kappaG`: the constant $\kappa_g$ of Lemma 5.2.
* (5.16), (5.18), `CartisGouldTointPartII.kappaS`: the constants of Corollary 5.3.
* (5.26), `CartisGouldTointPartII.kappaCurv`: the constant $\kappa_{\mathrm{curv}}$ of
  Corollary 5.4.
* (5.39), `CartisGouldTointPartII.kappaFs`: the constants of Corollary 5.5, corrected.

## Main results

* Lemma 5.1, `CartisGouldTointPartII.lemma_5_1`: $\sigma_k \le L_0$ at every reached iteration.
* Lemma 5.2, `CartisGouldTointPartII.lemma_5_2`: $\|s_k\| \ge \kappa_g\sqrt{\|g_{k+1}\|}$ at
  successful iterations.
* Corollary 5.3, `CartisGouldTointPartII.corollary_5_3_i`, `CartisGouldTointPartII.corollary_5_3_ii`
  and `CartisGouldTointPartII.corollary_5_3_iii`: the bounds $\lceil\kappa^s_S\epsilon^{-3/2}\rceil$
  on $|\mathcal{S}^\epsilon_g|$, $\lceil\kappa^s_S\epsilon^{-3/2}\rceil + 1$ on the successful
  iterations and $\lceil\kappa_S\epsilon^{-3/2}\rceil$ on all iterations until
  $\|g_{l_1+1}\| \le \epsilon$.
* Corollary 5.4, `CartisGouldTointPartII.corollary_5_4_i`, `CartisGouldTointPartII.corollary_5_4_ii`
  and `CartisGouldTointPartII.corollary_5_4_iii`: the bounds
  $\lceil\kappa_{\mathrm{curv}}\epsilon^{-3}\rceil$ on $|\mathcal{S}^\epsilon_\lambda|$ and on the
  successful iterations, and $\lceil\kappa^t_{\mathrm{curv}}\epsilon^{-3}\rceil$ on all iterations
  until $-\lambda_{l_2+1} \le \epsilon$.
* (5.35), `CartisGouldTointPartII.remark_5_35`: $|\lambda_{\min}(H|_{\mathcal{L}}) -
  \lambda_{\min}(B|_{\mathcal{L}})| \le \sqrt n\,\|H - B\|$.
* (5.36)–(5.37), `CartisGouldTointPartII.remark_5_37`: the sufficient condition (5.37) for (5.33).
* Corollary 5.5, `CartisGouldTointPartII.corollary_5_5`: the bounds on the successful and on all
  iterations until $\max(\|g_{l_3+1}\|, -\lambda_{l_3+1}) \le \epsilon$.

## Proof outline

Each corollary bounds the successful iterations of a set $\mathcal{S}^\epsilon$ by Theorem 2.2,
using a uniform model decrease ((5.20), (5.29)). While the measure exceeds $\epsilon$, (2.7) or
(4.8) shows that the run does not terminate, and every successful iteration lies in
$\mathcal{S}^\epsilon$ (up to the last one). The real form of (2.14) with $\bar\sigma = L_0$ bounds
the unsuccessful iterations by $(|\mathcal{S}_j| + 1)\kappa^u_S$; together these bound the
iteration count, which forces the first hit to exist.

## Conventions

* $\lambda_k$ is $\lambda_{\min}(Q_k^T B_k Q_k)$, the least Rayleigh quotient of $B_k$ on the
  subspace $\mathcal{L}_k$, which is `Subproblem.leftmostOn (B k) (𝓛 k)` for a family
  `𝓛 : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin n))`. It does not depend on the choice of $Q_k$,
  and it is $0$ when $\mathcal{L}_k = 0$.
* The sets (5.19) $\mathcal{S}^\epsilon_g$ and $\mathcal{S}^\epsilon_\lambda$ are
  `CartisGouldTointPartII.eq_2_16` with $F_k = \min(\|g_k\|, \|g_{k+1}\|)$ and $F_k = -\lambda_k$.
* $\mathcal{S}_j$ is
  `Optimization.successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) j`, the
  iterations $k \le j$ with $\rho_k \ge \eta_1$; a first iteration $l$ with a property is
  `Optimization.IsFirstHit`.
* The lower bound $f(x_k) \ge f_{\mathrm{low}}$ and, in Corollaries 5.4–5.5, $s_k \in
  \mathcal{L}_k$ and the minimality of $s_k$ over $\mathcal{L}_k$ are assumed at every reached
  iteration. AF.6, AM.4, (2.11) and $x_k \in X$ are assumed at every $k$, as printed; after
  termination they concern whatever values the sequences take there.
* The hypotheses follow the order of the source: the run, AF.3, AF.4, AF.6, AM.4, the lower bound
  $f_{\mathrm{low}}$, (2.11), the subspaces $\mathcal{L}_k$, then $\epsilon$ and the condition at
  $k = 0$.

## Implementation notes

* The openness and convexity of the set $X$ of AF.4 are not used, but AF.4 is kept as one
  assumption (`CartisGouldTointPartII.AssumptionAF4`) where the proofs use its Lipschitz bound.
* The constants $\kappa^u_S$, $\kappa_S$, $\kappa^t_{\mathrm{curv}}$ and $\kappa_{\mathrm{fs}}$ are
  real numbers; the bounds are the ceilings `Nat.ceil` of real bounds.
* The paragraph "Counting zero gradient values" at the end of Section 5 is reflected in the
  hypotheses: Corollaries 5.4 and 5.5 do not assume $g_k \neq 0$, and (4.8) gives (2.6) when
  $-\lambda_k > \epsilon$.

## Deviations from the source

* **AM.4** (generalization). $C \ge 0$ instead of $C > 0$, covering $B_k = H(x_k)$ as remarked
  after (5.3). See `CartisGouldTointPartII.AssumptionAM4`.
* **Lemma 5.1** (reading). The bound is stated at every reached iteration. See
  `CartisGouldTointPartII.lemma_5_1`.
* **Corollaries 5.3–5.5** (generalization). AM.1 is not assumed, and Corollary 5.4 does not
  assume AF.4; the proofs do not use them. See `CartisGouldTointPartII.corollary_5_3_i` and
  `CartisGouldTointPartII.corollary_5_4_i`.
* **Corollary 5.5** (correction). The count of successful iterations is proved with
  $2(\kappa^s_S + \kappa_{\mathrm{curv}}) + 3$ in place of the printed
  $\kappa^s_S + \kappa_{\mathrm{curv}} + 1$, which the printed proof does not establish: a
  successful iteration can lie in neither counted set. No counterexample to the printed constant is
  known, so the printed form is neither established nor refuted.
  See `CartisGouldTointPartII.corollary_5_5`.
* **Corollary 5.5** (reading). Condition (2.6) is assumed at $k = 0$. See
  `CartisGouldTointPartII.corollary_5_5`.
* **Corollaries 5.4–5.5 and (5.35)** (reading). $\lambda_{\min}(Q_k^T B_k Q_k)$ is the least
  Rayleigh quotient of $B_k$ on the subspace $\mathcal{L}_k$. See
  `CartisGouldTointPartII.remark_5_35`.

## Not formalized

* **Remark after Corollary 5.3** on the variants with $\sigma\|s\|^\alpha/\alpha$. It is stated
  only as "one can show", without hypotheses on the step.
* **Text after (5.37)** applying Corollary 5.4 with $\epsilon_3$ after the iteration $k_1$ of
  (5.34). It is an informal $O(\epsilon_3^{-3})$ remark.
* **Remarks citing Part I** on global convergence. They refer to results of [cartis2011adaptiveI].
* **Remark after Corollary 5.4** on negative curvature along $s_k$. It is the special case of
  `CartisGouldTointPartII.corollary_5_4_i` with $\mathcal{L}_k$ spanned by $s_k$, and is not
  stated separately.
* **Remark on $B_k = H(x_k)$** recovering the bound of Nesterov and Polyak. It is the special case
  of Corollary 5.4 with $C = 0$ (allowed by AM.4 here) and $\mathcal{L}_k = \mathbb{R}^n$, and is
  not stated separately.
-/

open scoped RealInnerProductSpace
open Optimization

namespace CartisGouldTointPartII

variable {n : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Assumption AF.3** (5.1) of [cartis2011adaptiveII]. A function
$f \colon \mathbb{R}^n \to \mathbb{R}$ satisfies AF.3 if $f \in C^2(\mathbb{R}^n)$, that is, $f$
is twice continuously differentiable. -/
def AssumptionAF3 (f : 𝔼 → ℝ) : Prop := ContDiff ℝ 2 f

/-- **Assumption AF.6** (5.2) of [cartis2011adaptiveII]. Let $f \colon \mathbb{R}^n \to \mathbb{R}$,
iterates $x_k$ and steps $s_k$ in $\mathbb{R}^n$, and $L \in \mathbb{R}$. They satisfy AF.6 if
$L > 0$ and
$$\|H(y) - H(x_k)\| \le L\|y - x_k\| \quad \text{for all } y \in [x_k, x_k + s_k]
  \text{ and all } k \ge 0.$$

The Hessian $H(y)$ is `Optimization.hessianOperator f y`, and the segment $[x_k, x_k + s_k]$ is
`segment ℝ (x k) (x k + s k)`. -/
def AssumptionAF6 (f : 𝔼 → ℝ) (x s : ℕ → 𝔼) (L : ℝ) : Prop :=
  0 < L ∧ ∀ k, ∀ y ∈ segment ℝ (x k) (x k + s k),
    ‖hessianOperator f y - hessianOperator f (x k)‖ ≤ L * ‖y - x k‖

/-- **Assumption AM.4** (5.3) of [cartis2011adaptiveII]. Let $f \colon \mathbb{R}^n \to \mathbb{R}$,
iterates $x_k$, steps $s_k$, operators $B_k$ on $\mathbb{R}^n$ and $C \in \mathbb{R}$. They satisfy
AM.4 if $C \ge 0$ and
$$\|(H(x_k) - B_k)s_k\| \le C\|s_k\|^2 \quad \text{for all } k \ge 0.$$

**Generalization.** The source asks for $C > 0$. The definition allows $C = 0$, which covers the
choice $B_k = H(x_k)$ mentioned after (5.3) in the source.

The Hessian $H(x_k)$ is `Optimization.hessianOperator f (x k)`. -/
def AssumptionAM4 (f : 𝔼 → ℝ) (x s : ℕ → 𝔼) (B : ℕ → 𝔼 →L[ℝ] 𝔼) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ k, ‖(hessianOperator f (x k) - B k) (s k)‖ ≤ C * ‖s k‖ ^ 2

/-- **Equation (5.4)** of [cartis2011adaptiveII], the bound on the weights. For the constants $P$
of ARC and $C, L \in \mathbb{R}$,
$$L_0 = \max\Bigl(\sigma_0, \frac32\gamma_2(C + L)\Bigr).$$ -/
noncomputable def sigmaL0 (P : ARCParams) (C L : ℝ) : ℝ := max P.σ₀ (3 / 2 * P.γ₂ * (C + L))

variable {f : 𝔼 → ℝ} {P : ARCParams} {x s : ℕ → 𝔼} {σ : ℕ → ℝ} {B : ℕ → 𝔼 →L[ℝ] 𝔼}

/-- **Lemma 5.1** of [cartis2011adaptiveII] (Lemma 5.2 of [cartis2011adaptiveI]). Let
$(x_k, s_k, \sigma_k, B_k)$ be a run of ARC (Algorithm 2.1) with constants $P$, and let AF.3, AF.6
with constant $L$ and AM.4 with constant $C$ hold. Then for every iteration $k$ such that (2.6)
holds at all $j < k$,
$$\sigma_k \le L_0 = \max\Bigl(\sigma_0, \frac32\gamma_2(C + L)\Bigr).$$

**Reading.** The source states the bound for all $k \ge 0$. A run terminates at the first
iteration at which (2.6) fails, and the weights after termination are not defined by the
algorithm, so the bound is stated at every reached iteration.

The proof specializes `Optimization.IsARCRun.sigma_le_of_hessian_lipschitzAnchored`, which gives
the bound $\max(\sigma_0, \gamma_2(L + 3C)/2)$, and $(L + 3C)/2 \le \frac32(C + L)$. -/
theorem lemma_5_1 (h : algorithm_2_1 f P x s σ B) (hf : AssumptionAF3 f) {L C : ℝ}
    (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C) :
    ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → σ k ≤ sigmaL0 P C L := by
  intro k hk
  have hb := IsARCRun.sigma_le_of_hessian_lipschitzAnchored h (L := L) (C := C) (K := k)
    (fun _ _ _ _ => ContDiff.contDiffAt hf) (fun j _ => h6.2 j) (fun j _ => h4.2 j)
    (fun j hj => by rw [← cubicModel_eq_arcModel]; exact hk j hj) k le_rfl
  refine hb.trans (max_le_max le_rfl ?_)
  have := P.one_lt_γ₁
  have := P.γ₁_le_γ₂
  nlinarith [h6.1, h4.1]

/-! ### Auxiliary facts about runs -/

/-- If (2.6) follows at every reached iteration from a property $p$, and $p$ holds at all
$i \le K$, then (2.6) holds at all $i \le K$. -/
private theorem eq_2_6_of_forall {p : ℕ → Prop}
    (hp : ∀ i, (∀ j < i, eq_2_6 f x s σ B j) → p i → eq_2_6 f x s σ B i) {K : ℕ}
    (hK : ∀ i ≤ K, p i) : ∀ i ≤ K, eq_2_6 f x s σ B i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih => exact fun hi => hp i (fun j hj => ih j hj (hj.le.trans hi)) (hK i hi)

/-- At a reached iteration of $\mathrm{ARC}_{(\mathrm{S})}$, the step satisfies (2.2), (4.1), (4.2)
and TC.s. -/
private theorem step_of_reached {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) {k : ℕ}
    (hk : ∀ j < k, eq_2_6 f x s σ B j) :
    cauchyCondition f (x k) (B k) (σ k) (s k) ∧ eq_4_1 f (x k) (B k) (σ k) (s k) ∧
      eq_4_2 (B k) (σ k) (s k) ∧ TCs κθ f (x k) (B k) (σ k) (s k) :=
  h.run.step k fun j hj => eq_2_6_iff.1 (hk j hj)

/-- If $p(0)$ holds and $p(j + 1)$ holds whenever the test $t$ fails at $j$, then $p(i)$ holds at
all $i \le k$ whenever $t$ fails at all $j < k$. -/
private theorem forall_le_of_not_test {p t : ℕ → Prop} (h0 : p 0)
    (hs : ∀ j, ¬ t j → p (j + 1)) {k : ℕ} (hk : ∀ j < k, ¬ t j) : ∀ i ≤ k, p i
  | 0, _ => h0
  | i + 1, hi => hs i (hk i (Nat.lt_of_succ_le hi))

/-- In $\mathrm{ARC}_{(\mathrm{S})}$, a reached iteration $k$ with $\|g_k\| > \epsilon > 0$
satisfies (2.6), by (2.7). -/
private theorem eq_2_6_of_lt_norm_gradient {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} (hk : ∀ j < k, eq_2_6 f x s σ B j) (hg : ε < ‖gradient f (x k)‖) :
    eq_2_6 f x s σ B k :=
  eq_2_7 (h.toAlgorithm_2_1.sigma_pos hk _ le_rfl) (step_of_reached h hk).1
    (norm_pos_iff.1 (hε.trans hg))

/-- In $\mathrm{ARC}_{(\mathrm{S})}$ with subspace minimizers $s_k \in \mathcal{L}_k$, a reached
iteration $k$ with $-\lambda_k > \epsilon > 0$ satisfies (2.6), by (4.8). -/
private theorem eq_2_6_of_lt_neg_leftmostOn {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B)
    {𝓛 : ℕ → Submodule ℝ 𝔼} (hs𝓛 : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → s k ∈ 𝓛 k)
    (hmin : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) →
      IsMinOn (cubicModel f (x k) (B k) (σ k)) (𝓛 k) (s k)) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : ∀ j < k, eq_2_6 f x s σ B j) (hl : ε < -Subproblem.leftmostOn (B k) (𝓛 k)) :
    eq_2_6 f x s σ B k :=
  (eq_2_6_of_leftmostOn_neg (IsARCRun.symm h.run k) (h.toAlgorithm_2_1.sigma_pos hk _ le_rfl)
    (hs𝓛 k hk) (hmin k hk) (by linarith)).2

/-- If (2.6) holds at all $i < b$ and no iteration $i$ with $a \le i < b$ of an ARC run is
successful, then $x_b = x_a$. -/
private theorem x_eq_of_not_succ (h : algorithm_2_1 f P x s σ B) {a b : ℕ} (hab : a ≤ b)
    (hreach : ∀ i < b, eq_2_6 f x s σ B i)
    (hns : ∀ i, a ≤ i → i < b → ¬ P.η₁ ≤ arcRatio f (B i) (σ i) (x i) (s i)) : x b = x a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [IsARCRun.eq_of_not_succ h (fun j hj => eq_2_6_iff.1 (hreach j (Nat.lt_succ_of_le hj)))
        (not_le.1 (hns b hab b.lt_succ_self)),
      ih (fun i hi => hreach i (hi.trans b.lt_succ_self))
        (fun i hi hib => hns i hi (hib.trans b.lt_succ_self))]

/-- The constant $L_0$ of (5.4) is positive. -/
private theorem sigmaL0_pos (P : ARCParams) (C L : ℝ) : 0 < sigmaL0 P C L :=
  P.σ₀_pos.trans_le (le_max_left _ _)

/-- **The constant $\kappa_g$ of (5.6)** of [cartis2011adaptiveII]. For the constants $P$ of ARC and
$\kappa_\theta, \kappa_H, C, L \in \mathbb{R}$,
$$\kappa_g = \sqrt{\frac{1 - \kappa_\theta}{\frac12 L + C + L_0 + \kappa_\theta\kappa_H}},$$
with $L_0$ = `CartisGouldTointPartII.sigmaL0 P C L`. -/
noncomputable def kappaG (P : ARCParams) (κθ κH C L : ℝ) : ℝ :=
  √((1 - κθ) / (L / 2 + C + sigmaL0 P C L + κθ * κH))

/-- The denominator of $\kappa_g$ is positive for $\mathrm{ARC}_{(\mathrm{S})}$ under AF.4, AF.6 and
AM.4. -/
private theorem kappaG_denom_pos {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) {X : Set 𝔼}
    {κH : ℝ} (hX : AssumptionAF4 f X κH) {L C : ℝ} (h6 : AssumptionAF6 f x s L)
    (h4 : AssumptionAM4 f x s B C) : 0 < L / 2 + C + sigmaL0 P C L + κθ * κH := by
  have := mul_pos h.κθ_pos (zero_lt_one.trans_le hX.2.2.1)
  linarith [sigmaL0_pos P C L, h6.1, h4.1]

/-- The constant $\kappa_g$ is positive for $\mathrm{ARC}_{(\mathrm{S})}$ under AF.4, AF.6 and
AM.4. -/
private theorem kappaG_pos {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) {X : Set 𝔼}
    {κH : ℝ} (hX : AssumptionAF4 f X κH) {L C : ℝ} (h6 : AssumptionAF6 f x s L)
    (h4 : AssumptionAM4 f x s B C) : 0 < kappaG P κθ κH C L :=
  Real.sqrt_pos.2 (div_pos (by linarith [h.κθ_lt_one]) (kappaG_denom_pos h hX h6 h4))

/-- **Lemma 5.2** of [cartis2011adaptiveII], (5.5). Let $(x_k, s_k, \sigma_k, B_k)$ be a run of
$\mathrm{ARC}_{(\mathrm{S})}$ (Algorithm 4.1) with constants $P$ and $\kappa_\theta \in (0, 1)$, and
let AF.3 hold, AF.4 hold on a set $X$ with constant $\kappa_H$ and $x_k \in X$ for all $k$, AF.6
hold with constant $L$ and AM.4 with constant $C$. Then for every successful iteration $k$ before
termination,
$$\|s_k\| \ge \kappa_g\sqrt{\|g_{k+1}\|},$$
with $\kappa_g$ = `CartisGouldTointPartII.kappaG P κθ κH C L` of (5.6).

The successful iterations before termination form `CartisGouldTointPartII.successfulSet`. The proof
specializes `Optimization.norm_gradient_le_of_relGradientTest` and uses
`CartisGouldTointPartII.lemma_5_1`. -/
theorem lemma_5_2 {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {X : Set 𝔼} {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) {L C : ℝ}
    (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C) {k : ℕ}
    (hk : k ∈ successfulSet f P x s σ B) :
    kappaG P κθ κH C L * √‖gradient f (x (k + 1))‖ ≤ ‖s k‖ := by
  obtain ⟨hreach, hsucc⟩ := hk
  have h2 := h.toAlgorithm_2_1
  have hlt : ∀ j < k, eq_2_6 f x s σ B j := fun j hj => hreach j hj.le
  have hx1 : x (k + 1) = x k + s k :=
    IsARCRun.eq_add_of_succ h2 (fun j hj => eq_2_6_iff.1 (hreach j hj)) hsucc
  have hσ := h2.sigma_pos hlt _ le_rfl
  have hσL := lemma_5_1 h2 hf h6 h4 k hlt
  have hg : ‖gradient f (x k + s k) - gradient f (x k)‖ ≤ κH * ‖s k‖ := by
    have := hX.2.2.2 _ (hx (k + 1)) _ (hx k)
    rwa [hx1, add_sub_cancel_left] at this
  have key := norm_gradient_le_of_relGradientTest h.κθ_pos.le hσ.le
    (fun _ _ => ContDiff.contDiffAt hf) (h6.2 k) (h4.2 k) hg
    (tcs_iff_regRelativeGradientTest.1 (step_of_reached h hlt).2.2.2)
  rw [← hx1] at key
  have hD := kappaG_denom_pos h hX h6 h4
  have hκ : 0 < 1 - κθ := by linarith [h.κθ_lt_one]
  have hkey : (1 - κθ) * ‖gradient f (x (k + 1))‖ ≤
      (L / 2 + C + sigmaL0 P C L + κθ * κH) * ‖s k‖ ^ 2 :=
    key.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  rw [kappaG, ← Real.sqrt_mul (div_nonneg hκ.le hD.le)]
  calc √((1 - κθ) / (L / 2 + C + sigmaL0 P C L + κθ * κH) * ‖gradient f (x (k + 1))‖)
      ≤ √(‖s k‖ ^ 2) :=
        Real.sqrt_le_sqrt (by rw [div_mul_eq_mul_div, div_le_iff₀ hD]; linarith)
    _ = ‖s k‖ := Real.sqrt_sq (norm_nonneg _)

/-- The constant $\alpha_S = \sigma_{\min}\kappa_g^3/6$ of (5.16) of [cartis2011adaptiveII]. -/
noncomputable def alphaS (σmin κg : ℝ) : ℝ := σmin * κg ^ 3 / 6

/-- The constant $\kappa^s_S = (f_0 - f_{\mathrm{low}})/(\eta_1\alpha_S)$ of (5.16) of
[cartis2011adaptiveII], with $\alpha_S$ = `CartisGouldTointPartII.alphaS σmin κg`. -/
noncomputable def kappaSs (P : ARCParams) (f₀ flow σmin κg : ℝ) : ℝ :=
  (f₀ - flow) / (P.η₁ * alphaS σmin κg)

/-- The constant $\kappa^u_S = \log(L_0/\sigma_{\min})/\log\gamma_1$ of (5.18) of
[cartis2011adaptiveII], with $L_0$ = `CartisGouldTointPartII.sigmaL0 P C L`. -/
noncomputable def kappaSu (P : ARCParams) (σmin C L : ℝ) : ℝ :=
  Real.log (sigmaL0 P C L / σmin) / Real.log P.γ₁

/-- **The constant $\kappa_S$ of (5.18)** of [cartis2011adaptiveII]. For the constants $P$ of ARC
and $f_0, f_{\mathrm{low}}, \sigma_{\min}, \kappa_g, C, L \in \mathbb{R}$,
$$\kappa_S = (1 + \kappa^u_S)(2 + \kappa^s_S),$$
with $\kappa^s_S$ = `CartisGouldTointPartII.kappaSs P f₀ flow σmin κg` of (5.16) and
$\kappa^u_S$ = `CartisGouldTointPartII.kappaSu P σmin C L`. -/
noncomputable def kappaS (P : ARCParams) (f₀ flow σmin κg C L : ℝ) : ℝ :=
  (1 + kappaSu P σmin C L) * (2 + kappaSs P f₀ flow σmin κg)

/-! ### The counting argument -/

/-- Under (2.11), the constant $\kappa^u_S$ is nonnegative, because
$\sigma_{\min} \le \sigma_0 \le L_0$. -/
private theorem kappaSu_nonneg (h : algorithm_2_1 f P x s σ B) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) (C L : ℝ) : 0 ≤ kappaSu P σmin C L := by
  have h0 : σmin ≤ sigmaL0 P C L :=
    ((h211.2 0).trans_eq (IsARCRun.sigma_zero h)).trans (le_max_left _ _)
  exact div_nonneg (Real.log_nonneg ((one_le_div h211.1).2 h0))
    (Real.log_pos P.one_lt_γ₁).le

/-- In an ARC run under AF.3, AF.6, AM.4 and (2.11), if (2.6) holds at all $i \le k$, then
$k + 1 \le (1 + \kappa^u_S)|\mathcal{S}_k| + \kappa^u_S$. -/
private theorem succ_le_of_reached (h : algorithm_2_1 f P x s σ B) (hf : AssumptionAF3 f)
    {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {k : ℕ} (hk : ∀ i ≤ k, eq_2_6 f x s σ B i) :
    (k + 1 : ℝ) ≤ (1 + kappaSu P σmin C L) *
      (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) k).card +
        kappaSu P σmin C L := by
  have hU := card_failureSet_le_of_arcUpdate_of_sigmaMin
    (ρ := fun k => arcRatio f (B k) (σ k) (x k) (s k)) (σbar := sigmaL0 P C L) (j := k)
    h211.1 P.one_lt_γ₁
    (IsARCRun.updates h fun i hi => eq_2_6_iff.1 (hk i hi))
    (fun i _ => h211.2 i)
    (fun i hi => lemma_5_1 h hf h6 h4 i fun j hj => hk j (Nat.lt_succ_iff.1 (hj.trans_le hi)))
  have hsum : ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) k).card : ℝ) +
      (failureSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) k).card = k + 1 := by
    exact_mod_cast card_successSet_add_card_failureSet
  rw [kappaSu]
  linarith

/-- The counting argument of Corollaries 5.3–5.5. In an ARC run under AF.3, AF.6, AM.4 and (2.11),
let $t$ be a test such that (2.6) holds at all $i \le k$ whenever $t$ fails at all $j < k$, and let
$N$ bound $|\mathcal{S}_k|$ at those $k$. Then $t$ has a first hit $l$, with
$|\mathcal{S}_l| \le N$ and $l + 1 \le (1 + \kappa^u_S)N + \kappa^u_S$. -/
private theorem exists_isFirstHit_of_card_le (h : algorithm_2_1 f P x s σ B)
    (hf : AssumptionAF3 f) {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {σmin : ℝ} (h211 : eq_2_11 σmin σ) {test : ℕ → Prop}
    (hreach : ∀ k, (∀ j < k, ¬ test j) → ∀ i ≤ k, eq_2_6 f x s σ B i) {N : ℝ}
    (hN : ∀ k, (∀ j < k, ¬ test j) →
      ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) k).card : ℝ) ≤ N) :
    ∃ l, IsFirstHit test l ∧
      ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) l).card : ℝ) ≤ N ∧
      (l : ℝ) + 1 ≤ (1 + kappaSu P σmin C L) * N + kappaSu P σmin C L := by
  have hu := kappaSu_nonneg h h211 C L
  obtain ⟨j, -, hj⟩ := exists_hit_le_of_counting (test := test) (N := N) (by linarith)
    (fun k hk => succ_le_of_reached h hf h6 h4 h211 (hreach k fun j hj => hk j hj.le))
    (fun k hk => hN k fun j hj => hk j hj.le)
  obtain ⟨l, -, hl⟩ := exists_isFirstHit_le hj
  have hlt : ∀ j < l, ¬ test j := fun j hj => hl.not_test_of_lt hj
  have h1 := hN l hlt
  have h2 := succ_le_of_reached h hf h6 h4 h211 (hreach l hlt)
  refine ⟨l, hl, h1, ?_⟩
  nlinarith

/-- Under (2.11), the constant $\kappa^s_S$ is nonnegative. -/
private theorem kappaSs_nonneg {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) {X : Set 𝔼}
    {κH : ℝ} (hX : AssumptionAF4 f X κH) {L C : ℝ} (h6 : AssumptionAF6 f x s L)
    (h4 : AssumptionAM4 f x s B C) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) : 0 ≤ kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) := by
  have hα : 0 < alphaS σmin (kappaG P κθ κH C L) := by
    have := kappaG_pos h hX h6 h4
    have := h211.1
    rw [alphaS]
    positivity
  exact div_nonneg (sub_nonneg.2 (hlow 0 fun j hj => absurd hj (Nat.not_lt_zero j)))
    (mul_pos P.η₁_pos hα).le

/-! ### Corollary 5.3 -/

/-- The decrease (5.20): $f(x_k) - m_k(s_k) \ge \alpha_S\epsilon^{3/2}$ for
$k \in \mathcal{S}^\epsilon_g$. -/
private theorem decrease_5_20 {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {X : Set 𝔼} {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) {L C : ℝ}
    (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : k ∈ eq_2_16 f P x s σ B
      (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε) :
    alphaS σmin (kappaG P κθ κH C L) * ε ^ (3 / 2 : ℝ) ≤
      f (x k) - cubicModel f (x k) (B k) (σ k) (s k) := by
  obtain ⟨hS, hF⟩ := hk
  have hlt : ∀ j < k, eq_2_6 f x s σ B j := fun j hj => hS.1 j hj.le
  have hstep := step_of_reached h hlt
  have h42 := lemma_4_2 (h.toAlgorithm_2_1.sigma_pos hlt _ le_rfl).le hstep.2.1 hstep.2.2.1
  have h52 := lemma_5_2 h hf hX hx h6 h4 hS
  have hκg : 0 ≤ kappaG P κθ κH C L := Real.sqrt_nonneg _
  have hg1 : ε < ‖gradient f (x (k + 1))‖ := (lt_min_iff.1 hF).2
  have hsq : kappaG P κθ κH C L * √ε ≤ ‖s k‖ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg1.le) hκg).trans h52
  have hpow : (kappaG P κθ κH C L * √ε) ^ 3 ≤ ‖s k‖ ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg hκg (Real.sqrt_nonneg _)) hsq 3
  have he : ε ^ (3 / 2 : ℝ) = √ε ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hσ := h211.2 k
  have hσmin := h211.1
  rw [alphaS, he]
  calc σmin * kappaG P κθ κH C L ^ 3 / 6 * √ε ^ 3
      = σmin / 6 * (kappaG P κθ κH C L * √ε) ^ 3 := by ring
    _ ≤ σ k / 6 * ‖s k‖ ^ 3 := mul_le_mul (by linarith) hpow (by positivity) (by linarith)
    _ ≤ _ := h42

/-- Corollary 5.3, first part, with the real bound $|\mathcal{S}^\epsilon_g| \le
\kappa^s_S\epsilon^{-3/2}$. -/
private theorem corollary_5_3_real {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B)
    (hf : AssumptionAF3 f) {X : Set 𝔼} {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X)
    {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {ε : ℝ} (hε : 0 < ε) :
    (eq_2_16 f P x s σ B (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε).Finite ∧
      ((eq_2_16 f P x s σ B (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖)
        ε).ncard : ℝ) ≤
        kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) * ε ^ (-(3 / 2) : ℝ) := by
  have hα : 0 < alphaS σmin (kappaG P κθ κH C L) := by
    have := kappaG_pos h hX h6 h4
    have := h211.1
    rw [alphaS]
    positivity
  exact theorem_2_2_real h.toAlgorithm_2_1 hlow hε _ hα subset_rfl
    fun k hk => decrease_5_20 h hf hX hx h6 h4 h211 hε hk

/-- **Corollary 5.3** of [cartis2011adaptiveII], first part. Let $(x_k, s_k, \sigma_k, B_k)$ be a
run of $\mathrm{ARC}_{(\mathrm{S})}$ (Algorithm 4.1) with constants $P$ and
$\kappa_\theta \in (0, 1)$. Let AF.3 hold, AF.4 hold on a set $X$ with constant $\kappa_H$ and
$x_k \in X$ for all $k$, AF.6 hold with constant $L$ and AM.4 with constant $C$. Let
$f(x_k) \ge f_{\mathrm{low}}$ at every reached iteration $k$, let (2.11) hold with $\sigma_{\min}$,
and let $\epsilon > 0$. Then the set (5.19)
$$\mathcal{S}^\epsilon_g = \{k \in \mathcal{S} : \min(\|g_k\|, \|g_{k+1}\|) > \epsilon\}$$
of successful iterations before termination with (5.14) is finite, and
$$|\mathcal{S}^\epsilon_g| \le \tilde L^s_1 = \lceil\kappa^s_S\epsilon^{-3/2}\rceil, \qquad
  \kappa^s_S = \frac{f(x_0) - f_{\mathrm{low}}}{\eta_1\alpha_S}, \quad
  \alpha_S = \frac{\sigma_{\min}\kappa_g^3}{6},$$
with $\kappa_g$ = `CartisGouldTointPartII.kappaG P κθ κH C L` of (5.6).

**Generalization.** The source also assumes AM.1, $\|B_k\| \le \kappa_B$, which the proof does not
use.

The set $\mathcal{S}^\epsilon_g$ is `CartisGouldTointPartII.eq_2_16` with
$F_k = \min(\|g_k\|, \|g_{k+1}\|)$. The proof uses (5.20), from (4.4), (2.11) and
`CartisGouldTointPartII.lemma_5_2`, and Theorem 2.2 with $p = 3/2$. -/
theorem corollary_5_3_i {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {X : Set 𝔼} {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) {L C : ℝ}
    (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {ε : ℝ} (hε : 0 < ε) :
    (eq_2_16 f P x s σ B (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε).Finite ∧
      (eq_2_16 f P x s σ B (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε).ncard ≤
        ⌈kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) * ε ^ (-(3 / 2) : ℝ)⌉₊ := by
  obtain ⟨hfin, hle⟩ := corollary_5_3_real h hf hX hx h6 h4 hlow h211 hε
  exact ⟨hfin, Nat.cast_le.1 (hle.trans (Nat.le_ceil _))⟩

/-- The first hit $l_1$ of Corollary 5.3 exists, with $|\mathcal{S}_{l_1}| \le
\kappa^s_S\epsilon^{-3/2} + 1$ and $l_1 + 1 \le (1 + \kappa^u_S)(\kappa^s_S\epsilon^{-3/2} + 1) +
\kappa^u_S$. -/
private theorem corollary_5_3_hit {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B)
    (hf : AssumptionAF3 f) {X : Set 𝔼} {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X)
    {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {ε : ℝ} (hε : 0 < ε)
    (h0 : ε < min ‖gradient f (x 0)‖ ‖gradient f (x 1)‖) :
    ∃ l₁, IsFirstHit (fun j => ‖gradient f (x (j + 1))‖ ≤ ε) l₁ ∧
      ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) l₁).card : ℝ) ≤
        kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) * ε ^ (-(3 / 2) : ℝ) + 1 ∧
      (l₁ : ℝ) + 1 ≤ (1 + kappaSu P σmin C L) *
        (kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) * ε ^ (-(3 / 2) : ℝ) + 1) +
          kappaSu P σmin C L := by
  have h2 := h.toAlgorithm_2_1
  have hbig : ∀ k, (∀ j < k, ¬ ‖gradient f (x (j + 1))‖ ≤ ε) → ∀ i ≤ k,
      ε < ‖gradient f (x i)‖ := fun _ =>
    forall_le_of_not_test (p := fun i => ε < ‖gradient f (x i)‖)
      (t := fun j => ‖gradient f (x (j + 1))‖ ≤ ε) (lt_min_iff.1 h0).1 fun _ hj => not_le.1 hj
  have hreach : ∀ k, (∀ j < k, ¬ ‖gradient f (x (j + 1))‖ ≤ ε) → ∀ i ≤ k,
      eq_2_6 f x s σ B i := fun k hk =>
    eq_2_6_of_forall (fun _ hi hp => eq_2_6_of_lt_norm_gradient h hε hi hp) (hbig k hk)
  obtain ⟨hfin, hle⟩ := corollary_5_3_real h hf hX hx h6 h4 hlow h211 hε
  refine exists_isFirstHit_of_card_le h2 hf h6 h4 h211 hreach fun k hk => ?_
  have hr := hreach k hk
  have hsub : (↑(successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) k) : Set ℕ) ⊆
      insert k (eq_2_16 f P x s σ B
        (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε) := by
    intro j hj
    rw [Finset.mem_coe, mem_successSet] at hj
    rcases hj.1.lt_or_eq with hjk | hjk
    · exact Or.inr ⟨⟨fun i hi => hr i (hi.trans hj.1), hj.2⟩,
        lt_min (hbig k hk j hj.1) (not_le.1 (hk j hjk))⟩
    · exact Or.inl hjk
  have hc : (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) k).card ≤
      (eq_2_16 f P x s σ B
        (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε).ncard + 1 := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (hfin.insert k)).trans (Set.ncard_insert_le _ _)
  have hc' : ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) k).card : ℝ) ≤
      (eq_2_16 f P x s σ B
        (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε).ncard + 1 := by
    exact_mod_cast hc
  linarith

/-- **Corollary 5.3** of [cartis2011adaptiveII], second part, (5.22). Under the hypotheses of
`CartisGouldTointPartII.corollary_5_3_i`, suppose that (5.14) holds at $k = 0$:
$\min(\|g_0\|, \|g_1\|) > \epsilon$. Then there is a first iteration $l_1$ with
$\|g_{l_1+1}\| \le \epsilon$, and the number of successful iterations up to $l_1$ satisfies
$$|\mathcal{S}_{l_1}| \le \tilde L^s_1 + 1 = \lceil\kappa^s_S\epsilon^{-3/2}\rceil + 1.$$

Every successful iteration $k < l_1$ lies in $\mathcal{S}^\epsilon_g$, and the run does not
terminate before $l_1$ by (2.7).

**Generalization.** As in `CartisGouldTointPartII.corollary_5_3_i`, AM.1 is not assumed. -/
theorem corollary_5_3_ii {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {X : Set 𝔼} {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) {L C : ℝ}
    (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {ε : ℝ} (hε : 0 < ε)
    (h0 : ε < min ‖gradient f (x 0)‖ ‖gradient f (x 1)‖) :
    ∃ l₁, IsFirstHit (fun j => ‖gradient f (x (j + 1))‖ ≤ ε) l₁ ∧
      (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) l₁).card ≤
        ⌈kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) * ε ^ (-(3 / 2) : ℝ)⌉₊ + 1 := by
  obtain ⟨l, hl, hc, -⟩ := corollary_5_3_hit h hf hX hx h6 h4 hlow h211 hε h0
  refine ⟨l, hl, ?_⟩
  have := Nat.le_ceil (kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) * ε ^ (-(3 / 2) : ℝ))
  have hc' : ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) l).card : ℝ) ≤
      ((⌈kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) * ε ^ (-(3 / 2) : ℝ)⌉₊ + 1 : ℕ) :
        ℝ) := by
    push_cast
    linarith
  exact_mod_cast hc'

/-- **Corollary 5.3** of [cartis2011adaptiveII], third part, (5.17). Under the hypotheses of
`CartisGouldTointPartII.corollary_5_3_ii` and $\epsilon \le 1$, the first iteration $l_1$ with
$\|g_{l_1+1}\| \le \epsilon$ satisfies
$$l_1 \le \tilde L_1 = \lceil\kappa_S\epsilon^{-3/2}\rceil, \qquad
  \kappa_S = (1 + \kappa^u_S)(2 + \kappa^s_S), \quad
  \kappa^u_S = \frac{\log(L_0/\sigma_{\min})}{\log\gamma_1}.$$

The constant $\kappa_S$ is `CartisGouldTointPartII.kappaS`. The proof bounds the unsuccessful
iterations by the real form $|\mathcal{U}_{l_1}| \le (|\mathcal{S}_{l_1}| + 1)\kappa^u_S$ of
(2.14) with $\bar\sigma = L_0$ (`Optimization.card_failureSet_le_of_arcUpdate_of_sigmaMin`).

**Generalization.** As in `CartisGouldTointPartII.corollary_5_3_i`, AM.1 is not assumed. -/
theorem corollary_5_3_iii {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {X : Set 𝔼} {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) {L C : ℝ}
    (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : ε < min ‖gradient f (x 0)‖ ‖gradient f (x 1)‖) :
    ∃ l₁, IsFirstHit (fun j => ‖gradient f (x (j + 1))‖ ≤ ε) l₁ ∧
      l₁ ≤ ⌈kappaS P (f (x 0)) flow σmin (kappaG P κθ κH C L) C L * ε ^ (-(3 / 2) : ℝ)⌉₊ := by
  obtain ⟨l, hl, -, hle⟩ := corollary_5_3_hit h hf hX hx h6 h4 hlow h211 hε h0
  refine ⟨l, hl, Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))⟩
  have hu := kappaSu_nonneg h.toAlgorithm_2_1 h211 C L
  have he : 1 ≤ ε ^ (-(3 / 2) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + kappaSu P σmin C L) (sub_nonneg.2 he)
  rw [kappaS]
  nlinarith

/-! ### Corollary 5.4 -/

/-- The constant $\alpha_{\mathrm{curv}} = \sigma_{\min}/(6L_0^3)$ of (5.26) of
[cartis2011adaptiveII]. -/
noncomputable def alphaCurv (σmin L₀ : ℝ) : ℝ := σmin / (6 * L₀ ^ 3)

/-- **The constant $\kappa_{\mathrm{curv}}$ of (5.26)** of [cartis2011adaptiveII]. For the
constants $P$ of ARC and $f_0, f_{\mathrm{low}}, \sigma_{\min}, L_0 \in \mathbb{R}$,
$$\kappa_{\mathrm{curv}} = \frac{f_0 - f_{\mathrm{low}}}{\eta_1\alpha_{\mathrm{curv}}}, \qquad
  \alpha_{\mathrm{curv}} = \frac{\sigma_{\min}}{6L_0^3}.$$ -/
noncomputable def kappaCurv (P : ARCParams) (f₀ flow σmin L₀ : ℝ) : ℝ :=
  (f₀ - flow) / (P.η₁ * alphaCurv σmin L₀)

/-- The constant $\kappa^t_{\mathrm{curv}} = (1 + \kappa^u_S)\kappa_{\mathrm{curv}} + \kappa^u_S$
of (5.27) of [cartis2011adaptiveII], with $L_0$ = `CartisGouldTointPartII.sigmaL0 P C L`. -/
noncomputable def kappaCurvT (P : ARCParams) (f₀ flow σmin C L : ℝ) : ℝ :=
  (1 + kappaSu P σmin C L) * kappaCurv P f₀ flow σmin (sigmaL0 P C L) + kappaSu P σmin C L

/-- The decrease (5.29): $f(x_k) - m_k(s_k) \ge \alpha_{\mathrm{curv}}\epsilon^3$ for
$k \in \mathcal{S}^\epsilon_\lambda$. -/
private theorem decrease_5_29 {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {𝓛 : ℕ → Submodule ℝ 𝔼}
    (hs𝓛 : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → s k ∈ 𝓛 k)
    (hmin : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) →
      IsMinOn (cubicModel f (x k) (B k) (σ k)) (𝓛 k) (s k)) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : k ∈ eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε) :
    alphaCurv σmin (sigmaL0 P C L) * ε ^ (3 : ℝ) ≤
      f (x k) - cubicModel f (x k) (B k) (σ k) (s k) := by
  obtain ⟨hS, hF⟩ := hk
  have hlt : ∀ j < k, eq_2_6 f x s σ B j := fun j hj => hS.1 j hj.le
  have h2 := h.toAlgorithm_2_1
  have hstep := step_of_reached h hlt
  have hσ := h2.sigma_pos hlt _ le_rfl
  have hσL := lemma_5_1 h2 hf h6 h4 k hlt
  have hσmin := h211.2 k
  have hlam := Subproblem.neg_leftmostOn_le_of_isMinOn_regModel_subspace (IsARCRun.symm h.run k)
    hσ (by norm_num) (hs𝓛 k hlt) (isMinOn_cubicModel_iff.1 (hmin k hlt))
  norm_num at hlam
  have hL0 := sigmaL0_pos P C L
  have hs1 : ε / sigmaL0 P C L ≤ ‖s k‖ := by
    rw [div_le_iff₀ hL0]
    have : ε < σ k * ‖s k‖ := hF.trans_le hlam
    nlinarith [norm_nonneg (s k)]
  have h42 := lemma_4_2 hσ.le hstep.2.1 hstep.2.2.1
  have hmin0 := h211.1
  rw [show ε ^ (3 : ℝ) = ε ^ 3 from Real.rpow_ofNat ε 3, alphaCurv]
  calc σmin / (6 * sigmaL0 P C L ^ 3) * ε ^ 3 = σmin / 6 * (ε / sigmaL0 P C L) ^ 3 := by
        field_simp
    _ ≤ σ k / 6 * ‖s k‖ ^ 3 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (div_nonneg hε.le hL0.le) hs1 3)
          (by positivity) (by linarith)
    _ ≤ _ := h42

/-- Corollary 5.4, first part, with the real bound $|\mathcal{S}^\epsilon_\lambda| \le
\kappa_{\mathrm{curv}}\epsilon^{-3}$. -/
private theorem corollary_5_4_real {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B)
    (hf : AssumptionAF3 f) {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {𝓛 : ℕ → Submodule ℝ 𝔼}
    (hs𝓛 : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → s k ∈ 𝓛 k)
    (hmin : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) →
      IsMinOn (cubicModel f (x k) (B k) (σ k)) (𝓛 k) (s k)) {ε : ℝ} (hε : 0 < ε) :
    (eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε).Finite ∧
      ((eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε).ncard : ℝ) ≤
        kappaCurv P (f (x 0)) flow σmin (sigmaL0 P C L) * ε ^ (-3 : ℝ) := by
  have hα : 0 < alphaCurv σmin (sigmaL0 P C L) := by
    have := sigmaL0_pos P C L
    have := h211.1
    rw [alphaCurv]
    positivity
  exact theorem_2_2_real h.toAlgorithm_2_1 hlow hε _ hα subset_rfl
    fun k hk => decrease_5_29 h hf h6 h4 h211 hs𝓛 hmin hε hk

/-- **Corollary 5.4** of [cartis2011adaptiveII], first part, (5.30). Let
$(x_k, s_k, \sigma_k, B_k)$ be a run of $\mathrm{ARC}_{(\mathrm{S})}$ (Algorithm 4.1) with constants
$P$ and $\kappa_\theta \in (0, 1)$. Let AF.3 hold, AF.6 hold with constant $L$ and AM.4 with
constant $C$. Let $f(x_k) \ge f_{\mathrm{low}}$ at every reached iteration $k$, and let (2.11) hold
with $\sigma_{\min}$. Let $\mathcal{L}_k$ be subspaces of $\mathbb{R}^n$ such that, at every
reached iteration $k$, $s_k \in \mathcal{L}_k$ is a global minimizer of $m_k$ over
$\mathcal{L}_k$, and let $\lambda_k = \lambda_{\min}(Q_k^T B_k Q_k)$ be the least eigenvalue of
$B_k$ on $\mathcal{L}_k$. Then for every $\epsilon > 0$, the set
$$\mathcal{S}^\epsilon_\lambda = \{k \in \mathcal{S} : -\lambda_k > \epsilon\}$$
of successful iterations before termination with (5.24) is finite, and
$$|\mathcal{S}^\epsilon_\lambda| \le L^s_2 = \lceil\kappa_{\mathrm{curv}}\epsilon^{-3}\rceil,$$
with $\kappa_{\mathrm{curv}}$ = `CartisGouldTointPartII.kappaCurv` of (5.26) and $L_0$ of (5.4).

**Generalization.** The source also assumes AF.4 (a Lipschitz gradient on a set containing the
iterates) and AM.1 ($\|B_k\| \le \kappa_B$), which the proof does not use.

**Reading.** The source writes $\lambda_{\min}(Q_k^T B_k Q_k)$ for a matrix $Q_k$ with orthonormal
columns spanning $\mathcal{L}_k$. Here $\lambda_k$ is `Subproblem.leftmostOn (B k) (𝓛 k)`, the
least Rayleigh quotient of $B_k$ on $\mathcal{L}_k$, which equals the leftmost eigenvalue of
$Q_k^T B_k Q_k$ for every such $Q_k$.

The set $\mathcal{S}^\epsilon_\lambda$ is `CartisGouldTointPartII.eq_2_16` with
$F_k = -\lambda_k$. The proof uses (5.28),
`Subproblem.neg_leftmostOn_le_of_isMinOn_regModel_subspace`, (4.4) and
$\sigma_{\min} \le \sigma_k \le L_0$ for (5.29), and Theorem 2.2 with $p = 3$. -/
theorem corollary_5_4_i {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {𝓛 : ℕ → Submodule ℝ 𝔼}
    (hs𝓛 : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → s k ∈ 𝓛 k)
    (hmin : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) →
      IsMinOn (cubicModel f (x k) (B k) (σ k)) (𝓛 k) (s k)) {ε : ℝ} (hε : 0 < ε) :
    (eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε).Finite ∧
      (eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε).ncard ≤
        ⌈kappaCurv P (f (x 0)) flow σmin (sigmaL0 P C L) * ε ^ (-3 : ℝ)⌉₊ := by
  obtain ⟨hfin, hle⟩ := corollary_5_4_real h hf h6 h4 hlow h211 hs𝓛 hmin hε
  exact ⟨hfin, Nat.cast_le.1 (hle.trans (Nat.le_ceil _))⟩

/-- The first hit $l_2$ of Corollary 5.4 exists, with $|\mathcal{S}_{l_2}| \le
\kappa_{\mathrm{curv}}\epsilon^{-3}$ and $l_2 + 1 \le (1 + \kappa^u_S)\kappa_{\mathrm{curv}}
\epsilon^{-3} + \kappa^u_S$. -/
private theorem corollary_5_4_hit {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B)
    (hf : AssumptionAF3 f) {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {𝓛 : ℕ → Submodule ℝ 𝔼}
    (hs𝓛 : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → s k ∈ 𝓛 k)
    (hmin : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) →
      IsMinOn (cubicModel f (x k) (B k) (σ k)) (𝓛 k) (s k)) {ε : ℝ} (hε : 0 < ε)
    (h0 : ε < -Subproblem.leftmostOn (B 0) (𝓛 0)) :
    ∃ l₂, IsFirstHit (fun j => -Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1)) ≤ ε) l₂ ∧
      ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) l₂).card : ℝ) ≤
        kappaCurv P (f (x 0)) flow σmin (sigmaL0 P C L) * ε ^ (-3 : ℝ) ∧
      (l₂ : ℝ) + 1 ≤ (1 + kappaSu P σmin C L) *
        (kappaCurv P (f (x 0)) flow σmin (sigmaL0 P C L) * ε ^ (-3 : ℝ)) +
          kappaSu P σmin C L := by
  have h2 := h.toAlgorithm_2_1
  have hbig : ∀ k, (∀ j < k, ¬ -Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1)) ≤ ε) → ∀ i ≤ k,
      ε < -Subproblem.leftmostOn (B i) (𝓛 i) := fun _ =>
    forall_le_of_not_test (p := fun i => ε < -Subproblem.leftmostOn (B i) (𝓛 i))
      (t := fun j => -Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1)) ≤ ε) h0
      fun _ hj => not_le.1 hj
  have hreach : ∀ k, (∀ j < k, ¬ -Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1)) ≤ ε) →
      ∀ i ≤ k, eq_2_6 f x s σ B i := fun k hk =>
    eq_2_6_of_forall (fun _ hi hp => eq_2_6_of_lt_neg_leftmostOn h hs𝓛 hmin hε hi hp) (hbig k hk)
  obtain ⟨hfin, hle⟩ := corollary_5_4_real h hf h6 h4 hlow h211 hs𝓛 hmin hε
  refine exists_isFirstHit_of_card_le h2 hf h6 h4 h211 hreach fun k hk => ?_
  have hr := hreach k hk
  have hsub : (↑(successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) k) : Set ℕ) ⊆
      eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε := by
    intro j hj
    rw [Finset.mem_coe, mem_successSet] at hj
    exact ⟨⟨fun i hi => hr i (hi.trans hj.1), hj.2⟩, hbig k hk j hj.1⟩
  have hc := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at hc
  exact (Nat.cast_le.2 hc).trans hle

/-- **Corollary 5.4** of [cartis2011adaptiveII], second part, (5.31). Under the hypotheses of
`CartisGouldTointPartII.corollary_5_4_i`, suppose that (5.24) holds at $k = 0$:
$-\lambda_0 > \epsilon$. Then there is a first iteration $l_2$ with $-\lambda_{l_2+1} \le
\epsilon$, and the number of successful iterations up to $l_2$ satisfies
$$|\mathcal{S}_{l_2}| \le L^s_2 = \lceil\kappa_{\mathrm{curv}}\epsilon^{-3}\rceil.$$

Every successful iteration $k \le l_2$ lies in $\mathcal{S}^\epsilon_\lambda$, and the run does
not terminate before $l_2$ by (4.8).

**Generalization.** As in `CartisGouldTointPartII.corollary_5_4_i`, AF.4 and AM.1 are not
assumed. -/
theorem corollary_5_4_ii {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {𝓛 : ℕ → Submodule ℝ 𝔼}
    (hs𝓛 : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → s k ∈ 𝓛 k)
    (hmin : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) →
      IsMinOn (cubicModel f (x k) (B k) (σ k)) (𝓛 k) (s k)) {ε : ℝ} (hε : 0 < ε)
    (h0 : ε < -Subproblem.leftmostOn (B 0) (𝓛 0)) :
    ∃ l₂, IsFirstHit (fun j => -Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1)) ≤ ε) l₂ ∧
      (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) l₂).card ≤
        ⌈kappaCurv P (f (x 0)) flow σmin (sigmaL0 P C L) * ε ^ (-3 : ℝ)⌉₊ := by
  obtain ⟨l, hl, hc, -⟩ := corollary_5_4_hit h hf h6 h4 hlow h211 hs𝓛 hmin hε h0
  exact ⟨l, hl, Nat.cast_le.1 (hc.trans (Nat.le_ceil _))⟩

/-- **Corollary 5.4** of [cartis2011adaptiveII], third part, (5.27). Under the hypotheses of
`CartisGouldTointPartII.corollary_5_4_ii` and $\epsilon \le 1$, the first iteration $l_2$ with
$-\lambda_{l_2+1} \le \epsilon$ satisfies
$$l_2 \le L_2 = \lceil\kappa^t_{\mathrm{curv}}\epsilon^{-3}\rceil, \qquad
  \kappa^t_{\mathrm{curv}} = (1 + \kappa^u_S)\kappa_{\mathrm{curv}} + \kappa^u_S,$$
with $\kappa^u_S$ of (5.18).

The constant $\kappa^t_{\mathrm{curv}}$ is `CartisGouldTointPartII.kappaCurvT`. The unsuccessful
iterations are bounded as in `CartisGouldTointPartII.corollary_5_3_iii`.

**Generalization.** As in `CartisGouldTointPartII.corollary_5_4_i`, AF.4 and AM.1 are not
assumed. -/
theorem corollary_5_4_iii {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {L C : ℝ} (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {𝓛 : ℕ → Submodule ℝ 𝔼}
    (hs𝓛 : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → s k ∈ 𝓛 k)
    (hmin : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) →
      IsMinOn (cubicModel f (x k) (B k) (σ k)) (𝓛 k) (s k)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : ε < -Subproblem.leftmostOn (B 0) (𝓛 0)) :
    ∃ l₂, IsFirstHit (fun j => -Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1)) ≤ ε) l₂ ∧
      l₂ ≤ ⌈kappaCurvT P (f (x 0)) flow σmin C L * ε ^ (-3 : ℝ)⌉₊ := by
  obtain ⟨l, hl, -, hle⟩ := corollary_5_4_hit h hf h6 h4 hlow h211 hs𝓛 hmin hε h0
  refine ⟨l, hl, Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))⟩
  have hu := kappaSu_nonneg h.toAlgorithm_2_1 h211 C L
  have he : 1 ≤ ε ^ (-3 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)
  have := mul_nonneg hu (sub_nonneg.2 he)
  rw [kappaCurvT]
  nlinarith

/-! ### The Hessian and its approximation on a subspace -/

/-- **Equation (5.35)** of [cartis2011adaptiveII]. For operators $H$ and $B$ on $\mathbb{R}^n$ and
a subspace $\mathcal{L}$ of $\mathbb{R}^n$,
$$|\lambda_{\min}(H|_{\mathcal{L}}) - \lambda_{\min}(B|_{\mathcal{L}})| \le \sqrt n\,\|H - B\|,$$
where $\lambda_{\min}(H|_{\mathcal{L}}) = \inf\{d^T H d : d \in \mathcal{L}, \|d\| = 1\}$ is
the least Rayleigh quotient of $H$ on $\mathcal{L}$, which is $0$ when $\mathcal{L} = 0$.

**Reading.** The source writes $\lambda_{\min}(Q^T H Q)$ for a matrix $Q$ with orthonormal columns
spanning $\mathcal{L}$. Here it is `Subproblem.leftmostOn H V`, the least Rayleigh quotient of $H$
on $\mathcal{L}$, which equals the leftmost eigenvalue of $Q^T H Q$ for every such $Q$ when $H$
is symmetric.

The operator $B$ is `B'`, since `B` names the sequence $B_k$ in this module. The proof weakens
`Subproblem.abs_leftmostOn_sub_le`, which has the constant $1$ in place of $\sqrt n$; for $n = 0$
both sides are $0$. -/
theorem remark_5_35 (H B' : 𝔼 →L[ℝ] 𝔼) (V : Submodule ℝ 𝔼) :
    |Subproblem.leftmostOn H V - Subproblem.leftmostOn B' V| ≤ √n * ‖H - B'‖ := by
  refine (Subproblem.abs_leftmostOn_sub_le H B' V).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : H - B' = 0 := ContinuousLinearMap.ext fun v => Subsingleton.elim _ _
    simp [this]
  · refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)

/-- **Equations (5.36)–(5.37)** of [cartis2011adaptiveII]. Let $H$ and $B$ be operators on
$\mathbb{R}^n$, $\mathcal{L}$ a subspace of $\mathbb{R}^n$ and $\epsilon, \epsilon_2 \in
\mathbb{R}$. If $\|B - H\| \le \epsilon_2$ and (5.37)
$$-\lambda_{\min}(B|_{\mathcal{L}}) \le \epsilon - \epsilon_2\sqrt n = \epsilon_3$$
hold, then (5.33) holds: $-\lambda_{\min}(H|_{\mathcal{L}}) \le \epsilon$.

**Reading.** As in `CartisGouldTointPartII.remark_5_35`, $\lambda_{\min}(Q^T H Q)$ is
`Subproblem.leftmostOn H V`, and $B$ is `B'`. In the source $H = H(x_k)$, $B = B_k$ and
$\mathcal{L} = \mathcal{L}_k$ for $k \ge k_1$, and (5.36) is the bound of (5.35) under (5.34). -/
theorem remark_5_37 (H B' : 𝔼 →L[ℝ] 𝔼) (V : Submodule ℝ 𝔼) {ε ε₂ : ℝ} (hHB : ‖B' - H‖ ≤ ε₂)
    (hB : -Subproblem.leftmostOn B' V ≤ ε - ε₂ * √n) :
    -Subproblem.leftmostOn H V ≤ ε := by
  have h1 := abs_le.1 (remark_5_35 H B' V)
  have h2 : √n * ‖H - B'‖ ≤ ε₂ * √n := by
    rw [norm_sub_rev, mul_comm]
    exact mul_le_mul_of_nonneg_right hHB (Real.sqrt_nonneg _)
  linarith [h1.1]

/-! ### Corollary 5.5 -/

/-- The constant $\kappa^s_{\mathrm{fs}} = \kappa^s_S + \kappa_{\mathrm{curv}} + 1$ of (5.39) of
[cartis2011adaptiveII], as printed. `CartisGouldTointPartII.corollary_5_5` uses the corrected
constant `CartisGouldTointPartII.kappaFsS` instead. -/
noncomputable def kappaFsSPrinted (P : ARCParams) (f₀ flow σmin κg L₀ : ℝ) : ℝ :=
  kappaSs P f₀ flow σmin κg + kappaCurv P f₀ flow σmin L₀ + 1

/-- The corrected constant $\kappa'^s_{\mathrm{fs}} = 2(\kappa^s_S + \kappa_{\mathrm{curv}}) + 3$
of Corollary 5.5 of [cartis2011adaptiveII], in place of (5.39). -/
noncomputable def kappaFsS (P : ARCParams) (f₀ flow σmin κg L₀ : ℝ) : ℝ :=
  2 * (kappaSs P f₀ flow σmin κg + kappaCurv P f₀ flow σmin L₀) + 3

/-- **The constant $\kappa_{\mathrm{fs}}$ of Corollary 5.5** of [cartis2011adaptiveII], with the
corrected $\kappa'^s_{\mathrm{fs}}$. For the constants $P$ of ARC and
$f_0, f_{\mathrm{low}}, \sigma_{\min}, \kappa_g, C, L \in \mathbb{R}$,
$$\kappa'_{\mathrm{fs}} = (1 + \kappa^u_S)\kappa'^s_{\mathrm{fs}} + \kappa^u_S, \qquad
  \kappa'^s_{\mathrm{fs}} = 2(\kappa^s_S + \kappa_{\mathrm{curv}}) + 3,$$
with $\kappa^s_S$, $\kappa^u_S$ of (5.16), (5.18) and $\kappa_{\mathrm{curv}}$ of (5.26) at
$L_0$ = `CartisGouldTointPartII.sigmaL0 P C L`.

**Correction.** The source defines $\kappa_{\mathrm{fs}}$ from $\kappa^s_{\mathrm{fs}} =
\kappa^s_S + \kappa_{\mathrm{curv}} + 1$ (`CartisGouldTointPartII.kappaFsSPrinted`), which the
printed proof does not establish; no counterexample is known. See
`CartisGouldTointPartII.corollary_5_5` for the reason of the change. -/
noncomputable def kappaFs (P : ARCParams) (f₀ flow σmin κg C L : ℝ) : ℝ :=
  (1 + kappaSu P σmin C L) * kappaFsS P f₀ flow σmin κg (sigmaL0 P C L) + kappaSu P σmin C L

/-- The step of the counting argument of Corollary 5.5. Let (2.6) hold at all $i \le K$, and let
$\|g_i\| > \epsilon$ or $-\lambda_i > \epsilon$ at every $1 \le i \le K$. Call a successful
iteration good if it is $0$ or lies in $\mathcal{S}^\epsilon_g \cup \mathcal{S}^\epsilon_\lambda$.
If $j < j' \le K$ are consecutive successful iterations and $j$ is not good, then $j'$ is good:
$j' \in \mathcal{S}^\epsilon_\lambda$, because $x_{j'} = x_{j+1}$ and $\|g_{j+1}\| \le \epsilon$. -/
private theorem corollary_5_5_next (h : algorithm_2_1 f P x s σ B) {𝓛 : ℕ → Submodule ℝ 𝔼}
    {ε : ℝ} {K : ℕ} (hr : ∀ i ≤ K, eq_2_6 f x s σ B i)
    (hb : ∀ i ≤ K, i ≠ 0 →
      ε < ‖gradient f (x i)‖ ∨ ε < -Subproblem.leftmostOn (B i) (𝓛 i)) :
    ∀ j j', j < j' → j' ≤ K → P.η₁ ≤ arcRatio f (B j) (σ j) (x j) (s j) →
      ¬ (P.η₁ ≤ arcRatio f (B j) (σ j) (x j) (s j) ∧ (j = 0 ∨
        j ∈ eq_2_16 f P x s σ B (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε ∪
          eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε)) →
      P.η₁ ≤ arcRatio f (B j') (σ j') (x j') (s j') →
      (∀ i, j < i → i < j' → ¬ P.η₁ ≤ arcRatio f (B i) (σ i) (x i) (s i)) →
      P.η₁ ≤ arcRatio f (B j') (σ j') (x j') (s j') ∧ (j' = 0 ∨
        j' ∈ eq_2_16 f P x s σ B (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε ∪
          eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε) := by
  intro j j' hjj' hj'K hsj hng hsj' hbetween
  have hj0 : j ≠ 0 := fun h => hng ⟨hsj, Or.inl h⟩
  have hjS : j ∈ successfulSet f P x s σ B :=
    ⟨fun i hi => hr i (hi.trans (hjj'.le.trans hj'K)), hsj⟩
  have hnl : ¬ ε < -Subproblem.leftmostOn (B j) (𝓛 j) :=
    fun hl => hng ⟨hsj, Or.inr (Or.inr ⟨hjS, hl⟩)⟩
  have hng' : ¬ ε < min ‖gradient f (x j)‖ ‖gradient f (x (j + 1))‖ :=
    fun hl => hng ⟨hsj, Or.inr (Or.inl ⟨hjS, hl⟩)⟩
  have hgj : ε < ‖gradient f (x j)‖ := (hb j (hjj'.le.trans hj'K) hj0).resolve_right hnl
  have hgj1 : ‖gradient f (x (j + 1))‖ ≤ ε := by
    by_contra hcon
    exact hng' (lt_min hgj (not_le.1 hcon))
  have hxeq : x j' = x (j + 1) := x_eq_of_not_succ h hjj'
    (fun i hi => hr i (hi.le.trans hj'K)) (fun i hi hij => hbetween i hi hij)
  have hl' : ε < -Subproblem.leftmostOn (B j') (𝓛 j') :=
    (hb j' hj'K (by omega)).resolve_left (by rw [hxeq]; exact not_lt.2 hgj1)
  exact ⟨hsj', Or.inr (Or.inr ⟨⟨fun i hi => hr i (hi.trans hj'K), hsj'⟩, hl'⟩)⟩

/-- **Corollary 5.5** of [cartis2011adaptiveII], with a corrected constant. Let
$(x_k, s_k, \sigma_k, B_k)$ be a run of $\mathrm{ARC}_{(\mathrm{S})}$ (Algorithm 4.1) with constants
$P$ and $\kappa_\theta \in (0, 1)$. Let AF.3 hold, AF.4 hold on a set $X$ with constant $\kappa_H$
and $x_k \in X$ for all $k$, AF.6 hold with constant $L$ and AM.4 with constant $C$. Let
$f(x_k) \ge f_{\mathrm{low}}$ at every reached iteration $k$, and let (2.11) hold with
$\sigma_{\min}$. Let $\mathcal{L}_k$ be subspaces such that, at every reached iteration
$k$, $s_k \in \mathcal{L}_k$ is a global minimizer of $m_k$ over $\mathcal{L}_k$, and let
$\lambda_k$ be the least eigenvalue of $B_k$ on $\mathcal{L}_k$. Let $\epsilon \in (0, 1)$ and
suppose that (2.6) holds at $k = 0$. Then there is a first iteration $l_3$ with (5.38)
$$\max(\|g_{l_3+1}\|, -\lambda_{l_3+1}) \le \epsilon,$$
and
$$|\mathcal{S}_{l_3}| \le \lceil\kappa'^s_{\mathrm{fs}}\epsilon^{-3}\rceil, \qquad
  l_3 \le \lceil\kappa'_{\mathrm{fs}}\epsilon^{-3}\rceil,$$
with $\kappa'^s_{\mathrm{fs}} = 2(\kappa^s_S + \kappa_{\mathrm{curv}}) + 3$
(`CartisGouldTointPartII.kappaFsS`) and $\kappa'_{\mathrm{fs}} = (1 + \kappa^u_S)
\kappa'^s_{\mathrm{fs}} + \kappa^u_S$ (`CartisGouldTointPartII.kappaFs`).

**Correction.** The source prints the constant $\kappa^s_{\mathrm{fs}} = \kappa^s_S +
\kappa_{\mathrm{curv}} + 1$ of (5.39). Its proof counts only the successful iterations in
$\mathcal{S}^\epsilon_g \cup \mathcal{S}^\epsilon_\lambda$, plus one. A successful iteration
$k < l_3$ with $-\lambda_k \le \epsilon$, $\|g_k\| > \epsilon$ and $\|g_{k+1}\| \le \epsilon$ lies
in neither set, and such iterations can alternate with those of $\mathcal{S}^\epsilon_\lambda$.
The next successful iteration $k' \le l_3$ after such a $k$ has $x_{k'} = x_{k+1}$, so
$\|g_{k'}\| \le \epsilon$ and therefore $-\lambda_{k'} > \epsilon$: it lies in
$\mathcal{S}^\epsilon_\lambda$. Hence $|\mathcal{S}_{l_3}| \le 2(1 + |\mathcal{S}^\epsilon_g| +
|\mathcal{S}^\epsilon_\lambda|) + 1$, which gives the constant $2(\kappa^s_S +
\kappa_{\mathrm{curv}}) + 3$. The printed constant is not established by the printed proof; no
counterexample to it is known, so it is not claimed to be false.

**Reading.** The source assumes nothing at $k = 0$, but the run terminates at $k = 0$ when (2.6)
fails there, for example when $g_0 = 0$ and $\lambda_0 \ge 0$; Corollaries 5.3 and 5.4 obtain
(2.6) at $k = 0$ from their assumptions at $k = 0$. Here (2.6) at $k = 0$ is assumed. Also
$\lambda_k$ is `Subproblem.leftmostOn (B k) (𝓛 k)`, as in `CartisGouldTointPartII.corollary_5_4_i`.

**Generalization.** As in `CartisGouldTointPartII.corollary_5_3_i`, AM.1 is not assumed.

The proof uses `Optimization.card_successSet_le_two_mul_add_one`, the real bounds behind
`CartisGouldTointPartII.corollary_5_3_i` and `CartisGouldTointPartII.corollary_5_4_i`, and
$\epsilon^{-3/2} \le \epsilon^{-3}$. -/
theorem corollary_5_5 {κθ : ℝ} (h : algorithm_4_1 f P κθ x s σ B) (hf : AssumptionAF3 f)
    {X : Set 𝔼} {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) {L C : ℝ}
    (h6 : AssumptionAF6 f x s L) (h4 : AssumptionAM4 f x s B C)
    {flow : ℝ} (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {σmin : ℝ}
    (h211 : eq_2_11 σmin σ) {𝓛 : ℕ → Submodule ℝ 𝔼}
    (hs𝓛 : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → s k ∈ 𝓛 k)
    (hmin : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) →
      IsMinOn (cubicModel f (x k) (B k) (σ k)) (𝓛 k) (s k)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (h0 : eq_2_6 f x s σ B 0) :
    ∃ l₃, IsFirstHit (fun j => max ‖gradient f (x (j + 1))‖
        (-Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1))) ≤ ε) l₃ ∧
      (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) l₃).card ≤
        ⌈kappaFsS P (f (x 0)) flow σmin (kappaG P κθ κH C L) (sigmaL0 P C L) * ε ^ (-3 : ℝ)⌉₊ ∧
      l₃ ≤ ⌈kappaFs P (f (x 0)) flow σmin (kappaG P κθ κH C L) C L * ε ^ (-3 : ℝ)⌉₊ := by
  have h2 := h.toAlgorithm_2_1
  have hbig : ∀ k, (∀ j < k, ¬ max ‖gradient f (x (j + 1))‖
      (-Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1))) ≤ ε) → ∀ i ≤ k,
      i = 0 ∨ ε < ‖gradient f (x i)‖ ∨ ε < -Subproblem.leftmostOn (B i) (𝓛 i) := fun _ =>
    forall_le_of_not_test
      (p := fun i => i = 0 ∨ ε < ‖gradient f (x i)‖ ∨ ε < -Subproblem.leftmostOn (B i) (𝓛 i))
      (t := fun j => max ‖gradient f (x (j + 1))‖
        (-Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1))) ≤ ε)
      (Or.inl rfl) fun _ hj => Or.inr (lt_max_iff.1 (not_le.1 hj))
  have hreach : ∀ k, (∀ j < k, ¬ max ‖gradient f (x (j + 1))‖
      (-Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1))) ≤ ε) →
      ∀ i ≤ k, eq_2_6 f x s σ B i := by
    intro k hk
    refine eq_2_6_of_forall (fun i hi hp => ?_) (hbig k hk)
    rcases hp with rfl | hg | hl
    · exact h0
    · exact eq_2_6_of_lt_norm_gradient h hε hi hg
    · exact eq_2_6_of_lt_neg_leftmostOn h hs𝓛 hmin hε hi hl
  obtain ⟨hgfin, hgle⟩ := corollary_5_3_real h hf hX hx h6 h4 hlow h211 hε
  obtain ⟨hlfin, hlle⟩ := corollary_5_4_real h hf h6 h4 hlow h211 hs𝓛 hmin hε
  set Sg := eq_2_16 f P x s σ B (fun k => min ‖gradient f (x k)‖ ‖gradient f (x (k + 1))‖) ε
  set Sl := eq_2_16 f P x s σ B (fun k => -Subproblem.leftmostOn (B k) (𝓛 k)) ε
  have hSs := kappaSs_nonneg h hX h6 h4 hlow h211
  have he1 : 1 ≤ ε ^ (-3 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by norm_num)
  have hee : ε ^ (-(3 / 2) : ℝ) ≤ ε ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by norm_num)
  have hu := kappaSu_nonneg h2 h211 C L
  have hcard : ∀ K, (∀ j < K, ¬ max ‖gradient f (x (j + 1))‖
      (-Subproblem.leftmostOn (B (j + 1)) (𝓛 (j + 1))) ≤ ε) →
      ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) K).card : ℝ) ≤
        kappaFsS P (f (x 0)) flow σmin (kappaG P κθ κH C L) (sigmaL0 P C L) *
          ε ^ (-3 : ℝ) := by
    intro K hK
    have hr := hreach K hK
    have hb := hbig K hK
    have h2c := card_successSet_le_two_mul_add_one
      (succ := fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k))
      (good := fun j => P.η₁ ≤ arcRatio f (B j) (σ j) (x j) (s j) ∧ (j = 0 ∨ j ∈ Sg ∪ Sl))
      (K := K) (fun j _ hj => hj.1)
      (corollary_5_5_next h2 hr fun i hi hi0 => (hb i hi).resolve_left hi0) K le_rfl
    have hsub : (↑(successSet (fun j => P.η₁ ≤ arcRatio f (B j) (σ j) (x j) (s j) ∧
        (j = 0 ∨ j ∈ Sg ∪ Sl)) K) : Set ℕ) ⊆ insert 0 (Sg ∪ Sl) := by
      intro j hj
      rw [Finset.mem_coe, mem_successSet] at hj
      exact hj.2.2
    have hG : (successSet (fun j => P.η₁ ≤ arcRatio f (B j) (σ j) (x j) (s j) ∧
        (j = 0 ∨ j ∈ Sg ∪ Sl)) K).card ≤ Sg.ncard + Sl.ncard + 1 := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub ((hgfin.union hlfin).insert 0)).trans
        ((Set.ncard_insert_le _ _).trans (by linarith [Set.ncard_union_le Sg Sl]))
    have hG' : ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) K).card : ℝ)
        ≤ 2 * ((Sg.ncard : ℝ) + Sl.ncard + 1) + 1 := by
      have := le_trans h2c (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hG) 1)
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_left hee hSs
    have hexp : kappaFsS P (f (x 0)) flow σmin (kappaG P κθ κH C L) (sigmaL0 P C L) *
        ε ^ (-3 : ℝ) =
        2 * (kappaSs P (f (x 0)) flow σmin (kappaG P κθ κH C L) * ε ^ (-3 : ℝ)) +
          2 * (kappaCurv P (f (x 0)) flow σmin (sigmaL0 P C L) * ε ^ (-3 : ℝ)) +
            3 * ε ^ (-3 : ℝ) := by
      rw [kappaFsS]
      ring
    linarith
  obtain ⟨l, hl, hc, hle⟩ := exists_isFirstHit_of_card_le h2 hf h6 h4 h211 hreach hcard
  refine ⟨l, hl, Nat.cast_le.1 (hc.trans (Nat.le_ceil _)),
    Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))⟩
  have := mul_nonneg hu (sub_nonneg.2 he1)
  have hexp : kappaFs P (f (x 0)) flow σmin (kappaG P κθ κH C L) C L * ε ^ (-3 : ℝ) =
      (1 + kappaSu P σmin C L) *
        (kappaFsS P (f (x 0)) flow σmin (kappaG P κθ κH C L) (sigmaL0 P C L) *
          ε ^ (-3 : ℝ)) + kappaSu P σmin C L * ε ^ (-3 : ℝ) := by
    rw [kappaFs]
    ring
  nlinarith

end CartisGouldTointPartII
