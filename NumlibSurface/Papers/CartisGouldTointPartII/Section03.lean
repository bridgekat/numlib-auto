/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.CartisGouldTointPartII.Section02

set_option linter.style.longLine false in
/-!
# Cartis, Gould and Toint, Part II, Section 3: An iteration complexity bound based on the Cauchy condition

This module formalizes §3 of [cartis2011adaptiveII]: if the steps of ARC satisfy only the Cauchy
condition (2.2), the approximate Hessians are bounded (AM.1) and the gradient is Lipschitz
continuous (AF.4), then ARC reaches $\|g_k\| \le \epsilon$ within $O(\epsilon^{-2})$ iterations.
Lemma 3.1 bounds the model decrease and the step length at a Cauchy step; it implies (2.7), which
the source states in §2. Lemma 3.2 shows that an iteration with
$\sqrt{\sigma_k\|g_k\|} > \kappa_{HB}$ is very successful, and Lemma 3.3 deduces that $\sigma_k$
stays below $\max(\sigma_0, \gamma_2\kappa_{HB}^2/\epsilon)$ while $\|g_k\| > \epsilon$. Corollary
3.4 combines them with Theorems 2.1 and 2.2: at most $\lceil\kappa^s_C\epsilon^{-2}\rceil$
successful and $\lceil\kappa_C\epsilon^{-2}\rceil$ iterations in all occur before
$\|g_{j_1+1}\| \le \epsilon$.

The single-iteration estimates are `Subproblem.regModel_le_of_isRegCauchyStep` and
`Subproblem.norm_le_of_regModel_nonpos` of `Numlib.Optimization.Subproblem.CauchyStep`
(Lemmas 2.1–2.2 of [cartis2011adaptiveI]), and `Optimization.lt_arcRatio_of_lipschitzOn_gradient`
and `Optimization.IsARCRun.sigma_le_of_norm_gradient_gt` of
`Numlib.Optimization.ModelBased.CubicRegularization`.

## Main definitions

* AM.1 (3.1), `CartisGouldTointPartII.AssumptionAM1`: $\|B_k\| \le \kappa_B$ for all $k$.
* AF.4 (3.2), `CartisGouldTointPartII.AssumptionAF4`: the gradient is $\kappa_H$-Lipschitz on an
  open convex set $X$, with $\kappa_H \ge 1$.
* (3.5), `CartisGouldTointPartII.kappaHB`: the constant
  $\kappa_{HB} = \frac{108\sqrt2}{1 - \eta_2}(\kappa_H + \kappa_B)$.
* (3.16), `CartisGouldTointPartII.alphaC` and `CartisGouldTointPartII.kappaCs`: the constants
  $\alpha_C$ and $\kappa^s_C$ of the bound on successful iterations.
* (3.18), `CartisGouldTointPartII.kappaCu` and `CartisGouldTointPartII.kappaC`: the constants
  $\kappa^u_C$ and $\kappa_C$ of the bound on all iterations.

## Main results

* Lemma 3.1(i), `CartisGouldTointPartII.lemma_3_1_i`: the Cauchy decrease (3.3).
* Lemma 3.1(ii), `CartisGouldTointPartII.lemma_3_1_ii`: the step bound (3.4).
* (2.7), `CartisGouldTointPartII.eq_2_7`: under the Cauchy condition, $g \ne 0$ implies
  $m(s) < f(x)$.
* Lemma 3.2, `CartisGouldTointPartII.lemma_3_2`: if $\sqrt{\sigma_k\|g_k\|} > \kappa_{HB}$, then
  iteration $k$ is very successful and $\sigma_{k+1} \le \sigma_k$.
* Lemma 3.3, `CartisGouldTointPartII.lemma_3_3`: while $\|g_k\| > \epsilon$, the run does not
  terminate and $\sigma_k \le \max(\sigma_0, \gamma_2\kappa_{HB}^2/\epsilon)$.
* Corollary 3.4, first part, `CartisGouldTointPartII.corollary_3_4_i`: at most
  $\lceil\kappa^s_C\epsilon^{-2}\rceil$ successful iterations occur while $\|g_k\| > \epsilon$.
* Corollary 3.4, second part, `CartisGouldTointPartII.corollary_3_4_ii`: the first $j_1$ with
  $\|g_{j_1+1}\| \le \epsilon$ exists and $j_1 \le \lceil\kappa_C\epsilon^{-2}\rceil$.

## Proof outline

For Corollary 3.4, Lemma 3.1(i), AM.1 and Lemma 3.3 give $f(x_k) - m_k(s_k) \ge \alpha_C\epsilon^2$
for $k \le j_1$ (3.20), and Theorem 2.2 bounds $|\mathcal{S}_{j_1}|$. Lemma 3.3 bounds $\sigma_k$
for $k \le j_1 + 1$ by $\bar\sigma = \max(\sigma_0, \gamma_2\kappa_{HB}^2)/\epsilon$, so the
corrected Theorem 2.1 and $\log(\bar\sigma/\sigma_0) \le \bar\sigma/\sigma_0$ bound
$|\mathcal{U}_{j_1}|$. The two real bounds add up to $j_1 + 1 \le \kappa_C\epsilon^{-2}$, which
also forces $j_1$ to exist.

## Deviations from the source

* **Lemmas 3.2, 3.3 and Corollary 3.4** (reading). AF.4 asks that the open convex set $X$ contain
  the iterates $x_k$; the proof of Lemma 3.2 uses the Lipschitz gradient on $[x_k, x_k + s_k]$,
  so the trial points $x_k + s_k$ are also assumed to lie in $X$.
* **Lemma 3.3** (generalization). The bound (3.13) also holds for $\sigma_{j+1}$, which the
  corrected Theorem 2.1 needs in Corollary 3.4.
* **Corollary 3.4** (reading). "$\{f(x_k)\}$ bounded below" is read as $f(x_k) \ge f_{\mathrm{low}}$
  at every reached iteration, and the first part is stated for every $j$ with $\|g_k\| > \epsilon$
  for all $k \le j$.
-/

open scoped RealInnerProductSpace
open Optimization

namespace CartisGouldTointPartII

variable {n : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Assumption AM.1** (3.1) of [cartis2011adaptiveII]. A sequence of linear operators $B_k$ on
$\mathbb{R}^n$ satisfies **AM.1** with $\kappa_B$ if $\kappa_B \ge 0$ and
$$\|B_k\| \le \kappa_B \quad \text{for all } k \ge 0.$$

The norm is the operator norm, which is the $\ell_2$ matrix norm of the source. -/
def AssumptionAM1 (B : ℕ → 𝔼 →L[ℝ] 𝔼) (κB : ℝ) : Prop := 0 ≤ κB ∧ ∀ k, ‖B k‖ ≤ κB

/-- Under AM.1 of [cartis2011adaptiveII] with $\kappa_B$, the constant satisfies
$\kappa_B \ge 0$. -/
theorem AssumptionAM1.nonneg {B : ℕ → 𝔼 →L[ℝ] 𝔼} {κB : ℝ} (h : AssumptionAM1 B κB) : 0 ≤ κB :=
  h.1

/-- Under AM.1 of [cartis2011adaptiveII] with $\kappa_B$, $\|B_k\| \le \kappa_B$ for all $k$. -/
theorem AssumptionAM1.norm_le {B : ℕ → 𝔼 →L[ℝ] 𝔼} {κB : ℝ} (h : AssumptionAM1 B κB) (k : ℕ) :
    ‖B k‖ ≤ κB :=
  h.2 k

/-- **Assumption AF.4** (3.2) of [cartis2011adaptiveII]. A function
$f : \mathbb{R}^n \to \mathbb{R}$ satisfies **AF.4** on $X \subseteq \mathbb{R}^n$ with $\kappa_H$
if $X$ is open and convex, $\kappa_H \ge 1$, and
$$\|g(x) - g(y)\| \le \kappa_H\|x - y\| \quad \text{for all } x, y \in X,$$
where $g = \nabla f$.

The source also requires that $X$ contain all iterates; this is the separate hypothesis
`∀ k, x k ∈ X` of the results, together with `∀ k, x k + s k ∈ X` where the trial points are
needed. -/
def AssumptionAF4 (f : 𝔼 → ℝ) (X : Set 𝔼) (κH : ℝ) : Prop :=
  IsOpen X ∧ Convex ℝ X ∧ 1 ≤ κH ∧
    ∀ x ∈ X, ∀ y ∈ X, ‖gradient f x - gradient f y‖ ≤ κH * ‖x - y‖

section AssumptionAF4

variable {f : 𝔼 → ℝ} {X : Set 𝔼} {κH : ℝ}

/-- Under AF.4 of [cartis2011adaptiveII] on $X$, the set $X$ is open. -/
theorem AssumptionAF4.isOpen (h : AssumptionAF4 f X κH) : IsOpen X := h.1

/-- Under AF.4 of [cartis2011adaptiveII] on $X$, the set $X$ is convex. -/
theorem AssumptionAF4.convex (h : AssumptionAF4 f X κH) : Convex ℝ X := h.2.1

/-- Under AF.4 of [cartis2011adaptiveII] with $\kappa_H$, the constant satisfies
$\kappa_H \ge 1$. -/
theorem AssumptionAF4.one_le (h : AssumptionAF4 f X κH) : 1 ≤ κH := h.2.2.1

/-- Under AF.4 of [cartis2011adaptiveII] on $X$ with $\kappa_H$,
$\|\nabla f(x) - \nabla f(y)\| \le \kappa_H\|x - y\|$ for all $x, y \in X$. -/
theorem AssumptionAF4.lipschitz (h : AssumptionAF4 f X κH) :
    ∀ x ∈ X, ∀ y ∈ X, ‖gradient f x - gradient f y‖ ≤ κH * ‖x - y‖ :=
  h.2.2.2

end AssumptionAF4

variable {f : 𝔼 → ℝ} {P : ARCParams} {x s : ℕ → 𝔼} {σ : ℕ → ℝ} {B : ℕ → 𝔼 →L[ℝ] 𝔼}

/-- **Lemma 3.1(i)** of [cartis2011adaptiveII] (Lemma 2.1 of [cartis2011adaptiveI]). Let
$f : \mathbb{R}^n \to \mathbb{R}$, $x_k \in \mathbb{R}^n$, $B_k$ a linear operator on
$\mathbb{R}^n$ and $\sigma_k > 0$, and let the step $s_k$ satisfy the Cauchy condition (2.2). Then,
with $g_k = \nabla f(x_k)$ and $m_k$ the cubic model (1.2),
$$f(x_k) - m_k(s_k) \ge \frac{\|g_k\|}{6\sqrt2}\min\Bigl[\frac{\|g_k\|}{1 + \|B_k\|},
  \frac12\sqrt{\frac{\|g_k\|}{\sigma_k}}\Bigr]. \quad (3.3)$$

The statement is about a single iteration; it applies at every reached iteration of a run of
Algorithm 2.1 by `CartisGouldTointPartII.algorithm_2_1.cauchyCondition`. The proof specializes
`Subproblem.regModel_le_of_isRegCauchyStep`. -/
theorem lemma_3_1_i {xk sk : 𝔼} {Bk : 𝔼 →L[ℝ] 𝔼} {σk : ℝ} (hσ : 0 < σk)
    (h : cauchyCondition f xk Bk σk sk) :
    ‖gradient f xk‖ / (6 * √2) *
        min (‖gradient f xk‖ / (1 + ‖Bk‖)) (1 / 2 * √(‖gradient f xk‖ / σk)) ≤
      f xk - cubicModel f xk Bk σk sk := by
  obtain ⟨sC, hC, hs⟩ := cauchyCondition_iff.1 h
  have := Subproblem.regModel_le_of_isRegCauchyStep hσ hC hs
  rw [cubicModel_eq_add_regModel]
  linarith

/-- **Lemma 3.1(ii)** of [cartis2011adaptiveII] (Lemma 2.2 of [cartis2011adaptiveI]). Let
$f : \mathbb{R}^n \to \mathbb{R}$, $x_k \in \mathbb{R}^n$, $B_k$ a linear operator on
$\mathbb{R}^n$ with $\|B_k\| \le \kappa_B$ (AM.1 at this iteration) and $\sigma_k > 0$, and let the
step $s_k$ satisfy the Cauchy condition (2.2). Then
$$\|s_k\| \le \frac{3}{\sigma_k}\max\bigl(\kappa_B, \sqrt{\sigma_k\|g_k\|}\bigr). \quad (3.4)$$

The proof specializes `Subproblem.norm_le_of_regModel_nonpos`. -/
theorem lemma_3_1_ii {xk sk : 𝔼} {Bk : 𝔼 →L[ℝ] 𝔼} {σk κB : ℝ} (hσ : 0 < σk)
    (h : cauchyCondition f xk Bk σk sk) (hB : ‖Bk‖ ≤ κB) :
    ‖sk‖ ≤ 3 / σk * max κB √(σk * ‖gradient f xk‖) := by
  obtain ⟨sC, hC, hs⟩ := cauchyCondition_iff.1 h
  have h0 := hs.trans (Subproblem.regModel_nonpos_of_isRegCauchyStep hC (by norm_num))
  exact (Subproblem.norm_le_of_regModel_nonpos hσ h0).trans
    (mul_le_mul_of_nonneg_left (max_le_max hB le_rfl) (by positivity))

/-- **Equation (2.7)** of [cartis2011adaptiveII]. Let $f : \mathbb{R}^n \to \mathbb{R}$,
$x_k \in \mathbb{R}^n$, $B_k$ a linear operator on $\mathbb{R}^n$ and $\sigma_k > 0$, and let the
step $s_k$ satisfy the Cauchy condition (2.2). Then
$$g_k \ne 0 \implies m_k(s_k) < f(x_k).$$

The source states (2.7) in §2 as a consequence of Lemma 3.1; the proof specializes
`Subproblem.regModel_lt_zero_of_isRegCauchyStep`, which rests on Lemma 3.1(i). For
runs, see `CartisGouldTointPartII.algorithm_2_1.eq_2_6_of_gradient_ne_zero`. -/
theorem eq_2_7 {xk sk : 𝔼} {Bk : 𝔼 →L[ℝ] 𝔼} {σk : ℝ} (hσ : 0 < σk)
    (h : cauchyCondition f xk Bk σk sk) (hg : gradient f xk ≠ 0) :
    cubicModel f xk Bk σk sk < f xk := by
  obtain ⟨sC, hC, hs⟩ := cauchyCondition_iff.1 h
  have := Subproblem.regModel_lt_zero_of_isRegCauchyStep hσ hg hC hs
  rw [cubicModel_eq_add_regModel]
  linarith

/-- In a run of Algorithm 2.1 of [cartis2011adaptiveII], (2.6) holds at every reached iteration $k$
with $g_k \ne 0$; so the run does not terminate at a reached iteration with $g_k \ne 0$. -/
theorem algorithm_2_1.eq_2_6_of_gradient_ne_zero (h : algorithm_2_1 f P x s σ B) {k : ℕ}
    (hk : ∀ j < k, CartisGouldTointPartII.eq_2_6 f x s σ B j) (hg : gradient f (x k) ≠ 0) :
    CartisGouldTointPartII.eq_2_6 f x s σ B k :=
  CartisGouldTointPartII.eq_2_7 (h.sigma_pos hk k le_rfl) (h.cauchyCondition hk) hg

/-- **Equation (3.5)** of [cartis2011adaptiveII]. For the constants $P$ of ARC and
$\kappa_H, \kappa_B \in \mathbb{R}$, the constant $\kappa_{HB}$ is
$$\kappa_{HB} = \frac{108\sqrt2}{1 - \eta_2}(\kappa_H + \kappa_B).$$ -/
noncomputable def kappaHB (P : ARCParams) (κH κB : ℝ) : ℝ := 108 * √2 / (1 - P.η₂) * (κH + κB)

/-- The constant (3.5) of [cartis2011adaptiveII] is
$\kappa_{HB} = \frac{108\sqrt2}{1 - \eta_2}(\kappa_H + \kappa_B)$, by definition. -/
theorem kappaHB_def (P : ARCParams) (κH κB : ℝ) :
    kappaHB P κH κB = 108 * √2 / (1 - P.η₂) * (κH + κB) := rfl

/-- The constant $\kappa_{HB}$ of (3.5) of [cartis2011adaptiveII] is nonnegative when
$\kappa_H + \kappa_B \ge 0$. -/
theorem kappaHB_nonneg (P : ARCParams) {κH κB : ℝ} (hκ : 0 ≤ κH + κB) : 0 ≤ kappaHB P κH κB :=
  mul_nonneg (div_nonneg (by positivity) (by linarith [P.η₂_lt_one])) hκ

/-- **Lemma 3.2** of [cartis2011adaptiveII]. Let $x_k, s_k, \sigma_k, B_k$ be a run of ARC
(Algorithm 2.1) for $f : \mathbb{R}^n \to \mathbb{R}$, let $f$ satisfy AF.1 and AF.4 on $X$ with
$\kappa_H$, with $x_k \in X$ and $x_k + s_k \in X$ for all $k$, and let $B_k$ satisfy AM.1 with
$\kappa_B$. Let $k$ be a reached iteration ((2.6) holds at all $j < k$) with
$$\sqrt{\sigma_k\|g_k\|} > \kappa_{HB} = \frac{108\sqrt2}{1 - \eta_2}(\kappa_H + \kappa_B).
  \quad (3.5)$$
Then (2.6) holds at $k$, iteration $k$ is very successful ($\rho_k > \eta_2$), and
$$\sigma_{k+1} \le \sigma_k. \quad (3.6)$$

**Reading.** The source assumes AF.4 on an open convex set containing the iterates; its proof
applies the mean value theorem on $[x_k, x_k + s_k]$, so the trial points $x_k + s_k$ are also
assumed to lie in $X$. The source leaves implicit that $k$ is an iteration of the run, which is
the hypothesis that $k$ is reached; the conclusion that (2.6) holds at $k$ is part of its proof.

The ratio $\rho_k$ is `Optimization.arcRatio f (B k) (σ k) (x k) (s k)`. The proof specializes
`Optimization.lt_arcRatio_of_lipschitzOn_gradient`. -/
theorem lemma_3_2 (h : algorithm_2_1 f P x s σ B) (hf : AssumptionAF1 f) {X : Set 𝔼} {κH : ℝ}
    (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) (hxs : ∀ k, x k + s k ∈ X) {κB : ℝ}
    (hB : AssumptionAM1 B κB) {k : ℕ} (hk : ∀ j < k, eq_2_6 f x s σ B j)
    (hbig : kappaHB P κH κB < √(σ k * ‖gradient f (x k)‖)) :
    eq_2_6 f x s σ B k ∧ P.η₂ < arcRatio f (B k) (σ k) (x k) (s k) ∧ σ (k + 1) ≤ σ k := by
  have hσ : 0 < σ k := h.sigma_pos hk k le_rfl
  obtain ⟨sC, hC, hs⟩ := cauchyCondition_iff.1 (h.cauchyCondition hk)
  obtain ⟨h1, h2⟩ := lt_arcRatio_of_lipschitzOn_gradient hX.convex
    (fun y _ => hf.differentiable y) hX.lipschitz hX.one_le (hx k) (hxs k)
    (hB.norm_le k) hσ P.η₂_pos.le P.η₂_lt_one hC hs hbig
  have h26 : eq_2_6 f x s σ B k := eq_2_6_iff.2 h1
  have hall : ∀ j ≤ k, eq_2_6 f x s σ B j := fun j hj =>
    (lt_or_eq_of_le hj).elim (hk j) fun e => e ▸ h26
  exact ⟨h26, h2, ((h.arcUpdate hall).very_successful h2).2⟩

/-- **Lemma 3.3** of [cartis2011adaptiveII]. Let $x_k, s_k, \sigma_k, B_k$ be a run of ARC
(Algorithm 2.1) for $f : \mathbb{R}^n \to \mathbb{R}$, let $f$ satisfy AF.1 and AF.4 on $X$ with
$\kappa_H$, with $x_k \in X$ and $x_k + s_k \in X$ for all $k$, and let $B_k$ satisfy AM.1 with
$\kappa_B$. Let $\epsilon > 0$, $j \in \mathbb{N}$ and $\|g_k\| > \epsilon$ for all $k \le j$.
Then (2.6) holds at all $k \le j$, and
$$\sigma_k \le \max\Bigl(\sigma_0, \frac{\gamma_2}{\epsilon}\kappa_{HB}^2\Bigr)
  \quad \text{for all } k \le j + 1. \quad (3.13)$$

**Reading.** As in `CartisGouldTointPartII.lemma_3_2`, the trial points $x_k + s_k$ are also
assumed to lie in $X$. The case $j = \infty$ of the source is the statement for every $j$.

**Generalization.** The source states (3.13) for $k \le j$; its proof also bounds
$\sigma_{j+1}$, which the corrected Theorem 2.1 needs in Corollary 3.4.

The proof specializes `Optimization.IsARCRun.sigma_le_of_norm_gradient_gt`. -/
theorem lemma_3_3 (h : algorithm_2_1 f P x s σ B) (hf : AssumptionAF1 f) {X : Set 𝔼} {κH : ℝ}
    (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) (hxs : ∀ k, x k + s k ∈ X) {κB : ℝ}
    (hB : AssumptionAM1 B κB) {ε : ℝ} (hε : 0 < ε) {j : ℕ}
    (hg : ∀ k ≤ j, ε < ‖gradient f (x k)‖) :
    (∀ k ≤ j, eq_2_6 f x s σ B k) ∧
      ∀ k ≤ j + 1, σ k ≤ max P.σ₀ (P.γ₂ / ε * kappaHB P κH κB ^ 2) := by
  obtain ⟨h1, h2⟩ := IsARCRun.sigma_le_of_norm_gradient_gt h
    (fun k hk => cauchyCondition_iff.1 hk) hX.convex (fun y _ => hf.differentiable y)
    hX.lipschitz hX.one_le (fun k _ => hx k) (fun k _ => hxs k) (fun k _ => hB.norm_le k) hε hg
  refine ⟨fun k hk => eq_2_6_iff.2 (h1 k hk), fun k hk => (h2 k hk).trans (le_of_eq ?_)⟩
  rw [← kappaHB_def, div_mul_eq_mul_div, mul_div_assoc]

/-- **Equation (3.16)** of [cartis2011adaptiveII], the constant $\alpha_C$. For the constants $P$
of ARC and $\kappa_H, \kappa_B \in \mathbb{R}$,
$$\alpha_C = \Bigl[6\sqrt2\max\bigl(1 + \kappa_B,
  2\max(\sqrt{\sigma_0}, \kappa_{HB}\sqrt{\gamma_2})\bigr)\Bigr]^{-1},$$
with $\kappa_{HB}$ of (3.5). -/
noncomputable def alphaC (P : ARCParams) (κH κB : ℝ) : ℝ :=
  (6 * √2 * max (1 + κB) (2 * max (√P.σ₀) (kappaHB P κH κB * √P.γ₂)))⁻¹

/-- The constant $\alpha_C$ of (3.16) of [cartis2011adaptiveII] is positive. -/
theorem alphaC_pos (P : ARCParams) (κH κB : ℝ) : 0 < alphaC P κH κB :=
  inv_pos.2 (mul_pos (by positivity)
    (lt_max_of_lt_right (mul_pos two_pos (lt_max_of_lt_left (Real.sqrt_pos.2 P.σ₀_pos)))))

/-- The elementary inequality behind (3.20) of [cartis2011adaptiveII]. Let $0 < \epsilon \le 1$,
$g > \epsilon$, $0 \le b \le \kappa_B$, $\sigma, \sigma_0 > 0$, $\gamma_2, \kappa \ge 0$ and
$\sigma \le \max(\sigma_0, \gamma_2\kappa^2/\epsilon)$. Then
$$\frac{\epsilon^2}{6\sqrt2\max(1 + \kappa_B, 2\max(\sqrt{\sigma_0}, \kappa\sqrt{\gamma_2}))}
  \le \frac{g}{6\sqrt2}\min\Bigl(\frac{g}{1 + b}, \frac12\sqrt{\frac{g}{\sigma}}\Bigr).$$ -/
theorem alphaC_mul_sq_le {g b κB σ σ₀ γ₂ κ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hg : ε < g)
    (hb0 : 0 ≤ b) (hb : b ≤ κB) (hσ : 0 < σ) (hσ₀ : 0 < σ₀) (hγ₂ : 0 ≤ γ₂) (hκ : 0 ≤ κ)
    (hσle : σ ≤ max σ₀ (γ₂ / ε * κ ^ 2)) :
    (6 * √2 * max (1 + κB) (2 * max √σ₀ (κ * √γ₂)))⁻¹ * ε ^ 2 ≤
      g / (6 * √2) * min (g / (1 + b)) (1 / 2 * √(g / σ)) := by
  set m := max √σ₀ (κ * √γ₂)
  set D := max (1 + κB) (2 * m)
  have hm : 0 < m := lt_max_of_lt_left (Real.sqrt_pos.2 hσ₀)
  have hD : 2 * m ≤ D := le_max_right _ _
  have hD1 : 1 + b ≤ D := (by linarith : 1 + b ≤ 1 + κB).trans (le_max_left _ _)
  have hDpos : 0 < D := by linarith
  have hs2 : 0 < 6 * √2 := by positivity
  have hm2 : σ * ε ≤ m ^ 2 := by
    have h1 : σ₀ ≤ m ^ 2 :=
      calc σ₀ = √σ₀ ^ 2 := (Real.sq_sqrt hσ₀.le).symm
        _ ≤ m ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
    have h2 : γ₂ * κ ^ 2 ≤ m ^ 2 :=
      calc γ₂ * κ ^ 2 = (κ * √γ₂) ^ 2 := by rw [mul_pow, Real.sq_sqrt hγ₂]; ring
        _ ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    rcases le_max_iff.1 hσle with h | h
    · nlinarith
    · calc σ * ε ≤ γ₂ / ε * κ ^ 2 * ε := mul_le_mul_of_nonneg_right h hε.le
        _ = γ₂ * κ ^ 2 := by field_simp
        _ ≤ m ^ 2 := h2
  have hsq : ε / m ≤ √(g / σ) := by
    rw [Real.le_sqrt (by positivity) (div_nonneg (by linarith) hσ.le), div_pow,
      div_le_div_iff₀ (by positivity) hσ]
    nlinarith [mul_le_mul_of_nonneg_left hm2 hε.le,
      mul_le_mul_of_nonneg_right hg.le (sq_nonneg m)]
  have hmin : ε / D ≤ min (g / (1 + b)) (1 / 2 * √(g / σ)) := by
    refine le_min ?_ ?_
    · calc ε / D ≤ ε / (1 + b) := div_le_div_of_nonneg_left hε.le (by linarith) hD1
        _ ≤ g / (1 + b) := div_le_div_of_nonneg_right hg.le (by linarith)
    · calc ε / D ≤ ε / (2 * m) := div_le_div_of_nonneg_left hε.le (by positivity) hD
        _ = 1 / 2 * (ε / m) := by field_simp
        _ ≤ 1 / 2 * √(g / σ) := by linarith
  calc (6 * √2 * D)⁻¹ * ε ^ 2 = ε / (6 * √2) * (ε / D) := by field_simp
    _ ≤ g / (6 * √2) * min (g / (1 + b)) (1 / 2 * √(g / σ)) :=
      mul_le_mul (div_le_div_of_nonneg_right hg.le hs2.le) hmin (by positivity)
        (div_pos (hε.trans hg) hs2).le

/-- **Equation (3.16)** of [cartis2011adaptiveII], the constant $\kappa^s_C$. For the constants
$P$ of ARC, $\kappa_H, \kappa_B \in \mathbb{R}$, $f_0 = f(x_0)$ and $f_{\mathrm{low}}$,
$$\kappa^s_C = \frac{f_0 - f_{\mathrm{low}}}{\eta_1\alpha_C}.$$
The bound (3.15) on the successful iterations is $L^s_1 = \lceil\kappa^s_C\epsilon^{-2}\rceil$. -/
noncomputable def kappaCs (P : ARCParams) (κH κB f₀ flow : ℝ) : ℝ :=
  (f₀ - flow) / (P.η₁ * alphaC P κH κB)

/-- **Equation (3.18)** of [cartis2011adaptiveII], the constant $\kappa^u_C$. For the constants
$P$ of ARC and $\kappa_H, \kappa_B \in \mathbb{R}$,
$$\kappa^u_C = \frac{1}{\log\gamma_1}\max\Bigl(1, \frac{\gamma_2\kappa_{HB}^2}{\sigma_0}\Bigr).$$ -/
noncomputable def kappaCu (P : ARCParams) (κH κB : ℝ) : ℝ :=
  max 1 (P.γ₂ * kappaHB P κH κB ^ 2 / P.σ₀) / Real.log P.γ₁

/-- **Equation (3.18)** of [cartis2011adaptiveII], the constant $\kappa_C$. For the constants $P$
of ARC, $\kappa_H, \kappa_B, \gamma_3 \in \mathbb{R}$, $f_0 = f(x_0)$ and $f_{\mathrm{low}}$,
$$\kappa_C = \Bigl(1 - \frac{\log\gamma_3}{\log\gamma_1}\Bigr)\kappa^s_C + \kappa^u_C.$$
The bound (3.17) on all iterations is $L_1 = \lceil\kappa_C\epsilon^{-2}\rceil$. -/
noncomputable def kappaC (P : ARCParams) (κH κB γ₃ f₀ flow : ℝ) : ℝ :=
  (1 - Real.log γ₃ / Real.log P.γ₁) * kappaCs P κH κB f₀ flow + kappaCu P κH κB

/-- Corollary 3.4 of [cartis2011adaptiveII], first part, without the ceiling: under the hypotheses
of `CartisGouldTointPartII.corollary_3_4_i`,
$|\mathcal{S}_j| \le \kappa^s_C\epsilon^{-2}$. -/
theorem corollary_3_4_i_real (h : algorithm_2_1 f P x s σ B) (hf : AssumptionAF1 f) {X : Set 𝔼}
    {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) (hxs : ∀ k, x k + s k ∈ X)
    {κB : ℝ} (hB : AssumptionAM1 B κB) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {j : ℕ} (hg : ∀ k ≤ j, ε < ‖gradient f (x k)‖) :
    ((successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) j).card : ℝ) ≤
      kappaCs P κH κB (f (x 0)) flow * ε ^ (-2 : ℝ) := by
  obtain ⟨h1, h2⟩ := lemma_3_3 h hf hX hx hxs hB hε hg
  have hpos := h.sigma_pos (K := j) fun i hi => h1 i hi.le
  have hκ : 0 ≤ kappaHB P κH κB := kappaHB_nonneg P (by linarith [hX.one_le, hB.nonneg])
  have hγ₂ : 0 ≤ P.γ₂ := by linarith [P.one_lt_γ₁, P.γ₁_le_γ₂]
  have key := (theorem_2_2_real h hlow hε (fun k => ‖gradient f (x k)‖) (alphaC_pos P κH κB)
    (p := 2) (So := ↑(successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) j))
    (fun k hk => ?_) (fun k hk => ?_)).2
  · rwa [Set.ncard_coe_finset] at key
  · rw [Finset.mem_coe, mem_successSet] at hk
    exact ⟨⟨fun i hi => h1 i (hi.trans hk.1), hk.2⟩, hg k hk.1⟩
  · rw [Finset.mem_coe, mem_successSet] at hk
    rw [Real.rpow_two]
    exact (alphaC_mul_sq_le hε hε1 (hg k hk.1) (norm_nonneg _) (hB.norm_le k) (hpos k hk.1) P.σ₀_pos
      hγ₂ hκ (h2 k (by omega))).trans
      (lemma_3_1_i (hpos k hk.1) (h.cauchyCondition fun i hi => h1 i (by omega)))

/-- **Corollary 3.4** of [cartis2011adaptiveII], first part. Let $x_k, s_k, \sigma_k, B_k$ be a
run of ARC (Algorithm 2.1) for $f : \mathbb{R}^n \to \mathbb{R}$, let $f$ satisfy AF.1 and AF.4 on
$X$ with $\kappa_H$, with $x_k \in X$ and $x_k + s_k \in X$ for all $k$, let $B_k$ satisfy AM.1
with $\kappa_B$, and let $f(x_k) \ge f_{\mathrm{low}}$ at every reached iteration. Let
$\epsilon \in (0, 1]$ and $j \in \mathbb{N}$ with $\|g_k\| > \epsilon$ for all $k \le j$ (the first
half of (3.19)). Then the
number of successful iterations up to $j$ satisfies
$$|\mathcal{S}_j| \le L^s_1 = \lceil\kappa^s_C\epsilon^{-2}\rceil. \quad (3.15)$$

**Reading.** The source states the bound for $j = j_1$, the iteration before the first iterate
with $\|g_{j_1+1}\| \le \epsilon$; here it holds for every $j$ with (3.19), which includes $j_1$.
The trial points $x_k + s_k$ are assumed to lie in $X$, as in `CartisGouldTointPartII.lemma_3_2`,
and $f(x_k) \ge f_{\mathrm{low}}$ is assumed at the reached iterations only.

The set $\mathcal{S}_j$ is `Optimization.successSet` of
`fun k => P.η₁ ≤ Optimization.arcRatio f (B k) (σ k) (x k) (s k)` at $j$, and the power is
`Real.rpow`. The proof applies `CartisGouldTointPartII.theorem_2_2` with $F_k = \|g_k\|$,
$\mathcal{S}_o = \mathcal{S}_j$, $\alpha = \alpha_C$ and $p = 2$. -/
theorem corollary_3_4_i (h : algorithm_2_1 f P x s σ B) (hf : AssumptionAF1 f) {X : Set 𝔼}
    {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) (hxs : ∀ k, x k + s k ∈ X)
    {κB : ℝ} (hB : AssumptionAM1 B κB) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {j : ℕ} (hg : ∀ k ≤ j, ε < ‖gradient f (x k)‖) :
    (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) j).card ≤
      ⌈kappaCs P κH κB (f (x 0)) flow * ε ^ (-2 : ℝ)⌉₊ := by
  exact_mod_cast (corollary_3_4_i_real h hf hX hx hxs hB hlow hε hε1 hg).trans (Nat.le_ceil _)

/-- The counting step of the proof of Corollary 3.4 of [cartis2011adaptiveII], second part. Under
the hypotheses of `CartisGouldTointPartII.corollary_3_4_i` and (2.10) with $\gamma_3$,
$$j + 1 = |\mathcal{S}_j| + |\mathcal{U}_j| \le \kappa_C\epsilon^{-2}.$$ -/
theorem succ_le_kappaC_mul (h : algorithm_2_1 f P x s σ B) (hf : AssumptionAF1 f) {X : Set 𝔼}
    {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) (hxs : ∀ k, x k + s k ∈ X)
    {κB : ℝ} (hB : AssumptionAM1 B κB) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {γ₃ : ℝ} (h210 : eq_2_10 f P x s σ B γ₃) {j : ℕ}
    (hg : ∀ k ≤ j, ε < ‖gradient f (x k)‖) :
    (j + 1 : ℝ) ≤ kappaC P κH κB γ₃ (f (x 0)) flow * ε ^ (-2 : ℝ) := by
  obtain ⟨h1, h2⟩ := lemma_3_3 h hf hX hx hxs hB hε hg
  obtain ⟨hγ₃, hγ₃1, h210'⟩ := h210
  set K := kappaHB P κH κB
  set M := max P.σ₀ (P.γ₂ * K ^ 2)
  have hσ₀ := P.σ₀_pos
  have hM : 0 < M := lt_max_of_lt_left hσ₀
  have hlogγ₁ : 0 < Real.log P.γ₁ := Real.log_pos P.one_lt_γ₁
  have hmax : σ (j + 1) ≤ M / ε := by
    refine (h2 (j + 1) le_rfl).trans (max_le ?_ ?_)
    · exact (le_div_self hσ₀.le hε hε1).trans (div_le_div_of_nonneg_right (le_max_left _ _) hε.le)
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hε.le
  have hU := theorem_2_1_of_le_succ_real P h.isARCRun.sigma_zero hγ₃ hγ₃1
    (fun k hk => h.arcUpdate fun i hi => h1 i (hi.trans hk))
    (fun k hk => h210' k fun i hi => h1 i (hi.trans hk)) hmax
  have hS := corollary_3_4_i_real h hf hX hx hxs hB hlow hε hε1 hg
  have hsum := card_successSet_add_card_failureSet
    (succ := fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) (k := j)
  have hsum' : (j + 1 : ℝ) =
      (successSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) j).card +
        (failureSet (fun k => P.η₁ ≤ arcRatio f (B k) (σ k) (x k) (s k)) j).card := by
    exact_mod_cast hsum.symm
  have he : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_two]
  have hlog : Real.log (M / ε / P.σ₀) / Real.log P.γ₁ ≤ kappaCu P κH κB * ε ^ (-2 : ℝ) := by
    have e0 : max 1 (P.γ₂ * K ^ 2 / P.σ₀) = M / P.σ₀ := by
      rw [← max_div_div_right hσ₀.le, div_self hσ₀.ne']
    have hy : 0 < M / ε / P.σ₀ := by positivity
    have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 two_ne_zero
    have h3 : Real.log (M / ε / P.σ₀) ≤ M / P.σ₀ / ε ^ 2 := by
      calc Real.log (M / ε / P.σ₀) ≤ M / ε / P.σ₀ := by
            linarith [Real.log_le_sub_one_of_pos hy]
        _ = M / P.σ₀ / ε := div_right_comm _ _ _
        _ ≤ M / P.σ₀ / ε ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hε2
    calc Real.log (M / ε / P.σ₀) / Real.log P.γ₁ ≤ M / P.σ₀ / ε ^ 2 / Real.log P.γ₁ :=
          div_le_div_of_nonneg_right h3 hlogγ₁.le
      _ = kappaCu P κH κB * ε ^ (-2 : ℝ) := by
        rw [he, kappaCu, e0]
        ring
  have ha : Real.log γ₃ / Real.log P.γ₁ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hγ₃.le hγ₃1) hlogγ₁.le
  have hk : kappaC P κH κB γ₃ (f (x 0)) flow * ε ^ (-2 : ℝ) =
      (1 - Real.log γ₃ / Real.log P.γ₁) * (kappaCs P κH κB (f (x 0)) flow * ε ^ (-2 : ℝ)) +
        kappaCu P κH κB * ε ^ (-2 : ℝ) := by
    rw [kappaC]
    ring
  nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 1 - Real.log γ₃ / Real.log P.γ₁)]

/-- **Corollary 3.4** of [cartis2011adaptiveII], second part. Let $x_k, s_k, \sigma_k, B_k$ be a
run of ARC (Algorithm 2.1) for $f : \mathbb{R}^n \to \mathbb{R}$, let $f$ satisfy AF.1 and AF.4 on
$X$ with $\kappa_H$, with $x_k \in X$ and $x_k + s_k \in X$ for all $k$, let $B_k$ satisfy AM.1
with $\kappa_B$, and let $f(x_k) \ge f_{\mathrm{low}}$ at every reached iteration. Let
$\epsilon \in (0, 1]$ with $\|g_0\| > \epsilon$, and let (2.10) hold with $\gamma_3$. Then there is
a first iteration $j_1$ with $\|g_{j_1+1}\| \le \epsilon$, and
$$j_1 \le L_1 = \lceil\kappa_C\epsilon^{-2}\rceil. \quad (3.17)$$
So ARC takes at most $L_1$ iterations and function evaluations before $\|g_{j_1+1}\| \le \epsilon$.

**Reading.** The source allows $j_1 = \infty$ and then shows $j_1 \le L_1$; here the existence of
$j_1$ is part of the conclusion. The trial points $x_k + s_k$ are assumed to lie in $X$, as in
`CartisGouldTointPartII.lemma_3_2`, and $f(x_k) \ge f_{\mathrm{low}}$ is assumed at the reached
iterations only.

"First iteration" is `Optimization.IsFirstHit` of the test $\|g_{j+1}\| \le \epsilon$. The proof
adds the real bounds of `CartisGouldTointPartII.corollary_3_4_i_real` and
`CartisGouldTointPartII.theorem_2_1_of_le_succ_real` with
$\bar\sigma = \max(\sigma_0, \gamma_2\kappa_{HB}^2)/\epsilon$, instead of the ceilings (3.15) and
(3.22) of the source. -/
theorem corollary_3_4_ii (h : algorithm_2_1 f P x s σ B) (hf : AssumptionAF1 f) {X : Set 𝔼}
    {κH : ℝ} (hX : AssumptionAF4 f X κH) (hx : ∀ k, x k ∈ X) (hxs : ∀ k, x k + s k ∈ X)
    {κB : ℝ} (hB : AssumptionAM1 B κB) {flow : ℝ}
    (hlow : ∀ k, (∀ j < k, eq_2_6 f x s σ B j) → flow ≤ f (x k)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hg0 : ε < ‖gradient f (x 0)‖) {γ₃ : ℝ} (h210 : eq_2_10 f P x s σ B γ₃) :
    ∃ j₁, IsFirstHit (fun j => ‖gradient f (x (j + 1))‖ ≤ ε) j₁ ∧
      j₁ ≤ ⌈kappaC P κH κB γ₃ (f (x 0)) flow * ε ^ (-2 : ℝ)⌉₊ := by
  have key := fun j => succ_le_kappaC_mul h hf hX hx hxs hB hlow hε hε1 h210 (j := j)
  have hex : ∃ j, ‖gradient f (x (j + 1))‖ ≤ ε := by
    by_contra hne
    push Not at hne
    have h1 := key ⌈kappaC P κH κB γ₃ (f (x 0)) flow * ε ^ (-2 : ℝ)⌉₊ fun k _ => by
      cases k with
      | zero => exact hg0
      | succ i => exact hne i
    have h2 := Nat.le_ceil (kappaC P κH κB γ₃ (f (x 0)) flow * ε ^ (-2 : ℝ))
    linarith
  obtain ⟨j₁, hj₁⟩ := exists_isFirstHit (p := fun j => ‖gradient f (x (j + 1))‖ ≤ ε) hex
  refine ⟨j₁, hj₁, ?_⟩
  have h1 := key j₁ fun k hk => by
    cases k with
    | zero => exact hg0
    | succ i => exact not_le.1 (hj₁.not_test_of_lt (by omega))
  have h2 : (j₁ : ℝ) ≤ kappaC P κH κB γ₃ (f (x 0)) flow * ε ^ (-2 : ℝ) := by linarith
  exact_mod_cast h2.trans (Nat.le_ceil _)

end CartisGouldTointPartII
