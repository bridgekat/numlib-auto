/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.Krylov
import Numlib.Optimization.Subproblem.MinCurvature

/-!
# Minimizers of the regularized model over a subspace

Let $E$ be a finite-dimensional real inner product space, $g \in E$, $H$ a symmetric operator,
$\sigma > 0$, $r > 2$, and $m^R(s) = \langle g, s\rangle + \frac12\langle s, Hs\rangle +
\frac{\sigma}{r}\|s\|^r$ (`Subproblem.regModel g H σ r`). The second-order ARC variants of
[cartis2011adaptiveI] (§3.2) and [cartis2011adaptiveII] (§4) compute a step $s$ that minimizes
$m^R$ over a subspace $K$ containing it. This file states the consequences without compressions:
the conditions
$$\text{(4.1)}\ \ \langle g, s\rangle + \langle s, Hs\rangle + \sigma\|s\|^r = 0, \qquad
  \text{(4.3)}\ \ \langle d, Hd\rangle + \sigma\|s\|^{r-2}\|d\|^2 \ge 0 \quad (d \in K),$$
the case (4.2) $d = s$ of (4.3), the decrease (4.4)
$m^R(s) \le -\sigma(\frac12 - \frac1r)\|s\|^r$, and the bound
$-\lambda_{\min}(H|_K) \le \sigma\|s\|^{r-2}$ on the negative curvature in $K$, with its corollary
(4.8). The proofs read the Galerkin conditions of
`Subproblem.galerkin_of_isMinOn_regModel_subspace`.

The decrease (4.4) follows from (4.1) and (4.2) alone. That implication
(`Subproblem.regModel_le_of_inner_eq_zero`) holds on every real inner product space, for every
operator $H$ and all $\sigma, r \in \mathbb{R}$, whether or not $s$ is a minimizer.

## Main results

* `Subproblem.regModel_le_of_inner_eq_zero`: the decrease (4.4) for every $s$ that satisfies
  (4.1) and (4.2).
* `Subproblem.inner_add_eq_zero_of_isMinOn_regModel_subspace`: the condition (4.1).
* `Subproblem.inner_apply_add_nonneg_of_isMinOn_regModel_subspace`: the condition (4.3).
* `Subproblem.inner_self_apply_add_nonneg_of_isMinOn_regModel_subspace`: the condition (4.2).
* `Subproblem.regModel_le_of_isMinOn_regModel_subspace`: the decrease (4.4) at a subspace
  minimizer.
* `Subproblem.neg_leftmostOn_le_of_isMinOn_regModel_subspace`:
  $-\lambda_{\min}(H|_K) \le \sigma\|s\|^{r-2}$.
* `Subproblem.ne_zero_of_isMinOn_regModel_subspace`: $s \ne 0$ when $\lambda_{\min}(H|_K) < 0$,
  which is (4.8) of [cartis2011adaptiveII].
* `Subproblem.leftmostOn_eq_leftmost`: $\lambda_{\min}(H|_K)$ is the leftmost eigenvalue of the
  compression of $H$ to $K$.

## Implementation notes

* $\lambda_{\min}(H|_K)$ is `Subproblem.leftmostOn H K`.
* A Cauchy step minimizes $m^R$ over the line $\mathbb{R} g$
  (`Subproblem.IsRegCauchyStep.isMinOn_span`), so the results apply to it with $K = \mathbb{R} g$.
-/

open scoped RealInnerProductSpace

namespace Subproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E} {H : E →L[ℝ] E} {σ r : ℝ} {s : E}

omit [InnerProductSpace ℝ E] in
/-- For $r \neq 0$ and every vector $s$ of a normed space, $\|s\|^{r-2} \|s\|^2 = \|s\|^r$. -/
theorem norm_rpow_sub_two_mul_sq {r : ℝ} (hr : r ≠ 0) (s : E) :
    ‖s‖ ^ (r - 2) * ‖s‖ ^ 2 = ‖s‖ ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg _) (by simpa using hr)]
  norm_num

/-- **Model decrease from (4.1)–(4.2)** (Lemma 3.3 of [cartis2011adaptiveI], (4.4) of
[cartis2011adaptiveII]). Let $g \in E$, let $H$ be a continuous linear operator on $E$, let
$\sigma, r \in \mathbb{R}$, and let $s \in E$ satisfy
$$\langle g, s\rangle + \langle s, Hs\rangle + \sigma\|s\|^r = 0 \quad\text{and}\quad
  \langle s, Hs\rangle + \sigma\|s\|^r \ge 0.$$
Then
$$m^R(s) \le -\sigma\Bigl(\frac12 - \frac1r\Bigr)\|s\|^r.$$
For $r = 3$ this is $m^R(s) \le -\frac{\sigma}{6}\|s\|^3$.

The source assumes $\sigma > 0$ and $r = 3$; no condition on $\sigma$ or $r$ is needed, because
$$m^R(s) = -\tfrac12\bigl(\langle s, Hs\rangle + \sigma\|s\|^r\bigr)
  - \sigma\Bigl(\frac12 - \frac1r\Bigr)\|s\|^r$$
under the first condition. For $r = 0$, Lean reads $1 / r$ and $\sigma / r$ as $0$, so the bound
reads $m(s) \le -\frac{\sigma}{2}$ for the quadratic model $m$, with $\|s\|^0 = 1$. -/
theorem regModel_le_of_inner_eq_zero (h1 : ⟪g, s⟫ + ⟪s, H s⟫ + σ * ‖s‖ ^ r = 0)
    (h2 : 0 ≤ ⟪s, H s⟫ + σ * ‖s‖ ^ r) :
    regModel g H σ r s ≤ -(σ * (1 / 2 - 1 / r) * ‖s‖ ^ r) := by
  have h : regModel g H σ r s =
      -(1 / 2) * (⟪s, H s⟫ + σ * ‖s‖ ^ r) - σ * (1 / 2 - 1 / r) * ‖s‖ ^ r := by
    rw [regModel, quadModel]
    linear_combination h1
  rw [h]
  linarith

variable [FiniteDimensional ℝ E] {K : Submodule ℝ E}

/-- **First-order condition (4.1) at a subspace minimizer** (Lemma 4.1 of [cartis2011adaptiveII],
Lemma 3.2 of [cartis2011adaptiveI]). Let $E$ be finite-dimensional, let $H$ be symmetric, let
$\sigma > 0$ and $r > 2$, let $K$ be a subspace of $E$, and let $s \in K$ minimize
$m^R$ = `Subproblem.regModel g H σ r` over $K$. Then
$$\langle g, s\rangle + \langle s, H s\rangle + \sigma \|s\|^r = 0.$$

The proof takes $v = s$ in the Galerkin condition of
`Subproblem.galerkin_of_isMinOn_regModel_subspace`. -/
theorem inner_add_eq_zero_of_isMinOn_regModel_subspace (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hσ : 0 < σ) (hr : 2 < r) (hs : s ∈ K) (hmin : IsMinOn (regModel g H σ r) (K : Set E) s) :
    ⟪g, s⟫ + ⟪s, H s⟫ + σ * ‖s‖ ^ r = 0 := by
  have h := (galerkin_of_isMinOn_regModel_subspace hH hσ hr hs hmin).1 s hs
  rw [inner_add_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm s (H s), conj_trivial, mul_assoc,
    norm_rpow_sub_two_mul_sq (by linarith : r ≠ 0)] at h
  exact h

/-- **Second-order condition (4.3) at a subspace minimizer** (Lemma 4.1 of
[cartis2011adaptiveII], Lemma 3.2 of [cartis2011adaptiveI]). Let $E$ be finite-dimensional, let
$H$ be symmetric, let $\sigma > 0$ and $r > 2$, let $K$ be a subspace of $E$, and let $s \in K$
minimize $m^R$ = `Subproblem.regModel g H σ r` over $K$. Then for every $d \in K$
$$\langle d, H d\rangle + \sigma\|s\|^{r-2}\|d\|^2 \ge 0.$$

This is the positive semidefiniteness of $Q^T H Q + \sigma\|s\|^{r-2} I$ for a matrix $Q$ whose
columns form an orthonormal basis of $K$. The proof reads it off the compression in
`Subproblem.galerkin_of_isMinOn_regModel_subspace`. -/
theorem inner_apply_add_nonneg_of_isMinOn_regModel_subspace (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hσ : 0 < σ) (hr : 2 < r) (hs : s ∈ K) (hmin : IsMinOn (regModel g H σ r) (K : Set E) s)
    {d : E} (hd : d ∈ K) :
    0 ≤ ⟪d, H d⟫ + σ * ‖s‖ ^ (r - 2) * ‖d‖ ^ 2 := by
  have h := ContinuousLinearMap.inner_apply_nonneg_of_isPositive
    (galerkin_of_isMinOn_regModel_subspace hH hσ hr hs hmin).2 ⟨d, hd⟩
  simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_right,
    inner_smul_right, inner_compressionL_right, real_inner_self_eq_norm_sq] at h
  exact h

/-- **Condition (4.2) at a subspace minimizer** (Lemma 4.1 of [cartis2011adaptiveII]). Let $E$ be
finite-dimensional, let $H$ be symmetric, let $\sigma > 0$ and $r > 2$, let $K$ be a subspace of
$E$, and let $s \in K$ minimize $m^R$ = `Subproblem.regModel g H σ r` over $K$. Then
$$\langle s, H s\rangle + \sigma\|s\|^r \ge 0.$$
This is the case $d = s$ of `Subproblem.inner_apply_add_nonneg_of_isMinOn_regModel_subspace`. -/
theorem inner_self_apply_add_nonneg_of_isMinOn_regModel_subspace
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hσ : 0 < σ) (hr : 2 < r) (hs : s ∈ K)
    (hmin : IsMinOn (regModel g H σ r) (K : Set E) s) :
    0 ≤ ⟪s, H s⟫ + σ * ‖s‖ ^ r := by
  have h := inner_apply_add_nonneg_of_isMinOn_regModel_subspace hH hσ hr hs hmin hs
  rwa [mul_assoc, norm_rpow_sub_two_mul_sq (by linarith : r ≠ 0)] at h

/-- **Model decrease at a subspace minimizer** ((4.4) of [cartis2011adaptiveII]). Let $E$ be
finite-dimensional, let $H$ be symmetric, let $\sigma > 0$ and $r > 2$, let $K$ be a subspace of
$E$, and let $s \in K$ minimize $m^R$ = `Subproblem.regModel g H σ r` over $K$. Then
$$m^R(s) \le -\sigma\Bigl(\frac12 - \frac1r\Bigr)\|s\|^r.$$
-/
theorem regModel_le_of_isMinOn_regModel_subspace (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hσ : 0 < σ) (hr : 2 < r) (hs : s ∈ K) (hmin : IsMinOn (regModel g H σ r) (K : Set E) s) :
    regModel g H σ r s ≤ -(σ * (1 / 2 - 1 / r) * ‖s‖ ^ r) :=
  regModel_le_of_inner_eq_zero (inner_add_eq_zero_of_isMinOn_regModel_subspace hH hσ hr hs hmin)
    (inner_self_apply_add_nonneg_of_isMinOn_regModel_subspace hH hσ hr hs hmin)

/-- **Negative curvature at a subspace minimizer.** Let $E$ be finite-dimensional, let $H$ be
symmetric, let $\sigma > 0$ and $r > 2$, let $K$ be a subspace of $E$, and let $s \in K$ minimize
$m^R$ = `Subproblem.regModel g H σ r` over $K$. Then
$$-\lambda_{\min}(H|_K) \le \sigma\|s\|^{r-2},$$
where $\lambda_{\min}(H|_K)$ is `Subproblem.leftmostOn H K`. This is the step from (4.3) to
(4.8) and (5.28) of [cartis2011adaptiveII]. -/
theorem neg_leftmostOn_le_of_isMinOn_regModel_subspace (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hσ : 0 < σ) (hr : 2 < r) (hs : s ∈ K) (hmin : IsMinOn (regModel g H σ r) (K : Set E) s) :
    -leftmostOn H K ≤ σ * ‖s‖ ^ (r - 2) := by
  have hc : -(σ * ‖s‖ ^ (r - 2)) ≤ 0 :=
    neg_nonpos.2 (mul_nonneg hσ.le (Real.rpow_nonneg (norm_nonneg _) _))
  have h := le_leftmostOn (H := H) (K := K) hc fun d hd => by
    have := inner_apply_add_nonneg_of_isMinOn_regModel_subspace hH hσ hr hs hmin hd
    linarith
  linarith

/-- **Nonzero subspace minimizer under negative curvature** ((4.8) of [cartis2011adaptiveII]). Let
$E$ be finite-dimensional, let $H$ be symmetric, let $\sigma > 0$ and $r > 2$, let $K$ be a
subspace of $E$, and let $s \in K$ minimize $m^R$ = `Subproblem.regModel g H σ r` over $K$. If
$\lambda_{\min}(H|_K) < 0$, then $s \neq 0$. -/
theorem ne_zero_of_isMinOn_regModel_subspace (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hσ : 0 < σ) (hr : 2 < r) (hs : s ∈ K) (hmin : IsMinOn (regModel g H σ r) (K : Set E) s)
    (hneg : leftmostOn H K < 0) : s ≠ 0 := by
  rintro rfl
  have h := neg_leftmostOn_le_of_isMinOn_regModel_subspace hH hσ hr hs hmin
  rw [norm_zero, Real.zero_rpow (by linarith), mul_zero] at h
  linarith

/-- Let $E$ be finite-dimensional, let $H$ be symmetric, and let $K$ be a subspace of $E$. Then the
least Rayleigh quotient of $H$ on $K$ is the leftmost eigenvalue of the compression of $H$ to
$K$:
$$\lambda_{\min}(H|_K) = \lambda_1(P_K H|_K).$$
In matrix terms, $\lambda_{\min}(H|_K) = \lambda_{\min}(Q^T H Q)$ for every matrix $Q$ whose
columns form an orthonormal basis of $K$, the quantity of Corollary 5.4 of
[cartis2011adaptiveII].

The leftmost eigenvalue is `Subproblem.leftmost`, applied to the compression
`Subproblem.compressionL H K`. -/
theorem leftmostOn_eq_leftmost (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    leftmostOn H K = leftmost (isSymmetric_compressionL (K := K) hH) := by
  rw [leftmostOn_def, minCurvatureOn_def]
  refine minCurvature_eq_leftmost _ fun v w => ?_
  rw [inner_compressionL_right]
  simp

end Subproblem
