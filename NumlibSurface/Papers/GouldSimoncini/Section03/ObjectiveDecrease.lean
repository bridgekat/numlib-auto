/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.KrylovObjective
import NumlibSurface.Papers.GouldSimoncini.Section02

/-!
# Gould and Simoncini, Section 3.1: Bounds on the decrease of the objective functions

This module formalizes Section 3.1 of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric with extreme eigenvalues $\lambda_1 \le \lambda_n$. Theorem 3.1, due to
[carmon2018analysis], bounds the objective error of the Krylov iterates $x_k$ of (1.4) and (1.5)
against a global solution $x_*$ with multiplier $\mu_*$:
$$q(x_k) - q(x_*) \le 36 \bigl[q(0) - q(x_*)\bigr]
  \Bigl(e^{-4\sqrt{(\lambda_1 + \mu_*)/(\lambda_n + \mu_*)}}\Bigr)^k,$$
and the same for $q^R$. Corollary 3.2 compares $x_k$ with the solution $x_m$ on the last Krylov
space $\mathcal{K}_m$, with the rate governed by
$$\kappa_m = \frac{\lambda_+^{\max} + \mu_m}{\lambda_+^{\min} + \mu_m},$$
and (3.7) turns that rate into an iteration count.

The proofs specialize `Numlib.Optimization.Subproblem.KrylovObjective` to the operator
$x \mapsto H x$ on `EuclideanSpace ℝ (Fin n)`. The extreme eigenvalues of the compression of $H$
to $\mathcal{K}_m$ are $\lambda_+^{\min}$ and $\lambda_+^{\max}$
(`GouldSimoncini.leftmost_rightmost_compressionL_grade`); they replace the auxiliary matrix
$H_+$ of the paper's proof of Corollary 3.2.

## Main definitions

* Equation (3.5), `GouldSimoncini.kappaM`: the condition number
  $\kappa_m(\mu) = (\lambda_+^{\max} + \mu) / (\lambda_+^{\min} + \mu)$.

## Main results

* Theorem 3.1 (i), `GouldSimoncini.theorem_3_1_i`: the linear rate (3.1) of the GLTR iterates.
* Theorem 3.1 (ii), `GouldSimoncini.theorem_3_1_ii`: the linear rate (3.2) of the GLRT iterates,
  for every $p > 2$.
* Corollary 3.2 (i), `GouldSimoncini.corollary_3_2_i`: the rate (3.4) relative to $x_m$ for (1.4).
* Corollary 3.2 (ii), `GouldSimoncini.corollary_3_2_ii`: the rate (3.6) relative to $x_m$ for
  (1.5).
* Equation (3.7), `GouldSimoncini.eq_3_7` and `GouldSimoncini.eq_3_7_regularization`: after
  $\min(m, \lceil \frac{\sqrt{\kappa_m}}{4} \log(36 [q(0) - q(x_m)] / \epsilon) \rceil)$ iterations
  the objective error is at most $\epsilon$.

## Conventions

* The power $(e^{-4\sqrt{\cdot}})^k$ is the natural power of `Real.exp`.
* The multiplier $\mu_*$ of a solution $x_*$ of (1.1) is described by the conditions (2.1) of
  `GouldSimoncini.theorem_2_1`; the multiplier $\mu_m$ of $x_m$ by
  `GouldSimoncini.IsKrylovTrustRegionMultiplier`.

## Deviations from the source

* **Theorem 3.1 (ii) and Corollary 3.2 (ii)** (typo). The source prints the multipliers
  $\mu_* = \sigma \|x_*\|$ and $\mu_m = \sigma \|x_m\|$; they are $\sigma \|x_*\|^{p-2}$ and
  $\sigma \|x_m\|^{p-2}$. See `GouldSimoncini.theorem_3_1_ii`.
* **Footnote 3** (correction). The bound (3.2) is true for every $p > 2$ and is proved. Only the
  footnote's remark that the method of proof of [carmon2018analysis] for $p = 3$ "holds in
  general" is not correct: transferred verbatim, that method gives the constant $36$ only for
  $p \ge 18/7$, and for $2 < p < 18/7$ the library uses a second argument. See
  `GouldSimoncini.theorem_3_1_ii`.
* **Corollary 3.2** (generalization). The hypothesis $g \neq 0$ is not needed. See
  `GouldSimoncini.corollary_3_2_i`.
* **Equation (3.7)** (reading). The bound $O(\sqrt{\kappa_m} \log(1/\epsilon))$ is made explicit.
  See `GouldSimoncini.eq_3_7`.
-/

open Metric Set
open scoped RealInnerProductSpace Krylov

noncomputable section

namespace GouldSimoncini

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}

/-- The operator $\hat H : x \mapsto H x$ of a matrix $H$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥ" => (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-! ### Elementary identities for the rates -/

/-- The rate of the backbone in the form of the paper:
$e^{-4 k s} = (e^{-4 s})^k$. -/
private theorem exp_neg_four_mul_eq_pow (k : ℕ) (s : ℝ) :
    Real.exp (-4 * k * s) = Real.exp (-4 * s) ^ k := by
  rw [← Real.exp_natCast_mul]; ring_nf

/-- For real $a$ and $b$, $\sqrt{a / b} = 1 / \sqrt{b / a}$, with the convention $x / 0 = 0$. -/
private theorem sqrt_div_eq_inv_sqrt_div (a b : ℝ) : √(a / b) = (√(b / a))⁻¹ := by
  rw [← Real.sqrt_inv, inv_div]

/-- The rate of Corollary 3.2: $e^{-4 k \sqrt{a / b}} = (e^{-4 / \sqrt{b / a}})^k$. -/
private theorem exp_neg_four_mul_sqrt_div_eq_pow (k : ℕ) (a b : ℝ) :
    Real.exp (-4 * k * √(a / b)) = Real.exp (-4 / √(b / a)) ^ k := by
  rw [exp_neg_four_mul_eq_pow, sqrt_div_eq_inv_sqrt_div, ← div_eq_mul_inv]

/-! ### The compression to the last Krylov space -/

/-- The least and the greatest eigenvalues of the compression of $H$ to the Krylov space
$\mathcal{K}_m$, $m = \operatorname{grade}(H, g)$, are $\lambda_+^{\min}$ and $\lambda_+^{\max}$.
Here the compression is `Subproblem.compressionL` and its extreme eigenvalues are
`Subproblem.leftmost` and `Subproblem.rightmost`. For $g = 0$ both sides are $0$. -/
theorem leftmost_rightmost_compressionL_grade (hH : H.IsHermitian) :
    Subproblem.leftmost (Subproblem.isSymmetric_compressionL (K := krylovSpace g H (grade g H))
        (isSymmetric_toEuclideanCLM hH)) = lambdaPlusMin hH g ∧
      Subproblem.rightmost (Subproblem.isSymmetric_compressionL
        (K := krylovSpace g H (grade g H)) (isSymmetric_toEuclideanCLM hH)) =
        lambdaPlusMax hH g := by
  set hC := Subproblem.isSymmetric_compressionL (K := krylovSpace g H (grade g H))
    (isSymmetric_toEuclideanCLM hH)
  have hiff := Lanczos.hasEigenvalue_compression_grade_iff hH.eigenvectorBasis
    (lam := hH.eigenvalues) (isSymmetric_toEuclideanCLM hH) g (toEuclideanCLM_eigenvectorBasis hH)
  have hrange : range (hC.eigenvalues rfl) = range fun j : IPlus hH g => hH.eigenvalues j := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj, hjx⟩ := (hiff _).1 (hC.hasEigenvalue_eigenvalues rfl i)
      exact ⟨⟨j, mem_IPlus.2 hj⟩, hjx⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      obtain ⟨i, hi⟩ := hC.exists_eigenvalues_eq rfl ((hiff _).2 ⟨j, mem_IPlus.1 hj, rfl⟩)
      exact ⟨i, by exact_mod_cast hi⟩
  refine ⟨?_, ?_⟩
  · change sInf (range _) = sInf (range _); rw [hrange]
  · change sSup (range _) = sSup (range _); rw [hrange]

/-! ### Theorem 3.1 -/

/-- The conditions (2.1) of `GouldSimoncini.theorem_2_1` on a multiplier $\mu$ of a feasible
vector $x_*$ ($(H + \mu I) x_* = -g$, $\mu \ge \max(0, -\lambda_1)$ and
$\mu (\|x_*\|^2 - \delta^2) = 0$) make $\mu$ a trust-region multiplier
`Subproblem.IsTrustRegionMultiplier` of the backbone. -/
theorem isTrustRegionMultiplier_of_eq_2_1 (hH : H.IsHermitian) {δ μ : ℝ}
    {xs : EuclideanSpace ℝ (Fin n)} (hxs : ‖xs‖ ≤ δ) (hshift : Ĥ xs + μ • xs = -g)
    (hμ : max 0 (-lambdaMin hH) ≤ μ) (hc : μ * (‖xs‖ ^ 2 - δ ^ 2) = 0) :
    Subproblem.IsTrustRegionMultiplier g Ĥ δ xs μ := by
  refine ⟨(le_max_left _ _).trans hμ, shifted_iff.2 hshift, ?_, ?_⟩
  · rw [lambdaMin_eq_leftmost] at hμ
    exact Subproblem.isPositive_add_smul_of_le (hH := isSymmetric_toEuclideanCLM hH)
      ((le_max_right _ _).trans hμ)
  · rcases mul_eq_zero.1 hc with h | h
    · rw [h, zero_mul]
    · have : ‖xs‖ = δ := by nlinarith [norm_nonneg xs]
      rw [this, sub_self, mul_zero]

/-- **Theorem 3.1 (i)** of [gould2020error] ([carmon2018analysis], Theorem 1). Let
$H \in \mathbb{R}^{n \times n}$ be symmetric with leftmost and rightmost eigenvalues
$\lambda_1$ and $\lambda_n$, let $\delta \in \mathbb{R}$, and let $x_*$ solve the trust-region
subproblem (1.1) with a Lagrange multiplier $\mu_*$ as in (2.1):
$(H + \mu_* I) x_* = -g$, $\mu_* \ge \max(0, -\lambda_1)$ and
$\mu_* (\|x_*\|^2 - \delta^2) = 0$. Then for every $k \ge 0$ and every GLTR iterate $x_k$ (1.4),
$$q(x_k) - q(x_*) \le 36 \bigl[q(0) - q(x_*)\bigr]
  \Bigl(e^{-4\sqrt{\frac{\lambda_1 + \mu_*}{\lambda_n + \mu_*}}}\Bigr)^k. \tag{3.1}$$

Such a multiplier exists for $\delta > 0$ by `GouldSimoncini.theorem_2_1`. When
$\lambda_n + \mu_* = 0$ the quotient is $0$ by the convention $x / 0 = 0$, and the bound reads
$q(x_k) - q(x_*) \le 36 [q(0) - q(x_*)]$. The proof specializes
`Subproblem.quadModel_krylov_sub_le_trustRegion`. -/
theorem theorem_3_1_i (hH : H.IsHermitian) {δ : ℝ} {xs : EuclideanSpace ℝ (Fin n)}
    (hxs : IsTrustRegionSolution g H δ xs) {μ : ℝ} (hshift : Ĥ xs + μ • xs = -g)
    (hμ : max 0 (-lambdaMin hH) ≤ μ) (hc : μ * (‖xs‖ ^ 2 - δ ^ 2) = 0) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsKrylovTrustRegionIterate g H δ k x) :
    q g H x - q g H xs ≤ 36 * (q g H 0 - q g H xs) *
      Real.exp (-4 * √((lambdaMin hH + μ) / (lambdaMax hH + μ))) ^ k := by
  have h := Subproblem.quadModel_krylov_sub_le_trustRegion (isSymmetric_toEuclideanCLM hH)
    (isTrustRegionMultiplier_of_eq_2_1 hH hxs.norm_le hshift hμ hc) hxs.norm_le
    (isKrylovTrustRegionIterate_iff_isMinOn.1 hx).2.2
  rw [← lambdaMin_eq_leftmost, ← lambdaMax_eq_rightmost, exp_neg_four_mul_eq_pow] at h
  exact h

/-- **Theorem 3.1 (ii)** of [gould2020error] ([carmon2018analysis], Corollary 3). Let
$H \in \mathbb{R}^{n \times n}$ be symmetric with leftmost and rightmost eigenvalues
$\lambda_1$ and $\lambda_n$, let $\sigma > 0$ and $p > 2$, let $x_*$ solve the regularization
subproblem (1.2), and let $\mu_* = \sigma \|x_*\|^{p-2}$. Then for every $k \ge 0$ and every GLRT
iterate $x_k$ (1.5),
$$q^R(x_k, \sigma, p) - q^R(x_*, \sigma, p) \le 36 \bigl[q^R(0, \sigma, p) - q^R(x_*, \sigma, p)
  \bigr] \Bigl(e^{-4\sqrt{\frac{\lambda_1 + \mu_*}{\lambda_n + \mu_*}}}\Bigr)^k. \tag{3.2}$$

**Typo.** The source prints $\mu_* = \sigma \|x_*\|$, the multiplier for $p = 3$. The multiplier
of (1.2) is $\sigma \|x_*\|^{p-2}$ (`GouldSimoncini.theorem_2_2`).

**Correction.** The statement (3.2) is true for every $p > 2$, and this declaration proves it;
the correction concerns only footnote 3, which says that the proof of [carmon2018analysis], written
for $p = 3$, holds in general. Transferred verbatim, the rescaled feasible competitor $x$ of that
proof has $q^R(x) - q^R(x_*) \le (18 x_*^T (H + \mu_* I) x_* + 4 \mu_* \|x_*\|^2)
e^{-4k\sqrt{\alpha / \beta}}$, and this is at most $36 [q^R(0) - q^R(x_*)]
e^{-4k\sqrt{\alpha / \beta}}$ only for $p \ge 18/7$. For $2 < p < 3$ the proof of
`Subproblem.exists_mem_krylov_regModel_sub_le` uses instead the unscaled competitor, whose radial
error is of second order.

The proof specializes `Subproblem.regModel_krylov_sub_le`. -/
theorem theorem_3_1_ii (hH : H.IsHermitian) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p)
    {xs : EuclideanSpace ℝ (Fin n)} (hxs : IsRegularizationSolution g H σ p xs) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsKrylovRegularizationIterate g H σ p k x) :
    qR g H σ p x - qR g H σ p xs ≤ 36 * (qR g H σ p 0 - qR g H σ p xs) *
      Real.exp (-4 * √((lambdaMin hH + σ * ‖xs‖ ^ (p - 2)) /
        (lambdaMax hH + σ * ‖xs‖ ^ (p - 2)))) ^ k := by
  have h := Subproblem.regModel_krylov_sub_le (isSymmetric_toEuclideanCLM hH) hσ hp
    (isRegularizationSolution_iff.1 hxs) (isKrylovRegularizationIterate_iff_isMinOn.1 hx).2
  rw [← lambdaMin_eq_leftmost, ← lambdaMax_eq_rightmost, exp_neg_four_mul_eq_pow] at h
  exact h

/-! ### Corollary 3.2 -/

/-- **Equation (3.5)** of [gould2020error]. For a symmetric matrix $H$, $g \in \mathbb{R}^n$ and a
multiplier $\mu$, the **condition number**
$$\kappa_m(\mu) = \frac{\lambda_+^{\max} + \mu}{\lambda_+^{\min} + \mu},$$
where $\lambda_+^{\min}$ and $\lambda_+^{\max}$ are the extreme eigenvalues met by $g$ (3.3). The
paper evaluates it at the multiplier $\mu_m$ of $x_m$.

It is a function of $\mu$; the value at $\lambda_+^{\min} + \mu = 0$ is $0$. -/
def kappaM (hH : H.IsHermitian) (g : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : ℝ :=
  (lambdaPlusMax hH g + μ) / (lambdaPlusMin hH g + μ)

/-- The condition number is $\kappa_m(\mu) = (\lambda_+^{\max} + \mu) / (\lambda_+^{\min} + \mu)$,
by definition. -/
theorem kappaM_def (hH : H.IsHermitian) (μ : ℝ) :
    kappaM hH g μ = (lambdaPlusMax hH g + μ) / (lambdaPlusMin hH g + μ) :=
  rfl

/-- For $g \neq 0$, $\lambda_+^{\min} \le \lambda_+^{\max}$. -/
theorem lambdaPlusMin_le_lambdaPlusMax {hH : H.IsHermitian} (hg : g ≠ 0) :
    lambdaPlusMin hH g ≤ lambdaPlusMax hH g := by
  obtain ⟨j, hj, -⟩ := exists_eigenvalues_eq_lambdaPlusMin (hH := hH) hg
  exact (lambdaPlusMin_le hj).trans (le_lambdaPlusMax hj)

/-- For $g \neq 0$ and $\mu > -\lambda_+^{\min}$, the condition number satisfies
$\kappa_m(\mu) \ge 1$. -/
theorem one_le_kappaM {hH : H.IsHermitian} (hg : g ≠ 0) {μ : ℝ}
    (hμ : -lambdaPlusMin hH g < μ) : 1 ≤ kappaM hH g μ := by
  rw [kappaM_def, one_le_div (by linarith)]
  linarith [lambdaPlusMin_le_lambdaPlusMax (hH := hH) hg]

/-- **Corollary 3.2 (i)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric,
$\delta \in \mathbb{R}$, $m = \operatorname{grade}(H, g)$, and let $x_m$ be a GLTR iterate (1.4)
for $k = m$ with Lagrange multiplier $\mu_m$ (`GouldSimoncini.IsKrylovTrustRegionMultiplier`;
for $\delta > 0$ it makes $x_m$ a GLTR iterate, `GouldSimoncini.isKrylovTrustRegionIterate_iff`).
Then for every $k \ge 0$ and every GLTR iterate $x_k$,
$$q(x_k) - q(x_m) \le 36 \bigl[q(0) - q(x_m)\bigr] \bigl(e^{-4 / \sqrt{\kappa_m}}\bigr)^k,
  \qquad \kappa_m = \frac{\lambda_+^{\max} + \mu_m}{\lambda_+^{\min} + \mu_m}. \tag{3.4}$$

**Generalization.** The source assumes $g \neq 0$; the bound holds for every $g$.

The proof specializes `Subproblem.quadModel_krylov_sub_le_grade_trustRegion`, which applies
Theorem 3.1 to the data compressed to $\mathcal{K}_m$; the extreme eigenvalues of the compressed
matrix are $\lambda_+^{\min}$ and $\lambda_+^{\max}$
(`GouldSimoncini.leftmost_rightmost_compressionL_grade`). This replaces the auxiliary matrix $H_+$
of the source. -/
theorem corollary_3_2_i (hH : H.IsHermitian) {δ : ℝ} {xm : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μ) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsKrylovTrustRegionIterate g H δ k x) :
    q g H x - q g H xm ≤
      36 * (q g H 0 - q g H xm) * Real.exp (-4 / √(kappaM hH g μ)) ^ k := by
  obtain ⟨hxm, hxmδ, hmult⟩ := (isKrylovTrustRegionMultiplier_iff_compression hH).1 hm
  have h := Subproblem.quadModel_krylov_sub_le_grade_trustRegion (isSymmetric_toEuclideanCLM hH)
    hxm hxmδ hmult (isKrylovTrustRegionIterate_iff_isMinOn.1 hx).2.2
  obtain ⟨h1, h2⟩ := leftmost_rightmost_compressionL_grade (g := g) hH
  rw [h1, h2, exp_neg_four_mul_sqrt_div_eq_pow] at h
  exact h

/-- **Corollary 3.2 (ii)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric,
$\sigma > 0$, $p > 2$, $m = \operatorname{grade}(H, g)$, let $x_m$ be a GLRT iterate (1.5) for
$k = m$, and let $\mu_m = \sigma \|x_m\|^{p-2}$. Then for every $k \ge 0$ and every GLRT iterate
$x_k$,
$$q^R(x_k, \sigma, p) - q^R(x_m, \sigma, p) \le 36 \bigl[q^R(0, \sigma, p) - q^R(x_m, \sigma, p)
  \bigr] \bigl(e^{-4 / \sqrt{\kappa_m}}\bigr)^k, \tag{3.6}$$
with $\kappa_m = (\lambda_+^{\max} + \mu_m) / (\lambda_+^{\min} + \mu_m)$ as in (3.5).

**Typo.** The source prints $\mu_m = \sigma \|x_m\|$; the multiplier is $\sigma \|x_m\|^{p-2}$.

**Generalization.** The source assumes $g \neq 0$; the bound holds for every $g$.

The proof specializes `Subproblem.regModel_krylov_sub_le_grade` and
`GouldSimoncini.leftmost_rightmost_compressionL_grade`. -/
theorem corollary_3_2_ii (hH : H.IsHermitian) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p)
    {xm : EuclideanSpace ℝ (Fin n)} (hm : IsKrylovRegularizationIterate g H σ p (grade g H) xm)
    {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsKrylovRegularizationIterate g H σ p k x) :
    qR g H σ p x - qR g H σ p xm ≤ 36 * (qR g H σ p 0 - qR g H σ p xm) *
      Real.exp (-4 / √(kappaM hH g (σ * ‖xm‖ ^ (p - 2)))) ^ k := by
  have h := Subproblem.regModel_krylov_sub_le_grade (isSymmetric_toEuclideanCLM hH) hσ hp hm.mem
    (isKrylovRegularizationIterate_iff_isMinOn.1 hm).2
    (isKrylovRegularizationIterate_iff_isMinOn.1 hx).2
  obtain ⟨h1, h2⟩ := leftmost_rightmost_compressionL_grade (g := g) hH
  rw [h1, h2, exp_neg_four_mul_sqrt_div_eq_pow] at h
  exact h

/-! ### The iteration estimate (3.7) -/

/-- Let $D \ge 0$, $\epsilon > 0$ and $s > 0$. If
$k \ge \lceil \frac{s}{4} \log \frac{36 D}{\epsilon} \rceil$, then
$36 D (e^{-4/s})^k \le \epsilon$. -/
private theorem mul_exp_pow_le_of_ceil_le {D ε s : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hs : 0 < s) {k : ℕ}
    (hk : ⌈s / 4 * Real.log (36 * D / ε)⌉₊ ≤ k) :
    36 * D * Real.exp (-4 / s) ^ k ≤ ε := by
  rcases hD.eq_or_lt with rfl | hD
  · simpa using hε.le
  rw [← Real.exp_natCast_mul]
  have h1 : s / 4 * Real.log (36 * D / ε) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h2 : Real.log (36 * D / ε) ≤ 4 * k / s := by
    rw [le_div_iff₀ hs]; linarith
  have h3 : 36 * D / ε ≤ Real.exp (4 * k / s) :=
    calc 36 * D / ε = Real.exp (Real.log (36 * D / ε)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (4 * k / s) := Real.exp_le_exp.2 h2
  have h4 : Real.exp (k * (-4 / s)) = (Real.exp (4 * k / s))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h4, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hε] at h3
  linarith

/-- For $\delta \ge 0$, the vector $0$ is a GLTR iterate (1.4) for $k = 0$. -/
theorem isKrylovTrustRegionIterate_zero {δ : ℝ} (hδ : 0 ≤ δ) :
    IsKrylovTrustRegionIterate g H δ 0 0 := by
  refine ⟨zero_mem _, by simpa using hδ, fun y hy _ => ?_⟩
  rw [krylovSpace, Krylov.subspace_zero, Submodule.mem_bot] at hy
  rw [hy]

/-- For a GLTR iterate $x_m$ with multiplier $\mu_m$ at the grade, $q(0) - q(x_m) \ge 0$. -/
theorem q_zero_sub_nonneg (hH : H.IsHermitian) {δ : ℝ} {xm : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μ) :
    0 ≤ q g H 0 - q g H xm := by
  have h := corollary_3_2_i hH hm (isKrylovTrustRegionIterate_zero
    ((norm_nonneg xm).trans hm.norm_le))
  rw [pow_zero, mul_one] at h
  linarith

/-- For $g \neq 0$, the multiplier $\mu_m = \sigma \|x_m\|^{p-2}$ of a GLRT iterate at the grade
satisfies $\mu_m > -\lambda_+^{\min}$. -/
theorem neg_lambdaPlusMin_lt_regularization (hH : H.IsHermitian) (hg : g ≠ 0) {σ p : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) {xm : EuclideanSpace ℝ (Fin n)}
    (hm : IsKrylovRegularizationIterate g H σ p (grade g H) xm) :
    -lambdaPlusMin hH g < σ * ‖xm‖ ^ (p - 2) := by
  obtain ⟨j, hj, hjeq⟩ := exists_eigenvalues_eq_lambdaPlusMin (hH := hH) hg
  rw [← hjeq]
  exact neg_eigenvalues_lt_of_mem_IPlus hH (krylov_grade_isCritical_regularization hH hσ hp hm)
    (hm.galerkin_and_nonneg hH hσ hp).2 hj

/-- **Equation (3.7)** of [gould2020error], for the trust-region subproblem. Let $H$ be symmetric,
$g \neq 0$, $m = \operatorname{grade}(H, g)$, and let $x_m$ be a GLTR iterate (1.4) for $k = m$
with Lagrange multiplier $\mu_m$ (`GouldSimoncini.IsKrylovTrustRegionMultiplier`; for $\delta > 0$
it makes $x_m$ a GLTR iterate) and $\kappa_m = \kappa_m(\mu_m)$ as in (3.5). Let $\epsilon > 0$
and
$$K = \min\Bigl(m, \Bigl\lceil \frac{\sqrt{\kappa_m}}{4} \log \frac{36 [q(0) - q(x_m)]}{\epsilon}
  \Bigr\rceil\Bigr).$$
Then every GLTR iterate $x_k$ with $k \ge K$ satisfies $q(x_k) - q(x_m) \le \epsilon$.

**Reading.** The source states the iteration count $k \le \min(m, O(\sqrt{\kappa_m}
\log(1/\epsilon)))$; here the constant in $O(\cdot)$ is explicit.

The ceiling is `Nat.ceil`, which is $0$ for a negative argument. For $k \ge m$ the Krylov spaces
no longer grow (`GouldSimoncini.krylovSpace_eq_of_grade_le`), so $q(x_k) \le q(x_m)$; otherwise
the bound follows from (3.4) (`GouldSimoncini.corollary_3_2_i`), with $\kappa_m \ge 1$ by
(2.10). -/
theorem eq_3_7 (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ} {xm : EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μ) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : min (grade g H)
      ⌈√(kappaM hH g μ) / 4 * Real.log (36 * (q g H 0 - q g H xm) / ε)⌉₊ ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsKrylovTrustRegionIterate g H δ k x) :
    q g H x - q g H xm ≤ ε := by
  rcases min_le_iff.1 hk with hmk | hck
  · have hx' := ((krylovSpace_eq_of_grade_le hmk).2.1 δ x).1 hx
    linarith [hx'.le xm hm.mem hm.norm_le]
  · have hκ := one_le_kappaM hg (eq_2_10 hH hg hm).2
    exact (corollary_3_2_i hH hm hx).trans
      (mul_exp_pow_le_of_ceil_le (q_zero_sub_nonneg hH hm) hε (by positivity) hck)

/-- **Equation (3.7)** of [gould2020error], for the regularization subproblem. Let $H$ be
symmetric, $g \neq 0$, $\sigma > 0$, $p > 2$, $m = \operatorname{grade}(H, g)$, let $x_m$ be a
GLRT iterate (1.5) for $k = m$, $\mu_m = \sigma \|x_m\|^{p-2}$ and $\kappa_m = \kappa_m(\mu_m)$.
Let $\epsilon > 0$ and
$$K = \min\Bigl(m, \Bigl\lceil \frac{\sqrt{\kappa_m}}{4}
  \log \frac{36 [q^R(0, \sigma, p) - q^R(x_m, \sigma, p)]}{\epsilon} \Bigr\rceil\Bigr).$$
Then every GLRT iterate $x_k$ with $k \ge K$ satisfies
$q^R(x_k, \sigma, p) - q^R(x_m, \sigma, p) \le \epsilon$.

**Reading.** As in `GouldSimoncini.eq_3_7`, the constant in $O(\cdot)$ is explicit. -/
theorem eq_3_7_regularization (hH : H.IsHermitian) (hg : g ≠ 0) {σ p : ℝ} (hσ : 0 < σ)
    (hp : 2 < p) {xm : EuclideanSpace ℝ (Fin n)}
    (hm : IsKrylovRegularizationIterate g H σ p (grade g H) xm) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : min (grade g H) ⌈√(kappaM hH g (σ * ‖xm‖ ^ (p - 2))) / 4 *
      Real.log (36 * (qR g H σ p 0 - qR g H σ p xm) / ε)⌉₊ ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsKrylovRegularizationIterate g H σ p k x) :
    qR g H σ p x - qR g H σ p xm ≤ ε := by
  rcases min_le_iff.1 hk with hmk | hck
  · have hx' := ((krylovSpace_eq_of_grade_le hmk).2.2 σ p x).1 hx
    linarith [hx'.le xm hm.mem]
  · have hκ := one_le_kappaM hg (neg_lambdaPlusMin_lt_regularization hH hg hσ hp hm)
    have hD : 0 ≤ qR g H σ p 0 - qR g H σ p xm := by
      linarith [hm.le 0 (zero_mem _)]
    exact (corollary_3_2_ii hH hσ hp hm hx).trans
      (mul_exp_pow_le_of_ceil_le hD hε (by positivity) hck)

end GouldSimoncini
