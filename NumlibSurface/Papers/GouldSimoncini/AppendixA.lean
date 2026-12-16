/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.GouldSimoncini.Section03.Comments

/-!
# Gould and Simoncini, Appendix A

This module formalizes Appendix A of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric, $g \neq 0$, $\delta > 0$, $m = \operatorname{grade}(H, g)$, let $x_k$ be the GLTR
iterates (1.4) with Lagrange multipliers $\mu_k$, and let $r_k = g + H x_k + \mu_k x_k$. The
appendix derives the bound (3.34) from the identity (A.2)
$$r_k^T (H + \mu_m I)^{-1} r_k = 2 [q(x_k) - q(x_m)] + \rho_k,$$
and in the case $\mu_m = 0$, where $\rho_k = 0$, combines it with Corollary 3.2 into the residual
bound
$$\|r_k\| \le 6 \sqrt{2} \sqrt{\kappa_m} \bigl(e^{-2/\sqrt{\kappa_m}}\bigr)^k \|g\|. \tag{A.6}$$
The inverse $(H + \mu_m I)^{-1}$ is taken on $\mathcal{K}_m$ (`GouldSimoncini.krylovInverse`).

The proofs use `Numlib.Optimization.Subproblem.Model`, the identity and the bounds of
`NumlibSurface.Papers.GouldSimoncini.Section03.Comments`, Corollary 3.2
(`NumlibSurface.Papers.GouldSimoncini.Section03.ObjectiveDecrease`) and the monotonicity of the
Krylov multipliers (`NumlibSurface.Papers.GouldSimoncini.Section03.Residual`).

## Main results

* Equation (A.1), `GouldSimoncini.eq_A_1`: the objective decrease from $x_k$ to $x_m$ in terms
  of $H + \mu_m I$.
* Equation (A.2), `GouldSimoncini.eq_A_2`: the identity for $r_k^T (H + \mu_m I)^{-1} r_k$ and the
  lower bound $\|r_k\|^2 / (\lambda_+^{\max} + \mu_m)$.
* Equations (A.3)–(A.4), `GouldSimoncini.eq_A_4`: $\|x_k\| \le \|x_m\|$, $0 \le \mu_k \le \mu_m$,
  so $\mu_k (\|x_k\|^2 - \|x_m\|^2) \le 0$.
* Equation (A.5), `GouldSimoncini.eq_A_5`: for $\mu_m = 0$, $\mu_k = 0$, $\lambda_+^{\min} > 0$ and
  $q(0) - q(x_m) = \frac12 \sum_{j \in \mathcal{I}_+} (g^T u_j)^2 / \lambda_j \le
  \|g\|^2 / (\lambda_+^{\min} + \mu_m)$.
* Equation (A.6), `GouldSimoncini.eq_A_6`: the residual bound for $\mu_m = 0$.
* Appendix A, last display, `GouldSimoncini.appendix_A_identity`: the expansion of
  $x_k^T (H + \mu_m I)^{-1} x_k$; `GouldSimoncini.appendix_A_bound_counterexample`: the printed
  bound (`GouldSimoncini.appendix_A_bound_printed`) is false.

## Deviations from the source

* **Equation (A.2)** (generalization). The vector $x_k$ and the scalar $\mu_k$ need not come from
  (1.4). See `GouldSimoncini.eq_A_2`.
* **Equation (A.6)** (typo). The intermediate display prints the exponent
  $-4 / (\sqrt{\kappa_m} m)$; the bound uses $-4 / \sqrt{\kappa_m}$, as in (3.4). See
  `GouldSimoncini.eq_A_6`.
* **Appendix A, last display** (correction). The printed bound
  $x_k^T (H + \mu_m I)^{-1} x_k \le (x_k - x_m)^T (H + \mu_m I)^{-1} (x_k - x_m) - 2 g^T x_k$ is
  false. See `GouldSimoncini.appendix_A_bound_counterexample`.

## Not formalized

* The remarks after (A.6) on the case $\mu_m > 0$ and on the term (A.7) describe unsuccessful
  attempts; they contain no claim.
-/

open Metric Set
open scoped RealInnerProductSpace Krylov

noncomputable section

namespace GouldSimoncini

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}

/-- The operator $\hat H : x \mapsto H x$ of a matrix $H$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥ" => (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-! ### The identities (A.1)–(A.2) -/

/-- **Equation (A.1)** of [gould2020error]. Let $H$ be symmetric, $\mu_m \in \mathbb{R}$, and let
$x_m$ satisfy $g + H x_m + \mu_m x_m = 0$ (3.32). Then for every $x_k \in \mathbb{R}^n$
$$q(x_k) - q(x_m) = \frac12 (x_m - x_k)^T (H + \mu_m I)(x_m - x_k)
  + \frac12 \mu_m (\|x_m\|^2 - \|x_k\|^2).$$
The proof specializes `Subproblem.quadModel_sub_eq_of_shifted`. -/
theorem eq_A_1 (hH : H.IsHermitian) {xm : EuclideanSpace ℝ (Fin n)} {μm : ℝ}
    (hxm : lagrangianGradient g H μm xm = 0) (xk : EuclideanSpace ℝ (Fin n)) :
    q g H xk - q g H xm = 1 / 2 * ⟪xm - xk, Ĥ (xm - xk) + μm • (xm - xk)⟫ +
      1 / 2 * μm * (‖xm‖ ^ 2 - ‖xk‖ ^ 2) := by
  have h := Subproblem.quadModel_sub_eq_of_shifted (isSymmetric_toEuclideanCLM hH)
    (lagrangianGradient_eq_zero_iff.1 hxm) xk
  rw [add_smul_one_apply] at h
  have hneg : ⟪xk - xm, Ĥ (xk - xm) + μm • (xk - xm)⟫ =
      ⟪xm - xk, Ĥ (xm - xk) + μm • (xm - xk)⟫ := by
    rw [← neg_sub xm xk, map_neg, smul_neg, ← neg_add, inner_neg_neg]
  rw [q_eq_quadModel, q_eq_quadModel, h, hneg]
  ring

/-- **Equation (A.2)** of [gould2020error]. Let $H$ be symmetric, $g \neq 0$,
$m = \operatorname{grade}(H, g)$, and let $x_m$ be a GLTR iterate (1.4) for $k = m$ with Lagrange
multiplier $\mu_m$. Let $B = (H + \mu_m I)^{-1}$ on $\mathcal{K}_m$
(`GouldSimoncini.krylovInverse`). Then for every $k$, $x_k \in \mathcal{K}_k$ and
$\mu_k \in \mathbb{R}$, the residual $r_k = g + H x_k + \mu_k x_k$ satisfies
$$r_k^T B r_k = 2 [q(x_k) - q(x_m)] + \mu_k (\|x_k\|^2 - \|x_m\|^2)
  - (\mu_m - \mu_k) \|x_m - x_k\|^2 + (\mu_m - \mu_k)^2 x_k^T B x_k$$
and
$$r_k^T B r_k \ge \frac{\|r_k\|^2}{\lambda_+^{\max} + \mu_m}.$$

**Generalization.** The source takes $x_k$ from (1.4) with its multiplier $\mu_k$; any
$x_k \in \mathcal{K}_k$ and $\mu_k$ will do.

The source writes the lower bound in the eigenvector coordinates of $\mathcal{K}_m$. The proof
uses `GouldSimoncini.inner_residual_krylovInverse_eq` and
`GouldSimoncini.norm_sq_div_le_inner_krylovInverse`. -/
theorem eq_A_2 (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ} {xm : EuclideanSpace ℝ (Fin n)}
    {μm : ℝ} (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) {k : ℕ}
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ krylovSpace g H k) (μk : ℝ) :
    ⟪lagrangianGradient g H μk xk, krylovInverse g H μm (lagrangianGradient g H μk xk)⟫ =
        2 * (q g H xk - q g H xm) + μk * (‖xk‖ ^ 2 - ‖xm‖ ^ 2) -
          (μm - μk) * ‖xm - xk‖ ^ 2 + (μm - μk) ^ 2 * ⟪xk, krylovInverse g H μm xk⟫ ∧
      ‖lagrangianGradient g H μk xk‖ ^ 2 / (lambdaPlusMax hH g + μm) ≤
        ⟪lagrangianGradient g H μk xk, krylovInverse g H μm (lagrangianGradient g H μk xk)⟫ := by
  have hxk' := krylovSpace_le_grade g H k hxk
  exact ⟨inner_residual_krylovInverse_eq hH hg hm hxk' μk,
    norm_sq_div_le_inner_krylovInverse hH hg (eq_2_10 hH hg hm).2
      (lagrangianGradient_mem_krylovSpace_grade hxk' μk)⟩

/-! ### Monotonicity (A.3)–(A.4) and the case $\mu_m = 0$ -/

/-- **Equations (A.3)–(A.4)** of [gould2020error] ([steihaug1983conjugate]). Let $H$ be
symmetric, $\delta > 0$, $m = \operatorname{grade}(H, g)$, $1 \le k \le m$, and let $x_k$ and $x_m$
be GLTR iterates (1.4) with Lagrange multipliers $\mu_k$ and $\mu_m$. Then
$$\|x_k\| \le \|x_m\|, \tag{A.3}$$
$$0 \le \mu_k \le \mu_m, \tag{A.4}$$
and hence $\mu_k (\|x_k\|^2 - \|x_m\|^2) \le 0$.

The proof specializes `GouldSimoncini.IsKrylovTrustRegionMultiplier.mono` (footnote 4). -/
theorem eq_A_4 (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ grade g H) {xk xm : EuclideanSpace ℝ (Fin n)} {μk μm : ℝ}
    (hxk : IsKrylovTrustRegionMultiplier g H δ k xk μk)
    (hxm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) :
    ‖xk‖ ≤ ‖xm‖ ∧ 0 ≤ μk ∧ μk ≤ μm ∧ μk * (‖xk‖ ^ 2 - ‖xm‖ ^ 2) ≤ 0 := by
  obtain ⟨hμ, hx⟩ := hxk.mono hH hδ hk hkm hxm
  refine ⟨hx, hxk.nonneg, hμ, mul_nonpos_of_nonneg_of_nonpos hxk.nonneg ?_⟩
  have := pow_le_pow_left₀ (norm_nonneg _) hx 2
  linarith

/-- For $\delta > 0$, the multiplier of the GLTR iterate $x_0 = 0$ for $k = 0$ is $0$. -/
theorem IsKrylovTrustRegionMultiplier.eq_zero_of_zero {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (h : IsKrylovTrustRegionMultiplier g H δ 0 x μ) :
    μ = 0 := by
  have hx := h.mem
  rw [krylovSpace, Krylov.subspace_zero, Submodule.mem_bot] at hx
  have hc := h.complementarity
  rw [hx, norm_zero, zero_sub, mul_neg, neg_eq_zero] at hc
  exact (mul_eq_zero.1 hc).resolve_right hδ.ne'

/-- **Equation (A.5)** of [gould2020error]. Let $H$ be symmetric with eigenvalues $\lambda_j$ and
orthonormal eigenvectors $u_j$, $g \neq 0$, $\delta > 0$, $m = \operatorname{grade}(H, g)$, and let
$x_m$ be a GLTR iterate (1.4) for $k = m$ with Lagrange multiplier $\mu_m = 0$. Then:

* every GLTR iterate $x_k$, $1 \le k \le m$, has the multiplier $\mu_k = 0$;
* $\lambda_+^{\min} > 0$;
* $$q(0) - q(x_m) = \frac12 \bar g_+^T \Lambda_+^{-1} \bar g_+
  = \frac12 \sum_{j \in \mathcal{I}_+} \frac{(g^T u_j)^2}{\lambda_j}
  \le \frac{\|g\|^2}{\lambda_+^{\min} + \mu_m}. \tag{A.5}$$

The proof uses (A.4) (`GouldSimoncini.eq_A_4`), (2.10) (`GouldSimoncini.eq_2_10`), and
$H x_m = -g$ in the eigenvector coordinates. -/
theorem eq_A_5 (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    {xm : EuclideanSpace ℝ (Fin n)} {μm : ℝ}
    (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) (hμm : μm = 0) :
    (∀ (k : ℕ) (xk : EuclideanSpace ℝ (Fin n)) (μk : ℝ), 1 ≤ k → k ≤ grade g H →
      IsKrylovTrustRegionMultiplier g H δ k xk μk → μk = 0) ∧
      0 < lambdaPlusMin hH g ∧
      q g H 0 - q g H xm =
        1 / 2 * ∑ j ∈ IPlus hH g, ⟪hH.eigenvectorBasis j, g⟫ ^ 2 / hH.eigenvalues j ∧
      q g H 0 - q g H xm ≤ ‖g‖ ^ 2 / (lambdaPlusMin hH g + μm) := by
  subst hμm
  have hpos : 0 < lambdaPlusMin hH g := by linarith [(eq_2_10 hH hg hm).2]
  have hlam : ∀ j ∈ IPlus hH g, 0 < hH.eigenvalues j := fun j hj =>
    hpos.trans_le (lambdaPlusMin_le hj)
  -- The critical point equation $H x_m = -g$.
  have hcrit := krylov_grade_isCritical hm
  rw [lagrangianGradient_def, zero_smul, add_zero] at hcrit
  have hHx : Ĥ xm = -g := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hcrit
  -- The coordinates of $x_m$.
  have hcoord : ∀ j ∈ IPlus hH g, ⟪g, hH.eigenvectorBasis j⟫ * ⟪hH.eigenvectorBasis j, xm⟫ =
      -(⟪hH.eigenvectorBasis j, g⟫ ^ 2 / hH.eigenvalues j) := fun j hj => by
    have h1 : ⟪hH.eigenvectorBasis j, Ĥ xm⟫ = hH.eigenvalues j * ⟪hH.eigenvectorBasis j, xm⟫ := by
      have := isSymmetric_toEuclideanCLM hH (hH.eigenvectorBasis j) xm
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, toEuclideanCLM_eigenvectorBasis, real_inner_smul_left]
    rw [hHx, inner_neg_right] at h1
    have hne := (hlam j hj).ne'
    have hc : ⟪hH.eigenvectorBasis j, xm⟫ = -⟪hH.eigenvectorBasis j, g⟫ / hH.eigenvalues j := by
      rw [eq_div_iff hne]; linarith
    rw [hc, real_inner_comm (hH.eigenvectorBasis j) g]
    field_simp
  have hgx : ⟪g, xm⟫ = -∑ j ∈ IPlus hH g, ⟪hH.eigenvectorBasis j, g⟫ ^ 2 / hH.eigenvalues j := by
    rw [← hH.eigenvectorBasis.sum_inner_mul_inner g xm, ← Finset.sum_neg_distrib, IPlus,
      ← Finset.sum_filter_of_ne (p := fun j => ⟪hH.eigenvectorBasis j, g⟫ ≠ 0)]
    · exact Finset.sum_congr rfl fun j hj => hcoord j hj
    · intro j _ hj h0
      exact hj (by rw [real_inner_comm, h0, zero_mul])
  have hval : q g H 0 - q g H xm =
      1 / 2 * ∑ j ∈ IPlus hH g, ⟪hH.eigenvectorBasis j, g⟫ ^ 2 / hH.eigenvalues j := by
    have hq0 : q g H 0 = 0 := by simp [q]
    have hqm : q g H xm = 1 / 2 * ⟪g, xm⟫ := by
      rw [q, hHx, inner_neg_right, real_inner_comm g xm]; ring
    rw [hq0, hqm, hgx]; ring
  refine ⟨fun k xk μk hk hkm hxk => ?_, hpos, hval, ?_⟩
  · obtain ⟨-, h0, hle, -⟩ := eq_A_4 hH hδ hk hkm hxk hm
    linarith
  · have hsum : ∑ j ∈ IPlus hH g, ⟪hH.eigenvectorBasis j, g⟫ ^ 2 / hH.eigenvalues j ≤
        ‖g‖ ^ 2 / lambdaPlusMin hH g := by
      rw [← sum_IPlus_inner_sq hH g, Finset.sum_div]
      exact Finset.sum_le_sum fun j hj =>
        div_le_div_of_nonneg_left (sq_nonneg _) hpos (lambdaPlusMin_le hj)
    have hnn : 0 ≤ ∑ j ∈ IPlus hH g, ⟪hH.eigenvectorBasis j, g⟫ ^ 2 / hH.eigenvalues j :=
      Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (hlam j hj).le
    rw [hval, add_zero]
    linarith

/-- **Equation (A.6)** of [gould2020error]. Let $H$ be symmetric, $g \neq 0$, $\delta > 0$,
$m = \operatorname{grade}(H, g)$, and let $x_m$ be a GLTR iterate (1.4) for $k = m$ with Lagrange
multiplier $\mu_m = 0$, so that $\kappa_m = \lambda_+^{\max} / \lambda_+^{\min}$. Then for every
$k \ge 0$ and every GLTR iterate $x_k$ with Lagrange multiplier $\mu_k$, the residual
$r_k = g + H x_k + \mu_k x_k$ satisfies
$$\|r_k\| \le 6 \sqrt{2} \sqrt{\kappa_m} \bigl(e^{-2/\sqrt{\kappa_m}}\bigr)^k \|g\|. \tag{A.6}$$

**Typo.** The display before (A.6) prints the bound
$\|r_k\|^2 \le 72 \kappa_m (e^{-4 / (\sqrt{\kappa_m} m)})^k \|g\|^2$; the factor $m$ in the
exponent is a misprint. The printed display is true but weaker, and (A.6) does not follow from
it; (A.6) is the square root of the bound with exponent $-4 / \sqrt{\kappa_m}$ from (3.4).

The proof combines (3.34) with $\rho_k = 0$ (`GouldSimoncini.eq_3_34`), (3.4)
(`GouldSimoncini.corollary_3_2_i`) and (A.5) (`GouldSimoncini.eq_A_5`). For $k \ge m$ the residual
vanishes (`GouldSimoncini.krylov_grade_isCritical`). -/
theorem eq_A_6 (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    {xm : EuclideanSpace ℝ (Fin n)} {μm : ℝ}
    (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) (hμm : μm = 0) {k : ℕ}
    {xk : EuclideanSpace ℝ (Fin n)} {μk : ℝ} (hxk : IsKrylovTrustRegionMultiplier g H δ k xk μk) :
    ‖lagrangianGradient g H μk xk‖ ≤
      6 * √2 * √(kappaM hH g μm) * Real.exp (-2 / √(kappaM hH g μm)) ^ k * ‖g‖ := by
  set κ := kappaM hH g μm with hκdef
  have hrhs : 0 ≤ 6 * √2 * √κ * Real.exp (-2 / √κ) ^ k * ‖g‖ := by positivity
  rcases le_or_gt (grade g H) k with hmk | hkm
  · rw [krylov_grade_isCritical (hxk.of_grade_le hmk), norm_zero]
    exact hrhs
  obtain ⟨hμk0, hpos, -, hD⟩ := eq_A_5 hH hg hδ hm hμm
  have hμk : μk = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hxk.eq_zero_of_zero hδ
    · exact hμk0 k xk μk hk hkm.le hxk
  subst hμm hμk
  have hmax : lambdaPlusMin hH g ≤ lambdaPlusMax hH g := lambdaPlusMin_le_lambdaPlusMax hg
  have hbpos : 0 < lambdaPlusMax hH g := hpos.trans_le hmax
  have hκ : κ = lambdaPlusMax hH g / lambdaPlusMin hH g := by
    rw [hκdef, kappaM_def, add_zero, add_zero]
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨-, -, h34⟩ := eq_3_34 hH hg hm hxk.mem 0
  simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h34
  have hcor := corollary_3_2_i hH hm ((isKrylovTrustRegionIterate_iff hH hδ).2 ⟨0, hxk⟩)
  rw [← hκdef] at hcor
  set e := Real.exp (-4 / √κ) ^ k with he
  have he0 : 0 ≤ e := by positivity
  set r := lagrangianGradient g H 0 xk
  -- $\|r_k\|^2 \le 72 \kappa_m e \|g\|^2$.
  have hsq : ‖r‖ ^ 2 ≤ 72 * κ * e * ‖g‖ ^ 2 := by
    rw [div_le_iff₀ hbpos] at h34
    have h1 : q g H 0 - q g H xm ≤ ‖g‖ ^ 2 / lambdaPlusMin hH g := by simpa using hD
    have h2 : 72 * κ * e * ‖g‖ ^ 2 =
        2 * lambdaPlusMax hH g * (36 * (‖g‖ ^ 2 / lambdaPlusMin hH g) * e) := by
      rw [hκ]; field_simp; ring
    rw [h2]
    calc ‖r‖ ^ 2 ≤ 2 * (q g H xk - q g H xm) * lambdaPlusMax hH g := h34
      _ ≤ 2 * (36 * (q g H 0 - q g H xm) * e) * lambdaPlusMax hH g := by gcongr
      _ ≤ 2 * (36 * (‖g‖ ^ 2 / lambdaPlusMin hH g) * e) * lambdaPlusMax hH g := by gcongr
      _ = _ := by ring
  have hexp : (Real.exp (-2 / √κ) ^ k) ^ 2 = e := by
    rw [he, ← pow_mul, mul_comm, pow_mul, ← Real.exp_natCast_mul]
    norm_num [mul_div_assoc']
  have hsq2 : (6 * √2 * √κ * Real.exp (-2 / √κ) ^ k * ‖g‖) ^ 2 = 72 * κ * e * ‖g‖ ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hexp, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt hκ0]
    ring
  rw [← hsq2] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs two_ne_zero).1 hsq

/-! ### The last display of Appendix A -/

/-- **Appendix A** of [gould2020error], the identity of the last display. Let $H$ be symmetric,
$g \neq 0$, $m = \operatorname{grade}(H, g)$, let $x_m$ be a GLTR iterate (1.4) for $k = m$ with
Lagrange multiplier $\mu_m$, and let $B = (H + \mu_m I)^{-1}$ on $\mathcal{K}_m$
(`GouldSimoncini.krylovInverse`). Then for every $x_k \in \mathbb{R}^n$
$$x_k^T B x_k = (x_k - x_m)^T B (x_k - x_m) + 2 x_k^T B x_m - x_m^T B x_m,$$
and $B x_m = -B^2 g$, since $(H + \mu_m I) x_m = -g$. -/
theorem appendix_A_identity (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ}
    {xm : EuclideanSpace ℝ (Fin n)} {μm : ℝ}
    (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) (xk : EuclideanSpace ℝ (Fin n)) :
    ⟪xk, krylovInverse g H μm xk⟫ = ⟪xk - xm, krylovInverse g H μm (xk - xm)⟫ +
        2 * ⟪xk, krylovInverse g H μm xm⟫ - ⟪xm, krylovInverse g H μm xm⟫ ∧
      krylovInverse g H μm xm = -krylovInverse g H μm (krylovInverse g H μm g) := by
  have hu := isUnit_shiftedCompression hH (eq_2_10 hH hg hm).2
  refine ⟨?_, ?_⟩
  · have hs := inner_krylovInverse_left hH hu xm xk
    rw [real_inner_comm] at hs
    simp only [map_sub, inner_sub_left, inner_sub_right]
    linarith
  · have hcrit := krylov_grade_isCritical hm
    have hx : xm = -krylovInverse g H μm g := by
      have h := krylovInverse_shifted hu hm.mem
      have hsh : Ĥ xm + μm • xm = -g := by
        rw [eq_neg_iff_add_eq_zero, add_comm, ← add_assoc]; exact hcrit
      rw [hsh, map_neg] at h
      exact h.symm
    conv_lhs => rw [hx]
    rw [map_neg]

/-- **Appendix A** of [gould2020error], the last display as printed. For every symmetric
$H \in \mathbb{R}^{n \times n}$, $g \neq 0$, $\delta > 0$, every $k$, every GLTR iterate $x_k$ (1.4)
with Lagrange multiplier $\mu_k$ and every GLTR iterate $x_m$ for $m = \operatorname{grade}(H, g)$
with Lagrange multiplier $\mu_m$, with $B = (H + \mu_m I)^{-1}$ on $\mathcal{K}_m$,
$$x_k^T B x_k \le (x_k - x_m)^T B (x_k - x_m) - 2 g^T x_k.$$

This proposition is false (`GouldSimoncini.appendix_A_bound_counterexample`). The source seems to
replace $B x_m$ by $-g$ in `GouldSimoncini.appendix_A_identity`, whereas $B x_m = -B^2 g$. -/
def appendix_A_bound_printed : Prop :=
  ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (k : ℕ)
    (xk xm : EuclideanSpace ℝ (Fin n)) (μk μm : ℝ), H.IsHermitian → g ≠ 0 → 0 < δ →
    IsKrylovTrustRegionMultiplier g H δ k xk μk →
    IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm →
    ⟪xk, krylovInverse g H μm xk⟫ ≤ ⟪xk - xm, krylovInverse g H μm (xk - xm)⟫ - 2 * ⟪g, xk⟫

/-- The matrix $H = \operatorname{diag}(1/10, 1/2)$ of the counterexample. -/
private abbrev exH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1 / 2]

/-- The vector $g = (1, -1/2)$ of the counterexample. -/
private abbrev exG : EuclideanSpace ℝ (Fin 2) := !₂[1, -1 / 2]

private theorem exH_apply (a b : ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) exH : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) !₂[a, b] =
      !₂[a / 10, b / 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem inner_exH_nonneg (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪v, (Matrix.toEuclideanCLM (𝕜 := ℝ) exH : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) v +
      (0 : ℝ) • v⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private theorem eq_mk (v : EuclideanSpace ℝ (Fin 2)) : v = !₂[v 0, v 1] := by
  ext i; fin_cases i <;> rfl

/-- **Appendix A** of [gould2020error], the printed bound fails. Let
$H = \operatorname{diag}(1/10, 1/2)$, $g = (1, -1/2)$ and $\delta = 11$. The grade is $m = 2$, the
GLTR iterates are $x_1 = -\frac{g^T g}{g^T H g} g = (-\frac{50}{9}, \frac{25}{9})$ and
$x_2 = -H^{-1} g = (-10, 1)$, both interior with $\mu_1 = \mu_2 = 0$, and
$B = H^{-1} = \operatorname{diag}(10, 2)$. Then
$$x_1^T B x_1 = \frac{26250}{81} > \frac{17637}{81} = (x_1 - x_2)^T B (x_1 - x_2) - 2 g^T x_1,$$
so `GouldSimoncini.appendix_A_bound_printed` is false. -/
theorem appendix_A_bound_counterexample : ¬ appendix_A_bound_printed := by
  intro h
  have hH : exH.IsHermitian := by simp [Matrix.IsHermitian]
  have hg : exG ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    simp at this
  -- The grade is $2$ and $\mathcal{K}_2 = \mathbb{R}^2$.
  have hgrade : grade exG exH = 2 := by
    refine le_antisymm ((Krylov.grade_le_finrank _ _).trans (by simp)) ?_
    by_contra hlt
    have h1 := (Krylov.grade_le_iff _ _).1 (by omega : grade exG exH ≤ 1)
    rw [pow_one, Krylov.subspace_one, Submodule.mem_span_singleton] at h1
    obtain ⟨a, ha⟩ := h1
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) ha
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ha
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    linarith
  have htop : krylovSpace exG exH (grade exG exH) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Krylov.finrank_subspace, min_self, hgrade]
    simp
  have hK1 : ∀ v, v ∈ krylovSpace exG exH 1 ↔ ∃ a : ℝ, a • exG = v := fun v => by
    rw [krylovSpace, Krylov.subspace_one, Submodule.mem_span_singleton]
  -- The iterates and their multipliers.
  set x₁ : EuclideanSpace ℝ (Fin 2) := !₂[-50 / 9, 25 / 9]
  set x₂ : EuclideanSpace ℝ (Fin 2) := !₂[-10, 1]
  have hm₁ : IsKrylovTrustRegionMultiplier exG exH 11 1 x₁ 0 := by
    refine ⟨(hK1 _).2 ⟨-50 / 9, ?_⟩, ?_, le_rfl, by ring, fun v hv => ?_, fun v _ => ?_⟩
    · ext i; fin_cases i <;> norm_num [x₁]
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
      rw [EuclideanSpace.norm_sq_eq]; simp [x₁, Fin.sum_univ_two]; norm_num
    · obtain ⟨a, rfl⟩ := (hK1 v).1 hv
      rw [lagrangianGradient_def, exH_apply]
      simp [x₁, PiLp.inner_apply, Fin.sum_univ_two]; ring
    · exact inner_exH_nonneg v
  have hm₂ : IsKrylovTrustRegionMultiplier exG exH 11 (grade exG exH) x₂ 0 := by
    refine ⟨by rw [htop]; trivial, ?_, le_rfl, by ring, fun v _ => ?_, fun v _ => ?_⟩
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
      rw [EuclideanSpace.norm_sq_eq]; simp [x₂, Fin.sum_univ_two]; norm_num
    · have : lagrangianGradient exG exH 0 x₂ = 0 := by
        rw [lagrangianGradient_def, exH_apply]
        ext i; fin_cases i <;> norm_num
      rw [this, inner_zero_left]
    · exact inner_exH_nonneg v
  -- The inverse $B = H^{-1}$.
  have hu := isUnit_shiftedCompression hH (eq_2_10 hH hg hm₂).2
  have hB : ∀ a b : ℝ, krylovInverse exG exH 0 !₂[a, b] = !₂[10 * a, 2 * b] := fun a b => by
    have hmem : (!₂[10 * a, 2 * b] : EuclideanSpace ℝ (Fin 2)) ∈
        krylovSpace exG exH (grade exG exH) := by rw [htop]; trivial
    have := krylovInverse_shifted hu hmem
    rw [exH_apply, zero_smul, add_zero, show 10 * a / 10 = a by ring,
      show 2 * b / 2 = b by ring] at this
    exact this
  have hx₁₂ : x₁ - x₂ = !₂[40 / 9, 16 / 9] := by
    ext i; fin_cases i <;> simp [x₁, x₂] <;> norm_num
  have key := h 2 exG exH 11 1 x₁ x₂ 0 0 hH hg (by norm_num) hm₁ hm₂
  rw [hx₁₂, hB, hB] at key
  simp [x₁, PiLp.inner_apply, Fin.sum_univ_two] at key
  norm_num at key

end GouldSimoncini
