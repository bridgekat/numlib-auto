/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos
import Numlib.Optimization.NewtonCG.MinEigOracle
import NumlibSurface.RoyerONeillWright.AppendixA
import NumlibSurface.RoyerONeillWright.Section04

/-!
# Royer, O'Neill and Wright, Appendix B: Implementing Procedure 2 via Lanczos and conjugate gradient

This module formalizes Appendix B of [royer2020newton]. For a symmetric operator $\bar H$ on $E$
and $b \in E$, the Lanczos method explores the Krylov subspaces
$$\mathcal{K}_t(b, \bar H) = \operatorname{span}\{b, \bar H b, \dots, \bar H^t b\} \tag{41}$$
and estimates the extreme eigenvalues of $\bar H$ by the extreme values $\xi_{\min}(\bar H, b, t)$
and $\xi_{\max}(\bar H, b, t)$ of $z^\top \bar H z$ over the unit vectors of $\mathcal{K}_t$ (42).
For $b$ uniformly distributed on the unit sphere, Lemma 9 bounds the probability that these
estimates are poor, after Kuczyński and Woźniakowski [kuczynski1992estimating]. Appendix B.2 runs
CG (Algorithm 4) on $\bar H y = b$: its directions span the same Krylov subspaces (49), its
iterates minimize the quadratic over them (50), and it meets nonpositive curvature exactly at the
first Krylov subspace that contains such a direction (Theorem 5). With a random $b$, this makes
CG on the shifted operator $H + \frac{\varepsilon}{2} I$ an implementation of Procedure 2
(Corollary 3, which proves Theorem 1).

The probabilistic results specialize `Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos`,
where the bound of Kuczyński and Woźniakowski is proved from the slab bound of the uniform
distribution on the sphere. The results on CG specialize
`Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix`.

## Main definitions

* Display (41), `RoyerONeillWright.equation_41`: the Krylov subspace $\mathcal{K}_t(b, \bar H)$.
* Display (42), `RoyerONeillWright.equation_42a` and `RoyerONeillWright.equation_42b`: the extreme
  Ritz values $\xi_{\min}(\bar H, b, t)$ and $\xi_{\max}(\bar H, b, t)$.
* Display (53), `RoyerONeillWright.equation_53`: the estimate of $\|H\|$.
* Algorithm 5, `RoyerONeillWright.algorithm_5`: the Lanczos method with estimation of $\|H\|$,
  with its value `RoyerONeillWright.algorithm_5_lambda` and its cost
  `RoyerONeillWright.algorithm_5_cost`.

## Main results

* Display (43), `RoyerONeillWright.equation_43_of_ne_zero`: $\mathcal{K}_t(b, a_1 I + a_2 H) =
  \mathcal{K}_t(b, H)$ for $a_2 \ne 0$; `RoyerONeillWright.equation_43_counterexample` shows that
  $a_2 \ne 0$ is needed.
* Lemma 9, `RoyerONeillWright.lemma_9`: (44) and (47) hold with probability at least $1 - \delta$
  under (45); `RoyerONeillWright.equation_46` gives the sufficient condition (46).
* Displays (49)–(50), `RoyerONeillWright.equation_49`: the directions and the residuals of CG span
  the Krylov subspaces, $\bar H$ is positive definite on them, and the iterates minimize the
  quadratic over them.
* Theorem 5, `RoyerONeillWright.theorem_5`: CG terminates with a direction of nonpositive curvature
  exactly at the first Krylov subspace that contains one.
* Corollary 3, `RoyerONeillWright.corollary_3_a` and `RoyerONeillWright.corollary_3_b`: CG on
  $H + \frac{\varepsilon}{2} I$ with a random right-hand side detects $\lambda_{\min}(H) <
  -\varepsilon$ within $\bar J$ iterations (52), with probability at least $1 - \delta$.
* Lemma 10, `RoyerONeillWright.lemma_10`: Algorithm 5 meets (54) within (55) iterations with
  probability at least $1 - \delta$; `RoyerONeillWright.lemma_10_remark` and
  `RoyerONeillWright.lemma_10_remark_counterexample` treat the remark after Lemma 10.

## Conventions

* The Krylov subspace $\mathcal{K}_t(b, \bar H)$ of the source has dimension at most $t + 1$; it is
  `Krylov.subspace H b (t + 1)` of the backbone, whose index is the number of spanning vectors.
* $\lambda_{\min}(\bar H)$ and $\lambda_{\max}(\bar H)$ are the infimum and the supremum of the
  Rayleigh quotient, `⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y` and the corresponding `⨆`.
* "$b$ is uniformly distributed on the unit sphere" refers to the measure
  `MeasureTheory.Measure.uniformSphere E` on `Metric.sphere (0 : E) 1`. "With probability at least
  $1 - \delta$" means that the failure set has outer measure at most $\delta$, so no measurability
  is needed.

## Deviations from the source

* **Display (43)** (correction). The shift invariance fails for $a_2 = 0$; it is stated for
  $a_2 \ne 0$, the only case that the paper uses. See `RoyerONeillWright.equation_43_of_ne_zero`
  and `RoyerONeillWright.equation_43_counterexample`.
* **Lemma 9** (reading and generalization). The Ritz values are indexed as in (42), so that
  $\xi(\bar H, b, k)$ is taken over $\mathcal{K}_k(b, \bar H)$; the bound also holds over the
  $k$-dimensional subspace that $k$ Lanczos iterations produce
  (`Lanczos.measure_maxRitz_gap_gt_le`). $\delta \in (0, 1)$ is not needed. See
  `RoyerONeillWright.lemma_9`.
* **Theorem 5** (generalization). The source assumes $\|b\| = 1$, which is not needed. See
  `RoyerONeillWright.theorem_5`.
* **Corollary 3** (typo and reading). "Uniformly on the unit ball" is the unit sphere, $\delta \in
  (0, 1)$, and part (b) bounds the probability that CG runs $\bar J$ iterations without
  terminating although $\lambda_{\min}(H) < -\varepsilon$. See `RoyerONeillWright.corollary_3_a`
  and `RoyerONeillWright.corollary_3_b`.
* **Algorithm 5** (typo). $j_{total}$ is $\min\{n, \dots\}$, not $\min\{j_M, \dots\}$. See
  `RoyerONeillWright.algorithm_5`.
* **Lemma 10** (proof gap). The printed proof applies Lemma 2 with $M \leftarrow 2\|H\|$, which
  can need more than $j_{total}$ iterations; the proof here uses the bound $\|H\|$. In its first
  case $\xi_{\max} \ge \frac34\lambda_{\min}$ should read $\xi_{\max} \ge \frac34\lambda_{\max}$.
  See `RoyerONeillWright.lemma_10`.
* **Algorithm 5, Lemma 10 and the remark after it** (reading). The source allows $\delta \in
  [0, 1)$, but $\ln(25n/\delta^2)$ is undefined for $\delta = 0$; here $\delta \in (0, 1)$. See
  `RoyerONeillWright.lemma_10` and `RoyerONeillWright.lemma_10_remark`.
* **Remark after Lemma 10** (correction). The count (27) with $\mathcal{C}_{meo} =
  \ln(25n/\delta^2)\sqrt{U_H}/\sqrt2$ needs $2U_H \ge \varepsilon$. See
  `RoyerONeillWright.lemma_10_remark` and `RoyerONeillWright.lemma_10_remark_counterexample`.
-/

open MeasureTheory Metric Module Real Set
open scoped RealInnerProductSpace

namespace RoyerONeillWright

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Krylov subspaces and Ritz values -/

/-- **Display (41)** of [royer2020newton]. For an operator $\bar H$ on $E$, $b \in E$ and
$t \in \mathbb{N}$, the **Krylov subspace**
$$\mathcal{K}_t(b, \bar H) = \operatorname{span}\{b, \bar H b, \dots, \bar H^t b\}.$$

It is `Krylov.subspace H b (t + 1)`, the span of the first $t + 1$ vectors $\bar H^i b$. -/
def equation_41 (H : E →L[ℝ] E) (b : E) (t : ℕ) : Submodule ℝ E :=
  Krylov.subspace (H : E →ₗ[ℝ] E) b (t + 1)

/-- **Display (42a)** of [royer2020newton]. For an operator $\bar H$ on $E$, $b \in E$ and
$t \in \mathbb{N}$, the **smallest Ritz value**
$$\xi_{\min}(\bar H, b, t) = \min\{z^\top \bar H z \mid \|z\| = 1,\ z \in \mathcal{K}_t(b,
  \bar H)\}.$$

It is `Lanczos.minRitz H b (t + 1)`, defined as an infimum, with the value $0$ when
$\mathcal{K}_t(b, \bar H) = 0$; on a finite-dimensional space and for $b \ne 0$ the minimum is
attained (`Lanczos.exists_minRitz_eq`). -/
noncomputable def equation_42a (H : E →L[ℝ] E) (b : E) (t : ℕ) : ℝ :=
  Lanczos.minRitz H b (t + 1)

/-- **Display (42b)** of [royer2020newton]. For an operator $\bar H$ on $E$, $b \in E$ and
$t \in \mathbb{N}$, the **largest Ritz value**
$$\xi_{\max}(\bar H, b, t) = \max\{z^\top \bar H z \mid \|z\| = 1,\ z \in \mathcal{K}_t(b,
  \bar H)\}.$$

It is `Lanczos.maxRitz H b (t + 1)`, with the value $0$ when $\mathcal{K}_t(b, \bar H) = 0$. -/
noncomputable def equation_42b (H : E →L[ℝ] E) (b : E) (t : ℕ) : ℝ :=
  Lanczos.maxRitz H b (t + 1)

/-- **Display (43)** of [royer2020newton], corrected. Let $H$ be an operator on $E$, $b \in E$
and $a_1, a_2 \in \mathbb{R}$ with $a_2 \ne 0$. Then for every $t$,
$$\mathcal{K}_t(b, a_1 I + a_2 H) = \mathcal{K}_t(b, H).$$

**Correction.** The source states this for all $(a_1, a_2) \in \mathbb{R}^2$. For $a_2 = 0$ it
fails: $\mathcal{K}_1(b, a_1 I) = \operatorname{span}\{b\}$ while $\mathcal{K}_1(b, H)$ can have
dimension $2$ (`RoyerONeillWright.equation_43_counterexample`). The paper uses only
$a_2 = 1$.

The proof specializes `Lanczos.subspace_smul_add`. -/
theorem equation_43_of_ne_zero (H : E →L[ℝ] E) (b : E) {a₂ : ℝ} (ha : a₂ ≠ 0) (a₁ : ℝ) (t : ℕ) :
    equation_41 (a₁ • 1 + a₂ • H) b t = equation_41 H b t := by
  rw [equation_41, equation_41, add_comm]
  exact Lanczos.subspace_smul_add H b ha a₁ (t + 1)

/-- The operator $x \mapsto \langle e_0, x\rangle e_0$ on $\mathbb{R}^2$, used in
`RoyerONeillWright.equation_43_counterexample`. -/
private noncomputable def projFirst : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ (EuclideanSpace.single 0 1)).smulRight (EuclideanSpace.single 0 1)

/-- **Display (43)** of [royer2020newton], counterexample for $a_2 = 0$. On $E = \mathbb{R}^2$,
let $H$ be the orthogonal projection onto the first coordinate axis, $b = (1, 1)$, $a_1 = 1$ and
$a_2 = 0$. Then
$$\mathcal{K}_1(b, a_1 I + a_2 H) \ne \mathcal{K}_1(b, H).$$
Indeed $Hb = (1, 0) \in \mathcal{K}_1(b, H)$ is not a multiple of $b$, while
$\mathcal{K}_1(b, I) = \operatorname{span}\{b\}$. So the printed shift invariance (43) fails
for $a_2 = 0$. -/
theorem equation_43_counterexample :
    ∃ (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)) (a₁ a₂ : ℝ) (t : ℕ),
      equation_41 (a₁ • 1 + a₂ • H) b t ≠ equation_41 H b t := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨projFirst, e₀ + e₁, 1, 0, 1, fun h => ?_⟩
  rw [one_smul, zero_smul, add_zero] at h
  have hHb : projFirst (e₀ + e₁) = e₀ := by
    simp [projFirst, e₀, e₁, EuclideanSpace.inner_single_left]
  have hmem : e₀ ∈ equation_41 projFirst (e₀ + e₁) 1 := by
    have := Krylov.pow_apply_mem_subspace
      (A := ((projFirst : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (v := e₀ + e₁) (m := 1 + 1)
      (i := 1) (by norm_num)
    rw [pow_one, ContinuousLinearMap.coe_coe, hHb] at this
    exact this
  rw [← h, equation_41, Krylov.subspace_eq_span_image_Iio] at hmem
  have himg : (fun i : ℕ => (((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ^ i) (e₀ + e₁)) '' Iio (1 + 1) ⊆
      {e₀ + e₁} := by
    rintro _ ⟨i, -, rfl⟩
    simp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Submodule.span_mono himg hmem)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
  have hc0 : c = 1 := by simpa [e₀, e₁] using h0
  have hc1 : c = 0 := by simpa [e₀, e₁] using h1
  exact one_ne_zero (hc0.symm.trans hc1)

/-! ### Lemma 9 -/

section Lemma9

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E}

open MeasureTheory.Measure

/-- **Lemma 9** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$ of dimension
$n$, let $b$ be uniformly distributed on the unit sphere, $\bar\epsilon \in [0, 1)$ and
$\delta \in (0, 1)$, and let $k$ satisfy (45):
$$k = n \quad\text{or}\quad 1.648\sqrt n \exp(-\sqrt{\bar\epsilon}(2k - 1)) \le \delta.$$
Then (44) and (47) each hold with probability at least $1 - \delta$:
$$\lambda_{\max}(\bar H) - \xi_{\max}(\bar H, b, k) \le \bar\epsilon(\lambda_{\max}(\bar H) -
  \lambda_{\min}(\bar H)), \qquad \xi_{\min}(\bar H, b, k) - \lambda_{\min}(\bar H) \le
  \bar\epsilon(\lambda_{\max}(\bar H) - \lambda_{\min}(\bar H)).$$

**Generalization.** The source takes $\delta \in (0, 1)$; the statement holds for every
$\delta$.

**Reading.** The source says "after $k$ iterations of randomized Lanczos" and refers to (42) for
$\xi(\bar H, b, k)$, which is taken over $\mathcal{K}_k(b, \bar H)$; $k$ iterations produce only
$\mathcal{K}_{k-1}(b, \bar H)$. The statement follows (42). The bound also holds over the
$k$-dimensional subspace (`Lanczos.measure_maxRitz_gap_gt_le`,
`Lanczos.measure_minRitz_gap_gt_le`), which is the stronger form.

"With probability at least $1 - \delta$" means that the outer measure under
`MeasureTheory.Measure.uniformSphere E` of the set of $b$ that violate the inequality is at most
$\delta$. -/
theorem lemma_9 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {k : ℕ}
    (hk : k = finrank ℝ E ∨ 1.648 * √(finrank ℝ E) * exp (-(√ε * (2 * k - 1))) ≤ δ) :
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) - equation_42b H b k} ≤ ENNReal.ofReal δ ∧
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) <
      equation_42a H b k - ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y} ≤ ENNReal.ofReal δ := by
  rcases hk with hk | hk
  · have hk' : finrank ℝ E ≤ k + 1 := by omega
    exact ⟨(Lanczos.measure_maxRitz_gap_gt_eq_zero hH hε0 hk').le.trans zero_le,
      (Lanczos.measure_minRitz_gap_gt_eq_zero hH hε0 hk').le.trans zero_le⟩
  · have hle : ENNReal.ofReal (1.648 * √(finrank ℝ E) * exp (-(√ε * (2 * ((k + 1 : ℕ) : ℝ) - 1))))
        ≤ ENNReal.ofReal δ := by
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hk)
      gcongr
      nlinarith [Real.sqrt_nonneg ε]
    exact ⟨(Lanczos.measure_maxRitz_gap_gt_le hH hε0 hε1 (k + 1)).trans hle,
      (Lanczos.measure_minRitz_gap_gt_le hH hε0 hε1 (k + 1)).trans hle⟩

/-- **Display (46)** of [royer2020newton], the sufficient condition of Lemma 9. Let $\bar H$ be a
symmetric operator on $E$ of dimension $n$, let $b$ be uniformly distributed on the unit sphere,
$\bar\epsilon \in (0, 1)$, $\delta \in (0, 1)$ and
$$k \ge \min\Big\{n, 1 + \Big\lceil \frac{1}{4\sqrt{\bar\epsilon}}\ln\frac{2.75\, n}{\delta^2}
  \Big\rceil\Big\}.$$
Then (44) and (47) each hold with probability at least $1 - \delta$, with
$\xi(\bar H, b, k)$ as in (42).

The ceiling is `Nat.ceil`. The proof specializes `Lanczos.measure_ritz_gap_gt_le_of_le`. -/
theorem equation_46 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : min (finrank ℝ E) (1 + ⌈1 / (4 * √ε) * log (2.75 * finrank ℝ E / δ ^ 2)⌉₊) ≤ k) :
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) - equation_42b H b k} ≤ ENNReal.ofReal δ ∧
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) <
      equation_42a H b k - ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y} ≤ ENNReal.ofReal δ :=
  Lanczos.measure_ritz_gap_gt_le_of_le hH hε0 hε1 hδ0 hδ1 (hk.trans (Nat.le_succ k))

end Lemma9

/-! ### CG and the Krylov subspaces -/

section CG

variable [FiniteDimensional ℝ E] {H : E →L[ℝ] E} {b : E}

/-- The image of $\{0, \dots, i\}$ under a sequence is the range of its restriction to
`Fin (i + 1)`. -/
private theorem image_Iic_eq_range {α : Type*} (f : ℕ → α) (i : ℕ) :
    f '' Iic i = Set.range fun l : Fin (i + 1) => f l := by
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l, Nat.lt_succ_of_le hl⟩, rfl⟩
  · rintro ⟨l, rfl⟩; exact ⟨l, Nat.le_of_lt_succ l.2, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The Krylov subspace of the right-hand side $b$ is that of the backbone CG for $g = -b$. -/
private theorem krylov_eq (H : E →L[ℝ] E) (b : E) (m : ℕ) :
    Krylov.subspace (H : E →ₗ[ℝ] E) (-(-b) - (H : E →ₗ[ℝ] E) 0) m =
      Krylov.subspace (H : E →ₗ[ℝ] E) b m := by
  simp

/-- The smallest Ritz value detects nonpositive curvature. Let $E$ be finite-dimensional,
$\bar H$ an operator on $E$, $b \ne 0$ and $t \in \mathbb{N}$. Then $\mathcal{K}_t(b, \bar H)$
contains a nonzero $z$ with $z^\top \bar H z \le 0$ if and only if
$\xi_{\min}(\bar H, b, t) \le 0$. -/
theorem exists_nonpos_iff_equation_42a_nonpos (hb : b ≠ 0) (t : ℕ) :
    (∃ z ∈ equation_41 H b t, z ≠ 0 ∧ ⟪z, H z⟫ ≤ 0) ↔ equation_42a H b t ≤ 0 := by
  constructor
  · rintro ⟨z, hz, hz0, hzH⟩
    have h := Lanczos.minRitz_mul_norm_sq_le (A := H) (b := b) (k := t + 1) hz
    rw [real_inner_comm] at hzH
    have hz2 : 0 < ‖z‖ ^ 2 := by positivity
    by_contra hpos
    push Not at hpos
    exact absurd (h.trans hzH) (not_le.2 (mul_pos hpos hz2))
  · intro h
    obtain ⟨v, hv, hv1, hvH⟩ := Lanczos.exists_minRitz_eq (A := H) hb (Nat.succ_pos t)
    refine ⟨v, hv, fun h0 => by simp [h0] at hv1, ?_⟩
    rw [real_inner_comm, hvH]
    exact h

omit [FiniteDimensional ℝ E] in
/-- **Displays (49)–(50)** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$,
$b \in E$ and $t \in \mathbb{N}$, and apply Algorithm 4 with $g = -b$. Suppose that
$p_i^\top \bar H p_i > 0$ for $i = 0, 1, \dots, t$, so that the algorithm does not terminate with
$j \le t$. Then

* (49) for $i = 0, 1, \dots, t$,
  $$\operatorname{span}\{p_0, \dots, p_i\} = \operatorname{span}\{r_0, \dots, r_i\} =
    \mathcal{K}_i(b, \bar H);$$
* $\bar H$ is positive definite on $\mathcal{K}_t(b, \bar H)$: $z^\top \bar H z > 0$ for every
  nonzero $z \in \mathcal{K}_t(b, \bar H)$;
* (50) $y_{t+1}$ is the unique minimizer of $\frac12 y^\top \bar H y - b^\top y$ over
  $\mathcal{K}_t(b, \bar H)$: it lies in $\mathcal{K}_t(b, \bar H)$, and every other
  $y \in \mathcal{K}_t(b, \bar H)$ has a larger value.

The quadratic $\frac12 y^\top \bar H y - b^\top y$ is `RoyerONeillWright.equation_38 H (-b)`. The
spans are `Submodule.span ℝ` of the images of `Set.Iic i`. The proof specializes
`CG.span_direction_eq_of_pos_prefix`, `CG.inner_apply_pos_of_mem_subspace_of_pos_prefix` and the
Galerkin property `CG.isGalerkinIterate_of_pos_prefix`. -/
theorem equation_49 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ}
    (hpos : ∀ i ≤ t, 0 < ⟪(algorithm_4 H (-b) i).p, H (algorithm_4 H (-b) i).p⟫) :
    (∀ i ≤ t,
      Submodule.span ℝ ((fun l => (algorithm_4 H (-b) l).p) '' Iic i) =
          Submodule.span ℝ ((fun l => (algorithm_4 H (-b) l).r) '' Iic i) ∧
        Submodule.span ℝ ((fun l => (algorithm_4 H (-b) l).r) '' Iic i) = equation_41 H b i) ∧
    (∀ z ∈ equation_41 H b t, z ≠ 0 → 0 < ⟪z, H z⟫) ∧
    ((algorithm_4 H (-b) (t + 1)).x ∈ equation_41 H b t ∧
      ∀ y ∈ equation_41 H b t, y ≠ (algorithm_4 H (-b) (t + 1)).x →
        equation_38 H (-b) (algorithm_4 H (-b) (t + 1)).x < equation_38 H (-b) y) := by
  have hpos' : ∀ i < t + 1, 0 < RCLike.re (inner ℝ ((H : E →ₗ[ℝ] E)
      (CG.iterate (H : E →ₗ[ℝ] E) (-(-b)) 0 i).p) (CG.iterate (H : E →ₗ[ℝ] E) (-(-b)) 0 i).p) := by
    intro i hi
    have := hpos i (Nat.le_of_lt_succ hi)
    simpa [real_inner_comm] using this
  -- positive definiteness on the Krylov subspace
  have hposdef : ∀ z ∈ equation_41 H b t, z ≠ 0 → 0 < ⟪z, H z⟫ := by
    intro z hz hz0
    have := CG.inner_apply_pos_of_mem_subspace_of_pos_prefix (A := (H : E →ₗ[ℝ] E)) (-(-b)) 0 hH
      (t := t) (fun l hl => hpos' l (Nat.lt_succ_of_le hl)) (by rw [krylov_eq]; exact hz) hz0
    simpa [real_inner_comm] using this
  refine ⟨fun i hi => ?_, hposdef, ?_⟩
  · have hspan := CG.span_direction_eq_of_pos_prefix (A := (H : E →ₗ[ℝ] E)) (-(-b)) 0 (k := i)
      fun l hl => hpos' l (by omega)
    rw [krylov_eq] at hspan
    have hp : Submodule.span ℝ ((fun l => (algorithm_4 H (-b) l).p) '' Iic i) =
        equation_41 H b i := by
      rw [image_Iic_eq_range, equation_41, ← hspan]
      rfl
    have hr_le : Submodule.span ℝ ((fun l => (algorithm_4 H (-b) l).r) '' Iic i) ≤
        equation_41 H b i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      have := CG.residual_mem_subspace (H : E →ₗ[ℝ] E) (-(-b)) 0 l
      rw [krylov_eq] at this
      change (algorithm_4 H (-b) l).r ∈ _
      rw [algorithm_4_r]
      exact Submodule.neg_mem _ (Krylov.subspace_mono _ _ (Nat.succ_le_succ hl) this)
    have hp_le : Submodule.span ℝ ((fun l => (algorithm_4 H (-b) l).p) '' Iic i) ≤
        Submodule.span ℝ ((fun l => (algorithm_4 H (-b) l).r) '' Iic i) := by
      rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      change (algorithm_4 H (-b) l).p ∈ _
      rw [lemma_7_property_6 (j := i) (fun i' hi' => hpos i' (by omega)) hl]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨k, ?_, rfl⟩))
      exact (Nat.le_of_lt_succ (Finset.mem_range.1 hk)).trans hl
    have hr : Submodule.span ℝ ((fun l => (algorithm_4 H (-b) l).r) '' Iic i) =
        equation_41 H b i := le_antisymm hr_le (hp ▸ hp_le)
    exact ⟨hp.trans hr.symm, hr⟩
  · have hmem : (algorithm_4 H (-b) (t + 1)).x ∈ equation_41 H b t := by
      have := CG.iterate_sub_mem (A := (H : E →ₗ[ℝ] E)) (-(-b)) 0 (t + 1)
      rw [sub_zero, krylov_eq] at this
      exact this
    refine ⟨hmem, fun y hy hne => ?_⟩
    set x := (algorithm_4 H (-b) (t + 1)).x
    have hgal := (CG.isGalerkinIterate_of_pos_prefix (A := (H : E →ₗ[ℝ] E)) (-(-b)) 0 hH
      (k := t + 1) hpos').orth
    rw [krylov_eq] at hgal
    have hd : y - x ∈ equation_41 H b t := Submodule.sub_mem _ hy hmem
    have horth : ⟪y - x, -(-b) - H x⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hgal _ hd
    have hq := LinearMap.IsSymmetric.energyFunctional_add hH (-(-b)) x (y - x)
    rw [add_sub_cancel] at hq
    have h2 : RCLike.re ⟪(H : E →ₗ[ℝ] E) x - -(-b), y - x⟫ = 0 := by
      rw [RCLike.re_to_real, ← neg_sub, inner_neg_left, ContinuousLinearMap.coe_coe,
        real_inner_comm, horth, neg_zero]
    have hc : 0 < RCLike.re ⟪(H : E →ₗ[ℝ] E) (y - x), y - x⟫ := by
      simpa [real_inner_comm] using hposdef (y - x) hd (sub_ne_zero.2 hne)
    simp only [equation_38]
    rw [hq, h2]
    linarith

/-- **Theorem 5** of [royer2020newton]. Let $E$ be finite-dimensional, $\bar H$ a symmetric
operator on $E$ and $b \in E$, and apply Algorithm 4 to the quadratic (38) with $g = -b$. Let
$J$ be the smallest $t \ge 0$ such that $\mathcal{K}_t(b, \bar H)$ contains a nonzero $z$ with
$z^\top \bar H z \le 0$ (equivalently, by
`RoyerONeillWright.exists_nonpos_iff_equation_42a_nonpos`, the smallest $t$ with
$\xi_{\min}(\bar H, b, t) \le 0$). Then Algorithm 4 terminates with $j = J$ and
$p_J^\top \bar H p_J \le 0$: the loop runs at the iterations $0, \dots, J - 1$, it stops at $J$,
and moreover $p_J \ne 0$, $r_J \ne 0$ and $p_J^\top \bar H p_J \le 0$.

**Generalization.** The source assumes $\|b\| = 1$; the statement holds for every $b$ (the
existence of $J$ forces $b \ne 0$).

The loop condition is `RoyerONeillWright.Algorithm4Loop`. The proof specializes
`CG.inner_apply_direction_nonpos_of_isLeast`. -/
theorem theorem_5 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {J : ℕ}
    (hJ : IsLeast {t : ℕ | ∃ z ∈ equation_41 H b t, z ≠ 0 ∧ ⟪z, H z⟫ ≤ 0} J) :
    (∀ i < J, Algorithm4Loop H (-b) i) ∧ ¬ Algorithm4Loop H (-b) J ∧
      (algorithm_4 H (-b) J).p ≠ 0 ∧ (algorithm_4 H (-b) J).r ≠ 0 ∧
      ⟪(algorithm_4 H (-b) J).p, H (algorithm_4 H (-b) J).p⟫ ≤ 0 := by
  have hJ' : IsLeast {t : ℕ | ∃ z ∈ Krylov.subspace (H : E →ₗ[ℝ] E) b (t + 1), z ≠ 0 ∧
      RCLike.re (inner ℝ ((H : E →ₗ[ℝ] E) z) z) ≤ 0} J := by
    have : {t : ℕ | ∃ z ∈ Krylov.subspace (H : E →ₗ[ℝ] E) b (t + 1), z ≠ 0 ∧
        RCLike.re (inner ℝ ((H : E →ₗ[ℝ] E) z) z) ≤ 0} =
        {t : ℕ | ∃ z ∈ equation_41 H b t, z ≠ 0 ∧ ⟪z, H z⟫ ≤ 0} := by
      ext t; simp [equation_41, real_inner_comm]
    rw [this]; exact hJ
  obtain ⟨hpre, hr, hp, hcurv⟩ :=
    CG.inner_apply_direction_nonpos_of_isLeast (A := (H : E →ₗ[ℝ] E)) (b := b) hH hJ'
  have hcurv' : ⟪(algorithm_4 H (-b) J).p, H (algorithm_4 H (-b) J).p⟫ ≤ 0 := by
    simpa [real_inner_comm] using hcurv
  refine ⟨fun i hi => ?_, fun h => absurd h.1 (not_lt.2 hcurv'), by simpa using hp,
    by simpa using hr, hcurv'⟩
  rw [algorithm4Loop_iff]
  simpa [real_inner_comm] using (hpre i hi).1

end CG

/-! ### Corollary 3 -/

section Corollary3

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E}

open MeasureTheory.Measure

/-- The event of Corollary 3 (a): Algorithm 4 for $\bar H = H + \frac{\varepsilon}{2} I$ and
$g = -b$ stops at some $j < k$ with a direction $p_j \ne 0$ such that $p_j^\top \bar H p_j \le 0$
and $p_j^\top H p_j \le -\frac{\varepsilon}{2}\|p_j\|^2$. -/
def Corollary3Event (H : E →L[ℝ] E) (ε : ℝ) (b : E) (k : ℕ) : Prop :=
  ∃ j < k, (∀ i < j, Algorithm4Loop (H + (ε / 2) • 1) (-b) i) ∧
    (algorithm_4 (H + (ε / 2) • 1) (-b) j).p ≠ 0 ∧
    ⟪(algorithm_4 (H + (ε / 2) • 1) (-b) j).p,
      (H + (ε / 2) • 1) (algorithm_4 (H + (ε / 2) • 1) (-b) j).p⟫ ≤ 0 ∧
    ⟪(algorithm_4 (H + (ε / 2) • 1) (-b) j).p, H (algorithm_4 (H + (ε / 2) • 1) (-b) j).p⟫ ≤
      -(ε / 2) * ‖(algorithm_4 (H + (ε / 2) • 1) (-b) j).p‖ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The detection event of the backbone implies the event of Corollary 3 (a). -/
private theorem corollary3Event_of_detects {ε : ℝ} {b : E} {k : ℕ}
    (h : CG.DetectsNegCurvature H ε b k) : Corollary3Event H ε b k := by
  obtain ⟨j, hj, hp0, hpH, hpre, hneg⟩ := h
  have hp : ∀ i, (algorithm_4 (H + (ε / 2) • 1) (-b) i).p = CG.shiftedDirection H ε b i := by
    intro i; simp [algorithm_4_p, CG.shiftedDirection]
  refine ⟨j, hj, fun i hi => ?_, by rw [hp]; exact hp0, ?_, ?_⟩
  · rw [algorithm4Loop_iff, hp, real_inner_comm]; exact hpre i hi
  · rw [hp, real_inner_comm]; exact hpH
  · rw [hp, real_inner_comm]; exact hneg

/-- **Corollary 3 (a)** of [royer2020newton]. Let $H$ be a symmetric operator on $E$ of dimension
$n$ with $\|H\| \le M$, $\varepsilon > 0$, $\delta \in (0, 1)$, and let $b$ be uniformly
distributed on the unit sphere. Apply Algorithm 4 to $\bar H = H + \frac{\varepsilon}{2} I$ and
$g = -b$, and let
$$\bar J = \min\Big\{n, 1 + \Big\lceil \frac{\ln(2.75 n/\delta^2)}{2}
  \sqrt{\frac{M}{\varepsilon}} \Big\rceil\Big\}. \tag{52}$$
If $\lambda_{\min}(H) < -\varepsilon$, then with probability at least $1 - \delta$ Algorithm 4
stops at an iteration $j < \bar J$ with a direction $p_j \ne 0$ such that
$p_j^\top \bar H p_j \le 0$ and
$$p_j^\top H p_j \le -\frac{\varepsilon}{2}\|p_j\|^2.$$
The statement holds for every $k \ge \bar J$ in place of $\bar J$.

**Reading.** "Uniformly on the unit ball" is the unit sphere, as in Theorem 1, and
$\delta \in (0, 1)$. The source states $j \le \bar J$; the proof gives $j < \bar J$, because
$\bar J$ iterations of Lanczos explore $\mathcal{K}_{\bar J - 1}(b, \bar H)$. "With probability
at least $1 - \delta$" bounds the outer measure of the failure set under
`MeasureTheory.Measure.uniformSphere E` by $\delta$.

The event is `RoyerONeillWright.Corollary3Event`. The proof specializes
`CG.measure_not_detect_le`. -/
theorem corollary_3_a (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M ε δ : ℝ} (hHM : ‖H‖ ≤ M)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hneg : (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε) {k : ℕ}
    (hk : min (finrank ℝ E) (1 + ⌈log (2.75 * finrank ℝ E / δ ^ 2) / 2 * √(M / ε)⌉₊) ≤ k) :
    uniformSphere E {b | ¬Corollary3Event H ε (b : E) k} ≤ ENNReal.ofReal δ := by
  have hk' : min (finrank ℝ E) (1 + ⌈1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε)⌉₊) ≤
      k := by
    convert hk using 5; ring
  refine le_trans (measure_mono fun b hb => ?_)
    (CG.measure_not_detect_le hH hHM hε hδ0 hδ1 hneg hk')
  exact fun hd => hb (corollary3Event_of_detects hd)

/-- **Corollary 3 (b)** of [royer2020newton]. Let $H$ be a symmetric operator on $E$ of dimension
$n$ with $\|H\| \le M$, $\varepsilon > 0$, $\delta \in (0, 1)$, let $b$ be uniformly distributed
on the unit sphere, and let $\bar J$ be as in (52). Then

* for every $b$ and $t$, if Algorithm 4 for $\bar H = H + \frac{\varepsilon}{2} I$ and $g = -b$
  runs the iterations $0, \dots, t$ without terminating, then $\bar H$ is positive definite on
  $\mathcal{K}_t(b, \bar H)$;
* if $\lambda_{\min}(H) < -\varepsilon$, then for every $k \ge \bar J$ the probability that
  Algorithm 4 runs $k$ iterations without terminating is at most $\delta$.

**Reading.** The source concludes "$\lambda_{\min}(H) \ge -\varepsilon$ with probability at least
$1 - \delta$", a statement about a deterministic $H$. It is read as in Theorem 1: when
$\lambda_{\min}(H) < -\varepsilon$, the probability of running $\bar J$ iterations without
terminating is at most $\delta$.

The first part specializes `RoyerONeillWright.equation_49`, the second
`RoyerONeillWright.corollary_3_a`. -/
theorem corollary_3_b (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M ε δ : ℝ} (hHM : ‖H‖ ≤ M)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ (b : E) (t : ℕ), (∀ j ≤ t, Algorithm4Loop (H + (ε / 2) • 1) (-b) j) →
      ∀ z ∈ equation_41 (H + (ε / 2) • 1) b t, z ≠ 0 → 0 < ⟪z, (H + (ε / 2) • 1) z⟫) ∧
    ((⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε → ∀ {k : ℕ},
      min (finrank ℝ E) (1 + ⌈log (2.75 * finrank ℝ E / δ ^ 2) / 2 * √(M / ε)⌉₊) ≤ k →
      uniformSphere E {b | ∀ j < k, Algorithm4Loop (H + (ε / 2) • 1) (-(b : E)) j} ≤
        ENNReal.ofReal δ) := by
  have hHs : ((H + (ε / 2) • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
    intro x y
    have hxy := hH x y
    simp only [ContinuousLinearMap.coe_coe] at hxy
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hxy]
  refine ⟨fun b t ht => (equation_49 hHs fun i hi =>
    (algorithm4Loop_iff _ _ _).1 (ht i hi)).2.1, fun hneg k hk => ?_⟩
  refine le_trans (measure_mono fun b hb => ?_) (corollary_3_a hH hHM hε hδ0 hδ1 hneg hk)
  rintro ⟨j, hj, -, -, hpH, -⟩
  exact absurd hpH (not_le.2 ((algorithm4Loop_iff _ _ _).1 (hb j hj)))

end Corollary3

/-! ### Algorithm 5 and Lemma 10 -/

section Algorithm5

/-- **Display (53)** of [royer2020newton]. For an operator $H$ on $E$, $b \in E$ and
$j \in \mathbb{N}$, the estimate of $\|H\|$ after $j$ Lanczos iterations,
$$M = 2\max\{|\xi_{\max}(H, b, j)|, |\xi_{\min}(H, b, j)|\}.$$

The Ritz values are taken after $j$ iterations, over the $j$-dimensional Krylov subspace
(`Lanczos.minRitz H b j`, which is $\xi_{\min}(H, b, j - 1)$ in the indexing of (42)). It is
`Lanczos.normEstimate H b j`. -/
noncomputable def equation_53 (H : E →L[ℝ] E) (b : E) (j : ℕ) : ℝ :=
  Lanczos.normEstimate H b j

variable [FiniteDimensional ℝ E]

/-- **Algorithm 5** of [royer2020newton] (Lanczos with upper bound estimation), corrected. Let
$E$ have dimension $n$, $\varepsilon > 0$, $\delta \in (0, 1)$, $H$ a symmetric operator on $E$
and $b$ a unit vector. Run the Lanczos method from $b$ for
$j_M = \min\{n, 1 + \lceil\frac12\ln(25n/\delta^2)\rceil\}$ iterations, compute the estimate $M$
of (53), continue up to
$$j_{total} = \min\Big\{n, 1 + \Big\lceil \frac12 \ln\frac{25 n}{\delta^2}
  \sqrt{\frac{M}{\varepsilon}} \Big\rceil\Big\}$$
iterations, and let $\lambda$ be the smallest Ritz value after $j_{total}$ iterations. If
$\lambda \le -\varepsilon/2$, return a unit vector $v$ of the Krylov subspace with
$v^\top H v = \lambda$; otherwise return the certificate (`none`).

**Typo.** The source prints $j_{total} = \min\{j_M, \dots\}$, which leaves no second phase
("perform $\max\{0, j_{total} - j_M\}$ additional iterations"), so that (54) can fail; (55) shows
that $\min\{n, \dots\}$ is meant.

It is `NewtonCG.adaptiveLanczosOracle ε δ H b`. The value $\lambda$ is
`RoyerONeillWright.algorithm_5_lambda`, the number of iterations
`RoyerONeillWright.algorithm_5_cost`, $j_M$ is `Lanczos.normIterations` and $j_{total}$ is
`Lanczos.adaptiveIterations`. -/
noncomputable def algorithm_5 (ε δ : ℝ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) : Option E :=
  NewtonCG.adaptiveLanczosOracle ε δ H b

/-- The value $\lambda = \xi_{\min}$ after $j_{total}$ iterations computed by Algorithm 5. -/
noncomputable def algorithm_5_lambda (ε δ : ℝ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) : ℝ :=
  Lanczos.minRitz H b (Lanczos.adaptiveIterations H ε δ b)

/-- The number $\max\{j_M, j_{total}\}$ of Lanczos iterations (matrix-vector products) of
Algorithm 5. -/
noncomputable def algorithm_5_cost (ε δ : ℝ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) : ℕ :=
  NewtonCG.adaptiveLanczosCost ε δ H b

variable [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E}

open MeasureTheory.Measure

/-- **Lemma 10** of [royer2020newton]. Let $H$ be a symmetric operator on $E$ of dimension $n$,
$\varepsilon > 0$ and $\delta \in (0, 1)$, and run Algorithm 5 from $b$ uniformly distributed on
the unit sphere. Then

* every returned vector $v$ satisfies $\|v\| = 1$ and $v^\top H v \le -\varepsilon/2$;
* with probability at least $1 - \delta$, the value $\lambda$ satisfies
  $$\lambda \le \lambda_{\min}(H) + \frac{\varepsilon}{2} \tag{54}$$
  and the number of iterations is at most
  $$\min\Big\{n, 1 + \max\Big\{\Big\lceil\frac12\ln\frac{25n}{\delta^2}\Big\rceil,
    \Big\lceil\frac12\ln\frac{25n}{\delta^2}\sqrt{\frac{2\|H\|}{\varepsilon}}\Big\rceil\Big\}\Big\};
    \tag{55}$$
* if (56a)–(56b) hold after $j \ge 1$ iterations from $b \ne 0$,
  $$\lambda_{\max} - \xi_{\max} \le \tfrac14(\lambda_{\max} - \lambda_{\min}), \qquad
    \xi_{\min} - \lambda_{\min} \le \tfrac14(\lambda_{\max} - \lambda_{\min}),$$
  then the estimate (53) satisfies $\|H\| \le M \le 2\|H\|$.

**Proof gap.** The printed proof applies Lemma 2 with $M \leftarrow 2\|H\|$, whose iteration count
can exceed $j_{total}$; the proof here applies Lemma 2 with the bound $\|H\|$ on the event
$\|H\| \le M$. The first case of the printed proof has $\xi_{\max} \ge \frac34\lambda_{\min}$ for
$\xi_{\max} \ge \frac34\lambda_{\max}$.

**Reading.** The source allows $\delta \in [0, 1)$, but $\ln(25n/\delta^2)$ is undefined for
$\delta = 0$; here $\delta \in (0, 1)$.

"With probability at least $1 - \delta$" bounds the outer measure of the failure set under
`MeasureTheory.Measure.uniformSphere E`. The Ritz values are taken after $j$ iterations, over the
$j$-dimensional Krylov subspace. The proof specializes `NewtonCG.lanczosOracle_spec`,
`Lanczos.measure_adaptive_fail_le` and `Lanczos.norm_le_normEstimate`. -/
theorem lemma_10 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    (∀ {b : sphere (0 : E) 1} {v : E}, algorithm_5 ε δ H b = some v →
        ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(ε / 2)) ∧
    uniformSphere E {b | (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) + ε / 2 <
        algorithm_5_lambda ε δ H b ∨
      min (finrank ℝ E) (1 + max ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2)⌉₊
          ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2) * √(2 * ‖H‖ / ε)⌉₊) <
        algorithm_5_cost ε δ H b} ≤ ENNReal.ofReal δ ∧
    ∀ {b : E}, b ≠ 0 → ∀ {j : ℕ}, 0 < j →
      (⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) - Lanczos.maxRitz H b j ≤
        1 / 4 * ((⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) -
          ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) →
      Lanczos.minRitz H b j - ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y ≤
        1 / 4 * ((⨆ y : {y : E // y ≠ 0}, H.rayleighQuotient y) -
          ⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) →
      ‖H‖ ≤ equation_53 H b j ∧ equation_53 H b j ≤ 2 * ‖H‖ :=
  ⟨fun h => NewtonCG.lanczosOracle_spec h, Lanczos.measure_adaptive_fail_le hH hε hδ0 hδ1,
    fun hb _ hj h56a h56b => Lanczos.norm_le_normEstimate hH hb hj h56a h56b⟩

/-- **Remark after Lemma 10** of [royer2020newton], corrected. Let $E$ have dimension $n$,
$\varepsilon > 0$, $\delta \in (0, 1)$ and $U_H \ge \varepsilon/2$. Then Algorithm 5 with seeds
uniform on the unit sphere is a minimum eigenvalue oracle for operators with $\|H\| \le U_H$
which, with probability at least $1 - \delta$, uses at most
$$N_{meo} = \min\Big\{n, 1 + \Big\lceil \mathcal{C}_{meo}\varepsilon^{-1/2} \Big\rceil\Big\},
  \qquad \mathcal{C}_{meo} = \frac{\ln(25n/\delta^2)}{\sqrt2}\sqrt{U_H},$$
iterations, as required by Assumption 3 (27) (`RoyerONeillWright.equation_27`).

**Reading.** $\delta \in (0, 1)$, as in Lemma 10.

**Correction.** The source states this for every $U_H \ge \|H\|$. For $2U_H < \varepsilon$ the
first phase alone can exceed $N_{meo}$
(`RoyerONeillWright.lemma_10_remark_counterexample`).

The proof specializes `NewtonCG.isMinEigOracle_adaptiveLanczosOracle_of_le`. -/
theorem lemma_10_remark {ε δ U : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hU : ε ≤ 2 * U) :
    NewtonCG.IsMinEigOracle (uniformSphere E) (algorithm_5 ε δ) (algorithm_5_cost ε δ) ε δ
      (equation_27 (finrank ℝ E) (log (25 * finrank ℝ E / δ ^ 2) / √2 * √U) ε) U :=
  NewtonCG.isMinEigOracle_adaptiveLanczosOracle_of_le hε hδ0 hδ1 hU

/-- **Remark after Lemma 10** of [royer2020newton], counterexample for small $U_H$. Let $E$ have
dimension $n \ge 2$ and $\delta \in (0, 1)$, and take $U_H = 0$, so that
$N_{meo} = \min\{n, 1 + \lceil 0 \rceil\} = 1$. Then Algorithm 5 is not an oracle with cost
bound $N_{meo}$ for operators with $\|H\| \le U_H$: for $H = 0$ its first phase uses
$j_M \ge 2$ iterations for every seed. So the remark fails when $2U_H < \varepsilon$. -/
theorem lemma_10_remark_counterexample {ε δ : ℝ} (hn : 2 ≤ finrank ℝ E) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ¬NewtonCG.IsMinEigOracle (uniformSphere E) (algorithm_5 ε δ) (algorithm_5_cost ε δ) ε δ
      (equation_27 (finrank ℝ E) (log (25 * finrank ℝ E / δ ^ 2) / √2 * √0) ε) 0 :=
  NewtonCG.not_isMinEigOracle_adaptiveLanczosOracle_zero hn hδ0 hδ1

end Algorithm5

end RoyerONeillWright
