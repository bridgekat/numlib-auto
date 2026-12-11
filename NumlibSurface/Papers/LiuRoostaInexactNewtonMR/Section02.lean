/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Conditioning.PseudoinverseSolution
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section01

/-!
# Liu and Roosta, Section 2: Inexact Hessian and matrix perturbation theory

This module formalizes Section 2 of [liu2021convergence]. A symmetric operator $H$ (in the source
the Hessian at one point) is replaced by a symmetric approximation $\tilde H$ with
$\|\tilde H - H\| \le \varepsilon$, (2.1). The rank of $\tilde H$ may exceed that of $H$, so
neither $\tilde H^\dagger$ nor the projection $\tilde P$ onto $\operatorname{range}\tilde H$ is
close to its unperturbed counterpart. The section bounds what survives along one vector $g$ (the
gradient): the singular values of $\tilde H$ (Lemma 2.2, (2.11), (2.12)), the projected vector
$\|(P - \tilde P) g\|$ (Theorem 2.3), and the fraction of $g$ in $\operatorname{range}\tilde H$
(Lemma 2.4). It also states the perturbation model (Assumption 5), the modified
Davis–Kahan–Wedin theorem (Theorem 2.1), inherent stability (Definition 2.5) and the perturbation
regimes (Condition 1).

Everything is stated at one point: $H, \tilde H : E \to E$ are symmetric, $g \in E$, and
Assumptions 3 and 4 enter through their instances at that point,
$\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$ and
$\|g - Pg\|^2 \le (1 - \nu)\|g\|^2$ with $P = P_{\operatorname{range} H}$ (Lemma 1.1). The proofs
specialize `Numlib.Conditioning.PseudoinverseSolution`,
`Numlib.Analysis.Normed.Operator.Spectrum.DavisKahan` and
`Numlib.Analysis.InnerProductSpace.Spectrum.SingularValues`.

## Main definitions

* (2.1), `LiuRoostaInexactNewtonMR.eq_2_1`: $\|(\tilde H - H)v\| \le \varepsilon\|v\|$.
* Assumption 5, `LiuRoostaInexactNewtonMR.Assumption5`: $\|\tilde H^\dagger\| \le C/\varepsilon$.
* Theorem 2.1 as printed, `LiuRoostaInexactNewtonMR.theorem_2_1_printed`: the printed statement,
  which is false.
* Lemma 2.4, `LiuRoostaInexactNewtonMR.nuTilde`: the constant $\tilde\nu$.
* Definition 2.5, `LiuRoostaInexactNewtonMR.definition_2_5`: inherent stability.
* Condition 1, `LiuRoostaInexactNewtonMR.Condition1`: the two perturbation regimes.

## Main results

* Assumption 5, `LiuRoostaInexactNewtonMR.Assumption5.mul_norm_le`: equivalently
  $(\varepsilon/C)\|v\| \le \|\tilde H v\|$ on $\operatorname{range}\tilde H$.
* Theorem 2.1, `LiuRoostaInexactNewtonMR.theorem_2_1`: the Davis–Kahan–Wedin bound (2.8) for
  eigenvectors ordered by $|\lambda|$;
  `LiuRoostaInexactNewtonMR.theorem_2_1_printed_counterexample`: the printed ordering fails.
* §2, `LiuRoostaInexactNewtonMR.eq_2_7_of_acute`: the displays after Theorem 2.1.
* Lemma 2.2, `LiuRoostaInexactNewtonMR.lemma_2_2`: $\operatorname{rank}\tilde H \ge
  \operatorname{rank} H$.
* (2.11), `LiuRoostaInexactNewtonMR.eq_2_11` and (2.12), `LiuRoostaInexactNewtonMR.eq_2_12`: the
  singular values of $\tilde H$.
* Theorem 2.3, `LiuRoostaInexactNewtonMR.theorem_2_3`: (2.9).
* Lemma 2.4, `LiuRoostaInexactNewtonMR.lemma_2_4`: (2.14).
* Condition 1, `LiuRoostaInexactNewtonMR.condition1_of_nuTilde_pos`: the hypotheses of Lemma 2.4
  imply Condition 1.

## Conventions

* The block singular value decomposition (2.13) is replaced by the splitting
  `LinearMap.IsPerturbedRangeSplit` of $\operatorname{range}\tilde H$; the projections
  $\tilde U\tilde U^\top$ and $\tilde U_\perp\tilde U_\perp^\top$ are $\tilde P$ and $I - \tilde P$.
* Singular values are `LinearMap.singularValues`, indexed from $0$: $\sigma_i$ of the source is
  `singularValues (i - 1)`.
* The constants $\tilde\nu$ of Lemma 2.4 and $\tilde\gamma$ of Lemma 3.1 take a Boolean `acute`:
  `true` selects the formula of the acute case.

## Deviations from the source

* Theorem 2.1 (correction). The printed ordering of the eigenvectors by algebraic eigenvalue makes
  the statement false; the corrected statement orders them by $|\lambda|$.
* Theorem 2.1 (reading). The source takes $1 \le j \le \operatorname{rank} A$, and its bound is
  meaningless when $\sigma_j(A) = \sigma_{j+1}(A)$; the statement assumes a positive gap
  $\sigma_j(A) > \sigma_{j+1}(A)$, which implies $1 \le j \le \operatorname{rank} A$.
* Lemma 2.2, (2.11), (2.12) (generalization). Hypotheses the proofs do not use are dropped: the
  symmetry of $\tilde H$ in Lemma 2.2, the bound $\varepsilon < \gamma$ in (2.11) and (2.12), and
  the symmetry of $H$ and Assumption 3 in (2.12).
* (2.12) (typo). "$r < \tilde r$" should be $r \le \tilde r$.
* Lemma 2.4 (generalization). The bound holds with $\tilde\nu = \nu - 2\varepsilon/\gamma$ without
  any rank condition, and under the weaker hypotheses $0 \le \varepsilon < \gamma$, $\nu \le 1$.
* Lemma 2.4 (typo). The last display of the proof omits a factor $\|g\|^2$.

## Not formalized

* Examples 1 and 2: illustrations of Assumption 5 that cite external perturbation results;
  Example 2 is probabilistic (Gaussian perturbations).
* The motivating bounds (2.2)–(2.5): they quote conditions and results of other works on
  perturbed (pseudo)inverses and are not used later.
-/

open Module Submodule
open scoped RealInnerProductSpace

namespace LiuRoostaInexactNewtonMR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal projection of $E$ onto the range of an operator $A$. -/
noncomputable abbrev rangeProj (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (LinearMap.range (A : E →ₗ[ℝ] E)).starProjection

/-- The rank of an operator $A$: the dimension of its range. -/
noncomputable abbrev rank (A : E →L[ℝ] E) : ℕ := finrank ℝ (LinearMap.range (A : E →ₗ[ℝ] E))

/-- Pythagoras for an orthogonal projection: $\|v\|^2 = \|P_K v\|^2 + \|v - P_K v\|^2$. -/
theorem norm_sq_eq_starProjection (K : Submodule ℝ E) (v : E) :
    ‖v‖ ^ 2 = ‖K.starProjection v‖ ^ 2 + ‖v - K.starProjection v‖ ^ 2 := by
  have h := norm_sq_eq_add_norm_sq_starProjection v K
  rwa [starProjection_orthogonal_val] at h

/-- **(2.1)** of [liu2021convergence]: $\tilde H = H + E$ with $\|E\| \le \varepsilon$, stated
pointwise,
$$\|(\tilde H - H)v\| \le \varepsilon\|v\| \qquad \text{for all } v .$$
The symmetry of $H$ and $\tilde H$ is a separate hypothesis wherever it is used. -/
def eq_2_1 (H H' : E →L[ℝ] E) (ε : ℝ) : Prop :=
  ∀ v, ‖(H' - H) v‖ ≤ ε * ‖v‖

omit [FiniteDimensional ℝ E] in
/-- The perturbation bound (2.1) for the underlying linear maps. -/
theorem eq_2_1.toLinearMap {H H' : E →L[ℝ] E} {ε : ℝ}
    (h : LiuRoostaInexactNewtonMR.eq_2_1 H H' ε) (v : E) :
    ‖((H' : E →ₗ[ℝ] E) - H) v‖ ≤ ε * ‖v‖ :=
  h v

/-- **Assumption 5** of [liu2021convergence] (perturbation model): $C \ge 1$ and (2.6),
$\|\tilde H^\dagger\| \le C/\varepsilon$, stated pointwise as
$$\|\tilde H^\dagger y\| \le \frac{C}{\varepsilon}\|y\| \qquad \text{for all } y .$$
The pseudoinverse is `LinearMap.pinv`. At $\varepsilon = 0$ the quotient $C/\varepsilon$ is $0$ in
Lean, so the condition forces $\tilde H^\dagger = 0$, that is $\tilde H = 0$; the theorems that use
Assumption 5 assume $\varepsilon > 0$. -/
def Assumption5 (H' : E →L[ℝ] E) (ε C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ y, ‖(H' : E →ₗ[ℝ] E).pinv y‖ ≤ C / ε * ‖y‖

/-- **Assumption 5, the stretch form.** For a symmetric $\tilde H$ and $\varepsilon > 0$,
Assumption 5 gives
$$\frac{\varepsilon}{C}\|v\| \le \|\tilde H v\| \qquad \text{for all } v \in
  \operatorname{range}\tilde H ,$$
by `LinearMap.IsSymmetric.norm_pinv_apply_le_iff`. -/
theorem Assumption5.mul_norm_le {H' : E →L[ℝ] E} {ε C : ℝ} (h : Assumption5 H' ε C)
    (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric) (hε : 0 < ε) :
    ∀ v ∈ LinearMap.range (H' : E →ₗ[ℝ] E), ε / C * ‖v‖ ≤ ‖H' v‖ := by
  have hC : 0 < C := lt_of_lt_of_le one_pos h.1
  intro v hv
  have := (hH'.norm_pinv_apply_le_iff (by positivity : (0 : ℝ) ≤ C / ε)).1 h.2 v hv
  rw [ContinuousLinearMap.coe_coe] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  calc ε * ‖v‖ ≤ ε * (C / ε * ‖H' v‖) := mul_le_mul_of_nonneg_left this hε.le
    _ = ‖H' v‖ * C := by field_simp

/-! ### Theorem 2.1 -/

/-- **Theorem 2.1** of [liu2021convergence] (modified Davis–Kahan–Wedin sine theorem,
[orourke2018random], Theorem 19), corrected. Let $A, \tilde A$ be symmetric operators on $E$ of
dimension $n$, and let $(u_i)$ and $(\tilde u_i)$ be orthonormal eigenbases of $A$ and $\tilde A$,
$A u_i = \mu_i u_i$ and $\tilde A\tilde u_i = \tilde\mu_i\tilde u_i$, ordered by decreasing absolute
value of the eigenvalues. If $\sigma_j(A) > \sigma_{j+1}(A)$ (indices from $1$, as in the source),
then with $U_j = \operatorname{span}\{u_1, \dots, u_j\}$ and
$\tilde U_j = \operatorname{span}\{\tilde u_1, \dots, \tilde u_j\}$, (2.8) holds:
$$\sin\angle(U_j, \tilde U_j) = \|P_{U_j} - P_{\tilde U_j}\| \le
  \frac{2\|A - \tilde A\|}{\sigma_j(A) - \sigma_{j+1}(A)} .$$

**Correction.** The source takes $u_i$, $\tilde u_i$ to be the "$i$th eigenvectors", that is, in
the decreasing order of the eigenvalues fixed in its §1.1. With that order the statement is false
for indefinite operators (`LiuRoostaInexactNewtonMR.theorem_2_1_printed_counterexample`). The
theorem of [orourke2018random] concerns singular vectors; for symmetric operators these are the
eigenvectors ordered by $|\lambda|$, as here. The uses of Theorem 2.1 in the source are of this
form.

**Reading.** The source assumes $1 \le j \le \operatorname{rank} A$ only; when
$\sigma_j(A) = \sigma_{j+1}(A)$ its bound has a zero denominator and says nothing. The statement
assumes the gap $\sigma_j(A) > \sigma_{j+1}(A)$, which implies $1 \le j \le \operatorname{rank} A$.

In Lean the indices are from $0$: $u_1, \dots, u_j$ are `u i` with `i < j`, and $\sigma_j$ is
`singularValues (j - 1)`. The sine of the largest principal angle is `Submodule.gap`. -/
theorem theorem_2_1 {A A' : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hA' : (A' : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)
    (u v : OrthonormalBasis (Fin n) ℝ E) {μ μ' : Fin n → ℝ} (hu : ∀ i, A (u i) = μ i • u i)
    (hv : ∀ i, A' (v i) = μ' i • v i) (hμ : Antitone fun i => |μ i|)
    (hμ' : Antitone fun i => |μ' i|) {j : ℕ}
    (hj : (A : E →ₗ[ℝ] E).singularValues j < (A : E →ₗ[ℝ] E).singularValues (j - 1)) :
    (span ℝ (u '' {i | (i : ℕ) < j})).gap (span ℝ (v '' {i | (i : ℕ) < j})) ≤
      2 * ‖A - A'‖ /
        ((A : E →ₗ[ℝ] E).singularValues (j - 1) - (A : E →ₗ[ℝ] E).singularValues j) :=
  hA.gap_span_eigenvectors_le hA' hn (fun x => by
      rw [norm_sub_rev A A']
      exact (A' - A).le_opNorm x) u v hu hv hμ hμ' hj

/-- **Theorem 2.1** of [liu2021convergence], as printed: for symmetric $A, \tilde A$ on a
finite-dimensional space $E$ and orthonormal eigenbases $(u_i)$, $(\tilde u_i)$ ordered by
decreasing eigenvalue, $\mu_1 \ge \mu_2 \ge \dots$ and $\tilde\mu_1 \ge \tilde\mu_2 \ge \dots$, if
$\sigma_j(A) > \sigma_{j+1}(A)$ then
$$\|P_{U_j} - P_{\tilde U_j}\| \le \frac{2\|A - \tilde A\|}{\sigma_j(A) - \sigma_{j+1}(A)} .$$

This proposition is false (`LiuRoostaInexactNewtonMR.theorem_2_1_printed_counterexample`); the
corrected statement, with the eigenvalues ordered by absolute value, is
`LiuRoostaInexactNewtonMR.theorem_2_1`. -/
def theorem_2_1_printed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A A' : E →L[ℝ] E) (n : ℕ) (u v : OrthonormalBasis (Fin n) ℝ E) (μ μ' : Fin n → ℝ) (j : ℕ),
    (A : E →ₗ[ℝ] E).IsSymmetric → (A' : E →ₗ[ℝ] E).IsSymmetric → finrank ℝ E = n →
    (∀ i, A (u i) = μ i • u i) → (∀ i, A' (v i) = μ' i • v i) → Antitone μ → Antitone μ' →
    (A : E →ₗ[ℝ] E).singularValues j < (A : E →ₗ[ℝ] E).singularValues (j - 1) →
    (span ℝ (u '' {i | (i : ℕ) < j})).gap (span ℝ (v '' {i | (i : ℕ) < j})) ≤
      2 * ‖A - A'‖ /
        ((A : E →ₗ[ℝ] E).singularValues (j - 1) - (A : E →ₗ[ℝ] E).singularValues j)

section Counterexample

/-- The diagonal operator $\operatorname{diag}(d_0, \dots, d_{n-1})$ on $\mathbb{R}^n$, used in the
counterexamples. -/
noncomputable def diagOp {n : ℕ} (d : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)

/-- The coordinates of the image under the diagonal operator: $(\operatorname{diag}(d)x)_i =
d_i x_i$. -/
@[simp]
theorem diagOp_apply {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagOp d x i = d i * x i := by
  simp [diagOp, Matrix.mulVec_diagonal]

/-- The diagonal operator maps the $i$th unit vector to $d_i e_i$. -/
theorem diagOp_single {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    diagOp d (EuclideanSpace.single i 1) = d i • EuclideanSpace.single i 1 := by
  ext j
  simp only [diagOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, PiLp.smul_apply,
    smul_eq_mul]
  by_cases h : j = i
  · subst h; rfl
  · simp [h]

/-- The diagonal operator is symmetric. -/
theorem diagOp_isSymmetric {n : ℕ} (d : Fin n → ℝ) :
    (diagOp d : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.2 (by simp [Matrix.IsHermitian])

/-- The norm of the image under the diagonal operator: $\|\operatorname{diag}(d) x\|^2 =
\sum_i (d_i x_i)^2$. -/
theorem norm_diagOp_sq {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖diagOp d x‖ ^ 2 = ∑ i, (d i * x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [diagOp, Matrix.mulVec_diagonal, mul_pow]

/-- The difference of two diagonal operators is diagonal. -/
theorem diagOp_sub {n : ℕ} (d d' : Fin n → ℝ) : diagOp d - diagOp d' = diagOp (d - d') := by
  simp only [diagOp, ← map_sub, Matrix.diagonal_sub]
  rfl

/-- **Theorem 2.1** of [liu2021convergence] as printed is false. Let
$A = \operatorname{diag}(1, 0, -4)$ and $\tilde A = \operatorname{diag}(0, 1, -4)$ on
$\mathbb{R}^3$, so $\|A - \tilde A\| = 1$, and let $j = 1$. The singular values of $A$ are
$4, 1, 0$, so the printed bound is $2 \cdot 1/(4 - 1) = 2/3$. The eigenvectors for the largest
eigenvalue are $u_1 = e_1$ and $\tilde u_1 = e_2$, which are orthogonal, so
$\|P_{U_1} - P_{\tilde U_1}\| = 1$. So `LiuRoostaInexactNewtonMR.theorem_2_1_printed` is false.
For the order by $|\lambda|$ both top eigenvectors are $e_3$ and the gap is $0$. -/
theorem theorem_2_1_printed_counterexample : ¬ theorem_2_1_printed := by
  intro h
  set u := EuclideanSpace.basisFun (Fin 3) ℝ
  set v := u.reindex (Equiv.swap 0 1)
  set w := u.reindex (finRotate 3)
  have hA : ∀ i, diagOp ![1, 0, -4] (u i) = (![1, 0, -4] : Fin 3 → ℝ) i • u i := fun i => by
    simp only [u, EuclideanSpace.basisFun_apply]; exact diagOp_single _ i
  have hA' : ∀ i, diagOp ![0, 1, -4] (v i) = (![1, 0, -4] : Fin 3 → ℝ) i • v i := by
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    intro i
    simp only [v, u, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply, diagOp_single]
    fin_cases i <;> simp [h2]
  have hAw : ∀ i, diagOp ![1, 0, -4] (w i) = (![-4, 1, 0] : Fin 3 → ℝ) i • w i := by
    have h0 : (finRotate 3).symm 0 = 2 := by decide
    have h1 : (finRotate 3).symm 1 = 0 := by decide
    have h2 : (finRotate 3).symm 2 = 1 := by decide
    intro i
    simp only [w, u, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply, diagOp_single]
    fin_cases i <;> simp [h0, h1, h2]
  have hanti : Antitone (![1, 0, -4] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at hij ⊢
    norm_num
  have hantiw : Antitone fun i => |(![-4, 1, 0] : Fin 3 → ℝ) i| := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at hij ⊢
  have hsv := (diagOp_isSymmetric ![1, 0, -4]).singularValues_eq_abs finrank_euclideanSpace_fin w
    (fun i => by rw [RCLike.ofReal_real_eq_id, id]; exact hAw i) hantiw
  have hsv0 : (diagOp ![1, 0, -4] : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)).singularValues 0 = 4 := by
    simpa using hsv 0
  have hsv1 : (diagOp ![1, 0, -4] : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)).singularValues 1 = 1 := by
    simpa using hsv 1
  have hnorm : ‖diagOp ![1, 0, -4] - diagOp ![0, 1, -4]‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, diagOp_sub]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_diagOp_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hbound := h _ _ _ 3 u v _ _ 1 (diagOp_isSymmetric _) (diagOp_isSymmetric _)
    finrank_euclideanSpace_fin hA hA' hanti hanti (by rw [hsv0, hsv1]; norm_num)
  rw [Nat.sub_self, hsv0, hsv1] at hbound
  have hK : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ span ℝ (u '' {i | (i : ℕ) < 1}) :=
    subset_span ⟨0, by simp, by simp [u]⟩
  have hL : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ (span ℝ (v '' {i | (i : ℕ) < 1}))ᗮ := by
    rw [mem_orthogonal']
    intro y hy
    refine span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
    rintro _ ⟨i, hi, rfl⟩
    have hi0 : i = 0 := Fin.ext (by simpa using hi)
    subst hi0
    simp [v, u, EuclideanSpace.inner_single_left]
  have hgap := gap_eq_one_of_inf_orthogonal_ne_bot (K := span ℝ (u '' {i | (i : ℕ) < 1}))
    (L := span ℝ (v '' {i | (i : ℕ) < 1}))
    ((Submodule.ne_bot_iff _).2 ⟨_, Submodule.mem_inf.2 ⟨hK, hL⟩, by simp⟩)
  rw [hgap] at hbound
  have : 2 * ‖diagOp ![1, 0, -4] - diagOp ![0, 1, -4]‖ / (4 - 1) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  linarith

end Counterexample

/-! ### The range after an acute perturbation -/

variable {H H' : E →L[ℝ] E} {γ ν ε C : ℝ}

/-- **The displays after Theorem 2.1** of [liu2021convergence]. Let $H, \tilde H$ be symmetric,
$\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$, (2.1) and $0 \le \varepsilon <
\gamma$. If $\operatorname{rank}\tilde H = \operatorname{rank} H$ (an acute perturbation), then
$$\|P_{\operatorname{range} H} - P_{\operatorname{range}\tilde H}\| \le
  \frac{2\varepsilon}{\gamma} ,$$
the bound $2\|H^\dagger\|\varepsilon$ of the source with $\|H^\dagger\| = 1/\gamma$. If the ranks
differ, the distance is $1$. -/
theorem eq_2_7_of_acute (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hγ : ∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) (hε : eq_2_1 H H' ε)
    (hε0 : 0 ≤ ε) (hεγ : ε < γ) :
    (rank H' = rank H → ‖rangeProj H - rangeProj H'‖ ≤ 2 * ε / γ) ∧
      (rank H' ≠ rank H → ‖rangeProj H - rangeProj H'‖ = 1) :=
  ⟨fun hr => hH.gap_range_le_of_finrank_eq hH' hγ (eq_2_1.toLinearMap hε) hε0 hεγ hr, fun hr =>
    le_antisymm (gap_le_one _ _) (not_lt.1 fun h => hr (finrank_eq_of_gap_lt_one _ _ h).symm)⟩

/-! ### The rank and the singular values of the perturbed operator -/

/-- **Lemma 2.2** of [liu2021convergence] (rank of perturbed Hessian). Let $H$ be symmetric with
$\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$, and let (2.1) hold with
$\varepsilon < \gamma$. Then
$$\operatorname{rank}\tilde H \ge \operatorname{rank} H .$$

**Generalization.** The source takes $\tilde H$ symmetric; this is not needed. -/
theorem lemma_2_2 (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hγ : ∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) (hε : eq_2_1 H H' ε)
    (hεγ : ε < γ) : rank H ≤ rank H' :=
  LinearMap.finrank_range_le_of_norm_sub_le hεγ (hH.range_eq_orthogonal_ker ▸ hγ)
    (eq_2_1.toLinearMap hε)

/-- **(2.11)** of [liu2021convergence]. Let $H$ be symmetric with $\gamma\|v\| \le \|Hv\|$ for
$v \in \operatorname{range} H$, and let (2.1) hold. Then
$$\sigma_i(\tilde H) \ge \gamma - \varepsilon, \qquad i = 1, \dots, \operatorname{rank} H .$$

**Generalization.** The source derives (2.11) under $\varepsilon < \gamma$ and a symmetric
$\tilde H$; neither is needed.

The singular values are indexed from $0$, so $i$ ranges over `i < rank H`. -/
theorem eq_2_11 (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hγ : ∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) (hε : eq_2_1 H H' ε) {i : ℕ}
    (hi : i < rank H) : γ - ε ≤ (H' : E →ₗ[ℝ] E).singularValues i :=
  LinearMap.sub_le_singularValues_of_norm_sub_le (hH.range_eq_orthogonal_ker ▸ hγ)
    (eq_2_1.toLinearMap hε) hi

/-- **(2.12)** of [liu2021convergence]. Let $\tilde H$ be symmetric, let (2.1) hold with
$\varepsilon > 0$, and let $\tilde H$ satisfy Assumption 5. Then
$$\frac{\varepsilon}{C} \le \sigma_i(\tilde H) \le \varepsilon, \qquad
  i = \operatorname{rank} H + 1, \dots, \operatorname{rank}\tilde H .$$

**Typo.** The source writes "if $\varepsilon < \gamma$, we have $r < \tilde r$"; Lemma 2.2 gives
$r \le \tilde r$, and the range of indices is empty when $r = \tilde r$.

**Generalization.** The source assumes $\varepsilon < \gamma$, Assumption 3 and a symmetric $H$;
none is needed.

The singular values are indexed from $0$, so $i$ ranges over `rank H ≤ i < rank H'`. The upper
bound is Weyl's inequality with $\sigma_i(H) = 0$; the lower bound holds because every nonzero
singular value of $\tilde H$ is at least $1/\|\tilde H^\dagger\|$. -/
theorem eq_2_12 (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric) (hε : eq_2_1 H H' ε) (hε0 : 0 < ε)
    (h5 : Assumption5 H' ε C) {i : ℕ} (hi : rank H ≤ i) (hi' : i < rank H') :
    ε / C ≤ (H' : E →ₗ[ℝ] E).singularValues i ∧ (H' : E →ₗ[ℝ] E).singularValues i ≤ ε := by
  refine ⟨LinearMap.le_singularValues_of_mul_norm_le _ (S := LinearMap.range (H' : E →ₗ[ℝ] E))
    hi' (h5.mul_norm_le hH' hε0), ?_⟩
  have h0 : (H : E →ₗ[ℝ] E).singularValues i = 0 :=
    (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).2 hi
  have := LinearMap.abs_singularValues_sub_le hε0.le (eq_2_1.toLinearMap hε) i
  rw [h0, sub_zero] at this
  exact (le_abs_self _).trans this

/-! ### The projected gradient -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If $\|x\|^2 \le a\|g\|^2$, then $\|x\| \le \sqrt a\,\|g\|$. -/
theorem norm_le_sqrt_mul_of_sq_le {x g : E} {a : ℝ} (h : ‖x‖ ^ 2 ≤ a * ‖g‖ ^ 2) :
    ‖x‖ ≤ √a * ‖g‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg g), ← Real.sqrt_mul']
  · exact Real.sqrt_le_sqrt h
  · positivity

/-- **Theorem 2.3** of [liu2021convergence]. Let $H, \tilde H$ be symmetric,
$\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$ (Assumption 3 at the point),
$\|g - Pg\|^2 \le (1 - \nu)\|g\|^2$ with $P = P_{\operatorname{range} H}$ ((1.9b), Assumption 4
at the point), and (2.1) with $0 \le \varepsilon < \gamma$. Then, with
$\tilde P = P_{\operatorname{range}\tilde H}$, (2.9) holds:
$$\|(P - \tilde P)g\| \le \Bigl(\frac{4\varepsilon}{\gamma} + \sqrt{1 - \nu}\Bigr)\|g\| ,$$
and for an acute perturbation, $\operatorname{rank}\tilde H = \operatorname{rank} H$,
$$\|(P - \tilde P)g\| \le \frac{2\varepsilon}{\gamma}\|g\| .$$
The first bound is `LinearMap.IsSymmetric.norm_starProjection_range_sub_le`, which has
$\|g - Pg\|$ in place of $\sqrt{1 - \nu}\|g\|$. -/
theorem theorem_2_3 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hγ : ∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) {g : E}
    (hν : ‖g - rangeProj H g‖ ^ 2 ≤ (1 - ν) * ‖g‖ ^ 2) (hε : eq_2_1 H H' ε) (hε0 : 0 ≤ ε)
    (hεγ : ε < γ) :
    ‖rangeProj H g - rangeProj H' g‖ ≤ (4 * ε / γ + √(1 - ν)) * ‖g‖ ∧
      (rank H' = rank H → ‖rangeProj H g - rangeProj H' g‖ ≤ 2 * ε / γ * ‖g‖) := by
  refine ⟨?_, fun hr => hH.norm_starProjection_range_sub_le_of_finrank_eq hH' hγ
    (eq_2_1.toLinearMap hε) hε0 hεγ hr g⟩
  have h := hH.norm_starProjection_range_sub_le hH' hγ (eq_2_1.toLinearMap hε) hε0 hεγ g
  rw [add_mul]
  exact h.trans (add_le_add le_rfl (norm_le_sqrt_mul_of_sq_le hν))

/-- The constant $\tilde\nu$ of Lemma 2.4 of [liu2021convergence]:
$$\tilde\nu = 2\nu - 1 - \frac{4\varepsilon}{\gamma}$$
for general perturbations (`acute = false`), and
$$\tilde\nu = \nu - \frac{2\varepsilon}{\gamma}$$
for acute perturbations (`acute = true`). -/
noncomputable def nuTilde (acute : Bool) (γ ν ε : ℝ) : ℝ :=
  if acute then ν - 2 * ε / γ else 2 * ν - 1 - 4 * ε / γ

/-- The constant $\tilde\nu$ for general perturbations. -/
@[simp]
theorem nuTilde_false (γ ν ε : ℝ) : nuTilde false γ ν ε = 2 * ν - 1 - 4 * ε / γ := rfl

/-- The constant $\tilde\nu$ for acute perturbations. -/
@[simp]
theorem nuTilde_true (γ ν ε : ℝ) : nuTilde true γ ν ε = ν - 2 * ε / γ := rfl

/-- If $\nu \le 1$ and $\varepsilon / \gamma \ge 0$, then both constants $\tilde\nu$ are at most
$\nu - 2\varepsilon/\gamma$. -/
theorem nuTilde_le (acute : Bool) (hν1 : ν ≤ 1) (h : 0 ≤ ε / γ) :
    nuTilde acute γ ν ε ≤ ν - 2 * ε / γ := by
  have : 2 * ε / γ = 2 * (ε / γ) := by ring
  have : 4 * ε / γ = 4 * (ε / γ) := by ring
  cases acute
  · simp only [nuTilde_false]; linarith
  · simp only [nuTilde_true]; linarith

/-- If $\tilde\nu > 0$, $\nu \le 1$, $\gamma > 0$ and $\varepsilon \ge 0$, then
$\varepsilon < \gamma / 2$; in particular $\varepsilon < \gamma$. -/
theorem lt_of_nuTilde_pos {acute : Bool} (h : 0 < nuTilde acute γ ν ε) (hν1 : ν ≤ 1)
    (hγ : 0 < γ) (hε0 : 0 ≤ ε) : ε < γ / 2 := by
  have h1 := nuTilde_le acute (γ := γ) (ε := ε) hν1 (by positivity)
  have h2 : 2 * ε / γ < 1 := by linarith
  rw [div_lt_one hγ] at h2
  linarith

/-- **The hypotheses of Lemma 2.4** of [liu2021convergence]. Let $\gamma > 0$. Then
$\tilde\nu > 0$ for general perturbations if and only if
$\varepsilon < \gamma(2\nu - 1)/4$, and then $\nu > \frac12$ if $\varepsilon \ge 0$; and
$\tilde\nu > 0$ for acute perturbations if and only if $\varepsilon < \gamma\nu/2$. -/
theorem nuTilde_pos_iff (hγ : 0 < γ) :
    (0 < nuTilde false γ ν ε ↔ ε < γ * (2 * ν - 1) / 4) ∧
      (0 < nuTilde true γ ν ε ↔ ε < γ * ν / 2) := by
  simp only [nuTilde_false, nuTilde_true, sub_pos]
  constructor
  · rw [div_lt_iff₀ hγ, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    constructor <;> intro h <;> nlinarith
  · rw [div_lt_iff₀ hγ, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> nlinarith

/-- **Lemma 2.4** of [liu2021convergence]. Let $H, \tilde H$ be symmetric,
$\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$, $\|g - Pg\|^2 \le (1 - \nu)\|g\|^2$
with $P = P_{\operatorname{range} H}$ and $\nu \le 1$, and (2.1) with $0 \le \varepsilon < \gamma$.
Then, with $\tilde P = P_{\operatorname{range}\tilde H}$ and $\tilde\nu$ = `nuTilde acute γ ν ε`,
(2.14) holds:
$$\|\tilde P g\|^2 \ge \tilde\nu\|g\|^2, \qquad \|g - \tilde P g\|^2 \le (1 - \tilde\nu)\|g\|^2 ,$$
and $\tilde\nu \le \nu$.

**Generalization.** The source proves this for general perturbations with
$\tilde\nu = 2\nu - 1 - 4\varepsilon/\gamma$ under $\frac12 < \nu \le 1$ and
$\varepsilon < \gamma(2\nu - 1)/4$, and for acute perturbations with
$\tilde\nu = \nu - 2\varepsilon/\gamma$ under $0 < \nu \le 1$ and $\varepsilon < \gamma\nu/2$; these
ranges are $\tilde\nu > 0$ (`LiuRoostaInexactNewtonMR.nuTilde_pos_iff`). Here both constants are
valid without any rank condition and for every $\varepsilon < \gamma$, by the bound
$\|\tilde P g\|^2 \ge \|Pg\|^2 - \frac{2\varepsilon}{\gamma}\|g\|^2$ of
`LinearMap.IsSymmetric.norm_starProjection_range_sq_ge`.

**Typo.** The last display of the printed proof omits the factor $\|g\|^2$ in
$\frac{4\varepsilon}{\gamma}\|g\|^2$. -/
theorem lemma_2_4 (acute : Bool) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hγ : ∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) {g : E}
    (hν : ‖g - rangeProj H g‖ ^ 2 ≤ (1 - ν) * ‖g‖ ^ 2) (hν1 : ν ≤ 1) (hε : eq_2_1 H H' ε)
    (hε0 : 0 ≤ ε) (hεγ : ε < γ) :
    nuTilde acute γ ν ε * ‖g‖ ^ 2 ≤ ‖rangeProj H' g‖ ^ 2 ∧
      ‖g - rangeProj H' g‖ ^ 2 ≤ (1 - nuTilde acute γ ν ε) * ‖g‖ ^ 2 ∧
      nuTilde acute γ ν ε ≤ ν := by
  have hγ0 : 0 < γ := hε0.trans_lt hεγ
  have hge := hH.norm_starProjection_range_sq_ge hH' hγ (eq_2_1.toLinearMap hε) hε0 hεγ g
  have hP := norm_sq_eq_starProjection (LinearMap.range (H : E →ₗ[ℝ] E)) g
  have hP' := norm_sq_eq_starProjection (LinearMap.range (H' : E →ₗ[ℝ] E)) g
  have hle := nuTilde_le acute (γ := γ) (ε := ε) hν1 (by positivity)
  have hεγ' : 0 ≤ 2 * ε / γ := by positivity
  have h1 : nuTilde acute γ ν ε * ‖g‖ ^ 2 ≤ ‖rangeProj H' g‖ ^ 2 := by
    have : 2 * ε / γ * ‖g‖ ^ 2 = (2 * ε / γ) * ‖g‖ ^ 2 := rfl
    nlinarith [sq_nonneg ‖g‖]
  exact ⟨h1, by nlinarith, by linarith⟩

/-! ### Inherent stability and the perturbation regimes -/

/-- **Definition 2.5** of [liu2021convergence] (inherent stability). The perturbation $\tilde H$ of
$H$ is inherently stable if it is acute, $\operatorname{rank}\tilde H = \operatorname{rank} H$, or
$\nu = 1$ (the gradient lies in $\operatorname{range} H$), $\nu$ the constant of Assumption 4. -/
def definition_2_5 (H H' : E →L[ℝ] E) (ν : ℝ) : Prop :=
  rank H' = rank H ∨ ν = 1

/-- **Condition 1** of [liu2021convergence] (perturbation regimes): either a general perturbation
with
$$\tfrac12 < \nu \le 1, \qquad \varepsilon < \frac{\gamma(2\nu - 1)}{4} ,$$
or an inherently stable perturbation (`LiuRoostaInexactNewtonMR.definition_2_5`) with
$$0 < \nu \le 1, \qquad \varepsilon < \frac{\gamma\nu}{2} .$$
-/
def Condition1 (H H' : E →L[ℝ] E) (γ ν ε : ℝ) : Prop :=
  (1 / 2 < ν ∧ ν ≤ 1 ∧ ε < γ * (2 * ν - 1) / 4) ∨
    (definition_2_5 H H' ν ∧ 0 < ν ∧ ν ≤ 1 ∧ ε < γ * ν / 2)

omit [FiniteDimensional ℝ E] in
/-- **The hypotheses of Lemma 2.4 give Condition 1** of [liu2021convergence]. Let $\gamma > 0$,
$\varepsilon \ge 0$, $\nu \le 1$ and $\tilde\nu$ = `nuTilde acute γ ν ε` $> 0$, where an acute
constant is used only for an acute perturbation. Then Condition 1 holds. -/
theorem condition1_of_nuTilde_pos {acute : Bool} (hacute : acute = true → rank H' = rank H)
    (hγ : 0 < γ) (hε0 : 0 ≤ ε) (hν1 : ν ≤ 1) (h : 0 < nuTilde acute γ ν ε) :
    Condition1 H H' γ ν ε := by
  obtain ⟨hf, ht⟩ := nuTilde_pos_iff (ν := ν) (ε := ε) hγ
  cases acute with
  | false =>
    have := hf.1 h
    refine Or.inl ⟨?_, hν1, this⟩
    nlinarith
  | true =>
    have := ht.1 h
    refine Or.inr ⟨Or.inl (hacute rfl), ?_, hν1, this⟩
    nlinarith

end LiuRoostaInexactNewtonMR
