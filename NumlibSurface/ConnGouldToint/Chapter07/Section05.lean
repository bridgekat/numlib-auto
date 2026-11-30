/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.PosDef
import Numlib.LinearAlgebra.Eigenspace.InverseEigenvalue
import Mathlib.Algebra.Order.Star.Real
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.NumericalAnalysis.LinearAlgebra.Eigen.Sturm
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Preconditioned
import Numlib.Optimization.Subproblem.Krylov
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Conn, Gould and Toint, Section 7.5: Truncated conjugate gradients and the Lanczos method

Section 7.5 of [conn2000trust] solves the trust-region subproblem approximately in Krylov subspaces.
Let $H$ be a symmetric operator on a real inner product space $E$, let $g \in E$, and let $m(s) =
\langle g, s \rangle + \frac{1}{2} \langle s, H s \rangle$. Conjugate gradients (CG) for $Hx = -g$
from $x_0 = 0$ produce iterates $x_k$, residuals $r_k = -g - H x_k = -\nabla m(x_k)$, search
directions $p_k$ and step lengths $\alpha_k = \|r_k\|^2 / \langle H p_k, p_k \rangle$. The first
part of the module proves the growth of the CG iterates while the curvatures
$\langle H p_i, p_i \rangle$ stay positive (Theorem 7.5.1 and Lemmas 7.5.2–7.5.5), compares CG on
$H$ with CG on the shifted operator $H + \mu I$ (Lemmas 7.5.6–7.5.8), and proves that the truncated
CG method of Algorithm 7.5.1 attains at least half of the optimal model decrease for a convex model
(Theorem 7.5.9).

The second part concerns the Lanczos method. With a Lanczos basis $Q$ and the tridiagonal matrix
$T$, the subproblem reduces to a problem in the coefficients. Theorem 7.5.10 gives the residual of a
solution of the reduced shifted system, Lemma 7.5.11 to Theorem 7.5.15 give properties of
irreducible tridiagonal matrices, and Theorems 7.5.16 and 7.5.17 show when the reduced solution
solves the full subproblem. The proofs use the CG and PCG iterations of
`Numlib.NumericalAnalysis.LinearAlgebra.Krylov.CG` and
`Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Preconditioned`, the Arnoldi basis of
`Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi`, and the subproblem theory of
`Numlib.Optimization.Subproblem.Krylov`.

## Main definitions

* Section 7.5.2, `ConnGouldToint.Chapter07.cgPath`: the piecewise linear path through the CG
  iterates $x_0, \dots, x_{k+1}$, with parameter $t \in [0, k + 1]$.
* Equation (7.5.17), `ConnGouldToint.Chapter07.cgPathCoefficient`: the coefficient of the normalized
  residual $r_i / \|r_i\|$ along this path.
* Algorithm 7.5.1, `ConnGouldToint.Chapter07.steihaugRay`: the terminal ray $x_k + \sigma p_k$.
* Algorithm 7.5.1, `ConnGouldToint.Chapter07.IsSteihaugTointBoundaryStop`: the boundary stopping
  rules of the truncated CG method.

## Main results

* Theorem 7.5.1, `ConnGouldToint.Chapter07.theorem_7_5_1`: while all curvatures are positive, the
  PCG iterates grow strictly in the preconditioner norm.
* Lemma 7.5.2, `ConnGouldToint.Chapter07.lemma_7_5_2`: the CG direction $p_k$ and the iterate
  $x_{k+1}$ expand in the residuals $r_0, \dots, r_k$.
* Lemma 7.5.3, `ConnGouldToint.Chapter07.inv_apply_last_zero_of_isUpperHessenberg`: the bottom-left
  entry of the inverse of an upper Hessenberg matrix is the signed product of its subdiagonal
  entries divided by the determinant.
* Lemma 7.5.3, `ConnGouldToint.Chapter07.lemma_7_5_3`: in Lanczos coordinates, the residual of the
  solution of the leading block is a multiple of the last unit vector, with an explicit norm.
* Section 7.5.2, `ConnGouldToint.Chapter07.cgPath_eq_segment`: on $[j, j + 1]$ the CG path is the
  segment from $x_j$ to $x_{j+1}$.
* Lemma 7.5.4, `ConnGouldToint.Chapter07.lemma_7_5_4`: the CG path expands in the normalized
  residuals with the coefficients (7.5.17).
* Lemma 7.5.5, `ConnGouldToint.Chapter07.lemma_7_5_5`: while the curvatures are positive, the
  coefficients, the linear decrease $-\langle g, x \rangle$ and the norm grow strictly along the
  path.
* Lemma 7.5.6, `ConnGouldToint.Chapter07.det_lt_det_add_smul_one_of_posDef`: a positive shift
  increases the determinant of a positive definite matrix.
* Lemma 7.5.6, `ConnGouldToint.Chapter07.lemma_7_5_6_step`: the shifted solution has smaller linear
  term and smaller norm, (7.5.23)–(7.5.24).
* Lemma 7.5.6, `ConnGouldToint.Chapter07.lemma_7_5_6`: the same comparisons for a tridiagonal
  matrix, and the residual ratio (7.5.26).
* Lemma 7.5.7, `ConnGouldToint.Chapter07.lemma_7_5_7`: the linear term of the last shifted CG
  iterate is attained on the unshifted CG path at a point where the path coefficients are smaller.
* Lemma 7.5.8, `ConnGouldToint.Chapter07.lemma_7_5_8`: the unshifted path has a unique point with
  the norm of the last shifted iterate, and its linear decrease is at least as large.
* Equation (7.5.47), `ConnGouldToint.Chapter07.cgPath_inner_gradient_nonpos`: the radial derivative
  $\langle \nabla m(x), x \rangle$ is nonpositive on the CG path.
* Theorem 7.5.9, `ConnGouldToint.Chapter07.theorem_7_5_9_boundary`: the boundary case under the
  comparisons of Lemma 7.5.6.
* Theorem 7.5.9, `ConnGouldToint.Chapter07.theorem_7_5_9_stationary`: the stationary case.
* Lemma 7.5.6, `ConnGouldToint.Chapter07.cg_shift_comparisons_of_coercive`: the comparisons of Lemma
  7.5.6 for CG on a positive definite operator.
* Lemma 7.5.7, `ConnGouldToint.Chapter07.lemma_7_5_7_of_coercive`: Lemma 7.5.7 for a positive
  definite Hessian.
* Lemma 7.5.8, `ConnGouldToint.Chapter07.lemma_7_5_8_of_coercive`: Lemma 7.5.8 for a positive
  definite Hessian.
* Theorem 7.5.9, `ConnGouldToint.Chapter07.theorem_7_5_9_of_coercive`: half of the optimal decrease
  for a positive definite Hessian.
* Algorithm 7.5.1, `ConnGouldToint.Chapter07.steihaugRay_boundary_unique`: from an interior iterate,
  the terminal ray meets the boundary at exactly one positive parameter.
* Algorithm 7.5.1, `ConnGouldToint.Chapter07.steihaugRay_quadModel_of_nullCurvature`: along a ray of
  zero curvature, a convex model decreases affinely.
* Theorem 7.5.9, `ConnGouldToint.Chapter07.theorem_7_5_9`: for a convex model, the output of
  Algorithm 7.5.1 attains at least half of the decrease at any feasible point.
* Algorithm 7.5.1, `ConnGouldToint.Chapter07.exists_steihaugToint_stop`: in finite dimension the
  stopping rules produce a feasible point.
* Theorem 7.5.10, `ConnGouldToint.Chapter07.theorem_7_5_10`: the residual of the Lanczos
  approximation is $\beta y_{n} w$, with $M^{-1}$-norm $\beta |y_n|$.
* Lemma 7.5.11, `ConnGouldToint.Chapter07.lemma_7_5_11`: an eigenvector of an irreducible
  tridiagonal matrix has a nonzero first component.
* Theorem 7.5.12, `ConnGouldToint.Chapter07.theorem_7_5_12`: every eigenvector of an irreducible
  symmetric tridiagonal matrix is not orthogonal to $\gamma e_1$ when $\gamma \neq 0$.
* Corollary 7.5.13, `ConnGouldToint.Chapter07.corollary_7_5_13`: with an irreducible full Lanczos
  tridiagonal, no generalized eigenvector is orthogonal to $g$.
* Theorem 7.5.14, `ConnGouldToint.Chapter07.theorem_7_5_14`: a positive semidefinite shift
  $T + \mu I$ with $(T + \mu I) h = -\gamma e_1$ is positive definite.
* Theorem 7.5.15, `ConnGouldToint.Chapter07.theorem_7_5_15`: if the last component of $h$ vanishes,
  then $T$ has a zero subdiagonal entry.
* Theorem 7.5.16, `ConnGouldToint.Chapter07.theorem_7_5_16`: in the easy case, after a Lanczos
  breakdown the Krylov solution solves the full subproblem.
* Theorem 7.5.17, `ConnGouldToint.Chapter07.theorem_7_5_17`: the solution of the subproblem from an
  invariant subspace and an orthogonal leftmost eigenvector.

## Conventions

* The CG iterates for $Hx = -g$ from $0$ are `(CG.iterate H (-g) 0 k).x`, with residual `.r` and
  direction `.p`. The step length is `CG.alpha H (CG.iterate H (-g) 0 k)`. The residual $r_k$ is the
  negative of the gradient $g_k = \nabla m(x_k)$ of the source, so expansions in residuals have the
  opposite sign from the printed expansions in gradients.
* The CG recurrence is never stopped. When $\langle H p_k, p_k \rangle = 0$, the step length is
  $\alpha_k = 0$ because division by zero gives zero.
* Vectors and matrices in Lanczos coordinates are indexed from $0$: $e_1$ of the source is
  `Pi.single 0 1`, and the last index of `Fin (n + 1)` is $n$.

## Implementation notes

* The model $m$ is `Subproblem.quadModel g H`. A convex model has `H.toLinearMap.IsPositive`, and a
  positive definite Hessian is `LinearMap.IsSymmetricCoercive`.
* Lemmas 7.5.7 and 7.5.8 and the boundary case of Theorem 7.5.9 take the comparisons of Lemma 7.5.6
  as hypotheses. The versions with suffix `_of_coercive` derive these hypotheses for a positive
  definite Hessian.
* The preconditioned problems of Theorems 7.5.16 and 7.5.17 are stated in an arbitrary inner product
  space, which can carry the preconditioner inner product.

## Deviations from the source

* **Explicit nondegeneracy.** Lemma 7.5.3 makes the nondegenerate gradient and leading block
  assumptions explicit and includes the initial iteration. See
  `ConnGouldToint.Chapter07.lemma_7_5_3`.
* **Generalized linear systems.** Equations (7.5.23)–(7.5.24) are also proved for general positive
  definite shifted systems. See `ConnGouldToint.Chapter07.lemma_7_5_6_step`.
* **Explicit curvature and stopping assumptions.** Lemma 7.5.6 has explicit positive curvature and
  Krylov range assumptions for the shifted-system comparisons. See
  `ConnGouldToint.Chapter07.lemma_7_5_6`,
  `ConnGouldToint.Chapter07.cg_shift_comparisons_of_coercive`.
* **Endpoint convention.** The interpolated CG path and its coefficients use a clipped-weight
  extension outside the printed parameter interval. See `ConnGouldToint.Chapter07.cgPath`,
  `ConnGouldToint.Chapter07.cgPathCoefficient`.
* **Coordinate and curvature formulation.** The path expansion uses normalized residuals and makes
  the positive-curvature conditions for monotonicity explicit. See
  `ConnGouldToint.Chapter07.lemma_7_5_4`, `ConnGouldToint.Chapter07.lemma_7_5_5`.
* **Explicit shifted comparisons.** Lemma 7.5.7 gives both an explicit comparison form and a
  coercive CG form before exact termination. See `ConnGouldToint.Chapter07.lemma_7_5_7`,
  `ConnGouldToint.Chapter07.lemma_7_5_7_of_coercive`.
* **Correction and explicit assumptions.** Lemma 7.5.8 uses the iteration index, corrects the
  gradient typo and exposes the shifted norm comparison. See `ConnGouldToint.Chapter07.lemma_7_5_8`,
  `ConnGouldToint.Chapter07.lemma_7_5_8_of_coercive`.
* **Radial derivative inequality.** The radial derivative estimate used in (7.5.47) avoids division
  by zero radial curvature. See `ConnGouldToint.Chapter07.cgPath_inner_gradient_nonpos`.
* **Explicit stopping cases.** Theorem 7.5.9 makes the exact stopping cases, including a
  zero-curvature terminal ray, explicit. See `ConnGouldToint.Chapter07.theorem_7_5_9_boundary`,
  `ConnGouldToint.Chapter07.theorem_7_5_9_stationary`,
  `ConnGouldToint.Chapter07.theorem_7_5_9_of_coercive`, `ConnGouldToint.Chapter07.theorem_7_5_9`.
* **Exact unpreconditioned stopping.** Algorithm 7.5.1 gives an exact unpreconditioned stopping
  relation, unique positive root and finite-dimensional termination. See
  `ConnGouldToint.Chapter07.steihaugRay_boundary_unique`,
  `ConnGouldToint.Chapter07.steihaugRay_quadModel_of_nullCurvature`,
  `ConnGouldToint.Chapter07.IsSteihaugTointBoundaryStop`,
  `ConnGouldToint.Chapter07.exists_steihaugToint_stop`.
* **Generalization.** Lemma 7.5.11 requires only unreduced superdiagonal entries of the tridiagonal
  matrix. See `ConnGouldToint.Chapter07.lemma_7_5_11`.
* **Spectral formulation.** Theorem 7.5.12 and Corollary 7.5.13 give the nonorthogonality conditions
  in reduced and full coordinates. See `ConnGouldToint.Chapter07.theorem_7_5_12`,
  `ConnGouldToint.Chapter07.corollary_7_5_13`.
* **Explicit nonzero gradient scale.** Theorems 7.5.14–7.5.15 make the nonzero right-hand-side scale
  explicit. See `ConnGouldToint.Chapter07.theorem_7_5_14`,
  `ConnGouldToint.Chapter07.theorem_7_5_15`.
* **Invariant subspace formulation.** Theorems 7.5.16–7.5.17 use the preconditioner inner product
  and explicit spectral and invariant-subspace assumptions. See
  `ConnGouldToint.Chapter07.theorem_7_5_16`, `ConnGouldToint.Chapter07.theorem_7_5_17`.
* **Lemma 7.5.11** (generalization). A tridiagonal matrix with nonzero superdiagonal entries
  suffices for the eigenvector conclusion. See `ConnGouldToint.Chapter07.lemma_7_5_11`.
* **Lemma 7.5.8** (typo). The source prints the condition $g \ge 0$. The intended condition is on
  the iteration index, $k \ge 0$. See `ConnGouldToint.Chapter07.lemma_7_5_8_of_coercive`.
* **Theorem 7.5.12** (reading). The exclusion of the hard case is stated as the nonorthogonality of
  every eigenvector of $T$ to the reduced gradient $\gamma e_1$. See
  `ConnGouldToint.Chapter07.theorem_7_5_12`.
* **Theorem 7.5.16** (reading). The preconditioned problem is stated in the coordinates of the
  preconditioner inner product, where $H$ and $g$ are the preconditioned Hessian and gradient. See
  `ConnGouldToint.Chapter07.theorem_7_5_16`.
-/

namespace ConnGouldToint.Chapter07

open Matrix

/-! ### Tridiagonal determinant identities -/

/-- **Lemma 7.5.3** of [conn2000trust], determinant formula from the proof. Let
$A \in \mathbb{R}^{(k+1) \times (k+1)}$ be upper Hessenberg, with rows and columns indexed from
$0$. Then
$$(A^{-1})_{k, 0} = \frac{(-1)^k \prod_{i=0}^{k-1} A_{i+1, i}}{\det A}.$$

If $\det A = 0$, both sides are $0$, because the Lean inverse of a singular matrix is $0$ and
division by zero gives zero. The proof deletes the first row and the last column, which leaves
an upper triangular minor. -/
theorem inv_apply_last_zero_of_isUpperHessenberg {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.IsUpperHessenberg) :
    A⁻¹ (Fin.last k) 0 = (-1 : ℝ) ^ k *
      (∏ i : Fin k, A i.succ i.castSucc) / A.det := by
  have hminor : (A.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
    intro i j hij
    exact hA i.succ j.castSucc ⟨i.castSucc, by simpa using hij, by simp [Fin.lt_def]⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.succAbove_zero,
    Fin.succAbove_last, Matrix.det_of_isUpperTriangular hminor, Matrix.submatrix_apply]
  rw [div_eq_mul_inv, mul_comm]

/-- **Lemma 7.5.3** of [conn2000trust]. Let $T \in \mathbb{R}^{(k+2) \times (k+2)}$ be tridiagonal,
with rows and columns indexed from $0$, let $\gamma \neq 0$, and assume $T_{i+1, i} \neq 0$ for
$i < k$. Let $A$ be the leading $(k+1) \times (k+1)$ block of $T$, and assume $\det A \neq 0$.
Let $s = (-A^{-1} \gamma e_1, 0) \in \mathbb{R}^{k+2}$, let $r = \gamma e_1 + T s$, and let
$\beta = T_{k+1, k}$. Then
$$r = \frac{(-1)^{k+1} \gamma \prod_{i=0}^{k} T_{i+1, i}}{\det A} \, e_{k+2}, \qquad \|r\|^2 =
  \frac{\gamma^2 \prod_{i=0}^{k} T_{i+1, i}^2}{(\det A)^2},$$
and $r = 0$ if and only if $\beta = 0$.

These are equations (7.5.13)–(7.5.14) and the zero residual criterion. The exponent $k + 1$ in
the sign also covers the case $k = 0$, which the source treats separately. The criterion
$r = 0 \iff \beta = 0$ uses $\gamma \neq 0$ and the nonzero earlier subdiagonal entries.

**Reading.** The residual criterion explicitly assumes a nonzero initial gradient scale and
invertibility of the leading block. The sign exponent is written as k plus one, which has the
displayed parity and also covers the first iteration.
-/
theorem lemma_7_5_3 {k : ℕ}
    (T : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (hT : T.IsTridiagonal)
    (γ : ℝ) (hγ : γ ≠ 0)
    (hprev : ∀ i : Fin k, T i.succ.castSucc i.castSucc.castSucc ≠ 0)
    (hdet : (T.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) :
    let A := T.submatrix Fin.castSucc Fin.castSucc
    let s := Fin.snoc (-(A⁻¹ *ᵥ Pi.single 0 γ)) 0
    let r := Pi.single 0 γ + T *ᵥ s
    let β := T (Fin.last (k + 1)) (Fin.last k).castSucc
    r = Pi.single (Fin.last (k + 1))
        ((-1 : ℝ) ^ (k + 1) * γ * (∏ i : Fin (k + 1), T i.succ i.castSucc) / A.det) ∧
      ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin (k + 2)))‖ ^ 2 =
        γ ^ 2 * (∏ i : Fin (k + 1), T i.succ i.castSucc ^ 2) / A.det ^ 2 ∧
      (r = 0 ↔ β = 0) := by
  classical
  dsimp only
  let A := T.submatrix Fin.castSucc Fin.castSucc
  let x := A⁻¹ *ᵥ Pi.single 0 γ
  let β := T (Fin.last (k + 1)) (Fin.last k).castSucc
  let r := Pi.single (0 : Fin (k + 2)) γ + T *ᵥ Fin.snoc (-x) 0
  let c := (-1 : ℝ) ^ (k + 1) * γ * (∏ i : Fin (k + 1), T i.succ i.castSucc) / A.det
  change r = Pi.single (Fin.last (k + 1)) c ∧ _ ∧ (r = 0 ↔ β = 0)
  have hA : A.IsUpperHessenberg :=
    hT.isUpperHessenberg.submatrix_of_strictMono (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h)
  have hx : A *ᵥ x = Pi.single 0 γ := by
    let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet)
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hprod : (∏ i : Fin (k + 1), T i.succ i.castSucc) =
      (∏ i : Fin k, A i.succ i.castSucc) * β := by
    rw [Fin.prod_univ_castSucc]
    simp only [A, β, Matrix.submatrix_apply, Fin.succ_castSucc, Fin.succ_last]
  have hc : c = -(β * x (Fin.last k)) := by
    dsimp only [c, x]
    rw [hprod, Matrix.mulVec_single]
    change _ = -(β * ((A⁻¹) (Fin.last k) 0 * γ))
    rw [inv_apply_last_zero_of_isUpperHessenberg A hA, pow_succ]
    ring
  have hr : r = Pi.single (Fin.last (k + 1)) c := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hzero (j : Fin k) :
          T (Fin.last (k + 1)) j.castSucc.castSucc = 0 :=
        hT _ _ (Or.inl ⟨(Fin.last k).castSucc,
          Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last j),
          by simp [Fin.lt_def]⟩)
      simp [r, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hzero, hc, β]
    · have hs : (Pi.single (0 : Fin (k + 2)) γ : Fin (k + 2) → ℝ) j.castSucc =
          (Pi.single (0 : Fin (k + 1)) γ : Fin (k + 1) → ℝ) j := by
        by_cases hj : j = 0
        · subst j
          change (Pi.single 0 γ : Fin (k + 2) → ℝ) 0 = _
          simp
        · rw [Pi.single_eq_of_ne (by simpa using hj), Pi.single_eq_of_ne hj]
      have hsingle : (Pi.single (Fin.last (k + 1)) c : Fin (k + 2) → ℝ) j.castSucc = 0 := by
        rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
      have hrestrict : (T *ᵥ Fin.snoc (-x) 0) j.castSucc = -(A *ᵥ x) j := by
        change (∑ i, T j.castSucc i * (Fin.snoc (-x) 0 : Fin (k + 2) → ℝ) i) = -(A *ᵥ x) j
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Pi.neg_apply,
          mul_neg, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply]
      change (Pi.single (0 : Fin (k + 2)) γ : Fin (k + 2) → ℝ) j.castSucc +
        (T *ᵥ Fin.snoc (-x) 0) j.castSucc = _
      rw [hs, hrestrict, hsingle, congrFun hx j, add_neg_cancel]
  refine ⟨hr, ?_, ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (r i) ^ 2) = _
    rw [hr, Fintype.sum_eq_single (Fin.last (k + 1))]
    · rw [Pi.single_eq_same]
      dsimp only [c]
      rw [div_pow, mul_pow, mul_pow, ← Finset.prod_pow]
      have hsign : (((-1 : ℝ) ^ (k + 1)) ^ 2) = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [hsign, one_mul]
    · intro i hi
      rw [Pi.single_eq_of_ne hi, zero_pow (by decide)]
  · rw [hr]
    have hsingle : (Pi.single (Fin.last (k + 1)) c : Fin (k + 2) → ℝ) = 0 ↔ c = 0 := by
      constructor
      · intro h
        simpa using congrFun h (Fin.last (k + 1))
      · intro h
        simp [h]
    rw [hsingle]
    dsimp only [c]
    rw [hprod, div_eq_mul_inv]
    have hP : (∏ i : Fin k, A i.succ i.castSucc) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hprev i)
    have hA_det : A.det ≠ 0 := hdet
    simp [mul_eq_zero, hγ, hP, hA_det]

/-- **Lemma 7.5.6** of [conn2000trust], determinant comparison from the proof. Let $n \ge 1$, let
$A \in \mathbb{R}^{n \times n}$ be positive definite, and let $\mu > 0$. Then
$$\det A < \det(A + \mu I).$$
-/
theorem det_lt_det_add_smul_one_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) {μ : ℝ} (hμ : 0 < μ) :
    A.det < (A + μ • 1).det := by
  have he := hA.isHermitian.det_sub_smul_one_eq_prod (-μ)
  rw [neg_smul, sub_neg_eq_add] at he
  rw [he, hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_lt_prod_of_nonempty₀
    (fun i _ => hA.eigenvalues_pos i) (fun i _ => by linarith) Finset.univ_nonempty

/-- **Lemma 7.5.6** of [conn2000trust], equations (7.5.23)–(7.5.24). Let
$A \in \mathbb{R}^{n \times n}$ be positive definite, let $b \in \mathbb{R}^n$ be nonzero, and
let $\mu > 0$. If $Ax = b$ and $(A + \mu I) y = b$, then
$$b^T y < b^T x \qquad \text{and} \qquad \|y\| < \|x\|.$$

This covers any nonzero right-hand side of the reduced system, including the one-dimensional
first step. The vectors $x$ and $y$ are the negatives of the trial steps of the source.

**Generalization.** The two shift inequalities are stated for an arbitrary nonzero right-hand side
and positive definite matrix, independent of a Lanczos recurrence.
-/
theorem lemma_7_5_6_step {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {b x y : n → ℝ} (hb : b ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) (hx : A *ᵥ x = b) (hy : (A + μ • 1) *ᵥ y = b) :
    b ⬝ᵥ y < b ⬝ᵥ x ∧
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ n)‖ <
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ := by
  have hy₀ : y ≠ 0 := fun hz => hb (by simpa [hz] using hy.symm)
  let d := x - y
  have hy' : A *ᵥ y + μ • y = b := by
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hy
  have hd : A *ᵥ d = μ • y := by
    rw [show d = x - y from rfl, Matrix.mulVec_sub, hx, ← hy', add_sub_cancel_left]
  have hd₀ : d ≠ 0 := fun h =>
    hy₀ ((smul_eq_zero.mp (by simpa [h] using hd.symm)).resolve_left hμ.ne')
  have hpos : 0 < d ⬝ᵥ (A *ᵥ d) := by
    simpa using hA.dotProduct_mulVec_pos hd₀
  rw [hd, dotProduct_smul] at hpos
  have hcross : 0 < d ⬝ᵥ y := pos_of_mul_pos_right hpos hμ.le
  have hself (z : n → ℝ) : 0 ≤ z ⬝ᵥ z :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
  have hypos : 0 < y ⬝ᵥ y :=
    (hself y).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hy₀))
  have hsym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hlinear := dotProduct_transpose_mulVec A x d
  rw [hsym, hx, hd, dotProduct_smul] at hlinear
  have hxpos : 0 < x ⬝ᵥ y := by
    change 0 < (x - y) ⬝ᵥ y at hcross
    rw [sub_dotProduct] at hcross
    linarith
  refine ⟨?_, ?_⟩
  · have hp : 0 < d ⬝ᵥ b := calc
      0 < μ • (x ⬝ᵥ y) := mul_pos hμ hxpos
      _ = _ := hlinear
    rw [dotProduct_comm d b, show d = x - y from rfl, dotProduct_sub] at hp
    linarith
  · apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change y ⬝ᵥ y < x ⬝ᵥ x
    have he : x = y + d := by dsimp [d]; abel
    conv_rhs => rw [he]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y d]
    linarith [hself d]

private theorem submatrix_castSucc_add_smul_one {k : ℕ}
    (T : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (μ : ℝ) :
    (T + μ • 1).submatrix Fin.castSucc Fin.castSucc =
      T.submatrix Fin.castSucc Fin.castSucc + μ • 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.castSucc_inj]

/-- **Lemma 7.5.6** of [conn2000trust] and equation (7.5.26), at a positive iteration. Let
$T \in \mathbb{R}^{(k+2) \times (k+2)}$ be tridiagonal and positive definite, with rows and
columns indexed from $0$, let $\gamma \neq 0$ and $\mu > 0$, and assume $T_{i+1, i} \neq 0$ for
$i < k$. Let $T_\mu = T + \mu I$, let $A$ be the leading $(k+1) \times (k+1)$ block of $T$ and
$A_\mu = A + \mu I$, and let $b = \gamma e_1$ in $\mathbb{R}^{k+2}$ and $b' = \gamma e_1$ in
$\mathbb{R}^{k+1}$. Put $x = T^{-1} b$, $y = T_\mu^{-1} b$, and
$$r = b + T (-A^{-1} b', 0), \qquad r_\mu = b + T_\mu (-A_\mu^{-1} b', 0).$$
If $r_\mu \neq 0$, then $b^T y < b^T x$, $\|y\| < \|x\|$,
$$\|r_\mu\| = \frac{\det A}{\det A_\mu} \|r\|, \qquad \text{and} \qquad \|r_\mu\| < \|r\|.$$

The matrix $T$ is the current reduced matrix, and its leading block gives the preceding Galerkin
step. The shifted preceding residual $r_\mu$ is the gradient of the shifted model at that step.

**Reading.** The matrix form assumes a positive definite tridiagonal system and the stated leading
nonzero links. The CG-coordinate form makes the valid range up to the Krylov grade explicit. The
strict residual comparison is used before exact termination.
-/
theorem lemma_7_5_6 {k : ℕ} {T : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ}
    (hT : T.IsTridiagonal) (hpos : T.PosDef) {γ μ : ℝ} (hγ : γ ≠ 0) (hμ : 0 < μ)
    (hprev : ∀ i : Fin k, T i.succ.castSucc i.castSucc.castSucc ≠ 0) :
    let Tμ := T + μ • 1
    let A := T.submatrix Fin.castSucc Fin.castSucc
    let Aμ := A + μ • 1
    let b : Fin (k + 2) → ℝ := Pi.single 0 γ
    let b' : Fin (k + 1) → ℝ := Pi.single 0 γ
    let x := T⁻¹ *ᵥ b
    let y := Tμ⁻¹ *ᵥ b
    let r := b + T *ᵥ Fin.snoc (-(A⁻¹ *ᵥ b')) 0
    let rμ := b + Tμ *ᵥ Fin.snoc (-(Aμ⁻¹ *ᵥ b')) 0
    rμ ≠ 0 →
      b ⬝ᵥ y < b ⬝ᵥ x ∧
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (k + 2)))‖ <
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (k + 2)))‖ ∧
      ‖(WithLp.toLp 2 rμ : EuclideanSpace ℝ (Fin (k + 2)))‖ =
        (A.det / Aμ.det) * ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin (k + 2)))‖ ∧
      ‖(WithLp.toLp 2 rμ : EuclideanSpace ℝ (Fin (k + 2)))‖ <
        ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin (k + 2)))‖ := by
  classical
  dsimp only
  let Tμ := T + μ • 1
  let A := T.submatrix Fin.castSucc Fin.castSucc
  let Aμ := A + μ • 1
  let b : Fin (k + 2) → ℝ := Pi.single 0 γ
  let b' : Fin (k + 1) → ℝ := Pi.single 0 γ
  let r := b + T *ᵥ Fin.snoc (-(A⁻¹ *ᵥ b')) 0
  let rμ := b + Tμ *ᵥ Fin.snoc (-(Aμ⁻¹ *ᵥ b')) 0
  let rn := ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin (k + 2)))‖
  let rμn := ‖(WithLp.toLp 2 rμ : EuclideanSpace ℝ (Fin (k + 2)))‖
  change rμ ≠ 0 → _ ∧ _ ∧ rμn = (A.det / Aμ.det) * rn ∧ rμn < rn
  intro hrμ
  have hA : A.PosDef := hpos.submatrix (Fin.castSucc_injective _)
  have hTμdet : 0 < Tμ.det := hpos.det_pos.trans (det_lt_det_add_smul_one_of_posDef hpos hμ)
  have hAdet : 0 < A.det := hA.det_pos
  have hdetlt : A.det < Aμ.det := det_lt_det_add_smul_one_of_posDef hA hμ
  have hAμdet : 0 < Aμ.det := hAdet.trans hdetlt
  have hsolve (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (hd : M.det ≠ 0) :
      M *ᵥ (M⁻¹ *ᵥ b) = b := by
    let : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hd)
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hb : b ≠ 0 := fun hz => hγ (by simpa [b] using congrFun hz (0 : Fin (k + 2)))
  obtain ⟨hlin, hstep⟩ :=
    lemma_7_5_6_step hpos hb hμ (hsolve T hpos.det_pos.ne') (hsolve Tμ hTμdet.ne')
  refine ⟨hlin, hstep, ?_⟩
  have hoff {i j : Fin (k + 2)} (hij : i ≠ j) : Tμ i j = T i j := by
    simp [Tμ, Matrix.one_apply_ne hij]
  have hTμ : Tμ.IsTridiagonal := by
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      rcases hij with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩ <;> exact (lt_asymm hz hz').elim
    rw [hoff hne, hT i j hij]
  have hsub (i : Fin (k + 1)) : Tμ i.succ i.castSucc = T i.succ i.castSucc :=
    hoff (Fin.ne_of_gt (by simp [Fin.lt_def]))
  have hprevμ (i : Fin k) : Tμ i.succ.castSucc i.castSucc.castSucc ≠ 0 := by
    rw [hoff (Fin.ne_of_gt (by simp [Fin.lt_def]))]
    exact hprev i
  have hprincipal : Tμ.submatrix Fin.castSucc Fin.castSucc = Aμ :=
    submatrix_castSucc_add_smul_one T μ
  obtain ⟨-, hsq, -⟩ := lemma_7_5_3 T hT γ hγ hprev hAdet.ne'
  obtain ⟨-, hsqμ, -⟩ :=
    lemma_7_5_3 Tμ hTμ γ hγ hprevμ (hprincipal.symm ▸ hAμdet.ne')
  rw [hprincipal] at hsqμ
  simp only [hsub] at hsqμ
  change rn ^ 2 = γ ^ 2 * (∏ i : Fin (k + 1), T i.succ i.castSucc ^ 2) / A.det ^ 2 at hsq
  have hratio : rμn = (A.det / Aμ.det) * rn := by
    apply (pow_left_inj₀ (norm_nonneg _)
      (mul_nonneg (div_nonneg hAdet.le hAμdet.le) (norm_nonneg _)) two_ne_zero).mp
    change rμn ^ 2 = _
    rw [mul_pow, div_pow]
    change rμn ^ 2 = A.det ^ 2 / Aμ.det ^ 2 * rn ^ 2
    rw [show rn ^ 2 = _ from hsq, show rμn ^ 2 = _ from hsqμ]
    field_simp
  refine ⟨hratio, ?_⟩
  have hrμpos : 0 < rμn := norm_pos_iff.mpr (fun h => hrμ (WithLp.toLp_eq_zero 2 |>.mp h))
  have hratpos := div_pos hAdet hAμdet
  have hrpos : 0 < rn := by
    rw [hratio] at hrμpos
    exact pos_of_mul_pos_right hrμpos hratpos.le
  rw [hratio]
  exact mul_lt_of_lt_one_left hrpos ((div_lt_one hAμdet).mpr hdetlt)

/-! ### Truncated conjugate gradients -/

section TruncatedCG

open Krylov
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 7.5.1** of [conn2000trust]. Let $H$ be a symmetric operator on a real inner product
space $E$, let $M$ be a preconditioner with inverse $M^{-1}$, and let $g \in E$ and
$k \in \mathbb{N}$. Let $x_i$ and $p_i$ be the iterates and directions of preconditioned CG for
$Hx = -g$ from $x_0 = 0$. If $\langle p_i, H p_i \rangle > 0$ for all $i \le k$, then
$$\|x_j\|_M < \|x_{j+1}\|_M \qquad \text{for all } j < k,$$
where $\|x\|_M = \sqrt{\langle M x, x \rangle}$.

The Hessian need only be symmetric. The preconditioner condition is
`Krylov.IsPreconditioner M Minv`: $M$ is symmetric and coercive and $M M^{-1} = I$. The iterates
are `PCG.iterate H Minv (-g) 0 i`, and the norm is `energyNorm M`. -/
theorem theorem_7_5_1 {H M Minv : E →ₗ[ℝ] E} (hM : IsPreconditioner M Minv)
    (hH : H.IsSymmetric) (g : E) (k : ℕ)
    (hpos : ∀ i ≤ k, 0 < ⟪(PCG.iterate H Minv (-g) 0 i).p,
      H (PCG.iterate H Minv (-g) 0 i).p⟫) :
    ∀ j < k, energyNorm M (PCG.iterate H Minv (-g) 0 j).x <
      energyNorm M (PCG.iterate H Minv (-g) 0 (j + 1)).x := by
  let A := hM.energyEnd (Minv ∘ₗ H)
  let b := hM.toEnergy (Minv (-g))
  have hA : A.IsSymmetric := by
    intro u v
    obtain ⟨x, rfl⟩ := hM.toEnergy.surjective u
    obtain ⟨y, rfl⟩ := hM.toEnergy.surjective v
    change ⟪hM.energyEnd (Minv ∘ₗ H) (hM.toEnergy x), hM.toEnergy y⟫ =
      ⟪hM.toEnergy x, hM.energyEnd (Minv ∘ₗ H) (hM.toEnergy y)⟫
    rw [hM.inner_energyEnd_left H, hM.inner_energyEnd_right H]
    exact hH x y
  have hx (j : ℕ) : hM.toEnergy (PCG.iterate H Minv (-g) 0 j).x =
      (CG.iterate A b 0 j).x := by
    simpa only [map_zero, A, b] using PCG.toEnergy_iterate_x H Minv (-g) 0 hM j
  have hp (j : ℕ) : hM.toEnergy (PCG.iterate H Minv (-g) 0 j).p =
      (CG.iterate A b 0 j).p := by
    simpa only [map_zero, A, b] using
      (PCG.iterate_eq_CG_iterate_withEnergy H Minv (-g) 0 hM j).2.2.1
  have hpos' (j : ℕ) (hj : j < k) :
      0 < RCLike.re (inner ℝ (A (CG.iterate A b 0 j).p) (CG.iterate A b 0 j).p) := by
    rw [← hp j]
    change 0 < ⟪hM.energyEnd (Minv ∘ₗ H) (hM.toEnergy (PCG.iterate H Minv (-g) 0 j).p),
      hM.toEnergy (PCG.iterate H Minv (-g) 0 j).p⟫
    rw [hM.inner_energyEnd_left H, real_inner_comm]
    exact hpos j hj.le
  intro j hj
  have h := CG.norm_iterate_lt_of_re_inner_apply_direction_pos b hA hpos' hj
  rw [← hx j, ← hx (j + 1)] at h
  exact h

private theorem cg_residual_ne_zero_prefix (H : E →ₗ[ℝ] E) (g : E) {k : ℕ}
    (hk : (CG.iterate H (-g) 0 k).r ≠ 0) {j : ℕ} (hj : j ≤ k) :
    (CG.iterate H (-g) 0 j).r ≠ 0 := by
  intro h
  apply hk
  rw [CG.iterate_eq_of_residual_eq_zero' H (-g) 0 h k hj, h]

private theorem cg_direction_eq_residual_sum (H : E →ₗ[ℝ] E) (g : E) (k : ℕ)
    (hk : (CG.iterate H (-g) 0 k).r ≠ 0) :
    (CG.iterate H (-g) 0 k).p = ‖(CG.iterate H (-g) 0 k).r‖ ^ 2 •
      ∑ i ∈ Finset.range (k + 1), (‖(CG.iterate H (-g) 0 i).r‖ ^ 2)⁻¹ •
        (CG.iterate H (-g) 0 i).r := by
  induction k with
  | zero =>
    have hne := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    rw [CG.direction_zero, Finset.sum_range_one, smul_smul, mul_inv_cancel₀ hne, one_smul]
  | succ j ih =>
    have hj := cg_residual_ne_zero_prefix H g hk (Nat.le_succ j)
    have hnj := pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
    have hnk := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    rw [CG.iterate_succ_p, CG.beta_iterate, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ih hj, smul_smul, div_mul_cancel₀ _ hnj]
    conv_rhs => rw [Finset.sum_range_succ, smul_add, smul_smul, mul_inv_cancel₀ hnk, one_smul]
    exact add_comm _ _

private theorem cg_iterate_eq_direction_sum (H : E →ₗ[ℝ] E) (g : E) (k : ℕ) :
    (CG.iterate H (-g) 0 k).x =
      ∑ j ∈ Finset.range k, CG.alpha H (CG.iterate H (-g) 0 j) • (CG.iterate H (-g) 0 j).p := by
  induction k with
  | zero => simp [CG.iterate, CG.init]
  | succ j ih => rw [CG.iterate_succ_x, ih, Finset.sum_range_succ]

private theorem smul_sum_triangle (a : ℕ → ℝ) (v : ℕ → E) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), a j • ∑ i ∈ Finset.range (j + 1), v i) =
      ∑ i ∈ Finset.range (k + 1), (∑ j ∈ Finset.Icc i k, a j) • v i := by
  classical
  calc
    _ = ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
        if i ≤ j then a j • v i else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.smul_sum, ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
      omega
    _ = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        if i ≤ j then a j • v i else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_smul]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega

/-- **Lemma 7.5.2** of [conn2000trust]. Let $H$ be a linear operator on a real inner product space
$E$, let $g \in E$, and let $x_i$, $r_i$, $p_i$ and $\alpha_i$ be the CG iterates, residuals,
directions and step lengths for $Hx = -g$ from $x_0 = 0$. If $r_k \neq 0$, then
$$p_k = \|r_k\|^2 \sum_{i=0}^{k} \frac{r_i}{\|r_i\|^2} \qquad \text{and} \qquad x_{k+1} =
  \sum_{i=0}^{k} \Big( \sum_{j=i}^{k} \alpha_j \|r_j\|^2 \Big) \frac{r_i}{\|r_i\|^2}.$$

The residuals $r_i$ are the negatives of the gradients of the source, so both expansions have
positive overall signs. No symmetry of $H$ is needed. -/
theorem lemma_7_5_2 (H : E →ₗ[ℝ] E) (g : E) (k : ℕ)
    (hk : (CG.iterate H (-g) 0 k).r ≠ 0) :
    let r := fun i => (CG.iterate H (-g) 0 i).r
    let α := fun i => CG.alpha H (CG.iterate H (-g) 0 i)
    (CG.iterate H (-g) 0 k).p = ‖r k‖ ^ 2 •
      (∑ i ∈ Finset.range (k + 1), (‖r i‖ ^ 2)⁻¹ • r i) ∧
    (CG.iterate H (-g) 0 (k + 1)).x =
      ∑ i ∈ Finset.range (k + 1), (∑ j ∈ Finset.Icc i k, α j * ‖r j‖ ^ 2) •
        ((‖r i‖ ^ 2)⁻¹ • r i) := by
  refine ⟨cg_direction_eq_residual_sum H g k hk, ?_⟩
  dsimp only
  rw [cg_iterate_eq_direction_sum]
  calc
    _ = ∑ j ∈ Finset.range (k + 1), (CG.alpha H (CG.iterate H (-g) 0 j) *
          ‖(CG.iterate H (-g) 0 j).r‖ ^ 2) •
        ∑ i ∈ Finset.range (j + 1), (‖(CG.iterate H (-g) 0 i).r‖ ^ 2)⁻¹ •
          (CG.iterate H (-g) 0 i).r := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [cg_direction_eq_residual_sum H g j
        (cg_residual_ne_zero_prefix H g hk (Nat.le_of_lt_succ (Finset.mem_range.mp hj))), smul_smul]
    _ = _ := smul_sum_triangle _ _ k

private noncomputable def cgPathWeight (j : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 (t - j))

/-- **Section 7.5.2** of [conn2000trust], interpolated CG path. Let $x_j$, $p_j$ and $\alpha_j$ be
the CG iterates, directions and step lengths for $Hx = -g$ from $x_0 = 0$. The **CG path**
through step $k + 1$ is
$$x(t) = \sum_{j=0}^{k} w_j(t) \, \alpha_j p_j, \qquad w_j(t) = \min\{1, \max\{0, t - j\}\},
  \qquad t \in \mathbb{R}.$$

Each segment uses the full step length before its left endpoint, a fractional step length inside
the segment, and zero step length for later steps. Thus $x(t) = 0$ for $t \le 0$ and
$x(t) = x_{k+1}$ for $t \ge k + 1$.

**Reading.** The finite sum uses clipped weights and makes the path and coefficients constant
outside the listed parameter interval. Within each segment the active weight is exactly the
fractional progress along that segment.
-/
noncomputable def cgPath (H : E →ₗ[ℝ] E) (g : E) (k : ℕ) (t : ℝ) : E :=
  ∑ j ∈ Finset.range (k + 1), (cgPathWeight j t * CG.alpha H (CG.iterate H (-g) 0 j)) •
    (CG.iterate H (-g) 0 j).p

/-- **Equation (7.5.17)** of [conn2000trust], with (7.5.21). With the CG quantities of
`ConnGouldToint.Chapter07.cgPath`, the **path coefficient** of the residual $r_i$ at
$t \in \mathbb{R}$ is
$$c_i(t) = \frac{1}{\|r_i\|} \sum_{j=i}^{k} w_j(t) \, \alpha_j \|r_j\|^2, \qquad w_j(t) =
  \min\{1, \max\{0, t - j\}\}.$$

The clipped weights $w_j$ express the formula of the source with the floor and the fractional
part of $t$, without a separate convention at the endpoints. The definition is also applied to
the shifted operator $H + \mu I$.

**Reading.** The finite sum uses clipped weights and makes the path and coefficients constant
outside the listed parameter interval. Within each segment the active weight is exactly the
fractional progress along that segment.
-/
noncomputable def cgPathCoefficient (H : E →ₗ[ℝ] E) (g : E) (k i : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc i k, (cgPathWeight j t * CG.alpha H (CG.iterate H (-g) 0 j)) *
    ‖(CG.iterate H (-g) 0 j).r‖ ^ 2) / ‖(CG.iterate H (-g) 0 i).r‖

/-- **Section 7.5.2** of [conn2000trust], interpolated CG path. Let $j \le k$ and
$t \in [j, j + 1]$. Then the CG path through step $k + 1$ satisfies
$$x(t) = x_j + (t - j)(x_{j+1} - x_j).$$
-/
theorem cgPath_eq_segment (H : E →ₗ[ℝ] E) (g : E) {k j : ℕ} (hj : j ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1)) :
    cgPath H g k t = (CG.iterate H (-g) 0 j).x +
      (t - j) • ((CG.iterate H (-g) 0 (j + 1)).x - (CG.iterate H (-g) 0 j).x) := by
  have hz (i : ℕ) (hi : j < i) : cgPathWeight i t = 0 := by
    have hji : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hi)
    simp [cgPathWeight, max_eq_left (sub_nonpos.mpr (ht.2.trans hji))]
  have hone (i : ℕ) (hi : i < j) : cgPathWeight i t = 1 := by
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hi)
    have hp : 1 ≤ t - i := by linarith [ht.1]
    exact min_eq_left (hp.trans (le_max_right _ _))
  have hfrac : cgPathWeight j t = t - j := by
    rw [cgPathWeight, max_eq_right (sub_nonneg.mpr ht.1), min_eq_right (by linarith [ht.2])]
  unfold cgPath
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj))
    (fun i _ hi => by
      have hij : j < i := by
        simp only [Finset.mem_range, not_lt] at hi
        omega
      simp [hz i hij])]
  rw [Finset.sum_range_succ, hfrac, CG.iterate_succ_x, add_sub_cancel_left, smul_smul]
  congr 1
  rw [cg_iterate_eq_direction_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hone i (Finset.mem_range.mp hi), one_mul]

/-- **Lemma 7.5.4** of [conn2000trust]. Let $H$ be a linear operator on a real inner product space,
let $g \in E$, and let $r_i$ be the CG residuals for $Hx = -g$ from $0$. If $r_k \neq 0$, then
for every $t \in \mathbb{R}$ the CG path through step $k + 1$ satisfies
$$x(t) = \sum_{i=0}^{k} c_i(t) \, \frac{r_i}{\|r_i\|},$$
with the coefficients $c_i(t)$ of (7.5.17).

The vectors $r_i / \|r_i\|$ are the negatives of the normalized gradients of the source, which
absorbs the minus sign in (7.5.16). The coefficients are
`ConnGouldToint.Chapter07.cgPathCoefficient`.

**Reading.** The expansion uses normalized CG residuals directly where the source writes signed
basis vectors. The residual nonzero condition and the positive curvatures needed for strict
monotonicity are explicit, and both algebraic path identities extend to the clipped path.
-/
theorem lemma_7_5_4 (H : E →ₗ[ℝ] E) (g : E) (k : ℕ) (t : ℝ)
    (hk : (CG.iterate H (-g) 0 k).r ≠ 0) :
    cgPath H g k t =
      ∑ i ∈ Finset.range (k + 1), cgPathCoefficient H g k i t •
        (‖(CG.iterate H (-g) 0 i).r‖⁻¹ • (CG.iterate H (-g) 0 i).r) := by
  unfold cgPath
  calc
    _ = ∑ j ∈ Finset.range (k + 1), ((cgPathWeight j t * CG.alpha H (CG.iterate H (-g) 0 j)) *
          ‖(CG.iterate H (-g) 0 j).r‖ ^ 2) •
        ∑ i ∈ Finset.range (j + 1), (‖(CG.iterate H (-g) 0 i).r‖ ^ 2)⁻¹ •
          (CG.iterate H (-g) 0 i).r := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [cg_direction_eq_residual_sum H g j
        (cg_residual_ne_zero_prefix H g hk (Nat.le_of_lt_succ (Finset.mem_range.mp hj))), smul_smul]
    _ = _ := by
      rw [smul_sum_triangle]
      apply Finset.sum_congr rfl
      intro i _
      unfold cgPathCoefficient
      rw [smul_smul, smul_smul, div_eq_mul_inv, mul_assoc, ← pow_two, inv_pow]

private theorem cgPathWeight_mono (j : ℕ) : Monotone (cgPathWeight j) :=
  fun _ _ h => min_le_min_left 1 (max_le_max_left 0 (sub_le_sub_right h _))

private theorem cgPathWeight_pos_diff {j : ℕ} {s t : ℝ}
    (hjs : (j : ℝ) ≤ s) (hs : s < (j : ℝ) + 1) (hst : s < t) :
    cgPathWeight j s < cgPathWeight j t := by
  unfold cgPathWeight
  rw [max_eq_right (sub_nonneg.mpr hjs), min_eq_right (by linarith : s - j ≤ 1)]
  exact lt_min (by linarith) ((sub_lt_sub_right hst _).trans_le (le_max_right _ _))

/-- **Lemma 7.5.5** of [conn2000trust]. Let $H$ be a symmetric operator on a real inner product
space, let $g \in E$, and let $p_i$ be the CG directions for $Hx = -g$ from $0$. Assume
$\langle H p_i, p_i \rangle > 0$ for all $i \le k$. Then, with the CG path $x(t)$ and the
coefficients $c_i(t)$ through step $k + 1$:

* for each $i \le k$, $c_i$ is strictly increasing on $[i, k + 1]$;
* for every $t$, $-\langle g, x(t) \rangle = \|g\| \, c_0(t)$ and
  $\|x(t)\|^2 = \sum_{i=0}^{k} c_i(t)^2$;
* the functions $t \mapsto -\langle g, x(t) \rangle$ and $t \mapsto \|x(t)\|$ are strictly
  increasing on $[0, k + 1]$.

The hypothesis holds before a stop for nonpositive curvature or a zero residual.

**Reading.** The expansion uses normalized CG residuals directly where the source writes signed
basis vectors. The residual nonzero condition and the positive curvatures needed for strict
monotonicity are explicit, and both algebraic path identities extend to the clipped path.
-/
theorem lemma_7_5_5 (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (g : E) (k : ℕ)
    (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫) :
    (∀ i ≤ k, StrictMonoOn (cgPathCoefficient H g k i) (Set.Icc (i : ℝ) ((k : ℝ) + 1))) ∧
      (∀ t : ℝ, -⟪g, cgPath H g k t⟫ = ‖g‖ * cgPathCoefficient H g k 0 t ∧
        ‖cgPath H g k t‖ ^ 2 = ∑ i ∈ Finset.range (k + 1), (cgPathCoefficient H g k i t) ^ 2) ∧
      StrictMonoOn (fun t => -⟪g, cgPath H g k t⟫) (Set.Icc 0 ((k : ℝ) + 1)) ∧
      StrictMonoOn (fun t => ‖cgPath H g k t‖) (Set.Icc 0 ((k : ℝ) + 1)) := by
  let r := fun i => (CG.iterate H (-g) 0 i).r
  let ρ := fun i => cgPathCoefficient H g k i
  have hk : r k ≠ 0 := by
    intro hz
    have hp := CG.direction_eq_zero_of_residual_eq_zero H (-g) 0 hz
    simpa only [hp, map_zero, inner_zero_left, lt_self_iff_false] using hpos k le_rfl
  have hn (i : ℕ) (hi : i ≤ k) : 0 < ‖r i‖ :=
    norm_pos_iff.mpr (cg_residual_ne_zero_prefix H g hk hi)
  have hα (i : ℕ) (hi : i ≤ k) : 0 < CG.alpha H (CG.iterate H (-g) 0 i) := by
    rw [CG.alpha, real_inner_self_eq_norm_sq]
    exact div_pos (pow_pos (hn i hi) 2) (hpos i hi)
  have hmono (i : ℕ) : Monotone (ρ i) := by
    intro s t hst
    unfold ρ cgPathCoefficient
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cgPathWeight_mono j hst)
        (hα j (Finset.mem_Icc.mp hj).2).le) (sq_nonneg _)
  have hρ0 (i : ℕ) (t : ℝ) : 0 ≤ ρ i t := by
    unfold ρ cgPathCoefficient
    apply div_nonneg _ (norm_nonneg _)
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (le_min zero_le_one (le_max_left _ _))
      (hα j (Finset.mem_Icc.mp hj).2).le) (sq_nonneg _)
  have hstrict (i : ℕ) (hi : i ≤ k) :
      StrictMonoOn (ρ i) (Set.Icc (i : ℝ) ((k : ℝ) + 1)) := by
    intro s hs t ht hst
    have hs0 : 0 ≤ s := (Nat.cast_nonneg i).trans hs.1
    let j := ⌊s⌋₊
    have hij : i ≤ j := (Nat.le_floor_iff hs0).mpr hs.1
    have hjk : j ≤ k := Nat.lt_succ_iff.mp ((Nat.floor_lt hs0).mpr (by
      push_cast
      exact hst.trans_le ht.2))
    have hst' := cgPathWeight_pos_diff (j := j) (Nat.floor_le hs0) (Nat.lt_floor_add_one s) hst
    unfold ρ cgPathCoefficient
    apply div_lt_div_of_pos_right _ (hn i hi)
    refine Finset.sum_lt_sum (fun l hl => ?_) ⟨j, Finset.mem_Icc.mpr ⟨hij, hjk⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (cgPathWeight_mono l hst.le)
          (hα l (Finset.mem_Icc.mp hl).2).le) (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hst' (hα j hjk))
        (pow_pos (hn j hjk) 2)
  let e : Fin (k + 1) → E := fun i => ‖r i‖⁻¹ • r i
  have he : Orthonormal ℝ e := by
    constructor
    · intro i
      dsimp [e]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn i (Nat.le_of_lt_succ i.isLt)).ne']
    · intro i j hij
      have hcurv (l : ℕ) (hl : l < k + 1) :
          0 < RCLike.re (inner ℝ (H (CG.iterate H (-g) 0 l).p) (CG.iterate H (-g) 0 l).p) :=
        hpos l (Nat.le_of_lt_succ hl)
      have hord := CG.inner_residual_eq_zero_of_pos_prefix (-g) 0 hH hcurv i.isLt.le j.isLt.le
        (fun he => hij (Fin.ext he))
      dsimp [e, r]
      rw [real_inner_smul_left, real_inner_smul_right, hord, mul_zero, mul_zero]
  have hp (t : ℝ) : cgPath H g k t = ∑ i : Fin (k + 1), ρ i t • e i := by
    rw [lemma_7_5_4 H g k t hk]
    exact (Fin.sum_univ_eq_sum_range (fun i => ρ i t • (‖r i‖⁻¹ • r i)) (k + 1)).symm
  have hr₀ : r 0 = -g := by simp [r, CG.iterate, CG.init]
  have hgpos : 0 < ‖g‖ := by simpa only [hr₀, norm_neg] using hn 0 (Nat.zero_le k)
  have hg : -g = ‖g‖ • e 0 := by
    change -g = ‖g‖ • (‖r 0‖⁻¹ • r 0)
    rw [hr₀, norm_neg, smul_smul, mul_inv_cancel₀ hgpos.ne', one_smul]
  have hlin (t : ℝ) : -⟪g, cgPath H g k t⟫ = ‖g‖ * ρ 0 t := by
    rw [← inner_neg_left, hp, hg, real_inner_smul_left, he.inner_right_fintype]
    rfl
  have hnorm (t : ℝ) : ‖cgPath H g k t‖ ^ 2 =
      ∑ i ∈ Finset.range (k + 1), (ρ i t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hp]
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (ρ i t) ^ 2) (k + 1)]
    simpa only [conj_trivial, ← sq] using
      he.inner_sum (fun i => ρ i t) (fun i => ρ i t) Finset.univ
  refine ⟨hstrict, fun t => ⟨hlin t, hnorm t⟩, ?_, ?_⟩
  · intro s hs t ht hst
    change -⟪g, cgPath H g k s⟫ < -⟪g, cgPath H g k t⟫
    rw [hlin, hlin]
    exact mul_lt_mul_of_pos_left
      (hstrict 0 (Nat.zero_le k) (by simpa only [Nat.cast_zero] using hs)
        (by simpa only [Nat.cast_zero] using ht) hst) hgpos
  · intro s hs t ht hst
    change ‖cgPath H g k s‖ < ‖cgPath H g k t‖
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [hnorm, hnorm]
    refine Finset.sum_lt_sum (fun i _ => pow_le_pow_left₀ (hρ0 i s) (hmono i hst.le) 2)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    exact (pow_lt_pow_iff_left₀ (hρ0 0 s) (hρ0 0 t) two_ne_zero).mpr
      (hstrict 0 (Nat.zero_le k) (by simpa only [Nat.cast_zero] using hs)
        (by simpa only [Nat.cast_zero] using ht) hst)


private theorem continuous_cgPath (H : E →ₗ[ℝ] E) (g : E) (k : ℕ) :
    Continuous (cgPath H g k) := by
  unfold cgPath
  refine continuous_finsetSum _ fun j _ => ?_
  apply Continuous.smul _ continuous_const
  unfold cgPathWeight
  exact (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))).mul
    continuous_const

private theorem cgPath_eq_zero (H : E →ₗ[ℝ] E) (g : E) (k : ℕ) :
    cgPath H g k 0 = 0 := by
  have hw (j : ℕ) : cgPathWeight j 0 = 0 := by
    simp [cgPathWeight]
  simp [cgPath, hw]

private theorem cgPath_eq_iterate (H : E →ₗ[ℝ] E) (g : E) {k i : ℕ} (hi : i ≤ k + 1) :
    cgPath H g k (i : ℝ) = (CG.iterate H (-g) 0 i).x := by
  by_cases hik : i ≤ k
  · rw [cgPath_eq_segment H g hik (t := (i : ℝ)) (by simp), sub_self, zero_smul, add_zero]
  · have h : i = k + 1 := by omega
    subst i
    push_cast
    rw [cgPath_eq_segment H g le_rfl (by simp), add_sub_cancel_left, one_smul, add_sub_cancel]

private theorem cgPrefixCurvature (H : E →ₗ[ℝ] E) (g : E) {k : ℕ}
    (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫) :
    ∀ i ≤ k, 0 < ‖(CG.iterate H (-g) 0 i).r‖ ∧ 0 < CG.alpha H (CG.iterate H (-g) 0 i) := by
  intro i hi
  have hr : (CG.iterate H (-g) 0 i).r ≠ 0 := by
    intro hz
    have hp := CG.direction_eq_zero_of_residual_eq_zero H (-g) 0 hz
    simpa [hp] using hpos i hi
  have hn := norm_pos_iff.mpr hr
  refine ⟨hn, ?_⟩
  rw [CG.alpha, real_inner_self_eq_norm_sq]
  exact div_pos (sq_pos_of_pos hn) (hpos i hi)

private theorem cgPathCoefficient_nonneg (H : E →ₗ[ℝ] E) (g : E) {k : ℕ}
    (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫)
    (i : ℕ) (t : ℝ) : 0 ≤ cgPathCoefficient H g k i t := by
  unfold cgPathCoefficient
  apply div_nonneg _ (norm_nonneg _)
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (le_min zero_le_one (le_max_left _ _))
    (cgPrefixCurvature H g hpos j (Finset.mem_Icc.mp hj).2).2.le) (sq_nonneg _)

private theorem cgPathCoefficient_eq_positivePart (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric)
    (g : E) {k : ℕ}
    (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫)
    {i : ℕ} (hi : i ≤ k) (t : ℝ) :
    cgPathCoefficient H g k i t =
      max 0 (-⟪g, cgPath H g k t⟫ - -⟪g, cgPath H g k (i : ℝ)⟫) /
        ‖(CG.iterate H (-g) 0 i).r‖ := by
  let a (j : ℕ) (u : ℝ) := (cgPathWeight j u * CG.alpha H (CG.iterate H (-g) 0 j)) *
    ‖(CG.iterate H (-g) 0 j).r‖ ^ 2
  let F (u : ℝ) := ∑ j ∈ Finset.range (k + 1), a j u
  have hg : 0 < ‖g‖ := by
    simpa [CG.iterate, CG.init] using (cgPrefixCurvature H g hpos 0 (Nat.zero_le _)).1
  have hF (u : ℝ) : -⟪g, cgPath H g k u⟫ = F u := by
    rw [((lemma_7_5_5 H hH g k hpos).2.1 u).1, cgPathCoefficient]
    simp only [← Finset.Ico_add_one_right_eq_Icc, Nat.Ico_zero_eq_range]
    change ‖g‖ * (F u / ‖(CG.iterate H (-g) 0 0).r‖) = F u
    have hr : ‖(CG.iterate H (-g) 0 0).r‖ = ‖g‖ := by simp [CG.iterate, CG.init]
    rw [hr, ← mul_div_assoc, mul_comm ‖g‖, mul_div_cancel_right₀ _ hg.ne']
  have hz (j : ℕ) {u : ℝ} (h : u ≤ j) : a j u = 0 := by
    simp [a, cgPathWeight, max_eq_left (sub_nonpos.mpr h)]
  by_cases ht : t ≤ i
  · rw [cgPathCoefficient, hF, hF]
    have hmono : F t ≤ F i := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (cgPathWeight_mono j ht)
          (cgPrefixCurvature H g hpos j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2.le)
        (sq_nonneg _)
    rw [max_eq_left (sub_nonpos.mpr hmono)]
    have hs : (∑ j ∈ Finset.Icc i k, a j t) = 0 :=
      Finset.sum_eq_zero fun j hj => hz j (ht.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1))
    change (∑ j ∈ Finset.Icc i k, a j t) / _ = 0 / _
    rw [hs]
  · have hti : (i : ℝ) ≤ t := le_of_not_ge ht
    have hfull (j : ℕ) (hj : j < i) : a j t = a j i := by
      have hji : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hj
      have hw {u : ℝ} (hu : (j : ℝ) + 1 ≤ u) : cgPathWeight j u = 1 :=
        min_eq_left ((by linarith : 1 ≤ u - j).trans (le_max_right _ _))
      unfold a
      rw [hw (hji.trans hti), hw hji]
    have hFi : F i = ∑ j ∈ Finset.range i, a j i := by
      symm
      exact Finset.sum_subset (Finset.range_mono (Nat.le_succ_of_le hi)) fun j _ hj =>
        hz j (Nat.cast_le.mpr (Nat.le_of_not_lt (fun h => hj (Finset.mem_range.mpr h))))
    have hsplit : (∑ j ∈ Finset.Icc i k, a j t) = F t - F i := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      change (∑ j ∈ Finset.Ico i k.succ, a j t) = F t - F i
      rw [Finset.sum_Ico_eq_sub (fun j => a j t) (Nat.le_succ_of_le hi), hFi]
      congr 1
      exact Finset.sum_congr rfl fun j hj => hfull j (Finset.mem_range.mp hj)
    rw [hF, hF, cgPathCoefficient]
    change (∑ j ∈ Finset.Icc i k, a j t) / _ = max 0 (F t - F i) / _
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc i k, a j t := by
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (mul_nonneg (le_min zero_le_one (le_max_left _ _))
        (cgPrefixCurvature H g hpos j (Finset.mem_Icc.mp hj).2).2.le) (sq_nonneg _)
    rw [← hsplit, max_eq_right hnn]

/-- **Lemma 7.5.7** of [conn2000trust], equations (7.5.27)–(7.5.28). Let $H$ be a symmetric operator
on a real inner product space, let $g \in E$, $k \in \mathbb{N}$ and $\mu \in \mathbb{R}$, and
let $A = H + \mu I$. Write $x_i, r_i, p_i$ for the CG quantities for $Hx = -g$ and
$x_i^A, r_i^A, p_i^A$ for those for $Ax = -g$, both from $0$. Assume that
* $\langle H p_i, p_i \rangle > 0$ and $\langle A p_i^A, p_i^A \rangle > 0$ for all $i \le k$;
* $-\langle g, x_i^A \rangle < -\langle g, x_i \rangle$ for $0 < i \le k + 1$;
* $\|r_i^A\| < \|r_i\|$ for $0 < i \le k$.

Then there is $t \in [0, k + 1)$ with $-\langle g, x_{k+1}^A \rangle = -\langle g, x(t) \rangle$
on the CG path of $H$, and for every $i \le k$ the path coefficients satisfy
$c_i(t) \le c_i^A(k + 1)$, with strict inequality when $i > 0$.

The second and third assumptions are the shifted-system estimates (7.5.23) and (7.5.26) at the
earlier iterates. `ConnGouldToint.Chapter07.lemma_7_5_7_of_coercive` derives all assumptions for
a positive definite $H$ and $\mu > 0$. The proof compares the cumulative linear terms at each
integer breakpoint.

**Reading.** The general result assumes the two positive-curvature prefixes and the needed linear
and residual comparisons directly. The coercive result derives these conditions for a positive shift
before the Krylov grade.
-/
theorem lemma_7_5_7 (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (g : E) (k : ℕ) (μ : ℝ)
    (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫)
    (hshiftPos : let A := H + μ • (1 : E →ₗ[ℝ] E)
      ∀ i ≤ k, 0 < ⟪A (CG.iterate A (-g) 0 i).p, (CG.iterate A (-g) 0 i).p⟫)
    (hlinear : let A := H + μ • (1 : E →ₗ[ℝ] E)
      ∀ i, 0 < i → i ≤ k + 1 →
        -⟪g, (CG.iterate A (-g) 0 i).x⟫ < -⟪g, (CG.iterate H (-g) 0 i).x⟫)
    (hresidual : let A := H + μ • (1 : E →ₗ[ℝ] E)
      ∀ i, 0 < i → i ≤ k → ‖(CG.iterate A (-g) 0 i).r‖ < ‖(CG.iterate H (-g) 0 i).r‖) :
    let A := H + μ • (1 : E →ₗ[ℝ] E)
    ∃ t ∈ Set.Ico 0 ((k : ℝ) + 1), -⟪g, (CG.iterate A (-g) 0 (k + 1)).x⟫ =
      -⟪g, cgPath H g k t⟫ ∧
      ∀ i ≤ k, cgPathCoefficient H g k i t ≤ cgPathCoefficient A g k i ((k : ℝ) + 1) ∧
        (0 < i → cgPathCoefficient H g k i t < cgPathCoefficient A g k i ((k : ℝ) + 1)) := by
  let A := H + μ • (1 : E →ₗ[ℝ] E)
  have hA : A.IsSymmetric := hH.add (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.one)
  let F (t : ℝ) := -⟪g, cgPath H g k t⟫
  let G (t : ℝ) := -⟪g, cgPath A g k t⟫
  let K : ℝ := (k : ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hf0 : F 0 = 0 := by simp [F, cgPath_eq_zero]
  have hg0 : G 0 = 0 := by simp [G, cgPath_eq_zero]
  have hfmono : StrictMonoOn F (Set.Icc 0 K) := (lemma_7_5_5 H hH g k hpos).2.2.1
  have hgmono : StrictMonoOn G (Set.Icc 0 K) := (lemma_7_5_5 A hA g k hshiftPos).2.2.1
  have hgpos : G 0 < G K := hgmono ⟨le_rfl, hK.le⟩ ⟨hK.le, le_rfl⟩ hK
  have hcast (B : E →ₗ[ℝ] E) : cgPath B g k K = (CG.iterate B (-g) 0 (k + 1)).x := by
    simpa [K] using cgPath_eq_iterate B g (k := k) (i := k + 1) le_rfl
  have htop : G K < F K := by
    dsimp only [G, F]
    rw [hcast A, hcast H]
    exact hlinear (k + 1) (Nat.succ_pos _) le_rfl
  have hc : Continuous F := (continuous_const.inner (continuous_cgPath H g k)).neg
  obtain ⟨t, ht, hmatch⟩ := intermediate_value_Icc hK.le hc.continuousOn
    (show G K ∈ Set.Icc (F 0) (F K) from ⟨by linarith, htop.le⟩)
  have htK : t < K :=
    lt_of_le_of_ne ht.2 fun he => htop.ne (by rw [he] at hmatch; exact hmatch.symm)
  refine ⟨t, ⟨ht.1, htK⟩, ?_, ?_⟩
  · change -⟪g, (CG.iterate A (-g) 0 (k + 1)).x⟫ = F t
    rw [hmatch]
    exact congrArg (fun z : E => -⟪g, z⟫) (hcast A).symm
  intro i hi
  rw [cgPathCoefficient_eq_positivePart H hH g hpos hi,
    cgPathCoefficient_eq_positivePart A hA g hshiftPos hi]
  change max 0 (F t - F i) / ‖(CG.iterate H (-g) 0 i).r‖ ≤
    max 0 (G K - G i) / ‖(CG.iterate A (-g) 0 i).r‖ ∧
    (0 < i → max 0 (F t - F i) / ‖(CG.iterate H (-g) 0 i).r‖ <
      max 0 (G K - G i) / ‖(CG.iterate A (-g) 0 i).r‖)
  rw [hmatch]
  by_cases hi0 : i = 0
  · subst i
    simp [hf0, hg0, CG.iterate, CG.init]
  have hip := Nat.pos_of_ne_zero hi0
  have hFi : G i < F i := by
    dsimp only [G, F]
    rw [cgPath_eq_iterate A g (Nat.le_succ_of_le hi),
      cgPath_eq_iterate H g (Nat.le_succ_of_le hi)]
    exact hlinear i hip (Nat.le_succ_of_le hi)
  have hiK : (i : ℝ) < K := by dsimp [K]; exact_mod_cast Nat.lt_succ_of_le hi
  have hGi : G i < G K := hgmono ⟨Nat.cast_nonneg _, hiK.le⟩ ⟨hK.le, le_rfl⟩ hiK
  have hn : 0 < ‖(CG.iterate H (-g) 0 i).r‖ := (cgPrefixCurvature H g hpos i hi).1
  have ha : 0 < ‖(CG.iterate A (-g) 0 i).r‖ := (cgPrefixCurvature A g hshiftPos i hi).1
  have hnum : max 0 (G K - F i) < max 0 (G K - G i) := by
    rw [max_eq_right (sub_nonneg.mpr hGi.le)]
    exact max_lt (sub_pos.mpr hGi) (sub_lt_sub_left hFi _)
  have hd := (div_lt_div_of_pos_right hnum hn).trans_le
    (div_le_div_of_nonneg_left (le_max_left _ _) ha (hresidual i hip hi).le)
  exact ⟨hd.le, fun _ => hd⟩


/-- **Lemma 7.5.8** of [conn2000trust], equations (7.5.40)–(7.5.41). In the setting of
`ConnGouldToint.Chapter07.lemma_7_5_7`, with the same assumptions, assume also
$\|x_{k+1}^A\| < \|x_{k+1}\|$. Then there is a unique $t$ such that $t \in [0, k + 1)$, the CG
path of $H$ satisfies $\|x(t)\| = \|x_{k+1}^A\|$, and
$$-\langle g, x_{k+1}^A \rangle \le -\langle g, x(t) \rangle,$$
with strict inequality when $k > 0$.

The extra assumption is the endpoint norm comparison (7.5.24). The uniqueness of $t$ comes from
the strict growth of $\|x(t)\|$ in Lemma 7.5.5.

**Correction.** The source's nonnegative quantity is the iteration index, not the gradient. The
general result assumes the shifted endpoint norm comparison and other prefix bounds explicitly. The
coercive result derives them for a positive shift before the Krylov grade.
-/
theorem lemma_7_5_8 (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (g : E) (k : ℕ) (μ : ℝ)
    (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫)
    (hshiftPos : let A := H + μ • (1 : E →ₗ[ℝ] E)
      ∀ i ≤ k, 0 < ⟪A (CG.iterate A (-g) 0 i).p, (CG.iterate A (-g) 0 i).p⟫)
    (hlinear : let A := H + μ • (1 : E →ₗ[ℝ] E)
      ∀ i, 0 < i → i ≤ k + 1 →
        -⟪g, (CG.iterate A (-g) 0 i).x⟫ < -⟪g, (CG.iterate H (-g) 0 i).x⟫)
    (hresidual : let A := H + μ • (1 : E →ₗ[ℝ] E)
      ∀ i, 0 < i → i ≤ k → ‖(CG.iterate A (-g) 0 i).r‖ < ‖(CG.iterate H (-g) 0 i).r‖)
    (hnorm : let A := H + μ • (1 : E →ₗ[ℝ] E)
      ‖(CG.iterate A (-g) 0 (k + 1)).x‖ < ‖(CG.iterate H (-g) 0 (k + 1)).x‖) :
    let A := H + μ • (1 : E →ₗ[ℝ] E)
    ∃! t, t ∈ Set.Ico 0 ((k : ℝ) + 1) ∧
      ‖cgPath H g k t‖ = ‖(CG.iterate A (-g) 0 (k + 1)).x‖ ∧
      -⟪g, (CG.iterate A (-g) 0 (k + 1)).x⟫ ≤ -⟪g, cgPath H g k t⟫ ∧
      (0 < k → -⟪g, (CG.iterate A (-g) 0 (k + 1)).x⟫ < -⟪g, cgPath H g k t⟫) := by
  let A := H + μ • (1 : E →ₗ[ℝ] E)
  let K : ℝ := (k : ℝ) + 1
  have hA : A.IsSymmetric :=
    hH.add (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.one)
  obtain ⟨t, ht, hlin, hcoef⟩ := lemma_7_5_7 H hH g k μ hpos hshiftPos hlinear hresidual
  let F (t : ℝ) := ‖cgPath H g k t‖
  let N := ‖(CG.iterate A (-g) 0 (k + 1)).x‖
  have hcast (B : E →ₗ[ℝ] E) : cgPath B g k K = (CG.iterate B (-g) 0 (k + 1)).x := by
    simpa [K] using cgPath_eq_iterate B g (k := k) (i := k + 1) le_rfl
  have htop : N < F K := by simpa only [F, N, hcast H] using hnorm
  have hF := lemma_7_5_5 H hH g k hpos
  have hG := lemma_7_5_5 A hA g k hshiftPos
  have hsq (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      cgPathCoefficient H g k i t ^ 2 ≤ cgPathCoefficient A g k i K ^ 2 :=
    pow_le_pow_left₀ (cgPathCoefficient_nonneg H g hpos i t)
      (hcoef i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1 2
  have hsum : F t ^ 2 ≤ N ^ 2 := by
    change ‖cgPath H g k t‖ ^ 2 ≤ ‖(CG.iterate A (-g) 0 (k + 1)).x‖ ^ 2
    rw [← hcast A, (hF.2.1 t).2, (hG.2.1 K).2]
    exact Finset.sum_le_sum hsq
  have hlt (hk : 0 < k) : F t < N := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    change ‖cgPath H g k t‖ ^ 2 < ‖(CG.iterate A (-g) 0 (k + 1)).x‖ ^ 2
    rw [← hcast A, (hF.2.1 t).2, (hG.2.1 K).2]
    refine Finset.sum_lt_sum hsq ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    exact (pow_lt_pow_iff_left₀ (cgPathCoefficient_nonneg H g hpos 1 t)
      (cgPathCoefficient_nonneg A g hshiftPos 1 K) two_ne_zero).mpr
      ((hcoef 1 hk).2 (by decide))
  have hle : F t ≤ N :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsum
  obtain ⟨u, hu, huN⟩ := intermediate_value_Icc ht.2.le
    (continuous_cgPath H g k).norm.continuousOn
    (show N ∈ Set.Icc (F t) (F K) from ⟨hle, htop.le⟩)
  have huK : u < K := lt_of_le_of_ne hu.2 fun he => htop.ne (by rw [he] at huN; exact huN.symm)
  have htI : t ∈ Set.Icc 0 K := ⟨ht.1, ht.2.le⟩
  have huI : u ∈ Set.Icc 0 K := ⟨ht.1.trans hu.1, hu.2⟩
  have htu (hk : 0 < k) : t < u := lt_of_le_of_ne hu.1 fun he => (hlt hk).ne (he ▸ huN)
  refine ⟨u, ⟨⟨huI.1, huK⟩, huN, ?_, ?_⟩, ?_⟩
  · rw [hlin]
    exact hF.2.2.1.monotoneOn htI huI hu.1
  · intro hk
    rw [hlin]
    exact hF.2.2.1 htI huI (htu hk)
  · intro v hv
    exact hF.2.2.2.injOn ⟨hv.1.1, hv.1.2.le⟩ huI (hv.2.1.trans huN.symm)


private theorem cgInnerResidualIterate (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (g : E)
    {k : ℕ} (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫)
    {i j : ℕ} (hij : j ≤ i) (hi : i ≤ k + 1) :
    ⟪(CG.iterate H (-g) 0 i).r, (CG.iterate H (-g) 0 j).x⟫ = 0 := by
  rw [cg_iterate_eq_direction_sum]
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hmj := Finset.mem_range.mp hm
  have hmk : m ≤ k := by omega
  have hcurv (l : ℕ) (hl : l < k + 1) :
      0 < RCLike.re (inner ℝ (H (CG.iterate H (-g) 0 l).p) (CG.iterate H (-g) 0 l).p) :=
    hpos l (Nat.le_of_lt_succ hl)
  rw [cg_direction_eq_residual_sum H g m
    (norm_pos_iff.mp (cgPrefixCurvature H g hpos m hmk).1)]
  simp only [real_inner_smul_right, inner_sum]
  have hsum : (∑ l ∈ Finset.range (m + 1), (‖(CG.iterate H (-g) 0 l).r‖ ^ 2)⁻¹ *
      ⟪(CG.iterate H (-g) 0 i).r, (CG.iterate H (-g) 0 l).r⟫) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hlm := Finset.mem_range.mp hl
    rw [CG.inner_residual_eq_zero_of_pos_prefix (-g) 0 hH hcurv hi (by omega) (by omega),
      mul_zero]
  rw [hsum, mul_zero, mul_zero]

private theorem cgInnerResidualDirectionSelf (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (g : E)
    {k : ℕ} (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫)
    {i : ℕ} (hi : i ≤ k) :
    ⟪(CG.iterate H (-g) 0 i).r, (CG.iterate H (-g) 0 i).p⟫ =
      ‖(CG.iterate H (-g) 0 i).r‖ ^ 2 := by
  have hn := (cgPrefixCurvature H g hpos i hi).1
  have hcurv (l : ℕ) (hl : l < k + 1) :
      0 < RCLike.re (inner ℝ (H (CG.iterate H (-g) 0 l).p) (CG.iterate H (-g) 0 l).p) :=
    hpos l (Nat.le_of_lt_succ hl)
  rw [cg_direction_eq_residual_sum H g i (norm_pos_iff.mp hn),
    real_inner_smul_right, inner_sum, Finset.sum_range_succ]
  simp only [real_inner_smul_right]
  have hsum : (∑ l ∈ Finset.range i, (‖(CG.iterate H (-g) 0 l).r‖ ^ 2)⁻¹ *
      ⟪(CG.iterate H (-g) 0 i).r, (CG.iterate H (-g) 0 l).r⟫) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hli := Finset.mem_range.mp hl
    rw [CG.inner_residual_eq_zero_of_pos_prefix (-g) 0 hH hcurv (by omega) (by omega) (by omega),
      mul_zero]
  rw [hsum, zero_add, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (sq_pos_of_pos hn).ne', mul_one]

/-- **Equation (7.5.47)** of [conn2000trust], radial derivative from the proof. Let $H$ be a
symmetric operator on a real inner product space, let $g \in E$, and assume that the CG
directions for $Hx = -g$ from $0$ satisfy $\langle H p_i, p_i \rangle > 0$ for all $i \le k$.
Then for every $t \in [0, k + 1)$ the CG path through step $k + 1$ satisfies
$$\langle g + H x(t), x(t) \rangle \le 0.$$

**Reading.** The theorem directly proves a nonpositive radial derivative along the path under
positive prefix curvatures. This supplies the printed decrease argument without dividing by possibly
zero radial curvature.
-/
theorem cgPath_inner_gradient_nonpos (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (g : E)
    {k : ℕ} (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫)
    {t : ℝ} (ht : t ∈ Set.Ico 0 ((k : ℝ) + 1)) :
    ⟪g + H (cgPath H g k t), cgPath H g k t⟫ ≤ 0 := by
  let j := ⌊t⌋₊
  let u := t - (j : ℝ)
  let x := (CG.iterate H (-g) 0 j).x
  let y := (CG.iterate H (-g) 0 (j + 1)).x
  let r := (CG.iterate H (-g) 0 j).r
  let z := (CG.iterate H (-g) 0 (j + 1)).r
  have hj : j ≤ k := Nat.lt_succ_iff.mp ((Nat.floor_lt ht.1).mpr (by push_cast; exact ht.2))
  have htj : t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) :=
    ⟨Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
  have hu : 0 ≤ u := sub_nonneg.mpr htj.1
  have hu₁ : 0 ≤ 1 - u := by dsimp [u]; linarith [htj.2]
  have hx : cgPath H g k t = (1 - u) • x + u • y := by
    rw [cgPath_eq_segment H g hj htj]
    change x + u • (y - x) = (1 - u) • x + u • y
    rw [smul_sub]
    have he : (1 - u) • x = x - u • x := by
      calc
        (1 - u) • x = (1 : ℝ) • x - u • x := sub_smul _ _ _
        _ = _ := by rw [one_smul]
    rw [he]
    abel
  have hr : r = -g - H x := CG.residual_eq H (-g) 0 j
  have hz : z = -g - H y := CG.residual_eq H (-g) 0 (j + 1)
  have hres : -g - H (cgPath H g k t) = (1 - u) • r + u • z := by
    rw [hx, map_add, map_smul, map_smul, hr, hz, smul_sub, smul_sub]
    have hsum : (1 - u) • (-g) + u • (-g) = -g := by rw [← add_smul, sub_add_cancel, one_smul]
    calc
      _ = (1 - u) • (-g) + u • (-g) - ((1 - u) • H x + u • H y) := by rw [hsum]
      _ = _ := by abel
  have hrx : ⟪r, x⟫ = 0 := cgInnerResidualIterate H hH g hpos le_rfl (by omega)
  have hzx : ⟪z, x⟫ = 0 := cgInnerResidualIterate H hH g hpos (by omega) (by omega)
  have hzy : ⟪z, y⟫ = 0 := cgInnerResidualIterate H hH g hpos le_rfl (by omega)
  have hry : 0 ≤ ⟪r, y⟫ := by
    change 0 ≤ ⟪r, (CG.iterate H (-g) 0 (j + 1)).x⟫
    rw [CG.iterate_succ_x, inner_add_right, real_inner_smul_right]
    change 0 ≤ ⟪r, x⟫ + CG.alpha H (CG.iterate H (-g) 0 j) *
      ⟪r, (CG.iterate H (-g) 0 j).p⟫
    rw [hrx, zero_add, cgInnerResidualDirectionSelf H hH g hpos hj]
    exact mul_nonneg (cgPrefixCurvature H g hpos j hj).2.le (sq_nonneg _)
  have hinner : 0 ≤ ⟪-g - H (cgPath H g k t), cgPath H g k t⟫ := by
    calc
      _ ≤ ((1 - u) * u) * ⟪r, y⟫ := mul_nonneg (mul_nonneg hu₁ hu) hry
      _ = _ := by
        nth_rw 1 [hres]
        rw [hx]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hrx, hzx, hzy]
        ring
  rw [inner_sub_left, inner_neg_left] at hinner
  rw [inner_add_left]
  linarith

/-- **Theorem 7.5.9** of [conn2000trust], boundary case. Let $H$ be a positive semidefinite operator
on a real inner product space, let $g \in E$, $k \in \mathbb{N}$ and $\mu \in \mathbb{R}$, and
let $A = H + \mu I$. Assume the hypotheses of `ConnGouldToint.Chapter07.lemma_7_5_8`: positive
curvatures for both CG runs up to step $k$, the linear comparisons for $0 < i \le k + 1$, the
residual comparisons for $0 < i \le k$, and $\|x_{k+1}^A\| < \|x_{k+1}\|$. If $t \in [0, k + 1)$
and the CG path of $H$ satisfies $\|x(t)\| = \|x_{k+1}^A\|$, then
$$m(x(t)) \le \tfrac{1}{2} \, m(x_{k+1}^A),$$
where $m(s) = \langle g, s \rangle + \frac{1}{2} \langle s, H s \rangle$.

The point $x(t)$ is the unique point on the CG path with the norm of $x_{k+1}^A$.

**Reading.** The boundary calculation exposes the shifted-system comparisons. The full convex result
uses the normalized zero-at-origin model, covers boundary stops including zero curvature, and gives
the half-decrease inequality against any feasible comparison point. The stationary case is also
given separately.
-/
theorem theorem_7_5_9_boundary (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsPositive) (g : E) (k : ℕ) (μ : ℝ)
    (hpos : ∀ i ≤ k, 0 < ⟪H (CG.iterate H.toLinearMap (-g) 0 i).p,
      (CG.iterate H.toLinearMap (-g) 0 i).p⟫)
    (hshiftPos : let A := H.toLinearMap + μ • (1 : E →ₗ[ℝ] E)
      ∀ i ≤ k, 0 < ⟪A (CG.iterate A (-g) 0 i).p, (CG.iterate A (-g) 0 i).p⟫)
    (hlinear : let A := H.toLinearMap + μ • (1 : E →ₗ[ℝ] E)
      ∀ i, 0 < i → i ≤ k + 1 →
        -⟪g, (CG.iterate A (-g) 0 i).x⟫ < -⟪g, (CG.iterate H.toLinearMap (-g) 0 i).x⟫)
    (hresidual : let A := H.toLinearMap + μ • (1 : E →ₗ[ℝ] E)
      ∀ i, 0 < i → i ≤ k →
        ‖(CG.iterate A (-g) 0 i).r‖ < ‖(CG.iterate H.toLinearMap (-g) 0 i).r‖)
    (hnorm : let A := H.toLinearMap + μ • (1 : E →ₗ[ℝ] E)
      ‖(CG.iterate A (-g) 0 (k + 1)).x‖ < ‖(CG.iterate H.toLinearMap (-g) 0 (k + 1)).x‖)
    {t : ℝ} (ht : t ∈ Set.Ico 0 ((k : ℝ) + 1))
    (htnorm : ‖cgPath H.toLinearMap g k t‖ =
      ‖(CG.iterate (H.toLinearMap + μ • (1 : E →ₗ[ℝ] E)) (-g) 0 (k + 1)).x‖) :
    Subproblem.quadModel g H (cgPath H.toLinearMap g k t) ≤ (1 / 2) *
      Subproblem.quadModel g H
        (CG.iterate (H.toLinearMap + μ • (1 : E →ₗ[ℝ] E)) (-g) 0 (k + 1)).x := by
  obtain ⟨u, hu, _⟩ := lemma_7_5_8 H.toLinearMap hH.isSymmetric g k μ hpos hshiftPos
    hlinear hresidual hnorm
  have hm := (lemma_7_5_5 H.toLinearMap hH.isSymmetric g k hpos).2.2.2
  have htu := hm.injOn ⟨ht.1, ht.2.le⟩ ⟨hu.1.1, hu.1.2.le⟩ (htnorm.trans hu.2.1.symm)
  let x := cgPath H.toLinearMap g k t
  let y := (CG.iterate (H.toLinearMap + μ • (1 : E →ₗ[ℝ] E)) (-g) 0 (k + 1)).x
  have hlin : ⟪g, x⟫ ≤ ⟪g, y⟫ := by
    apply neg_le_neg_iff.mp
    change -⟪g, y⟫ ≤ -⟪g, cgPath H.toLinearMap g k t⟫
    rw [htu]
    exact hu.2.2.1
  have hrad := cgPath_inner_gradient_nonpos H.toLinearMap hH.isSymmetric g hpos ht
  change ⟪g + H x, x⟫ ≤ 0 at hrad
  rw [inner_add_left, real_inner_comm x (H x)] at hrad
  have hy := hH.inner_nonneg_left y
  change 0 ≤ ⟪H y, y⟫ at hy
  rw [real_inner_comm y (H y)] at hy
  change Subproblem.quadModel g H x ≤ (1 / 2) * Subproblem.quadModel g H y
  unfold Subproblem.quadModel
  linarith

/-- **Theorem 7.5.9** of [conn2000trust], stationary case. Let $H$ be a positive semidefinite
operator on a real inner product space, and let $g, x, y \in E$. If $Hx = -g$, then
$$m(x) \le \tfrac{1}{2} \, m(y),$$
where $m(s) = \langle g, s \rangle + \frac{1}{2} \langle s, H s \rangle$.

By convexity the stationary point $x$ minimizes $m$ globally, and $m(x) \le m(0) = 0$. Thus its
decrease is at least half of the decrease at any point, in particular at a trust-region
minimizer.

**Reading.** The boundary calculation exposes the shifted-system comparisons. The full convex result
uses the normalized zero-at-origin model, covers boundary stops including zero curvature, and gives
the half-decrease inequality against any feasible comparison point. The stationary case is also
given separately.
-/
theorem theorem_7_5_9_stationary (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsPositive) (g x y : E) (hx : H x = -g) :
    Subproblem.quadModel g H x ≤ (1 / 2) * Subproblem.quadModel g H y := by
  have hopt (v : E) : Subproblem.quadModel g H x ≤ Subproblem.quadModel g H v := by
    have h := hH.inner_nonneg_left (v - x)
    change 0 ≤ ⟪H (v - x), v - x⟫ at h
    have hsym : ⟪x, H v⟫ = -⟪g, v⟫ := by
      calc
        _ = ⟪H x, v⟫ := (hH.isSymmetric x v).symm
        _ = _ := by rw [hx, inner_neg_left]
    rw [real_inner_comm (v - x) (H (v - x)), map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, hsym] at h
    rw [hx, inner_neg_right, inner_neg_right, real_inner_comm g v, real_inner_comm g x] at h
    unfold Subproblem.quadModel
    rw [hx, inner_neg_right, real_inner_comm g x]
    linarith
  have hzero := hopt 0
  rw [Subproblem.quadModel_zero] at hzero
  linarith [hopt y]


private theorem cgShiftSubspace (H : E →ₗ[ℝ] E) (b : E) (μ : ℝ) (m : ℕ) :
    Krylov.subspace (H + μ • (1 : E →ₗ[ℝ] E)) b m = Krylov.subspace H b m := by
  have he : H + μ • (1 : E →ₗ[ℝ] E) = H + algebraMap ℝ (Module.End ℝ E) μ := by
    ext x
    simp [Module.algebraMap_end_apply]
  rw [he, Krylov.subspace_add_algebraMap]

private theorem cgShiftGrade [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E) (b : E) (μ : ℝ) :
    Krylov.grade (H + μ • (1 : E →ₗ[ℝ] E)) b = Krylov.grade H b := by
  have he : H + μ • (1 : E →ₗ[ℝ] E) = H + algebraMap ℝ (Module.End ℝ E) μ := by
    ext x
    simp [Module.algebraMap_end_apply]
  rw [he, Krylov.grade_add_algebraMap]

private theorem cgShiftArnoldiVec (H : E →ₗ[ℝ] E) (b : E) (μ : ℝ) (j : ℕ) :
    Arnoldi.vec (H + μ • (1 : E →ₗ[ℝ] E)) b j = Arnoldi.vec H b j := by
  induction j with
  | zero =>
    by_cases hb : b = 0
    · have hz (A : E →ₗ[ℝ] E) : Arnoldi.vec A b 0 = 0 := by
        rw [Arnoldi.vec_eq_zero_iff_pow_apply_mem, hb]
        simp
      rw [hz, hz]
    · rw [Arnoldi.vec_zero _ _ hb, Arnoldi.vec_zero _ _ hb]
  | succ j ih =>
    have hp (y : E) :
        ((Krylov.subspace (H + μ • (1 : E →ₗ[ℝ] E)) b (j + 1)).starProjection y : E) =
          (Krylov.subspace H b (j + 1)).starProjection y := by
      let z : E := (Krylov.subspace H b (j + 1)).starProjection y
      have he := cgShiftSubspace H b μ (j + 1)
      apply Submodule.eq_starProjection_of_mem_orthogonal
      · exact Eq.mpr (congrArg (fun K : Submodule ℝ E => z ∈ K) he)
          (Submodule.starProjection_apply_mem _ _)
      · exact Eq.mpr (congrArg (fun K : Submodule ℝ E => y - z ∈ Kᗮ) he)
          (Submodule.sub_starProjection_mem_orthogonal (K := Krylov.subspace H b (j + 1)) y)
    have hv : ((Krylov.subspace H b (j + 1)).starProjection (Arnoldi.vec H b j) : E) =
        Arnoldi.vec H b j :=
      Submodule.starProjection_mem_subspace_eq_self
        ⟨_, Arnoldi.vec_mem_subspace H b j⟩
    have hw : Arnoldi.w (H + μ • (1 : E →ₗ[ℝ] E)) b j = Arnoldi.w H b j := by
      rw [Arnoldi.w_eq_sub_starProjection, Arnoldi.w_eq_sub_starProjection, hp, ih,
        LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_add, map_smul, hv]
      abel
    rw [Arnoldi.vec_succ_eq, Arnoldi.vec_succ_eq, hw]

private theorem cgShiftCoercive (H : E →ₗ[ℝ] E) (hH : H.IsSymmetricCoercive)
    (μ : ℝ) (hμ : 0 < μ) : (H + μ • (1 : E →ₗ[ℝ] E)).IsSymmetricCoercive := by
  refine ⟨hH.isSymmetric.add (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.one), ?_⟩
  obtain ⟨C, hC, hbound⟩ := hH.isCoercive
  refine ⟨C, hC, fun x => ?_⟩
  have hx := hbound x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_add_left,
    real_inner_smul_left, RCLike.re_to_real, real_inner_self_eq_norm_sq] at hx ⊢
  exact hx.trans (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _)))

private theorem cgShiftHessenbergSq [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E)
    (b : E) (μ : ℝ) {m : ℕ} (hm : m ≤ grade H b) :
    Arnoldi.hessenbergSq (H + μ • (1 : E →ₗ[ℝ] E)) b m =
      Arnoldi.hessenbergSq H b m + μ • 1 := by
  ext i j
  change Arnoldi.coeff (H + μ • (1 : E →ₗ[ℝ] E)) b i j =
    Arnoldi.coeff H b i j + μ * (1 : Matrix (Fin m) (Fin m) ℝ) i j
  unfold Arnoldi.coeff
  rw [cgShiftArnoldiVec, cgShiftArnoldiVec, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, inner_add_right, real_inner_smul_right]
  have he (l : Fin m) : (l : ℕ) < grade H b := l.isLt.trans_le hm
  by_cases hij : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq, Arnoldi.norm_vec_eq_one_of_lt_grade H b (he i)]
    simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun e => hij (Fin.ext e)
    rw [Arnoldi.inner_vec_eq_zero H b hne]
    simp [hij]

private theorem cgShiftSubdiag (H : E →ₗ[ℝ] E) (b : E) (μ : ℝ) (j : ℕ) :
    Arnoldi.coeff (H + μ • (1 : E →ₗ[ℝ] E)) b (j + 1) j =
      Arnoldi.coeff H b (j + 1) j := by
  unfold Arnoldi.coeff
  rw [cgShiftArnoldiVec, cgShiftArnoldiVec, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, inner_add_right, real_inner_smul_right,
    Arnoldi.inner_vec_eq_zero H b (Nat.succ_ne_self j), mul_zero, add_zero]

private theorem cgHessenbergPosDef [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E)
    (hH : H.IsSymmetricCoercive) (b : E) {m : ℕ} (hm : m ≤ grade H b) :
    (Arnoldi.hessenbergSq H b m).PosDef := by
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin m),
      ⟪Matrix.toEuclideanLin (Arnoldi.hessenbergSq H b m) x, y⟫ =
        ⟪H (∑ i : Fin m, x i • Arnoldi.vec H b i), ∑ i : Fin m, y i • Arnoldi.vec H b i⟫ := by
    intro x y
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Matrix.toEuclideanLin]
    change (∑ i : Fin m, y i * ((Arnoldi.hessenbergSq H b m).mulVec x) i) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change y i * (Arnoldi.coeff H b i j * x j) =
      y i * (x j * ⟪H (Arnoldi.vec H b j), Arnoldi.vec H b i⟫)
    rw [Arnoldi.coeff, real_inner_comm (H (Arnoldi.vec H b j)) (Arnoldi.vec H b i)]
    ring
  rw [Matrix.posDef_iff_isSymmetricCoercive]
  refine ⟨fun x y => ?_, ?_⟩
  · calc
      _ = ⟪H (∑ i : Fin m, x i • Arnoldi.vec H b i), ∑ i : Fin m, y i • Arnoldi.vec H b i⟫ :=
        hinner x y
      _ = ⟪H (∑ i : Fin m, y i • Arnoldi.vec H b i), ∑ i : Fin m, x i • Arnoldi.vec H b i⟫ := by
        rw [hH.isSymmetric, real_inner_comm]
      _ = _ := (hinner y x).symm.trans (real_inner_comm _ _)
  rw [LinearMap.isCoercive_iff_forall_pos]
  intro x hx
  rw [RCLike.re_to_real, hinner]
  apply (LinearMap.isCoercive_iff_forall_pos H).mp hH.isCoercive
  intro hz
  apply hx
  ext i
  change x i = 0
  have horth : Orthonormal ℝ (fun i : Fin m => Arnoldi.vec H b i) :=
    ⟨fun i => Arnoldi.norm_vec_eq_one_of_lt_grade H b (i.isLt.trans_le hm),
      fun i j hij => Arnoldi.inner_vec_eq_zero H b (fun he => hij (Fin.ext he))⟩
  have hi := horth.inner_right_fintype (fun j => x j) i
  rw [hz, inner_zero_right] at hi
  exact hi.symm


private theorem cgArnoldiCoordinates [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E)
    (hH : H.IsSymmetricCoercive) (b : E) {m : ℕ} (hm : m ≤ grade H b) :
    ∃ y : Fin m → ℝ, (Arnoldi.hessenbergSq H b m).mulVec y = firstVec ‖b‖ m ∧
      (CG.iterate H b 0 m).x = ∑ j : Fin m, y j • Arnoldi.vec H b j := by
  have hgrade : m ≤ grade H (b - H 0) := by simpa using hm
  obtain ⟨y, hy, hx⟩ := (isGalerkinIterate_iff_exists_mulVec_eq hgrade _).mp
    (CG.isGalerkinIterate b 0 hH m)
  refine ⟨y, ?_, ?_⟩
  · simpa only [map_zero, sub_zero, RCLike.ofReal_real_eq_id, id_eq] using hy
  · simpa only [map_zero, sub_zero, zero_add] using hx

private theorem cgArnoldiCoordinates_dot_norm [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E)
    {b : E} {m : ℕ} (y : Fin (m + 1) → ℝ)
    (hm' : m + 1 ≤ grade H b) :
    ⟪b, ∑ j : Fin (m + 1), y j • Arnoldi.vec H b j⟫ =
      firstVec ‖b‖ (m + 1) ⬝ᵥ y ∧
    ‖∑ j : Fin (m + 1), y j • Arnoldi.vec H b j‖ =
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
  let e (i : Fin (m + 1)) := Arnoldi.vec H b i
  have he : Orthonormal ℝ e :=
    ⟨fun i => Arnoldi.norm_vec_eq_one_of_lt_grade H b (i.isLt.trans_le hm'),
      fun i j hij => Arnoldi.inner_vec_eq_zero H b (fun h => hij (Fin.ext h))⟩
  have hb' : b = ‖b‖ • e 0 := (Arnoldi.smul_vec_zero H b).symm
  have hdot : firstVec ‖b‖ (m + 1) ⬝ᵥ y = ‖b‖ * y 0 := by
    unfold dotProduct
    rw [Finset.sum_eq_single 0]
    · rfl
    · intro i _ hi
      have hne : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [firstVec, hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  constructor
  · rw [hdot]
    nth_rw 1 [hb']
    rw [real_inner_smul_left]
    congr 1
    exact he.inner_right_fintype y 0
  · apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simpa only [conj_trivial, ← sq] using he.inner_sum y y Finset.univ

/-- **Lemma 7.5.6** of [conn2000trust], in CG coordinates. Let $E$ be a finite-dimensional real
inner product space, let $H$ be symmetric positive definite on $E$, let $g \in E$, $\mu > 0$ and
$A = H + \mu I$, and let $m + 1 \le d$, where $d$ is the dimension of the Krylov space of $H$
generated by $g$. Then the CG iterates for $Hx = -g$ and $Ax = -g$ from $0$ satisfy
$$-\langle g, x_{m+1}^A \rangle < -\langle g, x_{m+1} \rangle \qquad \text{and} \qquad
  \|x_{m+1}^A\| < \|x_{m+1}\|,$$
and, if $m + 1 < d$, the residuals satisfy $\|r_{m+1}^A\| < \|r_{m+1}\|$.

The dimension $d$ is `Krylov.grade H (-g)`. The proof expresses both CG iterates in the common
Arnoldi basis and applies the matrix estimates of Lemma 7.5.6.

**Reading.** The matrix form assumes a positive definite tridiagonal system and the stated leading
nonzero links. The CG-coordinate form makes the valid range up to the Krylov grade explicit. The
strict residual comparison is used before exact termination.
-/
theorem cg_shift_comparisons_of_coercive [FiniteDimensional ℝ E]
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetricCoercive) (g : E) (m : ℕ)
    {μ : ℝ} (hμ : 0 < μ) (hm : m + 1 ≤ grade H (-g)) :
    let A := H + μ • (1 : E →ₗ[ℝ] E);
    -⟪g, (CG.iterate A (-g) 0 (m + 1)).x⟫ < -⟪g, (CG.iterate H (-g) 0 (m + 1)).x⟫ ∧
      ‖(CG.iterate A (-g) 0 (m + 1)).x‖ < ‖(CG.iterate H (-g) 0 (m + 1)).x‖ ∧
      (m + 1 < grade H (-g) →
        ‖(CG.iterate A (-g) 0 (m + 1)).r‖ < ‖(CG.iterate H (-g) 0 (m + 1)).r‖) := by
  let A := H + μ • (1 : E →ₗ[ℝ] E)
  let b := -g
  have hb : b ≠ 0 := by
    intro hz
    rw [show -g = b from rfl, hz, grade_zero] at hm
    omega
  have hAm : m + 1 ≤ grade A b := by simpa [A, b, cgShiftGrade] using hm
  obtain ⟨x, hx, hxx⟩ := cgArnoldiCoordinates H hH b hm
  obtain ⟨y, hy, hyy⟩ := cgArnoldiCoordinates A (cgShiftCoercive H hH μ hμ) b hAm
  let T := Arnoldi.hessenbergSq H b (m + 1)
  have hT : T.PosDef := cgHessenbergPosDef H hH b hm
  have hshift : Arnoldi.hessenbergSq A b (m + 1) = T + μ • 1 :=
    cgShiftHessenbergSq H b μ hm
  rw [hshift] at hy
  have hf : firstVec ‖b‖ (m + 1) = Pi.single 0 ‖b‖ := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [firstVec]
    · have hni : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
      simp [firstVec, hni, Pi.single_eq_of_ne hi]
  have hfne : firstVec ‖b‖ (m + 1) ≠ 0 := fun hz =>
    (norm_ne_zero_iff.mpr hb) (by simpa [firstVec] using congrFun hz 0)
  obtain ⟨hl, hn⟩ := lemma_7_5_6_step hT hfne hμ hx hy
  have hxb := cgArnoldiCoordinates_dot_norm H x hm
  have hyb := cgArnoldiCoordinates_dot_norm H y hm
  have hyy' : (CG.iterate A b 0 (m + 1)).x = ∑ j : Fin (m + 1), y j • Arnoldi.vec H b j := by
    simpa only [A, cgShiftArnoldiVec] using hyy
  change -⟪g, (CG.iterate A b 0 (m + 1)).x⟫ < -⟪g, (CG.iterate H b 0 (m + 1)).x⟫ ∧
    ‖(CG.iterate A b 0 (m + 1)).x‖ < ‖(CG.iterate H b 0 (m + 1)).x‖ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← inner_neg_left, ← inner_neg_left, hyy', hxx]
    change ⟪b, _⟫ < ⟪b, _⟫
    rw [hyb.1, hxb.1]
    exact hl
  · rw [hyy', hxx, hyb.2, hxb.2]
    exact hn
  intro hlt
  have hltA : m + 1 < grade A b := by simpa [A, b, cgShiftGrade] using hlt
  have hres (B : E →ₗ[ℝ] E) (hB : m + 1 < grade B b) (z : Fin (m + 1) → ℝ)
      (hz : (Arnoldi.hessenbergSq B b (m + 1)).mulVec z = firstVec ‖b‖ (m + 1))
      (hcoord : (CG.iterate B b 0 (m + 1)).x = ∑ j : Fin (m + 1), z j • Arnoldi.vec B b j) :
      ‖(CG.iterate B b 0 (m + 1)).r‖ =
        |Arnoldi.coeff B b (m + 1) m| * |z (Fin.last m)| := by
    have hr : b - B (0 + ∑ j : Fin (m + 1), z j • Arnoldi.vec B b j) =
        -(Arnoldi.coeff B b (m + 1) m * z (Fin.last m)) • Arnoldi.vec B b (m + 1) := by
      simpa only [map_zero, sub_zero, Nat.succ_sub_one, Fin.last] using
        (residual_galerkin_eq (b := b) (x₀ := 0) (Nat.succ_pos m) z
          (by simpa only [map_zero, sub_zero, RCLike.ofReal_real_eq_id, id_eq] using hz))
    rw [CG.residual_eq, hcoord, ← zero_add (∑ j : Fin (m + 1), z j • Arnoldi.vec B b j), hr,
      norm_smul, Arnoldi.norm_vec_eq_one_of_lt_grade B b hB, mul_one, Real.norm_eq_abs,
      abs_neg, abs_mul]
  have hxres := hres H hlt x hx hxx
  have hyres := hres A hltA y (hshift.symm ▸ hy) hyy
  rw [show Arnoldi.coeff A b (m + 1) m = Arnoldi.coeff H b (m + 1) m from
    cgShiftSubdiag H b μ m] at hyres
  have hdet : T.det ≠ 0 := hT.det_pos.ne'
  have hshiftT : (T + μ • 1).PosDef :=
    (cgHessenbergPosDef A (cgShiftCoercive H hH μ hμ) b hAm) |> (hshift ▸ ·)
  have hdetS : (T + μ • 1).det ≠ 0 := hshiftT.det_pos.ne'
  have hcoord (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hM : M.IsUpperHessenberg)
      (hd : M.det ≠ 0) (z : Fin (m + 1) → ℝ) (hz : M.mulVec z = firstVec ‖b‖ (m + 1)) :
      z (Fin.last m) = ((-1 : ℝ) ^ m * ∏ i : Fin m, M i.succ i.castSucc) * ‖b‖ / M.det := by
    let : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hd)
    have hz' : z = M⁻¹ *ᵥ Pi.single 0 ‖b‖ := by
      rw [← hf, ← hz, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    rw [hz', Matrix.mulVec_single]
    change (M⁻¹) (Fin.last m) 0 * ‖b‖ = _
    rw [inv_apply_last_zero_of_isUpperHessenberg M hM]
    ring
  have hhu : T.IsUpperHessenberg := Arnoldi.hessenbergSq_isUpperHessenberg H b _
  have hhs : (T + μ • 1).IsUpperHessenberg :=
    hshift ▸ Arnoldi.hessenbergSq_isUpperHessenberg A b _
  have hxlast := hcoord T hhu hdet x hx
  have hylast := hcoord (T + μ • 1) hhs hdetS y hy
  have hprod : (∏ i : Fin m, (T + μ • 1) i.succ i.castSucc) =
      ∏ i : Fin m, T i.succ i.castSucc := by
    apply Finset.prod_congr rfl
    intro i _
    have hi : i.succ ≠ i.castSucc := by
      intro h
      have he := congrArg Fin.val h
      simp at he
    simp [hi]
  have hrpos : 0 < ‖(CG.iterate H b 0 (m + 1)).r‖ := by
    apply norm_pos_iff.mpr
    apply CG.residual_ne_zero_of_lt_grade b 0
    simpa only [map_zero, sub_zero] using hlt
  let c := |Arnoldi.coeff H b (m + 1) m| * |((-1 : ℝ) ^ m * ∏ i : Fin m, T i.succ i.castSucc) * ‖b‖|
  have hx' : ‖(CG.iterate H b 0 (m + 1)).r‖ = c / T.det := by
    rw [hxres, hxlast, abs_div, abs_of_pos hT.det_pos, mul_div_assoc]
  have hy' : ‖(CG.iterate A b 0 (m + 1)).r‖ = c / (T + μ • 1).det := by
    rw [hyres, hylast, hprod, abs_div, abs_of_pos hshiftT.det_pos, mul_div_assoc]
  have hc : 0 < c := by
    rw [hx'] at hrpos
    simpa only [zero_mul] using (lt_div_iff₀ hT.det_pos).mp hrpos
  change ‖(CG.iterate A b 0 (m + 1)).r‖ < ‖(CG.iterate H b 0 (m + 1)).r‖
  rw [hx', hy']
  exact div_lt_div_of_pos_left hc hT.det_pos (det_lt_det_add_smul_one_of_posDef hT hμ)


private theorem cg_positive_prefix_of_coercive [FiniteDimensional ℝ E]
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetricCoercive) (g : E) {k : ℕ}
    (hk : k < grade H (-g)) :
    ∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫ := by
  intro i hi
  apply CG.re_inner_apply_direction_pos (-g) 0 hH
  apply CG.residual_ne_zero_of_lt_grade (-g) 0
  simpa only [map_zero, sub_zero] using hi.trans_lt hk

private theorem cg_prefix_comparisons_of_coercive [FiniteDimensional ℝ E]
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetricCoercive) (g : E) {k : ℕ} {μ : ℝ}
    (hμ : 0 < μ) (hk : k < grade H (-g)) :
    let A := H + μ • (1 : E →ₗ[ℝ] E)
    (∀ i ≤ k, 0 < ⟪H (CG.iterate H (-g) 0 i).p, (CG.iterate H (-g) 0 i).p⟫) ∧
    (∀ i ≤ k, 0 < ⟪A (CG.iterate A (-g) 0 i).p, (CG.iterate A (-g) 0 i).p⟫) ∧
    (∀ i, 0 < i → i ≤ k + 1 →
      -⟪g, (CG.iterate A (-g) 0 i).x⟫ < -⟪g, (CG.iterate H (-g) 0 i).x⟫) ∧
    (∀ i, 0 < i → i ≤ k → ‖(CG.iterate A (-g) 0 i).r‖ < ‖(CG.iterate H (-g) 0 i).r‖) ∧
    ‖(CG.iterate A (-g) 0 (k + 1)).x‖ < ‖(CG.iterate H (-g) 0 (k + 1)).x‖ := by
  let A := H + μ • (1 : E →ₗ[ℝ] E)
  have hkA : k < grade A (-g) := by simpa only [A, cgShiftGrade] using hk
  refine ⟨cg_positive_prefix_of_coercive H hH g hk,
    cg_positive_prefix_of_coercive A (cgShiftCoercive H hH μ hμ) g hkA, ?_, ?_, ?_⟩
  · intro i hi hik
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact (cg_shift_comparisons_of_coercive H hH g m hμ (by omega)).1
  · intro i hi hik
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact (cg_shift_comparisons_of_coercive H hH g m hμ (by omega)).2.2 (by omega)
  · exact (cg_shift_comparisons_of_coercive H hH g k hμ (by omega)).2.1

/-- **Lemma 7.5.7** of [conn2000trust], positive definite Hessian. Let $E$ be a finite-dimensional
real inner product space, let $H$ be symmetric positive definite on $E$, let $g \in E$,
$\mu > 0$ and $A = H + \mu I$, and let $k < d$, where $d$ is the dimension of the Krylov space
of $H$ generated by $g$. Then there is $t \in [0, k + 1)$ with $-\langle g, x_{k+1}^A \rangle =
-\langle g, x(t) \rangle$ on the CG path of $H$, and for every $i \le k$ the path coefficients
satisfy $c_i(t) \le c_i^A(k + 1)$, with strict inequality when $i > 0$.

The condition $k < d$ is equivalent to a nonzero shifted residual at step $k$. The dimension $d$
is `Krylov.grade H (-g)`. The proof derives the hypotheses of
`ConnGouldToint.Chapter07.lemma_7_5_7` from
`ConnGouldToint.Chapter07.cg_shift_comparisons_of_coercive`.

**Reading.** The general result assumes the two positive-curvature prefixes and the needed linear
and residual comparisons directly. The coercive result derives these conditions for a positive shift
before the Krylov grade.
-/
theorem lemma_7_5_7_of_coercive [FiniteDimensional ℝ E]
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetricCoercive) (g : E) (k : ℕ) {μ : ℝ}
    (hμ : 0 < μ) (hk : k < grade H (-g)) :
    let A := H + μ • (1 : E →ₗ[ℝ] E)
    ∃ t ∈ Set.Ico 0 ((k : ℝ) + 1), -⟪g, (CG.iterate A (-g) 0 (k + 1)).x⟫ =
      -⟪g, cgPath H g k t⟫ ∧
      ∀ i ≤ k, cgPathCoefficient H g k i t ≤ cgPathCoefficient A g k i ((k : ℝ) + 1) ∧
        (0 < i → cgPathCoefficient H g k i t < cgPathCoefficient A g k i ((k : ℝ) + 1)) := by
  obtain ⟨hp, hsp, hl, hr, _⟩ := cg_prefix_comparisons_of_coercive H hH g hμ hk
  exact lemma_7_5_7 H hH.isSymmetric g k μ hp hsp hl hr

/-- **Lemma 7.5.8** of [conn2000trust], positive definite Hessian. Let $E$ be a finite-dimensional
real inner product space, let $H$ be symmetric positive definite on $E$, let $g \in E$,
$\mu > 0$ and $A = H + \mu I$, and let $k < d$, where $d$ is the dimension of the Krylov space
of $H$ generated by $g$. Then there is a unique $t$ such that $t \in [0, k + 1)$, the CG path of
$H$ satisfies $\|x(t)\| = \|x_{k+1}^A\|$, and $-\langle g, x_{k+1}^A \rangle \le -\langle g,
x(t) \rangle$, with strict inequality when $k > 0$.

**Typo.** The source prints the condition $g \ge 0$. The intended condition is on the iteration
index, $k \ge 0$, which every $k \in \mathbb{N}$ satisfies.

The dimension $d$ is `Krylov.grade H (-g)`.

**Correction.** The source's nonnegative quantity is the iteration index, not the gradient. The
general result assumes the shifted endpoint norm comparison and other prefix bounds explicitly. The
coercive result derives them for a positive shift before the Krylov grade.
-/
theorem lemma_7_5_8_of_coercive [FiniteDimensional ℝ E]
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetricCoercive) (g : E) (k : ℕ) {μ : ℝ}
    (hμ : 0 < μ) (hk : k < grade H (-g)) :
    let A := H + μ • (1 : E →ₗ[ℝ] E)
    ∃! t, t ∈ Set.Ico 0 ((k : ℝ) + 1) ∧
      ‖cgPath H g k t‖ = ‖(CG.iterate A (-g) 0 (k + 1)).x‖ ∧
      -⟪g, (CG.iterate A (-g) 0 (k + 1)).x⟫ ≤ -⟪g, cgPath H g k t⟫ ∧
      (0 < k → -⟪g, (CG.iterate A (-g) 0 (k + 1)).x⟫ < -⟪g, cgPath H g k t⟫) := by
  obtain ⟨hp, hsp, hl, hr, hn⟩ := cg_prefix_comparisons_of_coercive H hH g hμ hk
  exact lemma_7_5_8 H hH.isSymmetric g k μ hp hsp hl hr hn


/-- **Theorem 7.5.9** of [conn2000trust], positive definite Hessian. Let $E$ be a finite-dimensional
real inner product space, let $H$ be symmetric positive definite on $E$, let $g \in E$ and
$\Delta > 0$, and let $y$ with $\|y\| \le \Delta$ minimize $m(s) = \langle g, s \rangle +
\frac{1}{2} \langle s, H s \rangle$ on the ball $\|s\| \le \Delta$. Let $d$ be the dimension of
the Krylov space of $H$ generated by $g$. Suppose that either $Hx = -g$, or $d = k + 1$ and
$x = x(t)$ with $\|x\| = \Delta$ for some $t \in [0, k + 1]$ on the CG path of $H$ through step
$k + 1$. Then
$$m(x) \le \tfrac{1}{2} \, m(y).$$

The output of the truncated method is either stationary or a boundary point on the CG path. The
endpoint $t = k + 1$ is included, because a zero multiplier can put the minimizer exactly at the
last CG iterate.

**Reading.** The boundary calculation exposes the shifted-system comparisons. The full convex result
uses the normalized zero-at-origin model, covers boundary stops including zero curvature, and gives
the half-decrease inequality against any feasible comparison point. The stationary case is also
given separately.
-/
theorem theorem_7_5_9_of_coercive [FiniteDimensional ℝ E] (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsSymmetricCoercive) (g : E) {Δ : ℝ} (hΔ : 0 < Δ)
    {x y : E} (hy : ‖y‖ ≤ Δ)
    (hmin : IsMinOn (Subproblem.quadModel g H) (Metric.closedBall 0 Δ) y)
    (hx : H x = -g ∨ ∃ k : ℕ, k + 1 = grade H.toLinearMap (-g) ∧
      ∃ t ∈ Set.Icc 0 ((k : ℝ) + 1), x = cgPath H.toLinearMap g k t ∧ ‖x‖ = Δ) :
    Subproblem.quadModel g H x ≤ (1 / 2) * Subproblem.quadModel g H y := by
  have hHpos : H.toLinearMap.IsPositive := by
    refine ⟨hH.isSymmetric, ?_⟩
    intro z
    obtain ⟨c, hc, hbound⟩ := hH.isCoercive
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hbound z)
  rcases hx with hs | ⟨k, hk, t, ht, rfl, hn⟩
  · exact theorem_7_5_9_stationary H hHpos g x y hs
  obtain ⟨μ, hμ⟩ := (Subproblem.isMinOn_closedBall_iff hH.isSymmetric hΔ hy).mp hmin
  have hklt : k < grade H.toLinearMap (-g) := by omega
  let A := H.toLinearMap + μ • (1 : E →ₗ[ℝ] E)
  have hEqShift : A y = -g := hμ.shifted
  have hend : cgPath H.toLinearMap g k ((k : ℝ) + 1) =
      (CG.iterate H.toLinearMap (-g) 0 (k + 1)).x := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (cgPath_eq_iterate H.toLinearMap g (k := k) (i := k + 1) le_rfl)
  by_cases hμ₀ : μ = 0
  · have hstat : H y = -g := by simpa [A, hμ₀] using hEqShift
    have hterm : (CG.iterate H.toLinearMap (-g) 0 (k + 1)).r = 0 := by
      apply CG.residual_eq_zero_of_grade_le (-g) 0 hH
      simpa only [map_zero, sub_zero] using hk.ge
    rw [CG.residual_eq, sub_eq_zero] at hterm
    have hy_eq : (CG.iterate H.toLinearMap (-g) 0 (k + 1)).x = y :=
      hH.isCoercive.injective (hterm.symm.trans hstat.symm)
    have hpos := cg_positive_prefix_of_coercive H.toLinearMap hH g hklt
    have hmono := (lemma_7_5_5 H.toLinearMap hH.isSymmetric g k hpos).2.2.2
    have hK : 0 ≤ (k : ℝ) + 1 := by positivity
    have ht_eq : t = (k : ℝ) + 1 := by
      by_contra hne
      have hlt := hmono ht ⟨hK, le_rfl⟩ (lt_of_le_of_ne ht.2 hne)
      change ‖cgPath H.toLinearMap g k t‖ <
        ‖cgPath H.toLinearMap g k ((k : ℝ) + 1)‖ at hlt
      rw [hend, hy_eq, hn] at hlt
      exact hlt.not_ge hy
    rw [ht_eq, hend, hy_eq]
    exact theorem_7_5_9_stationary H hHpos g y y hstat
  · have hμ' : 0 < μ := lt_of_le_of_ne hμ.nonneg (Ne.symm hμ₀)
    have hA := cgShiftCoercive H.toLinearMap hH μ hμ'
    have hterm : (CG.iterate A (-g) 0 (k + 1)).r = 0 := by
      apply CG.residual_eq_zero_of_grade_le (-g) 0 hA
      simpa only [map_zero, sub_zero, A, cgShiftGrade] using hk.ge
    rw [CG.residual_eq, sub_eq_zero] at hterm
    have hy_eq : (CG.iterate A (-g) 0 (k + 1)).x = y :=
      hA.isCoercive.injective (hterm.symm.trans hEqShift.symm)
    obtain ⟨hp, hsp, hl, hr, hn'⟩ :=
      cg_prefix_comparisons_of_coercive H.toLinearMap hH g hμ' hklt
    have htnorm : ‖cgPath H.toLinearMap g k t‖ = ‖(CG.iterate A (-g) 0 (k + 1)).x‖ := by
      rw [hy_eq, hn, hμ.norm_eq_of_pos hμ']
    have ht' : t ∈ Set.Ico 0 ((k : ℝ) + 1) := by
      refine ⟨ht.1, lt_of_le_of_ne ht.2 fun he => ?_⟩
      rw [he, hend] at htnorm
      exact hn'.ne htnorm.symm
    rw [← hy_eq]
    exact theorem_7_5_9_boundary H hHpos g k μ hp hsp hl hr hn' ht' htnorm


private theorem cg_orthogonal_shift_coercive [FiniteDimensional ℝ E]
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsPositive) (g : E) (n : ℕ)
    (hpos : ∀ j < n, 0 < ⟪H (CG.iterate H.toLinearMap (-g) 0 j).p,
      (CG.iterate H.toLinearMap (-g) 0 j).p⟫) {ε : ℝ} (hε : 0 < ε) :
    let K := Krylov.subspace H.toLinearMap (-g) n
    (H + ε • Kᗮ.starProjection).toLinearMap.IsSymmetricCoercive := by
  let K := Krylov.subspace H.toLinearMap (-g) n
  let P : E →L[ℝ] E := Kᗮ.starProjection
  let B := H + ε • P
  have hsym : B.toLinearMap.IsSymmetric :=
    hH.isSymmetric.add (LinearMap.IsSymmetric.smul (by simp) Kᗮ.starProjection_isSymmetric)
  refine ⟨hsym, (LinearMap.isCoercive_iff_forall_pos B.toLinearMap).mpr ?_⟩
  intro x hx
  have hHp := hH.inner_nonneg_left x
  have hPp : 0 ≤ ⟪P x, x⟫ := Kᗮ.re_inner_starProjection_nonneg x
  have hb : ⟪B x, x⟫ = ⟪H x, x⟫ + ε * ⟪P x, x⟫ := by
    simp [B, inner_add_left, real_inner_smul_left]
  change 0 < ⟪B x, x⟫
  rw [hb]
  refine lt_of_le_of_ne (add_nonneg hHp (mul_nonneg hε.le hPp)) ?_
  intro hz
  have hPprod := mul_nonneg hε.le hPp
  change 0 ≤ ⟪H x, x⟫ at hHp
  have hH0 : ⟪H x, x⟫ = 0 := by linarith
  have hP0 : ⟪P x, x⟫ = 0 := by
    have hh : ε * ⟪P x, x⟫ = 0 := by linarith
    exact (mul_eq_zero.mp hh).resolve_left hε.ne'
  have hPnorm : ‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2 = 0 := by
    rw [← Kᗮ.re_inner_starProjection_eq_normSq]
    exact hP0
  have hPx : P x = 0 := by
    change Kᗮ.starProjection x = 0
    rw [Submodule.starProjection_apply, norm_eq_zero.mp (sq_eq_zero_iff.mp hPnorm)]
    rfl
  have hxK : x ∈ K := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Submodule.starProjection_apply_eq_zero_iff Kᗮ).mp hPx
  apply hx
  apply CG.eq_zero_of_apply_eq_zero_of_mem_subspace_of_pos_prefix (-g) 0 hH.isSymmetric hpos
  · simpa only [map_zero, sub_zero] using hxK
  · exact hH.apply_eq_zero_of_inner_eq_zero hH0

private theorem cg_iterates_eq_of_orthogonal_shift [FiniteDimensional ℝ E]
    (H : E →L[ℝ] E) (g : E) (n : ℕ) (ε : ℝ) :
    let K := Krylov.subspace H.toLinearMap (-g) n
    let B := H + ε • Kᗮ.starProjection
    ∀ i ≤ n, CG.iterate B.toLinearMap (-g) 0 i = CG.iterate H.toLinearMap (-g) 0 i := by
  let K := Krylov.subspace H.toLinearMap (-g) n
  let B := H + ε • Kᗮ.starProjection
  change ∀ i ≤ n, CG.iterate B.toLinearMap (-g) 0 i = CG.iterate H.toLinearMap (-g) 0 i
  intro i
  induction i with
  | zero => simp [CG.init]
  | succ i ih =>
    intro hi
    have hi' := ih (Nat.le_of_succ_le hi)
    have hp : (CG.iterate H.toLinearMap (-g) 0 i).p ∈ K := by
      have h := CG.direction_mem_subspace (-g) 0 (A := H.toLinearMap) i
      simp only [map_zero, sub_zero] at h
      exact Krylov.subspace_mono _ _ hi h
    let p := (CG.iterate H.toLinearMap (-g) 0 i).p
    have hz : Kᗮ.starProjection p = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff Kᗮ).mpr (K.le_orthogonal_orthogonal hp)
    have hBp : B.toLinearMap (CG.iterate H.toLinearMap (-g) 0 i).p =
        H.toLinearMap (CG.iterate H.toLinearMap (-g) 0 i).p := by
      change B p = H p
      simp [B, hz]
    rw [CG.iterate_succ, CG.iterate_succ, hi']
    simp only [CG.step, CG.alpha, hBp]

private theorem cg_index_lt_grade_of_coercive_residual [FiniteDimensional ℝ E]
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetricCoercive) (g : E)
    {j : ℕ} (hr : (CG.iterate H (-g) 0 j).r ≠ 0) : j < grade H (-g) := by
  by_contra! h
  apply hr
  apply CG.residual_eq_zero_of_grade_le (-g) 0 hH
  simpa only [map_zero, sub_zero] using h

private theorem cg_half_decrease_of_path_coercive [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E) (hB : B.toLinearMap.IsSymmetricCoercive)
    (g : E) {Δ : ℝ} (hΔ : 0 < Δ) {x y : E} (hy : ‖y‖ ≤ Δ)
    {j : ℕ} (hj : j < grade B.toLinearMap (-g)) {t : ℝ}
    (ht : t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1))
    (hx : x = (CG.iterate B.toLinearMap (-g) 0 j).x +
      (t - (j : ℝ)) • ((CG.iterate B.toLinearMap (-g) 0 (j + 1)).x -
        (CG.iterate B.toLinearMap (-g) 0 j).x))
    (hxΔ : ‖x‖ = Δ) :
    Subproblem.quadModel g B x ≤ (1 / 2) * Subproblem.quadModel g B y := by
  obtain ⟨z, hz, hmin⟩ := Subproblem.exists_isMinOn_closedBall g B hΔ.le
  let k := grade B.toLinearMap (-g) - 1
  have hkg : k + 1 = grade B.toLinearMap (-g) := by omega
  have hjk : j ≤ k := by omega
  have hxt : x = cgPath B.toLinearMap g k t :=
    hx.trans (cgPath_eq_segment B.toLinearMap g hjk ht).symm
  have ht' : t ∈ Set.Icc 0 ((k : ℝ) + 1) :=
    ⟨(Nat.cast_nonneg j).trans ht.1, ht.2.trans (add_le_add (Nat.cast_le.mpr hjk) le_rfl)⟩
  have h := theorem_7_5_9_of_coercive B hB g hΔ hz hmin
    (Or.inr ⟨k, hkg, t, ht', hxt, hxΔ⟩)
  have hym : y ∈ Metric.closedBall (0 : E) Δ := by simpa [Metric.mem_closedBall] using hy
  have hzy := (isMinOn_iff.mp hmin) y hym
  exact h.trans (mul_le_mul_of_nonneg_left hzy (by norm_num))

private theorem quadModel_half_decrease_of_perturbations
    (H P : E →L[ℝ] E) (g x y : E) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hpert : ∀ ε, 0 < ε → ε ≤ ε₀ →
      Subproblem.quadModel g (H + ε • P) x ≤ (1 / 2) * Subproblem.quadModel g (H + ε • P) y) :
    Subproblem.quadModel g H x ≤ (1 / 2) * Subproblem.quadModel g H y := by
  let C := |⟪y, P y⟫| + |⟪x, P x⟫| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hmodel (ε : ℝ) (v : E) :
      Subproblem.quadModel g (H + ε • P) v =
        Subproblem.quadModel g H v + ε / 2 * ⟪v, P v⟫ := by
    simp only [Subproblem.quadModel, add_apply, smul_apply,
      inner_add_right, real_inner_smul_right]
    ring
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := min ε₀ (δ / C)
  have hε : 0 < ε := lt_min hε₀ (div_pos hδ hC)
  have hh := hpert ε hε (min_le_left _ _)
  rw [hmodel, hmodel] at hh
  have heC : ε * C ≤ δ := (le_div_iff₀ hC).mp (min_le_right _ _)
  have habsx := mul_le_mul_of_nonneg_left (neg_abs_le (⟪x, P x⟫)) hε.le
  have habsy := mul_le_mul_of_nonneg_left (le_abs_self (⟪y, P y⟫)) hε.le
  have hnx := mul_nonneg hε.le (abs_nonneg (⟪x, P x⟫))
  have hny := mul_nonneg hε.le (abs_nonneg (⟪y, P y⟫))
  dsimp [C] at heC
  linarith [show ε * (|⟪y, P y⟫| + |⟪x, P x⟫| + 1) =
    ε * |⟪y, P y⟫| + ε * |⟪x, P x⟫| + ε by ring]

/-- **Algorithm 7.5.1** of [conn2000trust], terminal ray. For the CG iterate $x_k$ and direction
$p_k$ for $Hx = -g$ from $0$, the **terminal ray** is
$$\sigma \mapsto x_k + \sigma p_k, \qquad \sigma \in \mathbb{R}.$$

The algorithm uses this ray when the direction has nonpositive curvature or when its full step
reaches the trust-region boundary. -/
noncomputable def steihaugRay (H : E →ₗ[ℝ] E) (g : E) (k : ℕ) (σ : ℝ) : E :=
  (CG.iterate H (-g) 0 k).x + σ • (CG.iterate H (-g) 0 k).p

/-- **Algorithm 7.5.1** of [conn2000trust], positive boundary root. Let $H$ be a symmetric operator
on a real inner product space, let $g \in E$, and let $x_j$, $r_j$, $p_j$ be the CG quantities
for $Hx = -g$ from $0$. Assume $\langle H p_j, p_j \rangle > 0$ for all $j < k$, $r_k \neq 0$
and $\|x_k\| < \Delta$. Then there is exactly one $\sigma > 0$ with
$$\|x_k + \sigma p_k\| = \Delta.$$

The proof shows that $\|x_k + \sigma p_k\|$ is strictly increasing in $\sigma \ge 0$.

**Reading.** The exact unpreconditioned run stops at a stationary point or the first boundary ray.
The ray root uses a strictly interior base and nonzero current residual. A zero-curvature terminal
ray has a linear model value and finite-dimensional exact termination is explicit.
-/
theorem steihaugRay_boundary_unique (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (g : E)
    {k : ℕ} (hpos : ∀ j < k, 0 < ⟪H (CG.iterate H (-g) 0 j).p, (CG.iterate H (-g) 0 j).p⟫)
    (hr : (CG.iterate H (-g) 0 k).r ≠ 0) {Δ : ℝ}
    (hΔ : ‖(CG.iterate H (-g) 0 k).x‖ < Δ) :
    ∃! σ, 0 < σ ∧ ‖steihaugRay H g k σ‖ = Δ := by
  let s := CG.iterate H (-g) 0 k
  let F (σ : ℝ) := ‖steihaugRay H g k σ‖
  have hp : s.p ≠ 0 := by
    intro hp0
    have h := CG.inner_residual_direction_self_of_pos_prefix (-g) 0 hH hpos
    change ⟪s.r, s.p⟫ = ⟪s.r, s.r⟫ at h
    rw [hp0, inner_zero_right] at h
    exact hr (inner_self_eq_zero.mp h.symm)
  have hpn : 0 < ‖s.p‖ := norm_pos_iff.mpr hp
  have hxp : 0 ≤ ⟪s.x, s.p⟫ := by
    have h := CG.re_inner_sub_iterate_direction_nonneg_of_pos_prefix (-g) 0 hH hpos
      (Nat.zero_le k) le_rfl le_rfl
    simpa only [CG.iterate_zero, CG.init_x, sub_zero, RCLike.re_to_real] using h
  have hsq {σ : ℝ} (hσ : 0 ≤ σ) :
      F σ ^ 2 = ‖s.x‖ ^ 2 + 2 * (σ * ⟪s.x, s.p⟫) + (σ * ‖s.p‖) ^ 2 := by
    change ‖s.x + σ • s.p‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hσ]
  have hmono : StrictMonoOn F (Set.Ici 0) := by
    intro σ hσ τ hτ hστ
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [hsq hσ, hsq hτ]
    have hp₁ := mul_lt_mul_of_pos_right hστ hpn
    have hp₂ := (pow_lt_pow_iff_left₀ (mul_nonneg hσ hpn.le)
      (mul_nonneg hτ hpn.le) two_ne_zero).mpr hp₁
    have hp₃ := mul_le_mul_of_nonneg_right hστ.le hxp
    linarith
  let τ := (Δ + ‖s.x‖ + 1) / ‖s.p‖
  have hΔ₀ : 0 < Δ := (norm_nonneg _).trans_lt hΔ
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have htop : Δ < F τ := by
    have hbound := norm_sub_le (s.x + τ • s.p) s.x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le] at hbound
    have he : τ * ‖s.p‖ = Δ + ‖s.x‖ + 1 := div_mul_cancel₀ _ hpn.ne'
    rw [he] at hbound
    change Δ < ‖s.x + τ • s.p‖
    linarith
  have hf₀ : F 0 < Δ := by simpa [F, steihaugRay] using hΔ
  have hc : Continuous F := by
    change Continuous (fun σ : ℝ => ‖s.x + σ • s.p‖)
    exact (continuous_const.add (continuous_id.smul continuous_const)).norm
  obtain ⟨σ, hσ, he⟩ := intermediate_value_Icc hτ.le hc.continuousOn
    (show Δ ∈ Set.Icc (F 0) (F τ) from ⟨hf₀.le, htop.le⟩)
  have hσ₀ : 0 < σ := lt_of_le_of_ne hσ.1 fun h => hf₀.ne (h ▸ he)
  exact ⟨σ, ⟨hσ₀, he⟩, fun η hη => hmono.injOn hη.1.le hσ₀.le (hη.2.trans he.symm)⟩

/-- **Algorithm 7.5.1** of [conn2000trust], terminal ray of zero curvature. Let $H$ be a positive
semidefinite operator on a real inner product space, let $g \in E$, and let $x_j$, $r_j$, $p_j$
be the CG quantities for $Hx = -g$ from $0$. Assume $\langle H p_j, p_j \rangle > 0$ for all
$j < k$ and $\langle H p_k, p_k \rangle = 0$. Then for every $\sigma \in \mathbb{R}$,
$$m(x_k + \sigma p_k) = m(x_k) - \sigma \|r_k\|^2,$$
where $m(s) = \langle g, s \rangle + \frac{1}{2} \langle s, H s \rangle$.

**Reading.** The exact unpreconditioned run stops at a stationary point or the first boundary ray.
The ray root uses a strictly interior base and nonzero current residual. A zero-curvature terminal
ray has a linear model value and finite-dimensional exact termination is explicit.
-/
theorem steihaugRay_quadModel_of_nullCurvature (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsPositive) (g : E) {k : ℕ}
    (hpos : ∀ j < k, 0 < ⟪H (CG.iterate H.toLinearMap (-g) 0 j).p,
      (CG.iterate H.toLinearMap (-g) 0 j).p⟫)
    (hnull : ⟪H (CG.iterate H.toLinearMap (-g) 0 k).p,
      (CG.iterate H.toLinearMap (-g) 0 k).p⟫ = 0) (σ : ℝ) :
    Subproblem.quadModel g H (steihaugRay H.toLinearMap g k σ) =
      Subproblem.quadModel g H (CG.iterate H.toLinearMap (-g) 0 k).x -
        σ * ‖(CG.iterate H.toLinearMap (-g) 0 k).r‖ ^ 2 := by
  let s := CG.iterate H.toLinearMap (-g) 0 k
  have hp : H s.p = 0 := hH.apply_eq_zero_of_inner_eq_zero hnull
  have hpx : ⟪s.p, H s.x⟫ = 0 := by
    calc
      _ = ⟪H s.p, s.x⟫ := (hH.isSymmetric s.p s.x).symm
      _ = _ := by rw [hp, inner_zero_left]
  have hdiag := CG.inner_residual_direction_self_of_pos_prefix (-g) 0 hH.isSymmetric hpos
  change ⟪s.r, s.p⟫ = ⟪s.r, s.r⟫ at hdiag
  have hr : s.r = -g - H s.x := CG.residual_eq H.toLinearMap (-g) 0 k
  have hgp : ⟪g, s.p⟫ = -‖s.r‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hr, inner_sub_left, inner_neg_left,
      real_inner_comm s.p (H s.x), hpx, sub_zero] at hdiag
    rw [← hr] at hdiag
    linarith
  change Subproblem.quadModel g H (s.x + σ • s.p) =
    Subproblem.quadModel g H s.x - σ * ‖s.r‖ ^ 2
  unfold Subproblem.quadModel
  rw [map_add, map_smul, hp, smul_zero, add_zero, inner_add_right, inner_add_left,
    real_inner_smul_right, real_inner_smul_left, hgp, hpx, mul_zero, add_zero]
  ring

/-- **Algorithm 7.5.1** of [conn2000trust], boundary stopping rules. Let $x_j$, $r_j$, $p_j$ and
$\alpha_j$ be the CG quantities for $Hx = -g$ from $0$. A point $x$ is a **boundary stop** of
the truncated CG method with radius $\Delta$ if there are $k \in \mathbb{N}$ and
$\sigma \in \mathbb{R}$ such that
* $\langle H p_j, p_j \rangle > 0$ for all $j < k$, and $\|x_j\| < \Delta$ for all $j \le k$;
* $r_k \neq 0$, $\sigma > 0$, $x = x_k + \sigma p_k$ and $\|x\| = \Delta$;
* either $\langle H p_k, p_k \rangle \le 0$, or $\sigma \le \alpha_k$.

This is Algorithm 7.5.1 with the identity preconditioner. All earlier directions have positive
curvature and all earlier iterates are interior. The returned point is the positive boundary
point of the current ray, and when the curvature is positive it comes no later than the full CG
step.

**Reading.** The exact unpreconditioned run stops at a stationary point or the first boundary ray.
The ray root uses a strictly interior base and nonzero current residual. A zero-curvature terminal
ray has a linear model value and finite-dimensional exact termination is explicit.
-/
def IsSteihaugTointBoundaryStop (H : E →ₗ[ℝ] E) (g : E) (Δ : ℝ) (x : E) : Prop :=
  ∃ k : ℕ, ∃ σ : ℝ,
    (∀ j < k, 0 < ⟪H (CG.iterate H (-g) 0 j).p, (CG.iterate H (-g) 0 j).p⟫) ∧
    (∀ j ≤ k, ‖(CG.iterate H (-g) 0 j).x‖ < Δ) ∧
    (CG.iterate H (-g) 0 k).r ≠ 0 ∧
    0 < σ ∧ x = steihaugRay H g k σ ∧ ‖x‖ = Δ ∧
    (⟪H (CG.iterate H (-g) 0 k).p, (CG.iterate H (-g) 0 k).p⟫ ≤ 0 ∨
      σ ≤ CG.alpha H (CG.iterate H (-g) 0 k))

private theorem cgHalfDecrease_on_ray_of_coercive [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E) (hB : B.toLinearMap.IsSymmetricCoercive)
    (g : E) {Δ : ℝ} (hΔ : 0 < Δ) {x y : E} (hy : ‖y‖ ≤ Δ)
    {k : ℕ} (hr : (CG.iterate B.toLinearMap (-g) 0 k).r ≠ 0)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hα : 0 < CG.alpha B.toLinearMap (CG.iterate B.toLinearMap (-g) 0 k))
    (hσα : σ ≤ CG.alpha B.toLinearMap (CG.iterate B.toLinearMap (-g) 0 k))
    (hx : x = steihaugRay B.toLinearMap g k σ) (hxΔ : ‖x‖ = Δ) :
    Subproblem.quadModel g B x ≤ (1 / 2) * Subproblem.quadModel g B y := by
  let α := CG.alpha B.toLinearMap (CG.iterate B.toLinearMap (-g) 0 k)
  let t := (k : ℝ) + σ / α
  have ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨le_add_of_nonneg_right (div_nonneg hσ hα.le),
      add_le_add le_rfl ((div_le_one hα).mpr hσα)⟩
  apply cg_half_decrease_of_path_coercive B hB g hΔ hy
    (cg_index_lt_grade_of_coercive_residual B.toLinearMap hB g hr) ht _ hxΔ
  have hd : (CG.iterate B.toLinearMap (-g) 0 (k + 1)).x -
        (CG.iterate B.toLinearMap (-g) 0 k).x =
      α • (CG.iterate B.toLinearMap (-g) 0 k).p := by
    rw [CG.iterate_succ_x, add_sub_cancel_left]
  have hta : t - (k : ℝ) = σ / α := by dsimp [t]; ring
  rw [hta, hd, smul_smul]
  change x = (CG.iterate B.toLinearMap (-g) 0 k).x +
    (σ / α * α) • (CG.iterate B.toLinearMap (-g) 0 k).p
  rw [div_mul_cancel₀ _ hα.ne']
  exact hx

private theorem cg_orthogonal_projection_direction_end [FiniteDimensional ℝ E]
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) (g : E) {k : ℕ}
    (hpos : ∀ j < k, 0 < ⟪H (CG.iterate H.toLinearMap (-g) 0 j).p,
      (CG.iterate H.toLinearMap (-g) 0 j).p⟫) :
    let K := Krylov.subspace H.toLinearMap (-g) k
    Kᗮ.starProjection (CG.iterate H.toLinearMap (-g) 0 k).p =
      (CG.iterate H.toLinearMap (-g) 0 k).r := by
  let K := Krylov.subspace H.toLinearMap (-g) k
  let r := (CG.iterate H.toLinearMap (-g) 0 k).r
  have hr : r ∈ Kᗮ := by
    have hgal := CG.isGalerkinIterate_of_pos_prefix (-g) 0 hH hpos
    have ho := hgal.orth
    simpa only [r, K, CG.residual_eq, map_zero, sub_zero] using ho
  have hPr : Kᗮ.starProjection r = r := (Submodule.starProjection_eq_self_iff).mpr hr
  rcases k with _ | k
  · simpa only [CG.direction_zero] using hPr
  have hp : (CG.iterate H.toLinearMap (-g) 0 k).p ∈ K := by
    simpa only [K, map_zero, sub_zero] using
      CG.direction_mem_subspace (-g) 0 (A := H.toLinearMap) k
  have hPp : Kᗮ.starProjection (CG.iterate H.toLinearMap (-g) 0 k).p = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Kᗮ).mpr (K.le_orthogonal_orthogonal hp)
  change Kᗮ.starProjection (CG.iterate H.toLinearMap (-g) 0 (k + 1)).p = r
  rw [CG.iterate_succ_p, map_add, map_smul, hPp, smul_zero, add_zero]
  exact hPr

/-- **Theorem 7.5.9** of [conn2000trust], convex model. Let $E$ be a finite-dimensional real inner
product space, let $H$ be positive semidefinite on $E$, let $g \in E$ and $\Delta > 0$, and let
$\|y\| \le \Delta$. If $x$ satisfies $Hx = -g$ or is a boundary stop of Algorithm 7.5.1 with
radius $\Delta$, then
$$m(x) \le \tfrac{1}{2} \, m(y),$$
where $m(s) = \langle g, s \rangle + \frac{1}{2} \langle s, H s \rangle$. In particular this
holds for an exact minimizer $y$ of $m$ on the ball $\|s\| \le \Delta$.

The result covers stationary stops and boundary stops along rays of positive or zero curvature.
The boundary stop is `ConnGouldToint.Chapter07.IsSteihaugTointBoundaryStop`. The proof adds a
small positive perturbation on the orthogonal complement of the explored Krylov subspace; it
preserves the CG run and makes the operator positive definite. On a ray of zero curvature the
full step length tends to infinity as the perturbation tends to zero.

**Reading.** The boundary calculation exposes the shifted-system comparisons. The full convex result
uses the normalized zero-at-origin model, covers boundary stops including zero curvature, and gives
the half-decrease inequality against any feasible comparison point. The stationary case is also
given separately.
-/
theorem theorem_7_5_9 [FiniteDimensional ℝ E] (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsPositive) (g : E) {Δ : ℝ} (hΔ : 0 < Δ)
    {x y : E} (hy : ‖y‖ ≤ Δ) (hx : H x = -g ∨ IsSteihaugTointBoundaryStop H.toLinearMap g Δ x) :
    Subproblem.quadModel g H x ≤ (1 / 2) * Subproblem.quadModel g H y := by
  rcases hx with hs | ⟨k, σ, hp, _, hr, hσ, hx, hxΔ, hcut⟩
  · exact theorem_7_5_9_stationary H hH g x y hs
  let s := CG.iterate H.toLinearMap (-g) 0 k
  let c := ⟪H s.p, s.p⟫
  by_cases hc : 0 < c
  · have hσα := hcut.resolve_left (not_le.mpr hc)
    have hp' (j : ℕ) (hj : j < k + 1) :
        0 < ⟪H (CG.iterate H.toLinearMap (-g) 0 j).p,
          (CG.iterate H.toLinearMap (-g) 0 j).p⟫ := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
      · exact hp j hl
      · exact hc
    let K := Krylov.subspace H.toLinearMap (-g) (k + 1)
    let P := Kᗮ.starProjection
    apply quadModel_half_decrease_of_perturbations H P g x y (ε₀ := 1) zero_lt_one
    intro ε hε _
    let B := H + ε • P
    have hB := cg_orthogonal_shift_coercive H hH g (k + 1) hp' hε
    have he : CG.iterate B.toLinearMap (-g) 0 k = s :=
      cg_iterates_eq_of_orthogonal_shift H g (k + 1) ε k (Nat.le_succ _)
    have hsK : s.p ∈ K := by
      simpa only [s, K, map_zero, sub_zero] using
        CG.direction_mem_subspace (-g) 0 (A := H.toLinearMap) k
    have hPp : P s.p = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff Kᗮ).mpr (K.le_orthogonal_orthogonal hsK)
    have hBp : B s.p = H s.p := by simp [B, hPp]
    have hα : CG.alpha B.toLinearMap (CG.iterate B.toLinearMap (-g) 0 k) =
        CG.alpha H.toLinearMap s := by
      rw [he]
      change ⟪s.r, s.r⟫ / ⟪B s.p, s.p⟫ = _
      rw [hBp]
      rfl
    have hαpos : 0 < CG.alpha H.toLinearMap s := by
      rw [CG.alpha, real_inner_self_eq_norm_sq]
      exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hr)) hc
    have hxB : x = steihaugRay B.toLinearMap g k σ := by
      unfold steihaugRay at hx ⊢
      rw [he]
      exact hx
    exact cgHalfDecrease_on_ray_of_coercive B hB g hΔ hy
      (by rw [he]; exact hr) hσ.le (hα ▸ hαpos) (hα ▸ hσα) hxB hxΔ
  · have hc0 : c = 0 := le_antisymm (le_of_not_gt hc) (hH.inner_nonneg_left s.p)
    have hHp : H s.p = 0 := hH.apply_eq_zero_of_inner_eq_zero hc0
    let K := Krylov.subspace H.toLinearMap (-g) k
    let P := Kᗮ.starProjection
    have hPp : P s.p = s.r := cg_orthogonal_projection_direction_end H hH.isSymmetric g hp
    have hdiag : ⟪s.r, s.p⟫ = ⟪s.r, s.r⟫ :=
      CG.inner_residual_direction_self_of_pos_prefix (-g) 0 hH.isSymmetric hp
    have hrr : 0 < ⟪s.r, s.r⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hr)
    apply quadModel_half_decrease_of_perturbations H P g x y (ε₀ := 1 / σ)
      (one_div_pos.mpr hσ)
    intro ε hε hεσ
    let B := H + ε • P
    have hB := cg_orthogonal_shift_coercive H hH g k hp hε
    have he : CG.iterate B.toLinearMap (-g) 0 k = s :=
      cg_iterates_eq_of_orthogonal_shift H g k ε k le_rfl
    have hBp : B s.p = ε • s.r := by simp [B, hHp, hPp]
    have hα : CG.alpha B.toLinearMap (CG.iterate B.toLinearMap (-g) 0 k) = 1 / ε := by
      rw [he]
      change ⟪s.r, s.r⟫ / ⟪B s.p, s.p⟫ = _
      rw [hBp, real_inner_smul_left, hdiag]
      field_simp
    have hσα : σ ≤ 1 / ε := by
      apply (le_div_iff₀ hε).mpr
      rw [mul_comm]
      exact (le_div_iff₀ hσ).mp hεσ
    have hxB : x = steihaugRay B.toLinearMap g k σ := by
      unfold steihaugRay at hx ⊢
      rw [he]
      exact hx
    exact cgHalfDecrease_on_ray_of_coercive B hB g hΔ hy
      (by rw [he]; exact hr) hσ.le (hα ▸ one_div_pos.mpr hε) (hα ▸ hσα) hxB hxΔ


/-- **Algorithm 7.5.1** of [conn2000trust], termination. Let $E$ be a finite-dimensional real inner
product space, let $H$ be symmetric on $E$, let $g \in E$ and $\Delta > 0$. Then there is $x$
with $\|x\| \le \Delta$ such that $Hx = -g$ or $x$ is a boundary stop of Algorithm 7.5.1 with
radius $\Delta$.

If no ray meets the boundary, the CG residual vanishes when the step index reaches the dimension
of the Krylov space.

**Reading.** The exact unpreconditioned run stops at a stationary point or the first boundary ray.
The ray root uses a strictly interior base and nonzero current residual. A zero-curvature terminal
ray has a linear model value and finite-dimensional exact termination is explicit.
-/
theorem exists_steihaugToint_stop [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E)
    (hH : H.IsSymmetric) (g : E) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ x, ‖x‖ ≤ Δ ∧ (H x = -g ∨ IsSteihaugTointBoundaryStop H g Δ x) := by
  let done := ∃ x, ‖x‖ ≤ Δ ∧ (H x = -g ∨ IsSteihaugTointBoundaryStop H g Δ x)
  let s := CG.iterate H (-g) 0
  have hscan (k : ℕ) : done ∨
      (∀ j < k, 0 < ⟪H (s j).p, (s j).p⟫) ∧ (∀ j ≤ k, ‖(s j).x‖ < Δ) := by
    induction k with
    | zero =>
      right
      refine ⟨fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simpa [s, CG.init] using hΔ
    | succ k ih =>
      rcases ih with hd | ⟨hp, hi⟩
      · exact Or.inl hd
      by_cases hr : (s k).r = 0
      · left
        refine ⟨(s k).x, (hi k le_rfl).le, Or.inl ?_⟩
        have h := CG.residual_eq H (-g) 0 k
        change (s k).r = -g - H (s k).x at h
        rw [hr] at h
        exact (sub_eq_zero.mp h.symm).symm
      obtain ⟨σ, ⟨hσ, hσΔ⟩, _⟩ := steihaugRay_boundary_unique H hH g hp hr (hi k le_rfl)
      by_cases hc : 0 < ⟪H (s k).p, (s k).p⟫
      · have hα : 0 < CG.alpha H (s k) := by
          rw [CG.alpha, real_inner_self_eq_norm_sq]
          exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hr)) hc
        by_cases hn : ‖(s (k + 1)).x‖ < Δ
        · right
          constructor
          · intro j hj
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
            · exact hp j hlt
            · exact hc
          · intro j hj
            rcases lt_or_eq_of_le hj with hlt | rfl
            · exact hi j (Nat.le_of_lt_succ hlt)
            · exact hn
        · let F (t : ℝ) := ‖steihaugRay H g k t‖
          have hcF : Continuous F := by
            change Continuous (fun t : ℝ => ‖(s k).x + t • (s k).p‖)
            exact (continuous_const.add (continuous_id.smul continuous_const)).norm
          have hF0 : F 0 < Δ := by simpa [F, steihaugRay, s] using hi k le_rfl
          have hFα : Δ ≤ F (CG.alpha H (s k)) := by
            have he : (s (k + 1)).x = steihaugRay H g k (CG.alpha H (s k)) :=
              CG.iterate_succ_x H (-g) 0 k
            change Δ ≤ ‖steihaugRay H g k (CG.alpha H (s k))‖
            rw [← he]
            exact le_of_not_gt hn
          obtain ⟨τ, ht, htΔ⟩ := intermediate_value_Icc hα.le hcF.continuousOn
            (show Δ ∈ Set.Icc (F 0) (F (CG.alpha H (s k))) from ⟨hF0.le, hFα⟩)
          have ht0 : 0 < τ := lt_of_le_of_ne ht.1 fun h => hF0.ne (h ▸ htΔ)
          exact Or.inl ⟨steihaugRay H g k τ, htΔ.le, Or.inr
            ⟨k, τ, hp, hi, hr, ht0, rfl, htΔ, Or.inr ht.2⟩⟩
      · exact Or.inl ⟨steihaugRay H g k σ, hσΔ.le, Or.inr
          ⟨k, σ, hp, hi, hr, hσ, rfl, hσΔ, Or.inl (le_of_not_gt hc)⟩⟩
  let k := grade H (-g)
  rcases hscan k with hd | ⟨hp, hi⟩
  · exact hd
  have hg := CG.isGalerkinIterate_of_pos_prefix (-g) 0 hH hp
  have he : grade H (-g - H 0) ≤ k := by simp [k]
  exact ⟨(s k).x, (hi k le_rfl).le, Or.inl (hg.apply_eq_of_grade_le he)⟩

end TruncatedCG

/-! ### The Lanczos method -/

/-- **Theorem 7.5.10** of [conn2000trust]. Let $E$ be a real inner product space, let $H$, $M$ and
$M^{-1}$ be linear operators on $E$ with $M^{-1}$ symmetric and coercive, let
$Q : \mathbb{R}^{n+1} \to E$ be linear, and let $T \in \mathbb{R}^{(n+1) \times (n+1)}$,
$g, w \in E$, $\gamma, \mu \in \mathbb{R}$ and $\beta \ge 0$. Assume that $\|w\|_{M^{-1}} = 1$
if $\beta \neq 0$, that $M Q(\gamma e_1) = g$, and that the Lanczos relation
$$H Q y = M Q T y + \beta y_n w$$
holds for all $y \in \mathbb{R}^{n+1}$. If $(T + \mu I) y = -\gamma e_1$, then
$$H Q y + \mu M Q y + g = \beta y_n w \qquad \text{and} \qquad \|H Q y + \mu M Q y +
  g\|_{M^{-1}} = \beta |y_n|.$$

Here $\|v\|_{M^{-1}} = \sqrt{\langle M^{-1} v, v \rangle}$ is `energyNorm Minv`, and $y_n$ is
the last component of $y$. The vector $w$ is the next dual Lanczos vector. The statement does
not assume that $M^{-1}$ is the inverse of $M$; only the symmetry and coercivity of $M^{-1}$ are
used. -/
theorem theorem_7_5_10 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (H M Minv : E →ₗ[ℝ] E) (hMinv : Minv.IsSymmetricCoercive)
    (Q : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (g w : E) (γ β μ : ℝ) (hβ : 0 ≤ β)
    (hw : β ≠ 0 → energyNorm Minv w = 1)
    (hgrad : M (Q (Pi.single 0 γ)) = g)
    (hrel : ∀ y : Fin (n + 1) → ℝ,
      H (Q y) = M (Q (T *ᵥ y)) + (β * y (Fin.last n)) • w)
    (y : Fin (n + 1) → ℝ)
    (hsolve : (T + μ • 1) *ᵥ y = -(Pi.single 0 γ : Fin (n + 1) → ℝ)) :
    H (Q y) + μ • M (Q y) + g = (β * y (Fin.last n)) • w ∧
      energyNorm Minv (H (Q y) + μ • M (Q y) + g) = β * |y (Fin.last n)| := by
  have hsys : T *ᵥ y + μ • y = -(Pi.single 0 γ : Fin (n + 1) → ℝ) := by
    simpa only [add_mulVec, smul_mulVec, one_mulVec] using hsolve
  have hres : H (Q y) + μ • M (Q y) + g = (β * y (Fin.last n)) • w := calc
    _ = M (Q (T *ᵥ y + μ • y)) + g + (β * y (Fin.last n)) • w := by
      rw [hrel, map_add, map_smul, map_add, map_smul]
      abel
    _ = _ := by rw [hsys, map_neg, map_neg, hgrad]; abel
  refine ⟨hres, ?_⟩
  rw [hres]
  by_cases hb : β = 0
  · simp [hb, energyNorm]
  · rw [← WithEnergy.norm_equiv Minv hMinv, map_smul, norm_smul,
      WithEnergy.norm_equiv, hw hb, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ]

/-- **Lemma 7.5.11** of [conn2000trust]. Let $T \in \mathbb{R}^{(n+1) \times (n+1)}$ be tridiagonal
with $T_{i, i+1} \neq 0$ for all $i < n$, with indices from $0$. If $Tv = \theta v$ and
$v \neq 0$, then $v_0 \neq 0$.

**Generalization.** The book assumes a symmetric tridiagonal matrix with nonzero off-diagonal
entries. Only the superdiagonal entries enter the argument that $v_i = 0$ and the preceding
components being zero force $v_{i+1} = 0$.

**Generalization.** For the first component of an eigenvector to be nonzero, a tridiagonal matrix
with nonzero superdiagonal suffices. The lower diagonal need not be nonzero.
-/
theorem lemma_7_5_11 {n : ℕ} {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hT : T.IsTridiagonal) (hsup : ∀ i : Fin n, T i.castSucc i.succ ≠ 0) {θ : ℝ}
    {v : Fin (n + 1) → ℝ} (hv : T *ᵥ v = θ • v) (hv₀ : v ≠ 0) :
    v 0 ≠ 0 :=
  hT.apply_zero_ne_zero_of_superdiag_ne_zero
    (fun i hi => hsup ⟨i, by omega⟩) hv hv₀ (Nat.succ_pos _)

/-- **Theorem 7.5.12** of [conn2000trust]. Let $T \in \mathbb{R}^{(n+1) \times (n+1)}$ be symmetric
and unreduced upper Hessenberg, that is, an irreducible symmetric tridiagonal matrix, and let
$\gamma \neq 0$. If $Tv = \theta v$ and $v \neq 0$, then
$$(\gamma e_1)^T v \neq 0.$$

**Reading.** The source states that the hard case cannot occur for the reduced subproblem with
gradient $\gamma e_1$. The statement here is the nonorthogonality of every eigenvector of $T$ to
$\gamma e_1$, which includes the eigenvectors for the smallest eigenvalue.

The Lanczos starting coefficient $\gamma$ is nonzero when the starting gradient is nonzero.

**Reading.** The no-hard-case conclusion is stated as nonorthogonality of every eigenvector to the
gradient, first in the reduced coordinates and then in the full space through an explicit full basis
and pencil recurrence. The nonzero initial gradient factor is explicit.
-/
theorem theorem_7_5_12 {n : ℕ} {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hT : T.IsUnreducedUpperHessenberg) (hS : T.IsSymm) {γ : ℝ} (hγ : γ ≠ 0)
    {θ : ℝ} {v : Fin (n + 1) → ℝ} (hv : T *ᵥ v = θ • v) (hv₀ : v ≠ 0) :
    (Pi.single (0 : Fin (n + 1)) γ) ⬝ᵥ v ≠ 0 := by
  have hfirst : v 0 ≠ 0 :=
    hT.apply_zero_ne_zero_of_isSymm hS hv hv₀ (Nat.succ_pos _)
  rw [single_dotProduct]
  exact mul_ne_zero hγ hfirst

/-- **Corollary 7.5.13** of [conn2000trust]. Let $E$ be a real inner product space, let $H$ and $M$
be linear operators on $E$ with $M$ injective, let $Q : \mathbb{R}^{n+1} \to E$ be a linear
isomorphism, and let $T \in \mathbb{R}^{(n+1) \times (n+1)}$ be symmetric and unreduced upper
Hessenberg with $H Q y = M Q T y$ for all $y$. Let $g \in E$ and $\gamma \neq 0$ satisfy
$\langle g, Q y \rangle = \gamma y_0$ for all $y$. If $Hv = \theta M v$ and $v \neq 0$, then
$\langle g, v \rangle \neq 0$.

An irreducible full Lanczos tridiagonal thus rules out the hard case in the original problem: no
nonzero generalized eigenvector of $(H, M)$ is orthogonal to $g$.

**Reading.** The no-hard-case conclusion is stated as nonorthogonality of every eigenvector to the
gradient, first in the reduced coordinates and then in the full space through an explicit full basis
and pencil recurrence. The nonzero initial gradient factor is explicit.
-/
theorem corollary_7_5_13 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (H M : E →ₗ[ℝ] E) (hM : Function.Injective M)
    (Q : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] E) {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hT : T.IsUnreducedUpperHessenberg) (hS : T.IsSymm)
    (hrel : ∀ y : Fin (n + 1) → ℝ, H (Q y) = M (Q (T *ᵥ y)))
    {g : E} {γ : ℝ} (hγ : γ ≠ 0)
    (hgrad : ∀ y : Fin (n + 1) → ℝ, inner ℝ g (Q y) = (Pi.single 0 γ) ⬝ᵥ y)
    {θ : ℝ} {v : E} (hv : H v = θ • M v) (hv₀ : v ≠ 0) :
    inner ℝ g v ≠ 0 := by
  obtain ⟨y, rfl⟩ := Q.surjective v
  have hy : T *ᵥ y = θ • y := by
    apply Q.injective
    apply hM
    rwa [← hrel, map_smul, map_smul]
  rw [hgrad]
  exact theorem_7_5_12 hT hS hγ hy (fun hz => hv₀ (by simp [hz]))

/-- **Theorem 7.5.14** of [conn2000trust]. Let $T \in \mathbb{R}^{(n+1) \times (n+1)}$ be symmetric
and unreduced upper Hessenberg, let $\gamma \neq 0$ and $\mu \in \mathbb{R}$, and let
$h \in \mathbb{R}^{n+1}$ satisfy $(T + \mu I) h = -\gamma e_1$. If $T + \mu I$ is positive
semidefinite, then it is positive definite.

**Reading.** The shifted system has an explicitly nonzero first right-hand-side entry. In the
last-component theorem, reducibility is expressed as the existence of a zero subdiagonal link.
-/
theorem theorem_7_5_14 {n : ℕ} {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hT : T.IsUnreducedUpperHessenberg) (hS : T.IsSymm) {γ μ : ℝ} (hγ : γ ≠ 0)
    {h : Fin (n + 1) → ℝ}
    (hh : (T + μ • 1) *ᵥ h = Pi.single 0 (-γ))
    (hpos : (T + μ • 1).PosSemidef) :
    (T + μ • 1).PosDef := by
  let A := T + μ • 1
  have hsymm : A.IsSymm := isHermitian_iff_isSymm.mp hpos.isHermitian
  have hker (v : Fin (n + 1) → ℝ) (hv : A *ᵥ v = 0) : v = 0 := by
    by_contra hv₀
    have hev : T *ᵥ v = (-μ) • v := by
      have heq : T *ᵥ v + μ • v = 0 := by
        simpa only [A, add_mulVec, smul_mulVec, one_mulVec] using hv
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact heq
    have hdot := dotProduct_transpose_mulVec A h v
    rw [hsymm.eq, hv, hh, dotProduct_zero, dotProduct_single] at hdot
    have hfirst := hT.apply_zero_ne_zero_of_isSymm hS hev hv₀ (Nat.succ_pos _)
    exact (mul_ne_zero hfirst (neg_ne_zero.mpr hγ)) hdot.symm
  refine (hpos.posDef_iff_mulVec_injective).mpr fun u v huv => sub_eq_zero.mp ?_
  exact hker (u - v) (by rw [mulVec_sub, huv, sub_self])

/-- **Theorem 7.5.15** of [conn2000trust]. Let $T \in \mathbb{R}^{(n+1) \times (n+1)}$ be
tridiagonal, with indices from $0$, let $\gamma \neq 0$ and $\mu \in \mathbb{R}$, and let
$h \in \mathbb{R}^{n+1}$ satisfy $(T + \mu I) h = -\gamma e_1$. If $h_n = 0$, then
$T_{i+1, i} = 0$ for some $i < n$.

For a symmetric $T$ this means that $T$ is reducible.

**Reading.** The shifted system has an explicitly nonzero first right-hand-side entry. In the
last-component theorem, reducibility is expressed as the existence of a zero subdiagonal link.
-/
theorem theorem_7_5_15 {n : ℕ} {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : T.IsTridiagonal) {γ μ : ℝ} (hγ : γ ≠ 0) {h : Fin (n + 1) → ℝ}
    (hh : (T + μ • 1) *ᵥ h = Pi.single 0 (-γ)) (hlast : h (Fin.last n) = 0) :
    ∃ i : Fin n, T i.succ i.castSucc = 0 := by
  by_contra! hsub
  have hT : T.IsUnreducedUpperHessenberg := (isUnreducedUpperHessenberg_iff_fin.2
    ⟨htri.isUpperHessenberg, fun i hi => hsub ⟨i, by omega⟩⟩)
  let A := T + μ • 1
  have hoff {i j : Fin (n + 1)} (hij : i ≠ j) : A i j = T i j := by
    simp [A, one_apply_ne hij]
  have hbackward : ∀ j (hj : j ≤ n), h ⟨n - j, by omega⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      cases j with
      | zero => simpa [Fin.last] using hlast
      | succ j =>
        let row : Fin (n + 1) := ⟨n - j, by omega⟩
        let col : Fin (n + 1) := ⟨n - (j + 1), by omega⟩
        have hr : 0 < (row : ℕ) := by dsimp [row]; omega
        have hcr : (col : ℕ) + 1 = (row : ℕ) := by dsimp [row, col]; omega
        have hrc : row ≠ col := fun he => by have := congrArg Fin.val he; omega
        have hrow := congrFun hh row
        change ∑ a, A row a * h a = (Pi.single 0 (-γ) : Fin (n + 1) → ℝ) row at hrow
        have hr₀ : row ≠ 0 := fun he => by have := congrArg Fin.val he; simpa using hr.ne' this
        rw [Pi.single_eq_of_ne hr₀] at hrow
        rw [Finset.sum_eq_single col] at hrow
        · have hne : T row col ≠ 0 := by
            have he : row = ⟨(col : ℕ) + 1, by omega⟩ := Fin.ext hcr.symm
            rw [he]
            exact (isUnreducedUpperHessenberg_iff_fin.1 hT).2 (col : ℕ) (by omega)
          exact (mul_eq_zero.mp hrow).resolve_left (by simpa [hoff hrc] using hne)
        · intro a _ hac
          rcases lt_or_gt_of_ne (fun he => hac (Fin.ext he)) with hal | hla
          · have har : a ≠ row := fun he => by have := congrArg Fin.val he; omega
            rw [hoff har.symm, htri row a (Or.inl ⟨col, Fin.lt_def.2 hal,
              Fin.lt_def.2 (by omega)⟩), zero_mul]
          · have hz := ih (n - (a : ℕ)) (by dsimp [col] at hla; omega) (by omega)
            have he : (⟨n - (n - (a : ℕ)), by omega⟩ : Fin (n + 1)) = a :=
              Fin.ext (by simp; omega)
            rw [he] at hz
            rw [hz, mul_zero]
        · simp
  have hzero : h = 0 := by
    funext a
    change h a = 0
    have hz := hbackward (n - (a : ℕ)) (by omega)
    have he : (⟨n - (n - (a : ℕ)), by omega⟩ : Fin (n + 1)) = a :=
      Fin.ext (by simp; omega)
    rwa [he] at hz
  have hfirst := congrFun hh (0 : Fin (n + 1))
  simp [hzero, hγ] at hfirst

/-- **Theorem 7.5.16** of [conn2000trust]. Let $E$ be a finite-dimensional real inner product space,
let $H$ be symmetric on $E$ with least eigenvalue $\lambda_1$, and let $g \in E$. Assume a
Lanczos breakdown $\beta_n = 0$ for $H$ and $g$, and the easy case: some $v$ with
$Hv = \lambda_1 v$ satisfies $\langle v, g \rangle \neq 0$. Let $\Delta > 0$, and let $s$ in the
Krylov subspace $\mathcal{K}_{n+1} = \operatorname{span}\{g, Hg, \dots, H^n g\}$ with
$\|s\| \le \Delta$ minimize $m(s) = \langle g, s \rangle + \frac{1}{2} \langle s, H s \rangle$
on $\mathcal{K}_{n+1} \cap \{\|s\| \le \Delta\}$. Then $s$ minimizes $m$ on the whole ball
$\|s\| \le \Delta$.

**Reading.** For a preconditioned problem, the space $E$ carries the preconditioner inner
product, $H$ stands for the preconditioned Hessian and $g$ for the preconditioned gradient.

The coefficient $\beta_n$ is `Lanczos.beta H g n`. The least eigenvalue $\lambda_1$ is
`Subproblem.leftmost hH`.

**Reading.** The preconditioner is absorbed into the ambient inner product. The easy case gives full
optimality from a reduced minimizer at breakdown and a nonorthogonal leftmost eigenvector. The two
hard-case alternatives use an invariant first subspace and an orthogonal eigenvector at the global
threshold instead of a specific block-tridiagonal matrix representation.
-/
theorem theorem_7_5_16 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {g : E} {n : ℕ} (hbreak : Lanczos.beta (H : E →ₗ[ℝ] E) g n = 0)
    (heasy : ∃ v, H v = Subproblem.leftmost hH • v ∧ inner ℝ v g ≠ 0)
    {Δ : ℝ} (hΔ : 0 < Δ) {s : E} (hsΔ : ‖s‖ ≤ Δ)
    (hs : s ∈ Krylov.subspace (H : E →ₗ[ℝ] E) g (n + 1))
    (hmin : IsMinOn (Subproblem.quadModel g H)
      ((Krylov.subspace (H : E →ₗ[ℝ] E) g (n + 1) : Set E) ∩ Metric.closedBall 0 Δ) s) :
    IsMinOn (Subproblem.quadModel g H) (Metric.closedBall 0 Δ) s := by
  have hgrade := (Lanczos.beta_eq_zero_iff g n).mp hbreak
  apply Subproblem.isMinOn_closedBall_of_isMinOn_invariant_subspace hH _
    (Subproblem.mem_krylov H g (Nat.succ_pos n)) heasy hΔ hs hsΔ hmin
  rw [Krylov.subspace_eq_of_grade_le _ _ hgrade]
  exact Krylov.subspace_grade_mem_invtSubmodule _ _

/-- **Theorem 7.5.17** of [conn2000trust], in the preconditioner inner product. Let $E$ be a
finite-dimensional real inner product space, let $H$ be symmetric on $E$ with least eigenvalue
$\lambda_1$, let $V \subseteq E$ be a subspace with $HV \subseteq V$, let $g \in E$ and
$\Delta \in \mathbb{R}$, and let $\theta = -\lambda_1$. Let $s \in V$ with $\|s\| \le \Delta$
and $\mu \ge 0$ satisfy $(H + \mu I) s = -g$ and $\mu (\|s\| - \Delta) = 0$, and assume
$\langle (H + \mu I) x, x \rangle > 0$ for every nonzero $x \in V$. Let $v \in V^\perp$ be
nonzero with $Hv = -\theta v$. Then:
* if $\theta \le \mu$, then $s$ minimizes $m(s) = \langle g, s \rangle + \frac{1}{2} \langle s,
  H s \rangle$ on the ball $\|s\| \le \Delta$;
* if $\mu < \theta$, then there is a unique $y \in V$ with $(H + \theta I) y = -g$, and there is
  $\alpha \in \mathbb{R}$ with $\|y\|^2 + \alpha^2 \|v\|^2 = \Delta^2$ such that $y + \alpha v$
  minimizes $m$ on the ball $\|s\| \le \Delta$.

The subspace $V$ is the image of the first Lanczos block, and $v$ is the lift of a leftmost
eigenvector of the final block. If the multiplier of the first block reaches the global
threshold $\theta$, its step solves the full problem. Otherwise the threshold system on the
first block has a unique solution, and a correction along the orthogonal eigenvector takes it to
the boundary.

**Reading.** The preconditioner is absorbed into the ambient inner product. The easy case gives full
optimality from a reduced minimizer at breakdown and a nonorthogonal leftmost eigenvector. The two
hard-case alternatives use an invariant first subspace and an orthogonal eigenvector at the global
threshold instead of a specific block-tridiagonal matrix representation.
-/
theorem theorem_7_5_17 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (V : Submodule ℝ E) (hV : ∀ x ∈ V, H x ∈ V)
    {g s v : E} {Δ μ θ : ℝ}
    (hsV : s ∈ V) (hsΔ : ‖s‖ ≤ Δ) (hμ : 0 ≤ μ)
    (hs : (H + μ • (1 : E →L[ℝ] E)) s = -g) (hc : μ * (‖s‖ - Δ) = 0)
    (hfirst : ∀ x ∈ V, x ≠ 0 → 0 < inner ℝ ((H + μ • (1 : E →L[ℝ] E)) x) x)
    (hθ : θ = -Subproblem.leftmost hH)
    (hv : H v = (-θ) • v) (hv₀ : v ≠ 0) (hvV : v ∈ Vᗮ) :
    (θ ≤ μ → IsMinOn (Subproblem.quadModel g H) (Metric.closedBall 0 Δ) s) ∧
    (μ < θ → ∃ y ∈ V, (H + θ • (1 : E →L[ℝ] E)) y = -g ∧
      (∀ z ∈ V, (H + θ • (1 : E →L[ℝ] E)) z = -g → z = y) ∧
      ∃ α : ℝ, ‖y‖ ^ 2 + α ^ 2 * ‖v‖ ^ 2 = Δ ^ 2 ∧
        IsMinOn (Subproblem.quadModel g H) (Metric.closedBall 0 Δ) (y + α • v)) := by
  open scoped RealInnerProductSpace in
  constructor
  · intro h
    have hpos : ((H + μ • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsPositive :=
      Subproblem.isPositive_add_smul_of_le (hH := hH) (hθ ▸ h)
    exact (⟨hμ, hs, hpos, hc⟩ : Subproblem.IsTrustRegionMultiplier g H Δ s μ).isMinOn hH
  · intro h
    let A := H + θ • (1 : E →L[ℝ] E)
    let B := H + μ • (1 : E →L[ℝ] E)
    have hA (x : E) : A x = B x + (θ - μ) • x := by
      change H x + θ • x = H x + μ • x + (θ - μ) • x
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have hAV (x : E) (hx : x ∈ V) : A x ∈ V := by
      change H x + θ • x ∈ V
      exact V.add_mem (hV x hx) (V.smul_mem _ hx)
    have hrhs : -g ∈ V := by
      rw [← hs]
      exact V.add_mem (hV s hsV) (V.smul_mem _ hsV)
    let C : V →ₗ[ℝ] V :=
      (((A : E →ₗ[ℝ] E).comp V.subtype).codRestrict V fun x => hAV x x.property)
    have hker (x : V) (hx : C x = 0) : x = 0 := by
      by_contra hn
      have hx₀ : (x : E) ≠ 0 := fun he => hn (Subtype.ext he)
      have he : A (x : E) = 0 := congrArg Subtype.val hx
      rw [hA] at he
      have hpos := hfirst x x.property hx₀
      have hin := congrArg (fun z : E => inner ℝ z (x : E)) he
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hin
      linarith [mul_nonneg (sub_nonneg.mpr h.le) (real_inner_self_nonneg (x := (x : E)))]
    have hinj : Function.Injective C := by
      intro x z he
      apply sub_eq_zero.mp
      apply hker
      rw [map_sub, he, sub_self]
    obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨-g, hrhs⟩
    have hys : A (y : E) = -g := congrArg Subtype.val hy
    have hdiff : B (s - (y : E)) = (θ - μ) • (y : E) := by
      have hys' := hys
      rw [hA] at hys'
      rw [map_sub, show B s = -g from hs, ← hys', add_sub_cancel_left]
    have hcross : 0 ≤ inner ℝ (y : E) (s - (y : E)) := by
      have hpos : 0 ≤ inner ℝ (B (s - (y : E))) (s - (y : E)) := by
        by_cases hz : s - (y : E) = 0
        · simp [hz]
        · exact (hfirst _ (V.sub_mem hsV y.property) hz).le
      rw [hdiff, real_inner_smul_left] at hpos
      exact nonneg_of_mul_nonneg_right hpos (sub_pos.mpr h)
    have hyΔ : ‖(y : E)‖ ≤ Δ := by
      have hsq := norm_add_sq_real (y : E) (s - (y : E))
      rw [add_comm (y : E), sub_add_cancel] at hsq
      have hle : ‖(y : E)‖ ^ 2 ≤ ‖s‖ ^ 2 := by
        linarith [sq_nonneg ‖s - (y : E)‖]
      exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hle).trans hsΔ
    have hort : inner ℝ (y : E) v = 0 := hvV y y.property
    have hΔ : 0 ≤ Δ := (norm_nonneg _).trans hsΔ
    obtain ⟨α, hα, -⟩ := Subproblem.exists_norm_particular_add_smul_eq hort hv₀
      (pow_le_pow_left₀ (norm_nonneg _) hyΔ 2)
    have hnorm := (pow_left_inj₀ (norm_nonneg _) hΔ two_ne_zero).mp hα
    have hαsq := norm_add_sq_real (y : E) (α • v)
    rw [hα, inner_smul_right, hort, mul_zero, mul_zero, add_zero,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hαsq
    have hvker : A v = 0 := by
      change H v + θ • v = 0
      rw [hv, neg_smul, neg_add_cancel]
    refine ⟨y, y.property, hys, ?_, α, hαsq.symm, ?_⟩
    · intro z hz hzs
      exact congrArg Subtype.val (hinj (show C ⟨z, hz⟩ = C y from Subtype.ext (hzs.trans hys.symm)))
    · have hpos : (A : E →ₗ[ℝ] E).IsPositive :=
        Subproblem.isPositive_add_smul_of_le (hH := hH) hθ.ge
      have hshift : A ((y : E) + α • v) = -g := by
        rw [map_add, map_smul, hys, hvker, smul_zero, add_zero]
      exact (⟨hμ.trans h.le, hshift, hpos, by rw [hnorm, sub_self, mul_zero]⟩ :
        Subproblem.IsTrustRegionMultiplier g H Δ ((y : E) + α • v) θ).isMinOn hH

end ConnGouldToint.Chapter07
