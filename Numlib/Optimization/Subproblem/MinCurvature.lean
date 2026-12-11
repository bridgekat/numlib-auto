/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MinCurvature
import Numlib.Optimization.Subproblem.Secular

/-!
# The least curvature of a symmetric form and the leftmost eigenvalue

Let $E$ be a real inner product space and let $H : E \to E$ be a continuous linear operator. If a
continuous bilinear form $A$ on $E$ satisfies $A[v, w] = \langle v, H w \rangle$ and $E$ is
finite-dimensional with $H$ symmetric, then its least curvature
$\lambda_{\min}[A] = \inf_{\|d\| = 1} A[d, d]$ (the definition `minCurvature` of
`Numlib.Analysis.InnerProductSpace.MinCurvature`) equals the leftmost eigenvalue $\lambda_1$ of $H$
(the definition `Subproblem.leftmost`), which the trust-region subproblem theory uses. This is the
setting of Section A.5 of [cartis2022evaluation]. On the zero space both numbers are $0$.

The file also defines the least Rayleigh quotient of $H$ on a subspace $K$,
$$\lambda_{\min}(H|_K) = \inf_{d \in K,\ \|d\| = 1} \langle d, H d\rangle,$$
as in (4.8) and Corollary 5.4 of [cartis2011adaptiveII]. For symmetric $H$ on a finite-dimensional
$E$ it is $\lambda_{\min}(Q^T H Q)$ for a matrix $Q$ whose columns form an orthonormal basis of
$K$ (`Subproblem.leftmostOn_eq_leftmost`).

## Main definitions

* `Subproblem.leftmostOn`: the least Rayleigh quotient $\lambda_{\min}(H|_K)$.

## Main results

* `minCurvature_eq_leftmost`: if $A[v, w] = \langle v, H w \rangle$ with $H$ symmetric, then
  $\lambda_{\min}[A] = \lambda_1(H)$.
* `Subproblem.leftmostOn_eq_iInf`: $\lambda_{\min}(H|_K)$ is the infimum of
  $\langle d, H d\rangle$ over the unit vectors of $K$.
* `Subproblem.leftmostOn_mul_norm_sq_le`: $\lambda_{\min}(H|_K)\|d\|^2 \le \langle d, H d\rangle$
  for $d \in K$.
* `Subproblem.le_leftmostOn_iff`, `Subproblem.le_leftmostOn`: lower bounds on
  $\lambda_{\min}(H|_K)$ from lower bounds on the quadratic form.
* `Subproblem.abs_leftmostOn_sub_le`: Weyl's bound
  $|\lambda_{\min}(H|_K) - \lambda_{\min}(B|_K)| \le \|H - B\|$, which is (5.35) of
  [cartis2011adaptiveII].

## Implementation notes

* `Subproblem.leftmostOn H K` is `minCurvatureOn` of the bilinear form
  `innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, H]`, whose values are computed
  by `Subproblem.innerForm_compContinuousLinearMap_apply_vec` and
  `Subproblem.innerForm_compContinuousLinearMap_apply_diag`.
* The identification of $\lambda_{\min}(H|_K)$ with the leftmost eigenvalue of the compression of
  $H$ to $K$ is `Subproblem.leftmostOn_eq_leftmost` in
  `Numlib.Optimization.Subproblem.SubspaceMinimizer`, where the compression is available.
-/

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let $E$ be a finite-dimensional real inner product space, let $A$ be a continuous bilinear form
on $E$, and let $H : E \to E$ be a symmetric continuous linear operator with
$A[v, w] = \langle v, H w \rangle$ for all $v, w \in E$. Then the least curvature of $A$ equals
the leftmost eigenvalue of $H$:
$$\lambda_{\min}[A] = \lambda_1(H).$$

This links the least curvature of Section A.5 of [cartis2022evaluation] to the spectral theory
of the trust-region subproblem. The form $A$ is a `ContinuousMultilinearMap` on `Fin 2`, applied
to `![v, w]`. The least curvature is `minCurvature A` and the leftmost eigenvalue is
`Subproblem.leftmost hH`. Both are $0$ when $E$ is the zero space, so the identity also holds
there. -/
theorem minCurvature_eq_leftmost {A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ}
    {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hAH : ∀ v w, A ![v, w] = ⟪v, H w⟫) :
    minCurvature A = Subproblem.leftmost hH :=
  minCurvature_eq_iInf_eigenvalues hH rfl hAH

namespace Subproblem

section LeftmostOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **least Rayleigh quotient** of an operator $H$ on a subspace $K$,
$$\lambda_{\min}(H|_K) = \inf_{d \in K,\ \|d\| = 1} \langle d, H d\rangle,$$
defined as the least curvature on $K$ (`minCurvatureOn`) of the bilinear form
$(v, w) \mapsto \langle v, Hw\rangle$. On $K = 0$ the value is $0$.

For symmetric $H$ on a finite-dimensional $E$, it is $\lambda_{\min}(Q^T H Q)$ for every matrix
$Q$ whose columns form an orthonormal basis of $K$, that is, the leftmost eigenvalue of the
compression of $H$ to $K$ (`Subproblem.leftmostOn_eq_leftmost`). -/
noncomputable def leftmostOn (H : E →L[ℝ] E) (K : Submodule ℝ E) : ℝ :=
  minCurvatureOn (innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, H]) K

/-- The defining formula: $\lambda_{\min}(H|_K)$ is the least curvature on $K$ of the bilinear form
$(v, w) \mapsto \langle v, H w \rangle$. -/
theorem leftmostOn_def (H : E →L[ℝ] E) (K : Submodule ℝ E) :
    leftmostOn H K =
      minCurvatureOn (innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, H]) K :=
  rfl

/-- The bilinear form $(v, w) \mapsto \langle v, H w \rangle$ that defines
`Subproblem.leftmostOn` takes the value $\langle v, H w \rangle$ at the pair $(v, w)$. -/
theorem innerForm_compContinuousLinearMap_apply_vec (H : E →L[ℝ] E) (v w : E) :
    innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, H] ![v, w] = ⟪v, H w⟫ := by
  simp

/-- On the diagonal, the bilinear form $(v, w) \mapsto \langle v, H w \rangle$ that defines
`Subproblem.leftmostOn` is the quadratic form $d \mapsto \langle d, H d \rangle$. -/
theorem innerForm_compContinuousLinearMap_apply_diag (H : E →L[ℝ] E) (d : E) :
    innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, H] (fun _ => d) =
      ⟪d, H d⟫ := by
  simp

/-- The least Rayleigh quotient on $K$ is the infimum of $\langle d, H d \rangle$ over the unit
vectors $d$ of $K$:
$$\lambda_{\min}(H|_K) = \inf_{d \in K,\ \|d\| = 1} \langle d, H d\rangle.$$
The infimum is over the unit sphere of $K$ and is $0$ for $K = 0$. -/
theorem leftmostOn_eq_iInf (H : E →L[ℝ] E) (K : Submodule ℝ E) :
    leftmostOn H K = ⨅ d : Metric.sphere (0 : K) 1, ⟪(d : E), H d⟫ := by
  rw [leftmostOn_def, minCurvatureOn_def, minCurvature_def]
  simp

variable {H : E →L[ℝ] E} {K : Submodule ℝ E}

/-- The **Rayleigh bound on a subspace**: for every $d \in K$,
$$\lambda_{\min}(H|_K) \|d\|^2 \le \langle d, H d \rangle.$$
-/
theorem leftmostOn_mul_norm_sq_le {d : E} (hd : d ∈ K) : leftmostOn H K * ‖d‖ ^ 2 ≤ ⟪d, H d⟫ := by
  simpa [leftmostOn] using minCurvatureOn_mul_norm_sq_le
    (A := innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, H]) hd

/-- Let $K$ be a nonzero subspace and $c \in \mathbb{R}$. Then $c \le \lambda_{\min}(H|_K)$ if and
only if $c \|d\|^2 \le \langle d, H d \rangle$ for all $d \in K$. -/
theorem le_leftmostOn_iff [Nontrivial K] {c : ℝ} :
    c ≤ leftmostOn H K ↔ ∀ d ∈ K, c * ‖d‖ ^ 2 ≤ ⟪d, H d⟫ := by
  simp [leftmostOn, le_minCurvatureOn_iff]

/-- If $c \le 0$ and $c \|d\|^2 \le \langle d, H d \rangle$ for all $d \in K$, then
$c \le \lambda_{\min}(H|_K)$. The hypothesis $c \le 0$ covers the case $K = 0$, where
$\lambda_{\min}(H|_K) = 0$. -/
theorem le_leftmostOn {c : ℝ} (hc : c ≤ 0) (h : ∀ d ∈ K, c * ‖d‖ ^ 2 ≤ ⟪d, H d⟫) :
    c ≤ leftmostOn H K :=
  le_minCurvatureOn hc (by simpa using h)

/-- On the zero subspace, $\lambda_{\min}(H|_K) = 0$. -/
theorem leftmostOn_of_subsingleton [Subsingleton K] : leftmostOn H K = 0 :=
  minCurvature_of_subsingleton _

/-- For continuous linear operators $H, B$ on $E$, the difference of the bilinear forms
$(v, w) \mapsto \langle v, H w \rangle$ and $(v, w) \mapsto \langle v, B w \rangle$ has norm at
most $\|H - B\|$. -/
theorem norm_innerForm_compContinuousLinearMap_sub_le (H B : E →L[ℝ] E) :
    ‖innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, H] -
      innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, B]‖ ≤ ‖H - B‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
  simp only [sub_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, innerForm_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.id_apply, Real.norm_eq_abs]
  rw [← inner_sub_right, ← sub_apply]
  calc |⟪m 0, (H - B) (m 1)⟫| ≤ ‖m 0‖ * ‖(H - B) (m 1)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖m 0‖ * (‖H - B‖ * ‖m 1‖) := by gcongr; exact (H - B).le_opNorm _
    _ = ‖H - B‖ * (‖m 0‖ * ‖m 1‖) := by ring

/-- **Weyl's bound on a subspace.** For continuous linear operators $H, B$ on $E$ and a subspace
$K$,
$$|\lambda_{\min}(H|_K) - \lambda_{\min}(B|_K)| \le \|H - B\|.$$
This is (5.35) of [cartis2011adaptiveII], which cites Corollary 8.1.6 of Golub and Van Loan for
the compressions $Q^T H Q$ and $Q^T B Q$, with the constant $1$ in place of $\sqrt n$: for a
matrix $Q$ with orthonormal columns, $\|Q^T (H - B) Q\| \le \|H - B\|$. -/
theorem abs_leftmostOn_sub_le (H B : E →L[ℝ] E) (K : Submodule ℝ E) :
    |leftmostOn H K - leftmostOn B K| ≤ ‖H - B‖ := by
  rw [leftmostOn_def, leftmostOn_def]
  exact abs_minCurvatureOn_sub_le.trans (norm_innerForm_compContinuousLinearMap_sub_le H B)

end LeftmostOn

end Subproblem
