/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.Analysis.Matrix.PositiveCone
import Numlib.Optimization.InteriorPoint.MatrixGradientCentering
import NumlibSurface.Texts.Ye.Chapter01.Section03
import NumlibSurface.Texts.Ye.Chapter04.Section04
import Numlib.Analysis.Matrix.Function.LogDetPerturbation

/-!
# Ye, Section 8.3: Positive semidefinite programming

The primal and primal-dual potentials for semidefinite programming use the logarithm
of the determinant as a barrier. The quadratic remainder bound for this term uses
the spectral and Frobenius norms of symmetric matrices [ye1997interior].

## Main definitions

* `Ye.semidefinitePrimalPotential`: the objective gap logarithm with the log-det barrier.
* `Ye.semidefinitePrimalDualPotential`: the duality gap logarithm with the combined barriers.
* `Ye.semidefinitePrimalGradient`: the trace-pairing derivative of the primal potential.
* `Ye.semidefiniteDualPotentialTrial`: the candidate dual multiplier and slack.
* `Ye.semidefiniteScaledConstraint` and `Ye.semidefiniteScaledGram`: scaled constraint data.
* `Ye.semidefiniteProjectedGradient`: the scaled projected gradient for that trial.
* `Ye.semidefinitePrimalPotentialStep`: the normalized trial along the projected gradient.

## Main results

* Lemma 8.11, `Ye.lemma_8_11`: trace bounds for the log determinant of $I+X$.
* Corollary 8.12, `Ye.corollary_8_12`: the primal potential bound after a scaled perturbation.
* `Ye.semidefiniteProjectedGradient_eq_projection`: the scaled projection identities.
* `Ye.semidefinitePrimalPotentialStep_preserves`: preservation of the affine constraints and
  the exact linear potential change.
* Lemma 8.13, `Ye.lemma_8_13`: the positivity, proximity, and gap bounds for the dual trial.
* `Ye.semidefinitePrimalPotentialStep_minimizes`: the minimizer on the affine Frobenius ball.
* Theorem 8.14, `Ye.theorem_8_14`: a uniform decrease by either prescribed trial.
* Algorithm 8.2, `Ye.algorithm_8_2`: exact dual and primal line searches.
* Corollary 8.15, `Ye.corollary_8_15`: an iteration bound including initial barrier excess.
* Lemma 8.17, `Ye.lemma_8_17`: a lower bound for the ratio of the scaled gradient norms.

## Deviations from the source

* **Corollary 8.12** (reading). The positivity of the two objective gaps, the domain of the
  logarithms, is a hypothesis. See `Ye.corollary_8_12`.
* **Corollary 8.12** (generalization). The perturbed matrix is positive definite, not only
  positive semidefinite. See `Ye.corollary_8_12`.
* **Equations (8.11)–(8.12) and Theorem 8.14** (reading). The scaled Gram matrix is assumed
  invertible, as the inverse in (8.14) requires, and the trial (8.11) takes a zero step when the
  projected gradient vanishes. See `Ye.semidefinitePrimalPotentialStep` and `Ye.theorem_8_14`.
* **Corollary 8.15** (generalization). The bound holds at every strictly feasible start and
  includes the initial barrier excess, which vanishes at the central start assumed in §8.3. See
  `Ye.corollary_8_15`.
* **Lemma 8.17** (reading). The matrix $V$ is positive definite, so that $V^{-1/2}$ is defined.
  See `Ye.lemma_8_17`.
-/

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Section 8.3** of [ye1997interior]. The **primal potential** for a symmetric
matrix $X$ and lower bound $z$ is $(n+\rho)\log(C\bullet X-z)-\log\det X$,
where the trace pairing $C\bullet X$ is written $\operatorname{tr}(CX)$
for symmetric matrices. -/
noncomputable def semidefinitePrimalPotential (C X : Matrix n n ℝ) (z ρ : ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log ((C * X).trace - z) - Real.log X.det

/-- **Section 8.3** of [ye1997interior]. The **primal-dual potential** for symmetric
matrices $X,S$ is $(n+\rho)\log(S\bullet X)-\log\det(XS)$. -/
noncomputable def semidefinitePrimalDualPotential (X S : Matrix n n ℝ) (ρ : ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log (S * X).trace - Real.log (X * S).det

/-- **Lemma 8.11** of [ye1997interior]. Let $X$ be symmetric with spectral norm
$r<1$. Then the log determinant of $I+X$ satisfies
$$\operatorname{tr}(X)\geq\log\det(I+X)\geq
  \operatorname{tr}(X)-\frac{\Vert X\Vert_F^2}{2(1-r)}.$$
The spectral norm is the sup norm of the eigenvalues, and the square of the Frobenius
norm is the sum of their squares. -/
theorem lemma_8_11 {X : Matrix n n ℝ} (hX : X.IsHermitian) (hr : ‖hX.eigenvalues‖ < 1) :
    Real.log (1 + X).det ≤ X.trace ∧
      X.trace - (∑ i, hX.eigenvalues i ^ 2) / (2 * (1 - ‖hX.eigenvalues‖)) ≤
        Real.log (1 + X).det :=
  (Matrix.log_det_one_add_bounds hX hr).symm

open scoped Matrix MatrixOrder

/-- **Section 8.3.1** of [ye1997interior]. At a positive definite primal iterate
$X_0$ whose objective gap $\operatorname{tr}(CX_0)-z$ is positive,
the gradient in the trace pairing is
$(n+\rho)C/(\operatorname{tr}(CX_0)-z)-X_0^{-1}$. -/
noncomputable def semidefinitePrimalGradient (C X₀ : Matrix n n ℝ) (z ρ : ℝ) : Matrix n n ℝ :=
  ((Fintype.card n + ρ) / ((C * X₀).trace - z)) • C - X₀⁻¹

/-- A symmetric perturbation scaled by the inverse square root of a positive definite
matrix is symmetric. -/
theorem semidefiniteScaledStep_isHermitian {X X₀ : Matrix n n ℝ}
    (hX₀ : X₀.PosDef) (hX : X.IsHermitian) :
    ((CFC.sqrt X₀)⁻¹ * (X - X₀) * (CFC.sqrt X₀)⁻¹).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X₀)).isHermitian.scaledPerturbation
    hX hX₀.isHermitian

/-- **Corollary 8.12** of [ye1997interior]. Let $X_0$ be positive definite and
$X,C$ symmetric. Suppose the objective gaps at $X_0$ and $X$ relative to $z$
are positive, and $n+\rho\geq0$. If the scaled perturbation
$D=X_0^{-1/2}(X-X_0)X_0^{-1/2}$ has spectral norm $r<1$, then $X$ is positive definite
and the increase in primal potential is at most
$$\operatorname{tr}\bigl(\nabla\mathcal P(X_0,z)(X-X_0)\bigr)
  +\frac{\sum_i\lambda_i(D)^2}{2(1-r)}.$$

**Reading.** The positivity of the objective gaps at $X_0$ and $X$, the domain of the two
logarithms, is left implicit in the source and is a hypothesis here.

**Generalization.** The source concludes that $X$ is positive semidefinite. The corollary
proves that $X$ is positive definite. -/
theorem corollary_8_12 {C X₀ X : Matrix n n ℝ} (hX₀ : X₀.PosDef)
    (hX : X.IsHermitian) (_hC : C.IsHermitian) {z ρ : ℝ}
    (hcoef : 0 ≤ (Fintype.card n : ℝ) + ρ)
    (hgap₀ : 0 < (C * X₀).trace - z) (hgap : 0 < (C * X).trace - z)
    (hr : ‖(semidefiniteScaledStep_isHermitian hX₀ hX).eigenvalues‖ < 1) :
    X.PosDef ∧
      semidefinitePrimalPotential C X z ρ - semidefinitePrimalPotential C X₀ z ρ ≤
      ((semidefinitePrimalGradient C X₀ z ρ) * (X - X₀)).trace +
        (∑ i, (semidefiniteScaledStep_isHermitian hX₀ hX).eigenvalues i ^ 2) /
          (2 * (1 - ‖(semidefiniteScaledStep_isHermitian hX₀ hX).eigenvalues‖)) := by
  have hR₂ : CFC.sqrt X₀ * CFC.sqrt X₀ = X₀ := by
    simpa only [pow_two] using CFC.sq_sqrt X₀ hX₀.posSemidef.nonneg
  obtain ⟨hPos, hdet⟩ := Matrix.log_det_scaledPerturbation_lower hX₀
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X₀)).isHermitian hR₂ hX hr
  have hgapdiff :
      Real.log ((C * X).trace - z) - Real.log ((C * X₀).trace - z) ≤
        (C * (X - X₀)).trace / ((C * X₀).trace - z) := by
    rw [← Real.log_div hgap.ne' hgap₀.ne']
    calc
      _ ≤ ((C * X).trace - z) / ((C * X₀).trace - z) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hgap hgap₀)
      _ = _ := by
        rw [Matrix.mul_sub, Matrix.trace_sub]
        field_simp [hgap₀.ne']
        ring
  refine ⟨hPos, ?_⟩
  have hlinear := mul_le_mul_of_nonneg_left hgapdiff hcoef
  unfold semidefinitePrimalPotential semidefinitePrimalGradient
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hlinear' : ((Fintype.card n : ℝ) + ρ) *
        ((C * (X - X₀)).trace / ((C * X₀).trace - z)) =
      ((Fintype.card n + ρ) / ((C * X₀).trace - z)) * (C * (X - X₀)).trace := by
    ring
  rw [hlinear'] at hlinear
  nlinarith only [hlinear, hdet]

open Matrix Unitary
open scoped Matrix.Norms.Frobenius

open scoped Matrix.Norms.L2Operator in
private theorem opNorm_conjugate_diagonal (U : unitary (Matrix n n ℝ)) (v : n → ℝ) :
    ‖(Matrix.toEuclideanLin (conjStarAlgAut ℝ _ U (diagonal v))).toContinuousLinearMap‖ =
      ‖v‖ := by
  rw [← Matrix.l2_opNorm_eq_norm_toEuclideanLin, conjStarAlgAut_apply,
    Matrix.l2_opNorm_unitary_mul_mul_unitary U.property _ (Unitary.star_mem U.property),
    Matrix.l2_opNorm_diagonal]

/-- **Lemma 8.17** of [ye1997interior]. Let $V$ be a real positive definite matrix
of size $n\times n$ with $n\geq1$. For
$\rho\geq\sqrt n$, the Frobenius norm of $V^{-1/2}-(n+\rho)V^{1/2}/\operatorname{tr}(V)$
divided by the Euclidean operator norm of $V^{-1/2}$ is at least $\sqrt{3/4}$.

**Reading.** The scaling matrix from Section 8.3.2 is positive definite. This
condition ensures that $V^{-1/2}$ is defined as the inverse of the positive square root. -/
theorem lemma_8_17 [Nonempty n] {V : Matrix n n ℝ} (hV : V.PosDef)
    {ρ : ℝ} (hρ : Real.sqrt (Fintype.card n : ℝ) ≤ ρ) :
    Real.sqrt (3 / 4) ≤
      ‖(CFC.sqrt V)⁻¹ - ((Fintype.card n + ρ) / V.trace) • CFC.sqrt V‖ /
        ‖(Matrix.toEuclideanLin ((CFC.sqrt V)⁻¹)).toContinuousLinearMap‖ := by
  let v := hV.isHermitian.eigenvalues
  let U := hV.isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℝ _ U
  let c : ℝ := (Fintype.card n + ρ) / V.trace
  let a (i : n) : ℝ := Real.sqrt (v i)
  have hv (i : n) : 0 < v i := hV.eigenvalues_pos i
  have ha (i : n) : 0 < a i := Real.sqrt_pos_of_pos (hv i)
  have hroot : CFC.sqrt V = e (diagonal a) := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ V hV.posSemidef.nonneg,
      hV.isHermitian.cfc_eq]
    simp [a, v, e, U, IsHermitian.cfc, Real.coe_sqrt, Real.coe_toNNReal',
      Function.comp_def, max_eq_left (hV.eigenvalues_pos _).le]
  have hinv : (CFC.sqrt V)⁻¹ = e (diagonal fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hroot, ← map_mul, Matrix.diagonal_mul_diagonal]
    have he : (fun i => a i * (a i)⁻¹) = (1 : n → ℝ) :=
      funext fun i => mul_inv_cancel₀ (ha i).ne'
    rw [he]
    change e (diagonal (fun _ => (1 : ℝ))) = 1
    rw [Matrix.diagonal_one, map_one]
  have hdiag : (CFC.sqrt V)⁻¹ - c • CFC.sqrt V =
      e (diagonal (fun i => (a i)⁻¹ - c * a i)) := by
    rw [hinv, hroot, ← map_smul, ← map_sub, ← Matrix.diagonal_smul, ← Matrix.diagonal_sub]
    rfl
  have hnorm : ‖(CFC.sqrt V)⁻¹ - c • CFC.sqrt V‖ =
      ‖(WithLp.toLp 2 (fun i => (a i)⁻¹ - c * a i) : EuclideanSpace ℝ n)‖ := by
    rw [hdiag, conjStarAlgAut_apply,
      Matrix.frobenius_norm_unitary_mul_mul_unitary U.property _ (Unitary.star_mem U.property),
      Matrix.frobenius_norm_diagonal]
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  have hnormInv : ‖(Matrix.toEuclideanLin ((CFC.sqrt V)⁻¹)).toContinuousLinearMap‖ =
      (a i₀)⁻¹ := by
    rw [hinv, opNorm_conjugate_diagonal]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (ha i₀).le)).mpr
      intro i
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha i))]
      exact inv_anti₀ (ha i₀) (Real.sqrt_le_sqrt (hmin i (Finset.mem_univ i)))
    · simpa only [Real.norm_of_nonneg (inv_nonneg.mpr (ha i₀).le)] using
        norm_le_pi_norm (fun i => (a i)⁻¹) i₀
  have hc : c = (Fintype.card n + ρ) / (∑ j, v j) := by
    dsimp [c, v]
    rw [hV.isHermitian.trace_eq_sum_eigenvalues]
    rfl
  have hpoint : (fun i => (a i)⁻¹ - c * a i) = fun i => (1 - c * v i) / a i := by
    funext i
    field_simp [(ha i).ne']
    have hs : a i ^ 2 = v i := Real.sq_sqrt (hv i).le
    linear_combination -c * hs
  change _ ≤ ‖(CFC.sqrt V)⁻¹ - c • CFC.sqrt V‖ / _
  rw [hnorm, hnormInv, hpoint, hc, div_inv_eq_mul, mul_comm]
  have h := lemma_4_12 v hv hρ
  have he : Finset.univ.inf' Finset.univ_nonempty v = v i₀ :=
    le_antisymm (Finset.inf'_le v hi₀) (Finset.le_inf' _ _ hmin)
  rw [he] at h
  exact h

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Section 8.3.1** of [ye1997interior]. The constraint matrix in square-root
coordinates is $A'_i=X^{1/2}A_iX^{1/2}$. -/
noncomputable def semidefiniteScaledConstraint (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (i : m) : Matrix n n ℝ :=
  CFC.sqrt X * P.A i * CFC.sqrt X

/-- **Section 8.3.1** of [ye1997interior]. The Gram matrix of the
scaled constraints has entries $A'_i\bullet A'_j$. -/
noncomputable def semidefiniteScaledGram (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) : Matrix m m ℝ :=
  Matrix.of fun i j => matrixInner (semidefiniteScaledConstraint P X i)
    (semidefiniteScaledConstraint P X j)

/-- **Equations (8.13)–(8.15)** of [ye1997interior]. Let $R=X^{1/2}$,
$A'_i=RA_iR$, and $G_{ij}=A'_i\bullet A'_j$. For the trial at value $z$
the multiplier is $G^{-1}g-(C\bullet X-z)G^{-1}b/(n+\rho)$, where
$g_i=A'_i\bullet RCR$. The trial slack is $C-\sum_i y_i A_i$. -/
noncomputable def semidefiniteDualPotentialTrial (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ : ℝ) : (m → ℝ) × Matrix n n ℝ :=
  let R := CFC.sqrt X
  let A' := semidefiniteScaledConstraint P X
  let G := semidefiniteScaledGram P X
  let g := fun i => matrixInner (A' i) (R * P.C * R)
  let y := G⁻¹ *ᵥ g -
    ((P.primalObjective X - z) / (Fintype.card n + ρ)) • (G⁻¹ *ᵥ P.b)
  (y, P.C - ∑ i, y i • P.A i)

/-- **Equation (8.12)** of [ye1997interior]. The **semidefinite projected gradient**
at a primal matrix $X$, value $z$, and parameter $\rho$ is
$(n+\rho)X^{1/2}S(z)X^{1/2}/(C\bullet X-z)-I$ for the trial slack $S(z)$.

Its interpretation as a projection onto the scaled null space uses an invertible Gram
matrix $G$. -/
noncomputable def semidefiniteProjectedGradient (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ : ℝ) : Matrix n n ℝ :=
  let R := CFC.sqrt X
  ((Fintype.card n + ρ) / (P.primalObjective X - z)) •
    (R * (semidefiniteDualPotentialTrial P X z ρ).2 * R) - 1

private theorem semidefiniteDualPotentialTrial_isHermitian (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ : ℝ) :
    (semidefiniteDualPotentialTrial P X z ρ).2.IsHermitian := by
  let y := (semidefiniteDualPotentialTrial P X z ρ).1
  change (P.C - ∑ i, y i • P.A i).IsHermitian
  rw [Matrix.isHermitian_iff_isSymm]
  apply P.symm_C.sub
  change (∑ i, y i • P.A i)ᵀ = ∑ i, y i • P.A i
  simp only [transpose_sum, transpose_smul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (y i • ·) (P.symm_A i).eq)

/-- **Equation (8.11)** of [ye1997interior]. For $R=X^{1/2}$ and the
projected gradient $Q$, the primal trial is $X-(\alpha/\|Q\|_F)RQR$.

**Reading.** The source divides by $\|Q\|_F$ without treating $Q=0$. Here the trial is $X$
itself when $Q=0$. -/
noncomputable def semidefinitePrimalPotentialStep (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ α : ℝ) : Matrix n n ℝ :=
  let R := CFC.sqrt X
  let Q := semidefiniteProjectedGradient P X z ρ
  X - (α / ‖Q‖) • (R * Q * R)

/-- At step size zero, the primal potential trial (8.11) returns the current iterate. -/
@[simp]
theorem semidefinitePrimalPotentialStep_zero (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ : ℝ) :
    semidefinitePrimalPotentialStep P X z ρ 0 = X := by
  simp [semidefinitePrimalPotentialStep]

/-- The increment in (8.11) is the congruence lift of the normalized
negative projected gradient. -/
theorem semidefinitePrimalPotentialStep_sub (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ α : ℝ) :
    let R := CFC.sqrt X
    let Q := semidefiniteProjectedGradient P X z ρ
    semidefinitePrimalPotentialStep P X z ρ α - X = -(α / ‖Q‖) • (R * Q * R) := by
  dsimp only [semidefinitePrimalPotentialStep]
  rw [neg_smul]
  abel

/-- In the square-root coordinates of (8.11), the primal trial differs from
the identity by the normalized negative projected gradient. -/
theorem semidefinitePrimalPotentialStep_scaled (P : SemidefiniteProgram m n)
    {X : Matrix n n ℝ} (hX : X.PosDef) (z ρ α : ℝ) :
    let R := CFC.sqrt X
    let Q := semidefiniteProjectedGradient P X z ρ
    R⁻¹ * (semidefinitePrimalPotentialStep P X z ρ α - X) * R⁻¹ =
      -(α / ‖Q‖) • Q := by
  let R := CFC.sqrt X
  let Q := semidefiniteProjectedGradient P X z ρ
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hX.isUnit)
  have hRd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRu
  have hcancel : R⁻¹ * (R * Q * R) * R⁻¹ = Q := by
    rw [← Matrix.mul_assoc R⁻¹ (R * Q) R, ← Matrix.mul_assoc R⁻¹ R Q,
      Matrix.nonsing_inv_mul R hRd, Matrix.one_mul, Matrix.mul_nonsing_inv_cancel_right R Q hRd]
  change R⁻¹ * (semidefinitePrimalPotentialStep P X z ρ α - X) * R⁻¹ = -(α / ‖Q‖) • Q
  rw [semidefinitePrimalPotentialStep_sub, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (-(α / ‖Q‖) • ·) hcancel

omit [DecidableEq n] in
private theorem matrixInner_congruence {R : Matrix n n ℝ} (hR : R.IsSymm)
    (T D : Matrix n n ℝ) :
    matrixInner T (R * D * R) = matrixInner (R * T * R) D := by
  simp only [matrixInner, transpose_mul, hR.eq, ← Matrix.mul_assoc]
  rw [trace_mul_cycle, ← Matrix.mul_assoc R Tᵀ R]

omit [DecidableEq m] in
private theorem matrixInner_scaledCombination (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (y : m → ℝ) (i : m) :
    matrixInner (semidefiniteScaledConstraint P X i)
        (∑ j, y j • semidefiniteScaledConstraint P X j) =
      (semidefiniteScaledGram P X *ᵥ y) i := by
  classical
  simp only [matrixInner, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, semidefiniteScaledGram, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

omit [Fintype m] [DecidableEq m] in
private theorem scaledSemidefinitePrimalGradient_eq
    (P : SemidefiniteProgram m n) {X : Matrix n n ℝ} (hX : X.PosDef) (z ρ : ℝ) :
    let R := CFC.sqrt X
    R * semidefinitePrimalGradient P.C X z ρ * R =
      ((Fintype.card n + ρ) / (P.primalObjective X - z)) • (R * P.C * R) - 1 := by
  let R := CFC.sqrt X
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hX.isUnit)
  have hRd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRu
  have hRinv : R * X⁻¹ * R = 1 := by
    rw [← hR₂, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRd,
      Matrix.one_mul, Matrix.nonsing_inv_mul R hRd]
  have hcost : (P.C * X).trace = P.primalObjective X := by
    unfold SemidefiniteProgram.primalObjective matrixInner
    rw [P.symm_C.eq]
  change R * semidefinitePrimalGradient P.C X z ρ * R =
    ((Fintype.card n + ρ) / (P.primalObjective X - z)) • (R * P.C * R) - 1
  unfold semidefinitePrimalGradient
  rw [hcost]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hRinv]

/-- **Section 8.3.1** of [ye1997interior]. For a strictly feasible primal
iterate and an invertible scaled Gram matrix, the projected gradient $Q$ belongs
to the kernel of the scaled constraints. Its residual from the
square-root-scaled primal gradient is orthogonal to every matrix in this
kernel. The nonzero gap and coefficient make the formulas (8.12) and (8.14)
well-defined. -/
theorem semidefiniteProjectedGradient_eq_projection {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} (hx : X ∈ P.primalInterior) {z ρ : ℝ}
    (hgap : P.primalObjective X - z ≠ 0) (hcoef : (Fintype.card n : ℝ) + ρ ≠ 0)
    (hG : IsUnit (semidefiniteScaledGram P X)) :
    let R := CFC.sqrt X
    let W := R * semidefinitePrimalGradient P.C X z ρ * R
    let Q := semidefiniteProjectedGradient P X z ρ
    (∀ i, matrixInner (semidefiniteScaledConstraint P X i) Q = 0) ∧
      ∀ D : Matrix n n ℝ, (∀ i, matrixInner (semidefiniteScaledConstraint P X i) D = 0) →
        matrixInner (W - Q) D = 0 := by
  let R := CFC.sqrt X
  let A' := semidefiniteScaledConstraint P X
  let G := semidefiniteScaledGram P X
  let y := (semidefiniteDualPotentialTrial P X z ρ).1
  let k : ℝ := (Fintype.card n + ρ) / (P.primalObjective X - z)
  let g := fun i => matrixInner (A' i) (R * P.C * R)
  let U := ∑ j, y j • A' j
  let W := R * semidefinitePrimalGradient P.C X z ρ * R
  let Q := semidefiniteProjectedGradient P X z ρ
  have hX : X.PosDef := hx.1
  have hR : R.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.isSymm
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hk : k ≠ 0 := div_ne_zero hcoef hgap
  have hb (i : m) : matrixInner (A' i) 1 = P.b i := by
    rw [show A' i = R * P.A i * R from rfl, ← matrixInner_congruence hR,
      Matrix.mul_one, hR₂]
    exact hx.2 i
  have hGd : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hy : y = G⁻¹ *ᵥ g - k⁻¹ • (G⁻¹ *ᵥ P.b) := by
    change G⁻¹ *ᵥ g -
      ((P.primalObjective X - z) / (Fintype.card n + ρ)) • (G⁻¹ *ᵥ P.b) = _
    rw [show k⁻¹ = (P.primalObjective X - z) / (Fintype.card n + ρ) from inv_div _ _]
  have hnormal : G *ᵥ y = g - k⁻¹ • P.b := by
    rw [hy]
    simp only [mulVec_sub, mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv G hGd,
      Matrix.one_mulVec]
  have hslack : R * (semidefiniteDualPotentialTrial P X z ρ).2 * R =
      R * P.C * R - U := by
    change R * (P.C - ∑ i, y i • P.A i) * R = _
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, U, A', semidefiniteScaledConstraint, R]
  have hQ : Q = k • (R * P.C * R - U) - 1 := by
    change k • (R * (semidefiniteDualPotentialTrial P X z ρ).2 * R) - 1 = _
    rw [hslack]
  have hW : W = k • (R * P.C * R) - 1 := scaledSemidefinitePrimalGradient_eq P hX z ρ
  have hresidual : W - Q = k • U := by
    rw [hW, hQ, smul_sub]
    abel
  change (∀ i, matrixInner (A' i) Q = 0) ∧
    ∀ D : Matrix n n ℝ, (∀ i, matrixInner (A' i) D = 0) → matrixInner (W - Q) D = 0
  constructor
  · intro i
    have hnormal_i : (G *ᵥ y) i = g i - k⁻¹ * P.b i := congrFun hnormal i
    have hU : matrixInner (A' i) U = (G *ᵥ y) i :=
      matrixInner_scaledCombination P X y i
    calc
      matrixInner (A' i) Q =
          k * (g i - matrixInner (A' i) U) - matrixInner (A' i) 1 := by
        rw [hQ]
        simp only [matrixInner, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
          smul_eq_mul, g]
      _ = 0 := by
        rw [hU, hnormal_i, hb, sub_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hk,
          one_mul, sub_self]
  · intro D hD
    have hsum : matrixInner U D = ∑ j, y j * matrixInner (A' j) D := by
      simp only [matrixInner, U, transpose_sum, transpose_smul, Matrix.sum_mul,
        Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
    calc
      matrixInner (W - Q) D = k * matrixInner U D := by
        simp only [hresidual, matrixInner, transpose_smul, Matrix.smul_mul,
          trace_smul, smul_eq_mul]
      _ = 0 := by simp [hsum, hD]

/-- **Section 8.3.1** of [ye1997interior]. The normalized primal trial
preserves every affine equality. Its pairing with the primal gradient
is $-\alpha\|Q\|_F$, where $Q$ is the projected gradient. -/
theorem semidefinitePrimalPotentialStep_preserves {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} (hx : X ∈ P.primalInterior) {z ρ : ℝ}
    (hgap : P.primalObjective X - z ≠ 0) (hcoef : (Fintype.card n : ℝ) + ρ ≠ 0)
    (hG : IsUnit (semidefiniteScaledGram P X)) (α : ℝ) :
    let X' := semidefinitePrimalPotentialStep P X z ρ α
    (∀ i, matrixInner (P.A i) X' = P.b i) ∧
      (semidefinitePrimalGradient P.C X z ρ * (X' - X)).trace =
        -α * ‖semidefiniteProjectedGradient P X z ρ‖ := by
  let R := CFC.sqrt X
  let Q := semidefiniteProjectedGradient P X z ρ
  let grad := semidefinitePrimalGradient P.C X z ρ
  let W := R * grad * R
  let X' := semidefinitePrimalPotentialStep P X z ρ α
  let a := α / ‖Q‖
  have hR : R.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.isSymm
  have hgrad : grad.IsSymm :=
    (P.symm_C.smul _).sub (hx.1.isHermitian.isSymm.inv)
  obtain ⟨hker, horth⟩ := semidefiniteProjectedGradient_eq_projection hx hgap hcoef hG
  change ∀ i, matrixInner (R * P.A i * R) Q = 0 at hker
  have hlin : matrixInner W Q = ‖Q‖ ^ 2 := by
    have h := horth Q hker
    change matrixInner (W - Q) Q = 0 at h
    have hdiff : matrixInner (W - Q) Q = matrixInner W Q - matrixInner Q Q := by
      simp only [matrixInner, transpose_sub, Matrix.sub_mul, trace_sub]
    rwa [hdiff, sub_eq_zero, show matrixInner Q Q = ‖Q‖ ^ 2 from
      (Matrix.frobenius_norm_sq_eq_trace_transpose Q).symm] at h
  change (∀ i, matrixInner (P.A i) X' = P.b i) ∧
    (grad * (X' - X)).trace = -α * ‖Q‖
  constructor
  · intro i
    have hdelta : matrixInner (P.A i) X' =
        matrixInner (P.A i) X - a * matrixInner (P.A i) (R * Q * R) := by
      change matrixInner (P.A i) (X - a • (R * Q * R)) = _
      simp only [matrixInner, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
        smul_eq_mul]
    rw [hdelta, matrixInner_congruence hR, hker, mul_zero, sub_zero]
    exact hx.2 i
  · have hdelta : X' - X = -(a • (R * Q * R)) := by
      simpa only [neg_smul] using semidefinitePrimalPotentialStep_sub P X z ρ α
    have hpair : matrixInner grad (X' - X) = (grad * (X' - X)).trace := by
      rw [matrixInner, hgrad.eq]
    calc
      (grad * (X' - X)).trace = -a * matrixInner grad (R * Q * R) := by
        rw [← hpair, hdelta]
        simp only [matrixInner, Matrix.mul_neg, Matrix.mul_smul, trace_neg, trace_smul,
          smul_eq_mul, neg_mul]
      _ = -a * ‖Q‖ ^ 2 := by rw [matrixInner_congruence hR, hlin]
      _ = -α * ‖Q‖ := by
        by_cases hQ : ‖Q‖ = 0
        · simp [hQ]
        · calc
            -a * ‖Q‖ ^ 2 = -(a * ‖Q‖) * ‖Q‖ := by ring
            _ = -α * ‖Q‖ := by rw [show a * ‖Q‖ = α from div_mul_cancel₀ _ hQ]

/-- **Lemma 8.13** of [ye1997interior]. For a strictly feasible triple
$(X,y,S^k)$, set $z=b^Ty$, $\rho=\sqrt n$, and $\mu^k=(S^k\bullet X)/n$.
Write $S=S(z)$, $Q=X^{1/2}SX^{1/2}$, and $\mu=(S\bullet X)/n$.
If the Frobenius norm of the projected gradient is below
$\min(\beta\sqrt{n/(n+\beta^2)},1-\beta)$, then $S$ is positive definite,
$\|Q-\mu I\|_F<\beta\mu$, and $\mu<(1-\beta/(2\sqrt n))\mu^k$. -/
theorem lemma_8_13 [Nonempty n] {P : SemidefiniteProgram m n} {X : Matrix n n ℝ}
    {ys : (m → ℝ) × Matrix n n ℝ} (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    {β : ℝ}
    (hsmall : ‖semidefiniteProjectedGradient P X (P.dualObjective ys)
        (Real.sqrt (Fintype.card n : ℝ))‖ <
        min (β * Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card n + β ^ 2))) (1 - β)) :
    let S := (semidefiniteDualPotentialTrial P X (P.dualObjective ys)
      (Real.sqrt (Fintype.card n : ℝ))).2
    let μ := matrixInner S X / (Fintype.card n : ℝ)
    let μ₀ := matrixInner ys.2 X / (Fintype.card n : ℝ)
    S.PosDef ∧ ‖CFC.sqrt X * S * CFC.sqrt X - μ • 1‖ < β * μ ∧
      μ < (1 - β / (2 * Real.sqrt (Fintype.card n : ℝ))) * μ₀ := by
  let N : ℝ := Fintype.card n
  let z := P.dualObjective ys
  let S := (semidefiniteDualPotentialTrial P X z (Real.sqrt N)).2
  let R := CFC.sqrt X
  let Q := R * S * R
  let μ₀ := matrixInner ys.2 X / N
  have hN : 0 < N := by
    change (0 : ℝ) < Fintype.card n
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty n›
  have hX : X.PosDef := hx.1
  have hY : ys.2.PosDef := hy.1
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hX.isUnit)
  have hS : S.IsHermitian := semidefiniteDualPotentialTrial_isHermitian P X z (Real.sqrt N)
  have hstar : star R = R := by rw [star_eq_conjTranspose, hR.eq]
  have hcong {T : Matrix n n ℝ} : (R * T * R).PosDef ↔ T.PosDef := by
    simpa only [hstar] using Matrix.IsUnit.posDef_star_right_conjugate_iff (x := T) hRu
  have htrace {T : Matrix n n ℝ} (hT : T.IsHermitian) :
      (R * T * R).trace = matrixInner T X := by
    unfold matrixInner
    rw [trace_mul_cycle, hR₂, trace_mul_comm, hT.isSymm.eq]
  have hμ₀ : 0 < μ₀ := by
    have hW : (R * ys.2 * R).PosDef := hcong.mpr hY
    have ht : 0 < (R * ys.2 * R).trace := by
      rw [hW.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_pos (fun i _ => hW.eigenvalues_pos i) Finset.univ_nonempty
    exact div_pos (htrace hY.isHermitian ▸ ht) hN
  have hGap : P.primalObjective X - z = N * μ₀ := by
    rw [show z = P.dualObjective ys from rfl,
      SemidefiniteProgram.dualityGap_eq_matrixInner ⟨hX.posSemidef, hx.2⟩
        ⟨hY.posSemidef, hy.2⟩]
    exact (mul_div_cancel₀ _ hN.ne').symm
  have hQ : Q.IsHermitian := by
    change (R * S * R).IsHermitian
    simpa only [hR.eq] using Matrix.isHermitian_conjTranspose_mul_mul R hS
  change ‖((N + Real.sqrt N) / (P.primalObjective X - z)) • Q - 1‖ < _ at hsmall
  rw [hGap] at hsmall
  have h := InteriorPoint.centered_matrix_of_small_scaledGradient hQ hμ₀ hsmall
  change S.PosDef ∧ ‖Q - (matrixInner S X / N) • 1‖ < β * (matrixInner S X / N) ∧ _
  rw [← htrace hS]
  exact ⟨hcong.mp h.1, h.2⟩

private theorem semidefiniteProjectedGradient_isHermitian (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ : ℝ) :
    (semidefiniteProjectedGradient P X z ρ).IsHermitian := by
  let R := CFC.sqrt X
  let S := (semidefiniteDualPotentialTrial P X z ρ).2
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hcong : (R * S * R).IsHermitian := by
    simpa only [hR.eq] using
      Matrix.isHermitian_conjTranspose_mul_mul R
        (semidefiniteDualPotentialTrial_isHermitian P X z ρ)
  exact Matrix.isHermitian_iff_isSymm.mpr ((hcong.isSymm.smul _).sub Matrix.isSymm_one)

private theorem norm_normalized_smul_le (Q : Matrix n n ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ‖(-(α / ‖Q‖)) • Q‖ ≤ α := by
  by_cases hQ : ‖Q‖ = 0
  · simp [hQ, hα]
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg hα,
    abs_of_nonneg (norm_nonneg Q), div_mul_cancel₀ _ hQ]

/-- **Section 8.3.1** of [ye1997interior]. In square-root coordinates the
increment in (8.11) minimizes the linearized primal potential over symmetric
increments in the scaled constraint kernel whose Frobenius norm is at most
$\alpha$. The zero projected gradient gives a zero minimizer. -/
theorem semidefinitePrimalPotentialStep_minimizes {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} (hx : X ∈ P.primalInterior) {z ρ α : ℝ}
    (hgap : P.primalObjective X - z ≠ 0) (hcoef : (Fintype.card n : ℝ) + ρ ≠ 0)
    (hG : IsUnit (semidefiniteScaledGram P X)) (hα : 0 ≤ α) :
    let R := CFC.sqrt X
    let D := R⁻¹ * (semidefinitePrimalPotentialStep P X z ρ α - X) * R⁻¹
    let W := R * semidefinitePrimalGradient P.C X z ρ * R
    let K := {Y : Matrix n n ℝ | Y.IsHermitian ∧
      (∀ i, matrixInner (semidefiniteScaledConstraint P X i) Y = 0) ∧ ‖Y‖ ≤ α}
    D ∈ K ∧ IsMinOn (matrixInner W) K D := by
  let R := CFC.sqrt X
  let Q := semidefiniteProjectedGradient P X z ρ
  let W := R * semidefinitePrimalGradient P.C X z ρ * R
  let a := -(α / ‖Q‖)
  let D : Matrix n n ℝ := a • Q
  let K := {Y : Matrix n n ℝ | Y.IsHermitian ∧
    (∀ i, matrixInner (semidefiniteScaledConstraint P X i) Y = 0) ∧ ‖Y‖ ≤ α}
  obtain ⟨hker, horth⟩ := semidefiniteProjectedGradient_eq_projection hx hgap hcoef hG
  have hDQ : ∀ i, matrixInner (semidefiniteScaledConstraint P X i) D = 0 := by
    intro i
    have h := hker i
    change ((semidefiniteScaledConstraint P X i)ᵀ * Q).trace = 0 at h
    simp only [matrixInner, D, Matrix.mul_smul, trace_smul, smul_eq_mul, h, mul_zero]
  have hlin (Y : Matrix n n ℝ)
      (hY : ∀ i, matrixInner (semidefiniteScaledConstraint P X i) Y = 0) :
      matrixInner W Y = matrixInner Q Y := by
    have h := horth Y hY
    change matrixInner (W - Q) Y = 0 at h
    simp only [matrixInner, transpose_sub, Matrix.sub_mul, trace_sub, sub_eq_zero] at h
    exact h
  have hv : matrixInner Q D = -α * ‖Q‖ := by
    change matrixInner Q (-(α / ‖Q‖) • Q) = _
    have hs : matrixInner Q (-(α / ‖Q‖) • Q) = -(α / ‖Q‖) * ‖Q‖ ^ 2 := by
      simp only [matrixInner, Matrix.mul_smul, trace_smul, smul_eq_mul,
        Matrix.frobenius_norm_sq_eq_trace_transpose]
    rw [hs]
    by_cases hQ : ‖Q‖ = 0
    · simp [hQ]
    calc
      -(α / ‖Q‖) * ‖Q‖ ^ 2 = -((α / ‖Q‖) * ‖Q‖) * ‖Q‖ := by ring
      _ = -α * ‖Q‖ := by rw [div_mul_cancel₀ _ hQ]
  dsimp only
  rw [semidefinitePrimalPotentialStep_scaled P hx.1 z ρ α]
  change D ∈ K ∧ IsMinOn (matrixInner W) K D
  refine ⟨⟨Matrix.isHermitian_iff_isSymm.mpr
    ((semidefiniteProjectedGradient_isHermitian P X z ρ).isSymm.smul a),
    hDQ, norm_normalized_smul_le Q hα⟩, isMinOn_iff.mpr ?_⟩
  intro Y hY
  have hCS : -matrixInner Q Y ≤ ‖Q‖ * ‖Y‖ := by
    simpa only [RCLike.re_to_real, conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg,
      trace_neg, norm_neg, matrixInner] using Matrix.re_trace_conjTranspose_mul_le Q (-Y)
  have hbound := mul_le_mul_of_nonneg_left hY.2.2 (norm_nonneg Q)
  rw [hlin D hDQ, hv, hlin Y hY.2.1]
  linarith [mul_comm α ‖Q‖]

private theorem spectralNorm_le_frobenius_and_sum_sq {D : Matrix n n ℝ}
    (hD : D.IsHermitian) :
    ‖hD.eigenvalues‖ ≤ ‖D‖ ∧ ∑ i, hD.eigenvalues i ^ 2 = ‖D‖ ^ 2 := by
  let U := hD.eigenvectorUnitary
  have hdiag : D = conjStarAlgAut ℝ _ U (diagonal hD.eigenvalues) := by
    simpa only [U, RCLike.ofReal_real_eq_id, Function.id_comp] using hD.spectral_theorem
  have hnorm : ‖D‖ = ‖(WithLp.toLp 2 hD.eigenvalues : EuclideanSpace ℝ n)‖ := by
    conv_lhs => rw [hdiag]
    rw [conjStarAlgAut_apply, Matrix.frobenius_norm_unitary_mul_mul_unitary
      U.property _ (Unitary.star_mem U.property), Matrix.frobenius_norm_diagonal]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg D)).mpr
    intro i
    rw [hnorm]
    exact PiLp.norm_apply_le (WithLp.toLp 2 hD.eigenvalues : EuclideanSpace ℝ n) i
  · rw [hnorm, ← Matrix.dotProduct_self_eq_norm_sq]
    simp only [dotProduct, pow_two]

omit [DecidableEq n] [DecidableEq m] in
private theorem sdp_strict_gap_eq [Nonempty n] {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) :
    (P.C * X).trace - P.dualObjective ys = (ys.2 * X).trace ∧ 0 < (ys.2 * X).trace := by
  classical
  have hX : X.PosDef := hx.1
  have hS : ys.2.PosDef := hy.1
  have hCX : (P.C * X).trace = P.primalObjective X := by
    unfold SemidefiniteProgram.primalObjective matrixInner
    rw [P.symm_C.eq]
  have hSX : matrixInner ys.2 X = (ys.2 * X).trace := by rw [matrixInner, hS.isHermitian.isSymm.eq]
  refine ⟨?_, hS.posSemidef.trace_mul_pos_of_posDef hS.isUnit.ne_zero hX⟩
  rw [hCX, ← hSX]
  exact SemidefiniteProgram.dualityGap_eq_matrixInner ⟨hX.posSemidef, hx.2⟩
    ⟨hS.posSemidef, hy.2⟩

/-- **Section 8.3.1** of [ye1997interior]. The normalized primal trial
is strictly feasible for $0\leq\alpha<1$. At a strictly feasible pair it changes
the primal-dual potential by at most
$-\alpha\|Q\|_F+\alpha^2/(2(1-\alpha))$. -/
theorem semidefinitePrimalPotentialStep_reduction [Nonempty n] {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) {ρ α : ℝ}
    (hcoef : 0 < (Fintype.card n : ℝ) + ρ) (hG : IsUnit (semidefiniteScaledGram P X))
    (hα : 0 ≤ α) (hα₁ : α < 1) :
    let z := P.dualObjective ys
    let X' := semidefinitePrimalPotentialStep P X z ρ α
    let Q := semidefiniteProjectedGradient P X z ρ
    X' ∈ P.primalInterior ∧
      semidefinitePrimalDualPotential X' ys.2 ρ - semidefinitePrimalDualPotential X ys.2 ρ ≤
        -α * ‖Q‖ + α ^ 2 / (2 * (1 - α)) := by
  let z := P.dualObjective ys
  let X' := semidefinitePrimalPotentialStep P X z ρ α
  let Q := semidefiniteProjectedGradient P X z ρ
  let R := CFC.sqrt X
  let D := R⁻¹ * (X' - X) * R⁻¹
  have hX : X.PosDef := hx.1
  have hS : ys.2.PosDef := hy.1
  obtain ⟨hgapEq, hgapPos⟩ := sdp_strict_gap_eq hx hy
  have hgapTrace : 0 < (P.C * X).trace - z := hgapEq.symm ▸ hgapPos
  have hgapObj : 0 < P.primalObjective X - z := by
    simpa only [SemidefiniteProgram.primalObjective, matrixInner, P.symm_C.eq] using hgapTrace
  obtain ⟨hXeq, hlinear⟩ := semidefinitePrimalPotentialStep_preserves hx hgapObj.ne' hcoef.ne' hG α
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hQ : Q.IsHermitian := semidefiniteProjectedGradient_isHermitian P X z ρ
  have hRQ : (R * Q * R).IsHermitian := by
    simpa only [hR.eq] using Matrix.isHermitian_conjTranspose_mul_mul R hQ
  have hX' : X'.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (hX.isHermitian.isSymm.sub (hRQ.isSymm.smul _))
  have hD : D.IsHermitian := semidefiniteScaledStep_isHermitian hX hX'
  let r := ‖hD.eigenvalues‖
  have hDnorm : ‖D‖ ≤ α := by
    have he : D = -(α / ‖Q‖) • Q := semidefinitePrimalPotentialStep_scaled P hX z ρ α
    rw [he]
    exact norm_normalized_smul_le Q hα
  obtain ⟨hrF, hsum⟩ := spectralNorm_le_frobenius_and_sum_sq hD
  have hrα : r ≤ α := hrF.trans hDnorm
  have hr : r < 1 := hrα.trans_lt hα₁
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hX'pos : X'.PosDef := (Matrix.log_det_scaledPerturbation_lower hX hR hR₂ hX' hr).1
  have hx' : X' ∈ P.primalInterior := ⟨hX'pos, hXeq⟩
  obtain ⟨hgapEq', hgapPos'⟩ := sdp_strict_gap_eq hx' hy
  have hgapTrace' : 0 < (P.C * X').trace - z := hgapEq'.symm ▸ hgapPos'
  have hpotential := (corollary_8_12 hX hX' (Matrix.isHermitian_iff_isSymm.mpr P.symm_C) hcoef.le
    hgapTrace hgapTrace' hr).2
  change _ ≤ _ + (∑ i, hD.eigenvalues i ^ 2) / (2 * (1 - r)) at hpotential
  rw [hlinear, hsum] at hpotential
  have hden : 0 < 2 * (1 - r) := by linarith
  have hdenα : 0 < 2 * (1 - α) := by linarith
  have hremainder : ‖D‖ ^ 2 / (2 * (1 - r)) ≤ α ^ 2 / (2 * (1 - α)) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg D) hDnorm 2) hden.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg α) hdenα (by linarith))
  have heq : semidefinitePrimalDualPotential X' ys.2 ρ - semidefinitePrimalDualPotential X ys.2 ρ =
      semidefinitePrimalPotential P.C X' z ρ - semidefinitePrimalPotential P.C X z ρ := by
    unfold semidefinitePrimalDualPotential semidefinitePrimalPotential
    rw [← hgapEq, ← hgapEq', Matrix.det_mul, Matrix.det_mul,
      Real.log_mul hX'pos.det_pos.ne' hS.det_pos.ne', Real.log_mul hX.det_pos.ne' hS.det_pos.ne']
    ring
  refine ⟨hx', ?_⟩
  change semidefinitePrimalDualPotential X' ys.2 ρ - semidefinitePrimalDualPotential X ys.2 ρ ≤
    -α * ‖Q‖ + α ^ 2 / (2 * (1 - α))
  rw [heq]
  exact hpotential.trans (add_le_add_right hremainder _)

private theorem semidefinitePotentialThreshold_le {N : ℝ} (hN : 1 ≤ N) :
    (39 / 100 : ℝ) ≤
      min ((43 / 100) * Real.sqrt (N / (N + (43 / 100) ^ 2))) (1 - 43 / 100) := by
  have hden : 0 < N + (43 / 100 : ℝ) ^ 2 := by linarith
  have hratio : (91 / 100 : ℝ) ^ 2 ≤ N / (N + (43 / 100) ^ 2) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hratio
  rw [Real.sqrt_sq (by norm_num : 0 ≤ (91 / 100 : ℝ))] at hsqrt
  exact le_min (by linarith) (by norm_num)

/-- **Theorem 8.14** of [ye1997interior], primal branch. At the source's
parameters $\rho=\sqrt n$, $\alpha=3/10$, and $\beta=43/100$, a projected
gradient at least the threshold (8.16) gives a strictly feasible primal step
and a potential decrease of at least $21/400>1/20$. -/
theorem semidefinitePrimalPotentialStep_largeGradient [Nonempty n]
    {P : SemidefiniteProgram m n} {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P X))
    (hlarge : let N : ℝ := Fintype.card n
      min ((43 / 100) * Real.sqrt (N / (N + (43 / 100) ^ 2))) (1 - 43 / 100) ≤
        ‖semidefiniteProjectedGradient P X (P.dualObjective ys) (Real.sqrt N)‖) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let X' := semidefinitePrimalPotentialStep P X (P.dualObjective ys) ρ (3 / 10)
    X' ∈ P.primalInterior ∧
      semidefinitePrimalDualPotential X' ys.2 ρ ≤
        semidefinitePrimalDualPotential X ys.2 ρ - 21 / 400 := by
  let N : ℝ := Fintype.card n
  have hN_nat : 1 ≤ Fintype.card n := Fintype.card_pos
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast hN_nat
  have hρ : 0 < N + Real.sqrt N := by linarith [Real.sqrt_nonneg N]
  have hdim : (39 / 100 : ℝ) ≤
      ‖semidefiniteProjectedGradient P X (P.dualObjective ys) (Real.sqrt N)‖ :=
    (semidefinitePotentialThreshold_le hN).trans hlarge
  obtain ⟨hfeas, hdecrease⟩ := semidefinitePrimalPotentialStep_reduction hx hy
    hρ hG (α := (3 / 10 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨hfeas, ?_⟩
  linarith

omit [DecidableEq n] in
private theorem sdp_trace_pos [Nonempty n] {W : Matrix n n ℝ} (hW : W.PosDef) :
    0 < W.trace := by
  classical
  rw [hW.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_pos (fun i _ => hW.eigenvalues_pos i) Finset.univ_nonempty

private theorem sdp_barrier_lower [Nonempty n] {W : Matrix n n ℝ} (hW : W.PosDef) :
    let N : ℝ := Fintype.card n
    N * Real.log N ≤ N * Real.log W.trace - Real.log W.det := by
  let N : ℝ := Fintype.card n
  have hN_nat : 0 < Fintype.card n := Fintype.card_pos
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast hN_nat
  have ht := sdp_trace_pos hW
  have ham : W.det ^ (1 / N) ≤ W.trace / N := by
    rw [hW.isHermitian.det_eq_prod_eigenvalues, hW.isHermitian.trace_eq_sum_eigenvalues]
    exact arithmetic_geometric_mean hW.isHermitian.eigenvalues (fun i => (hW.eigenvalues_pos i).le)
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hW.det_pos (1 / N)) ham
  rw [Real.log_rpow hW.det_pos, Real.log_div ht.ne' hN.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl hN.le
  have he : N * (1 / N * Real.log W.det) = Real.log W.det := by
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  rw [he, mul_sub] at hm
  change N * Real.log N ≤ N * Real.log W.trace - Real.log W.det
  linarith only [hm]

private theorem sdp_barrier_upper_of_centered [Nonempty n] {W : Matrix n n ℝ}
    (hW : W.PosDef) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hcenter : let μ := W.trace / (Fintype.card n : ℝ)
      ‖W - μ • 1‖ < β * μ) :
    let N : ℝ := Fintype.card n
    N * Real.log W.trace - Real.log W.det ≤ N * Real.log N + β ^ 2 / (2 * (1 - β)) := by
  let N : ℝ := Fintype.card n
  let μ := W.trace / N
  let E : Matrix n n ℝ := μ⁻¹ • (W - μ • 1)
  have hN_nat : 0 < Fintype.card n := Fintype.card_pos
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast hN_nat
  have ht := sdp_trace_pos hW
  have hμ : 0 < μ := div_pos ht hN
  have htraceW : W.trace = N * μ := (mul_div_cancel₀ _ hN.ne').symm
  have hE : E.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    ((hW.isHermitian.isSymm.sub (Matrix.isSymm_one.smul μ)).smul μ⁻¹)
  have hEnorm : ‖E‖ < β := by
    have h := mul_lt_mul_of_pos_left hcenter (inv_pos.mpr hμ)
    change ‖μ⁻¹ • (W - μ • 1)‖ < β
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]
    exact h.trans_eq (by rw [mul_comm β μ, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul])
  have hEtrace : E.trace = 0 := by
    change (μ⁻¹ • (W - μ • 1)).trace = _
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      smul_eq_mul, htraceW, mul_comm N μ, sub_self, mul_zero]
  have hEid : 1 + E = μ⁻¹ • W := by
    change 1 + μ⁻¹ • (W - μ • 1) = _
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
    abel
  let r := ‖hE.eigenvalues‖
  obtain ⟨hrE, hEsq⟩ := spectralNorm_le_frobenius_and_sum_sq hE
  have hrβ : r < β := hrE.trans_lt hEnorm
  have hr : r < 1 := hrβ.trans hβ₁
  have hl := (lemma_8_11 hE hr).2
  change E.trace - (∑ i, hE.eigenvalues i ^ 2) / (2 * (1 - r)) ≤
    Real.log (1 + E).det at hl
  rw [hEtrace, hEsq, zero_sub] at hl
  have hden : 0 < 2 * (1 - r) := by linarith
  have hdenβ : 0 < 2 * (1 - β) := by linarith
  have hrem : ‖E‖ ^ 2 / (2 * (1 - r)) ≤ β ^ 2 / (2 * (1 - β)) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg E) hEnorm.le 2) hden.le).trans
      (div_le_div_of_nonneg_left (pow_nonneg hβ.le 2) hdenβ (by linarith))
  have hdet : Real.log (1 + E).det = -N * Real.log μ + Real.log W.det := by
    rw [hEid, Matrix.det_smul, Real.log_mul (pow_ne_zero _ (inv_ne_zero hμ.ne')) hW.det_pos.ne',
      Real.log_pow, Real.log_inv]
    change N * -Real.log μ + Real.log W.det = _
    ring
  have htrlog : Real.log W.trace = Real.log N + Real.log μ := by
    rw [htraceW, Real.log_mul hN.ne' hμ.ne']
  change N * Real.log W.trace - Real.log W.det ≤ N * Real.log N + β ^ 2 / (2 * (1 - β))
  rw [hdet] at hl
  rw [htrlog, mul_add]
  linarith only [hl, hrem]

private theorem sdp_primalDualPotential_congruent {X S R : Matrix n n ℝ}
    (hR : R * R = X) (ρ : ℝ) :
    let W := R * S * R
    semidefinitePrimalDualPotential X S ρ =
      ((Fintype.card n : ℝ) + ρ) * Real.log W.trace - Real.log W.det := by
  change semidefinitePrimalDualPotential X S ρ =
    ((Fintype.card n : ℝ) + ρ) * Real.log (R * S * R).trace - Real.log (R * S * R).det
  have ht : (R * S * R).trace = (S * X).trace := by
    rw [trace_mul_cycle, hR, trace_mul_comm]
  have hd : (R * S * R).det = (X * S).det := by
    rw [← hR]
    simp only [Matrix.det_mul]
    ring
  rw [semidefinitePrimalDualPotential, ht, hd]

omit [DecidableEq n] in
private theorem sdp_log_trace_reduction [Nonempty n] {W W₀ : Matrix n n ℝ}
    (hW : W.PosDef) (hW₀ : W₀.PosDef) {β : ℝ}
    (hgap : let N : ℝ := Fintype.card n
      W.trace / N < (1 - β / (2 * Real.sqrt N)) * (W₀.trace / N)) :
    Real.sqrt (Fintype.card n : ℝ) * (Real.log W.trace - Real.log W₀.trace) ≤ -β / 2 := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  have hN_nat : 0 < Fintype.card n := Fintype.card_pos
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast hN_nat
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hN
  have ht := sdp_trace_pos hW
  have ht₀ := sdp_trace_pos hW₀
  have hratio : W.trace / W₀.trace < 1 - β / (2 * ρ) := by
    apply (div_lt_iff₀ ht₀).mpr
    have h := mul_lt_mul_of_pos_right hgap hN
    change W.trace / N * N < ((1 - β / (2 * ρ)) * (W₀.trace / N)) * N at h
    rwa [div_mul_cancel₀ _ hN.ne', mul_assoc, div_mul_cancel₀ _ hN.ne'] at h
  have hl := Real.log_le_sub_one_of_pos (div_pos ht ht₀)
  have he : ρ * (β / (2 * ρ)) = β / 2 := by
    rw [← mul_div_assoc, mul_comm 2 ρ, mul_div_mul_left _ _ hρ.ne']
  change ρ * (Real.log W.trace - Real.log W₀.trace) ≤ _
  rw [← Real.log_div ht.ne' ht₀.ne']
  calc
    ρ * Real.log (W.trace / W₀.trace) ≤ ρ * (W.trace / W₀.trace - 1) :=
      mul_le_mul_of_nonneg_left hl hρ.le
    _ ≤ ρ * (-(β / (2 * ρ))) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
    _ = -β / 2 := by rw [mul_neg, he, neg_div]

/-- **Theorem 8.14** of [ye1997interior], dual branch. For a positive threshold
parameter $\beta<1$, if (8.16) holds then the prescribed trial is strictly dual
feasible. The increase in potential is at most $-\beta/2+\beta^2/(2(1-\beta))$. -/
theorem semidefiniteDualPotentialTrial_smallGradient [Nonempty n]
    {P : SemidefiniteProgram m n} {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) {β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1)
    (hsmall : ‖semidefiniteProjectedGradient P X (P.dualObjective ys)
        (Real.sqrt (Fintype.card n : ℝ))‖ <
        min (β * Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card n + β ^ 2))) (1 - β)) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let ys' := semidefiniteDualPotentialTrial P X (P.dualObjective ys) ρ
    ys' ∈ P.dualInterior ∧
      semidefinitePrimalDualPotential X ys'.2 ρ - semidefinitePrimalDualPotential X ys.2 ρ ≤
        -β / 2 + β ^ 2 / (2 * (1 - β)) := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let ys' := semidefiniteDualPotentialTrial P X (P.dualObjective ys) ρ
  let R := CFC.sqrt X
  let W := R * ys'.2 * R
  let W₀ := R * ys.2 * R
  obtain ⟨hS, hcenter, hgap⟩ := lemma_8_13 hx hy hsmall
  change ys'.2.PosDef at hS
  have hX : X.PosDef := hx.1
  have hS₀ : ys.2.PosDef := hy.1
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hX.isUnit)
  have hcong {T : Matrix n n ℝ} : (R * T * R).PosDef ↔ T.PosDef := by
    simpa only [star_eq_conjTranspose, hR.eq] using
      Matrix.IsUnit.posDef_star_right_conjugate_iff (x := T) hRu
  have htrace {T : Matrix n n ℝ} (hT : T.IsHermitian) :
      (R * T * R).trace = matrixInner T X := by
    unfold matrixInner
    rw [trace_mul_cycle, hR₂, trace_mul_comm, hT.isSymm.eq]
  have hW : W.PosDef := hcong.mpr hS
  have hW₀ : W₀.PosDef := hcong.mpr hS₀
  have ht : W.trace = matrixInner ys'.2 X := htrace hS.isHermitian
  have ht₀ : W₀.trace = matrixInner ys.2 X := htrace hS₀.isHermitian
  have hcenter' : ‖W - (W.trace / N) • 1‖ < β * (W.trace / N) := by
    rw [ht]
    exact hcenter
  have hgap' : W.trace / N < (1 - β / (2 * ρ)) * (W₀.trace / N) := by
    rw [ht, ht₀]
    exact hgap
  have hlow : N * Real.log N ≤ N * Real.log W₀.trace - Real.log W₀.det :=
    sdp_barrier_lower hW₀
  have hupp : N * Real.log W.trace - Real.log W.det ≤ N * Real.log N + β ^ 2 / (2 * (1 - β)) :=
    sdp_barrier_upper_of_centered hW hβ hβ₁ hcenter'
  have hlog : ρ * (Real.log W.trace - Real.log W₀.trace) ≤ -β / 2 :=
    sdp_log_trace_reduction hW hW₀ hgap'
  have hpot : semidefinitePrimalDualPotential X ys'.2 ρ =
      (N + ρ) * Real.log W.trace - Real.log W.det :=
    sdp_primalDualPotential_congruent (S := ys'.2) hR₂ ρ
  have hpot₀ : semidefinitePrimalDualPotential X ys.2 ρ =
      (N + ρ) * Real.log W₀.trace - Real.log W₀.det :=
    sdp_primalDualPotential_congruent (S := ys.2) hR₂ ρ
  change ys' ∈ P.dualInterior ∧
    semidefinitePrimalDualPotential X ys'.2 ρ - semidefinitePrimalDualPotential X ys.2 ρ ≤ _
  refine ⟨⟨hS, ?_⟩, ?_⟩
  · change (∑ i, ys'.1 i • P.A i) + (P.C - ∑ i, ys'.1 i • P.A i) = P.C
    abel
  · rw [hpot, hpot₀, add_mul, add_mul]
    rw [mul_sub] at hlog
    linarith only [hlow, hupp, hlog]

/-- **Theorem 8.14** of [ye1997interior]. Starting with a strictly feasible
semidefinite pair and an invertible scaled Gram matrix, use $\rho=\sqrt n$,
the normalized primal trial (8.11) at $\alpha=3/10$, and the dual trial
(8.13)–(8.15). At least one trial is strictly feasible and reduces the
primal-dual potential by $21/400$, which is greater than $1/20$.

**Reading.** The scaled Gram matrix $G$ is assumed invertible, as the inverse $G^{-1}$ in the
dual trial (8.14) requires. The source leaves this implicit. -/
theorem theorem_8_14 [Nonempty n] {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P X)) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let z := P.dualObjective ys
    let X' := semidefinitePrimalPotentialStep P X z ρ (3 / 10)
    let ys' := semidefiniteDualPotentialTrial P X z ρ
    (X' ∈ P.primalInterior ∧
      semidefinitePrimalDualPotential X' ys.2 ρ ≤
        semidefinitePrimalDualPotential X ys.2 ρ - 21 / 400) ∨
    (ys' ∈ P.dualInterior ∧
      semidefinitePrimalDualPotential X ys'.2 ρ ≤
        semidefinitePrimalDualPotential X ys.2 ρ - 21 / 400) := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let β : ℝ := 43 / 100
  by_cases h : ‖semidefiniteProjectedGradient P X (P.dualObjective ys) ρ‖ <
      min (β * Real.sqrt (N / (N + β ^ 2))) (1 - β)
  · obtain ⟨hd, hdecrease⟩ := semidefiniteDualPotentialTrial_smallGradient hx hy
      (β := β) (by norm_num [β]) (by norm_num [β]) h
    refine Or.inr ⟨hd, ?_⟩
    norm_num [β] at hdecrease
    linarith
  · exact Or.inl (semidefinitePrimalPotentialStep_largeGradient hx hy hG (le_of_not_gt h))

/-- Along the dual line search of Algorithm 8.2, the trial objective
is nondecreasing in its parameter. -/
theorem semidefiniteDualPotentialTrial_objective_monotone (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) {ρ : ℝ} (hcoef : 0 < (Fintype.card n : ℝ) + ρ)
    (hG : IsUnit (semidefiniteScaledGram P X)) :
    Monotone (fun z => P.dualObjective (semidefiniteDualPotentialTrial P X z ρ)) := by
  let G := semidefiniteScaledGram P X
  let R := CFC.sqrt X
  let g := fun i => matrixInner (semidefiniteScaledConstraint P X i) (R * P.C * R)
  let w := G⁻¹ *ᵥ P.b
  let V := ∑ i, w i • semidefiniteScaledConstraint P X i
  have hGd : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hGw : G *ᵥ w = P.b := by
    change G *ᵥ (G⁻¹ *ᵥ P.b) = P.b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hGd, Matrix.one_mulVec]
  have hnorm : matrixInner V V = ∑ i, w i * matrixInner (semidefiniteScaledConstraint P X i) V := by
    change matrixInner (∑ i, w i • semidefiniteScaledConstraint P X i) V = _
    simp only [matrixInner, transpose_sum, transpose_smul, Matrix.sum_mul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul]
  have hnonneg : 0 ≤ P.b ⬝ᵥ w := by
    have he : matrixInner V V = P.b ⬝ᵥ w := by
      rw [hnorm, dotProduct_comm P.b w, dotProduct]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (w i * ·) ((matrixInner_scaledCombination P X w i).trans (congrFun hGw i))
    rw [← he, show matrixInner V V = ‖V‖ ^ 2 from
      (Matrix.frobenius_norm_sq_eq_trace_transpose V).symm]
    exact sq_nonneg _
  have htrial (z : ℝ) : P.dualObjective (semidefiniteDualPotentialTrial P X z ρ) =
      P.b ⬝ᵥ (G⁻¹ *ᵥ g) -
        ((P.primalObjective X - z) / (Fintype.card n + ρ)) * (P.b ⬝ᵥ w) := by
    change P.b ⬝ᵥ (G⁻¹ *ᵥ g -
      ((P.primalObjective X - z) / (Fintype.card n + ρ)) • w) = _
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  intro z₁ z₂ hz
  dsimp only
  rw [htrial, htrial]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_left hz _) hcoef.le) hnonneg) _

private theorem semidefiniteDualPotentialTrial_objective_lt_of_smallGradient [Nonempty n]
    {P : SemidefiniteProgram m n} {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) {β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1)
    (hsmall : ‖semidefiniteProjectedGradient P X (P.dualObjective ys)
        (Real.sqrt (Fintype.card n : ℝ))‖ <
        min (β * Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card n + β ^ 2))) (1 - β)) :
    P.dualObjective ys <
      P.dualObjective (semidefiniteDualPotentialTrial P X (P.dualObjective ys)
        (Real.sqrt (Fintype.card n : ℝ))) := by
  let N : ℝ := Fintype.card n
  let ys' := semidefiniteDualPotentialTrial P X (P.dualObjective ys) (Real.sqrt N)
  have hN_nat : 0 < Fintype.card n := Fintype.card_pos
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast hN_nat
  have hy' : ys' ∈ P.dualInterior :=
    (semidefiniteDualPotentialTrial_smallGradient hx hy hβ hβ₁ hsmall).1
  obtain ⟨htrace₀, hpos₀⟩ := sdp_strict_gap_eq hx hy
  obtain ⟨htrace, _⟩ := sdp_strict_gap_eq hx hy'
  have hS : ys.2.PosDef := hy.1
  have hS' : ys'.2.PosDef := hy'.1
  have hpair₀ : matrixInner ys.2 X = (ys.2 * X).trace :=
    by rw [matrixInner, hS.isHermitian.isSymm.eq]
  have hpair : matrixInner ys'.2 X = (ys'.2 * X).trace :=
    by rw [matrixInner, hS'.isHermitian.isSymm.eq]
  have hg := (lemma_8_13 hx hy hsmall).2.2
  change matrixInner ys'.2 X / N <
    (1 - β / (2 * Real.sqrt N)) * (matrixInner ys.2 X / N) at hg
  rw [hpair, hpair₀] at hg
  have hμ : 0 ≤ (ys.2 * X).trace / N := (div_pos hpos₀ hN).le
  have hshrink : (1 - β / (2 * Real.sqrt N)) ≤ 1 :=
    sub_le_self _ (div_nonneg hβ.le (by positivity))
  have hlt : (ys'.2 * X).trace / N < (ys.2 * X).trace / N :=
    hg.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hshrink hμ)
  have hdiff := (div_lt_div_iff_of_pos_right hN).mp hlt
  rw [← htrace, ← htrace₀] at hdiff
  linarith only [hdiff]

/-- The dual search of Algorithm 8.2 compares all strictly feasible trials
with parameter at least the current dual objective, together with the old dual pair. -/
def semidefiniteDualPotentialSearch (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (ys : (m → ℝ) × Matrix n n ℝ) (ρ : ℝ) :
    Set ((m → ℝ) × Matrix n n ℝ) :=
  {u | u = ys ∨ u ∈ P.dualInterior ∧
    ∃ z ≥ P.dualObjective ys, u = semidefiniteDualPotentialTrial P X z ρ}

/-- The primal search of Algorithm 8.2 uses nonnegative steps along the
unscaled projected descent direction at the selected dual pair. -/
noncomputable def semidefinitePrimalPotentialSearch (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (ys : (m → ℝ) × Matrix n n ℝ) (ρ : ℝ) :
    Set (Matrix n n ℝ) :=
  let R := CFC.sqrt X
  let Q := semidefiniteProjectedGradient P X (P.dualObjective ys) ρ
  {Y ∈ P.primalInterior | ∃ a : ℝ, 0 ≤ a ∧ Y = X - a • (R * Q * R)}

private theorem dualSearch_mem_interior {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys u : (m → ℝ) × Matrix n n ℝ} {ρ : ℝ}
    (hy : ys ∈ P.dualInterior) (hu : u ∈ semidefiniteDualPotentialSearch P X ys ρ) :
    u ∈ P.dualInterior := by
  rcases hu with h | h
  · exact h.symm ▸ hy
  · exact h.1

/-- **Algorithm 8.2** of [ye1997interior]. An exact iteration stops when the
objective gap is within tolerance. Otherwise it minimizes the potential first
over the dual search and then over the primal search at the selected dual
pair. The current dual pair is a fallback and may be retained on a tie.
The relation describes exact searches when the minima are attained. -/
def algorithm_8_2 (P : SemidefiniteProgram m n) (ε : ℝ)
    (X : Matrix n n ℝ) (ys : (m → ℝ) × Matrix n n ℝ)
    (Y : Matrix n n ℝ) (u : (m → ℝ) × Matrix n n ℝ) : Prop :=
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let g := P.primalObjective X - P.dualObjective ys
  (g < ε ∧ Y = X ∧ u = ys) ∨
    (ε ≤ g ∧
      u ∈ semidefiniteDualPotentialSearch P X ys ρ ∧
      IsMinOn (fun v => semidefinitePrimalDualPotential X v.2 ρ)
        (semidefiniteDualPotentialSearch P X ys ρ) u ∧
      Y ∈ semidefinitePrimalPotentialSearch P X u ρ ∧
      IsMinOn (fun Z => semidefinitePrimalDualPotential Z u.2 ρ)
        (semidefinitePrimalPotentialSearch P X u ρ) Y)

private theorem algorithm_8_2_preserves {P : SemidefiniteProgram m n} {ε : ℝ}
    {X Y : Matrix n n ℝ} {ys u : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hstep : algorithm_8_2 P ε X ys Y u) :
    Y ∈ P.primalInterior ∧ u ∈ P.dualInterior := by
  rcases hstep with ⟨_, rfl, rfl⟩ | ⟨_, hu, _, hY, _⟩
  · exact ⟨hx, hy⟩
  · exact ⟨hY.1, dualSearch_mem_interior hy hu⟩

/-- On any nonterminal exact iteration of Algorithm 8.2 the two searches
decrease the primal-dual potential by at least the constant of Theorem 8.14. -/
theorem algorithm_8_2_decreases [Nonempty n] {P : SemidefiniteProgram m n} {ε : ℝ}
    {X Y : Matrix n n ℝ} {ys u : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P X))
    (hgap : ε ≤ P.primalObjective X - P.dualObjective ys)
    (hstep : algorithm_8_2 P ε X ys Y u) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    semidefinitePrimalDualPotential Y u.2 ρ ≤
      semidefinitePrimalDualPotential X ys.2 ρ - 21 / 400 := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let β : ℝ := 43 / 100
  have hN_nat : 0 < Fintype.card n := Fintype.card_pos
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast hN_nat
  have hcoef : 0 < N + ρ := add_pos_of_pos_of_nonneg hN (Real.sqrt_nonneg N)
  rcases hstep with ⟨hstop, _, _⟩ | ⟨_, hu, hdu, _, hpr⟩
  · exact (hstop.not_ge hgap).elim
  have huInt := dualSearch_mem_interior hy hu
  let Q := semidefiniteProjectedGradient P X (P.dualObjective u) ρ
  let threshold := min (β * Real.sqrt (N / (N + β ^ 2))) (1 - β)
  have hlarge : threshold ≤ ‖Q‖ := by
    by_contra! hs
    have hβ : 0 < β := by norm_num [β]
    have hβ₁ : β < 1 := by norm_num [β]
    obtain ⟨hv, hdesc⟩ := semidefiniteDualPotentialTrial_smallGradient hx huInt hβ hβ₁ hs
    let v := semidefiniteDualPotentialTrial P X (P.dualObjective u) ρ
    have hz : P.dualObjective ys ≤ P.dualObjective u := by
      rcases hu with h | ⟨_, z, hz, he⟩
      · rw [h]
      · have himp : P.dualObjective u < P.dualObjective v :=
          semidefiniteDualPotentialTrial_objective_lt_of_smallGradient hx huInt hβ hβ₁ hs
        have hzu : z < P.dualObjective u := by
          by_contra! h
          have hm := semidefiniteDualPotentialTrial_objective_monotone P X hcoef hG h
          change P.dualObjective v ≤ P.dualObjective (semidefiniteDualPotentialTrial P X z ρ) at hm
          rw [← he] at hm
          exact himp.not_ge hm
        exact hz.trans hzu.le
    have hv' : v ∈ semidefiniteDualPotentialSearch P X ys ρ := Or.inr ⟨hv, _, hz, rfl⟩
    have hmin := isMinOn_iff.mp hdu v hv'
    change semidefinitePrimalDualPotential X u.2 ρ ≤ semidefinitePrimalDualPotential X v.2 ρ at hmin
    norm_num [β] at hdesc
    linarith only [hmin, hdesc]
  obtain ⟨htrial, hdesc⟩ := semidefinitePrimalPotentialStep_largeGradient hx huInt hG hlarge
  let Y₀ := semidefinitePrimalPotentialStep P X (P.dualObjective u) ρ (3 / 10)
  let a : ℝ := (3 / 10) / ‖Q‖
  have hmem : Y₀ ∈ semidefinitePrimalPotentialSearch P X u ρ :=
    ⟨htrial, a, div_nonneg (by norm_num) (norm_nonneg Q), rfl⟩
  have hp := isMinOn_iff.mp hpr Y₀ hmem
  have hd := isMinOn_iff.mp hdu ys (show ys ∈ semidefiniteDualPotentialSearch P X ys ρ from
    Or.inl rfl)
  exact hp.trans (hdesc.trans (sub_le_sub_right hd _))

/-- **Corollary 8.15** of [ye1997interior], potential lower bound. The
log-det barrier contributes at least $n\log n$ at every strictly feasible
pair after subtracting the term $\rho\log(S\bullet X)$. -/
theorem semidefinitePrimalDualPotential_lower [Nonempty n]
    {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef) (ρ : ℝ) :
    let N : ℝ := Fintype.card n
    ρ * Real.log (S * X).trace + N * Real.log N ≤ semidefinitePrimalDualPotential X S ρ := by
  let R := CFC.sqrt X
  let W := R * S * R
  let N : ℝ := Fintype.card n
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hX.isUnit)
  have hW : W.PosDef := by
    simpa only [star_eq_conjTranspose, hR.eq] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := S) hRu).mpr hS
  have ht : W.trace = (S * X).trace := by
    change (R * S * R).trace = _
    rw [trace_mul_cycle, hR₂, trace_mul_comm]
  have hp : semidefinitePrimalDualPotential X S ρ =
      (N + ρ) * Real.log W.trace - Real.log W.det :=
    sdp_primalDualPotential_congruent (S := S) hR₂ ρ
  have hlow : N * Real.log N ≤ N * Real.log W.trace - Real.log W.det := sdp_barrier_lower hW
  change ρ * Real.log (S * X).trace + N * Real.log N ≤ _
  rw [← ht, hp, add_mul]
  linarith only [hlow]

/-- A central pair has zero initial barrier excess in Corollary 8.15. -/
theorem semidefinitePrimalDualPotential_centered [Nonempty n]
    {X S : Matrix n n ℝ} (hX : X.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (hc : CFC.sqrt X * S * CFC.sqrt X = μ • 1) :
    semidefinitePrimalDualPotential X S 0 =
      (Fintype.card n : ℝ) * Real.log (Fintype.card n : ℝ) := by
  let R := CFC.sqrt X
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hpot : semidefinitePrimalDualPotential X S 0 =
      (N + 0) * Real.log (R * S * R).trace - Real.log (R * S * R).det :=
    sdp_primalDualPotential_congruent (S := S) hR₂ 0
  have hcenter : R * S * R = μ • 1 := hc
  change semidefinitePrimalDualPotential X S 0 = N * Real.log N
  rw [hpot, hcenter, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Matrix.det_smul,
    Matrix.det_one, mul_one, add_zero, Real.log_mul hμ.ne' hN.ne', Real.log_pow]
  ring

/-- **Corollary 8.15** of [ye1997interior]. An exact run of Algorithm 8.2
with invertible Gram matrices reaches objective gap below $\epsilon$ within
$1+\lceil(\sqrt n\log(g_0/\epsilon)+B_0)/(21/400)\rceil_+$ iterations.
Here $g_0$ is the initial objective gap and
$B_0=n\log(g_0)-\log\det(X_0S_0)-n\log n$ is the initial barrier excess.
The iteration relation assumes attained line searches along the run.

**Generalization.** The source assumes a central starting pair throughout §8.3 and prints the
bound $O(\sqrt n\log(g_0/\epsilon))$. The bound here holds at every strictly feasible start;
the excess $B_0$ vanishes at a central start
(`Ye.semidefinitePrimalDualPotential_centered`). -/
theorem corollary_8_15 [Nonempty n] (P : SemidefiniteProgram m n)
    {ε : ℝ} (hε : 0 < ε)
    (X : ℕ → Matrix n n ℝ) (ys : ℕ → (m → ℝ) × Matrix n n ℝ)
    (hx : X 0 ∈ P.primalInterior) (hy : ys 0 ∈ P.dualInterior)
    (hG : ∀ k, IsUnit (semidefiniteScaledGram P (X k)))
    (hrun : ∀ k, algorithm_8_2 P ε (X k) (ys k) (X (k + 1)) (ys (k + 1))) :
    let N : ℝ := Fintype.card n
    let gap := fun k => P.primalObjective (X k) - P.dualObjective (ys k)
    let excess := semidefinitePrimalDualPotential (X 0) (ys 0).2 0 - N * Real.log N
    ∃ k ≤ ⌈(Real.sqrt N * Real.log (gap 0 / ε) + excess) / (21 / 400)⌉₊ + 1,
      gap k < ε := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let δ : ℝ := 21 / 400
  let gap (k : ℕ) := P.primalObjective (X k) - P.dualObjective (ys k)
  let pot (k : ℕ) := semidefinitePrimalDualPotential (X k) (ys k).2 ρ
  let excess := semidefinitePrimalDualPotential (X 0) (ys 0).2 0 - N * Real.log N
  let budget := ρ * Real.log (gap 0 / ε) + excess
  let K : ℕ := ⌈budget / δ⌉₊ + 1
  have hδ : 0 < δ := by norm_num [δ]
  have hfeas (k : ℕ) : X k ∈ P.primalInterior ∧ ys k ∈ P.dualInterior := by
    induction k with
    | zero => exact ⟨hx, hy⟩
    | succ k ih => exact algorithm_8_2_preserves ih.1 ih.2 (hrun k)
  have hgaptrace (k : ℕ) : gap k = ((ys k).2 * X k).trace := by
    simpa only [gap, SemidefiniteProgram.primalObjective, matrixInner, P.symm_C.eq] using
      (sdp_strict_gap_eq (hfeas k).1 (hfeas k).2).1
  have hgap₀ : 0 < gap 0 := (hgaptrace 0).symm ▸ (sdp_strict_gap_eq hx hy).2
  have hbudget : pot 0 = ρ * Real.log ε + N * Real.log N + budget := by
    change semidefinitePrimalDualPotential (X 0) (ys 0).2 ρ =
      ρ * Real.log ε + N * Real.log N + (ρ * Real.log (gap 0 / ε) + excess)
    rw [Real.log_div hgap₀.ne' hε.ne', hgaptrace]
    dsimp only [excess, semidefinitePrimalDualPotential]
    ring
  have hceil : budget / δ ≤ (⌈budget / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hcount : budget / δ < (K : ℝ) := by
    apply hceil.trans_lt
    change (↑⌈budget / δ⌉₊ : ℝ) < (↑(⌈budget / δ⌉₊ + 1) : ℝ)
    push_cast
    linarith
  have hbudgetK := (div_lt_iff₀ hδ).mp hcount
  change ∃ k ≤ K, gap k < ε
  by_contra! hnone
  have hpot (k : ℕ) (hk : k ≤ K) : pot k ≤ pot 0 - (k : ℝ) * δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ K := (Nat.le_succ k).trans hk
      have hstep := algorithm_8_2_decreases (hfeas k).1 (hfeas k).2
        (hG k) (hnone k hk') (hrun k)
      change pot (k + 1) ≤ pot k - δ at hstep
      change pot (k + 1) ≤ pot 0 - (↑(k + 1) : ℝ) * δ
      push_cast
      linarith only [hstep, ih hk']
  have hlow : ρ * Real.log (gap K) + N * Real.log N ≤ pot K := by
    rw [hgaptrace K]
    exact semidefinitePrimalDualPotential_lower (hfeas K).1.1 (hfeas K).2.1 ρ
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hε (hnone K le_rfl)) (Real.sqrt_nonneg N)
  change ρ * Real.log ε ≤ ρ * Real.log (gap K) at hlog
  linarith only [hpot K le_rfl, hlow, hbudget, hbudgetK, hlog]

end Ye
