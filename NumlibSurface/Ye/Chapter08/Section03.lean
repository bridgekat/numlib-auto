import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.Optimization.InteriorPoint.MatrixGradientCentering
import NumlibSurface.Ye.Chapter01.Section03
import NumlibSurface.Ye.Chapter04.Section04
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
* Lemma 8.17, `Ye.lemma_8_17`: a lower bound for the ratio of the scaled gradient norms.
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

The objective gap hypotheses make explicit the positive domain of the two logarithms.
The conclusion strengthens the source's semidefinite conclusion to positive definiteness. -/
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
When $Q=0$, the zero direction leaves $X$ fixed. -/
noncomputable def semidefinitePrimalPotentialStep (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ α : ℝ) : Matrix n n ℝ :=
  let R := CFC.sqrt X
  let Q := semidefiniteProjectedGradient P X z ρ
  X - (α / ‖Q‖) • (R * Q * R)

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

end Ye
