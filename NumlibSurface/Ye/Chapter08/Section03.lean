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
* `Ye.semidefiniteProjectedGradient`: the scaled projected gradient for that trial.

## Main results

* Lemma 8.11, `Ye.lemma_8_11`: trace bounds for the log determinant of $I+X$.
* Corollary 8.12, `Ye.corollary_8_12`: the primal potential bound after a scaled perturbation.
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

/-- **Equations (8.13)–(8.15)** of [ye1997interior]. Let $R=X^{1/2}$,
$A'_i=RA_iR$, and $G_{ij}=A'_i\bullet A'_j$. For the trial at value $z$
the multiplier is $G^{-1}g-(C\bullet X-z)G^{-1}b/(n+\rho)$, where
$g_i=A'_i\bullet RCR$. The trial slack is $C-\sum_i y_i A_i$. -/
noncomputable def semidefiniteDualPotentialTrial (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ : ℝ) : (m → ℝ) × Matrix n n ℝ :=
  let R := CFC.sqrt X
  let A' := fun i => R * P.A i * R
  let G : Matrix m m ℝ := Matrix.of fun i j => matrixInner (A' i) (A' j)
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
