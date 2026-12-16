/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import Numlib.NumericalLinearAlgebra.Multigrid.ModelProblem
import Numlib.NumericalLinearAlgebra.Multigrid.ResidualCycle
import Numlib.NumericalLinearAlgebra.Multigrid.TwoGrid
import Numlib.NumericalLinearAlgebra.Multigrid.FullMultigrid
import Numlib.NumericalLinearAlgebra.Krylov.Convergence.Polynomial
import Numlib.LinearAlgebra.Matrix.KroneckerSum
import Numlib.LinearAlgebra.Matrix.Special.MMatrix

/-!
# Elman, Silvester and Wathen, Section 2.5: Multigrid

For a discrete Poisson system, interpolation and its transpose give the two grid transfers. An exact
Galerkin coarse solve removes the energy-orthogonal coarse component. Stationary sweeps before and
after this solve give the two-grid error and inverse-defect formulas [elman2014finite].

## Main definitions

* Equations (2.42)–(2.44), `ElmanSilvesterWathen.Chapter02.poissonGridTransfer`: prolongation by a
  coefficient matrix and restriction by its transpose.
* Equation (2.48), `ElmanSilvesterWathen.Chapter02.poissonCoarseCorrection`: the error operator of
  an exact coarse solve.
* Algorithms 2.5–2.6, `ElmanSilvesterWathen.Chapter02.algorithm_2_5` and
  `ElmanSilvesterWathen.Chapter02.algorithm_2_6`: two-grid iteration with stationary smoothing.
* Algorithm 2.7, `ElmanSilvesterWathen.Chapter02.algorithm_2_7`: the response of a V-cycle.
* Figure 2.6, `ElmanSilvesterWathen.Chapter02.poissonFullMultigrid`: nested iteration on a
  hierarchy.
* Section 2.5.3, `ElmanSilvesterWathen.Chapter02.amgCoarsening` and
  `ElmanSilvesterWathen.Chapter02.amgFirstLevelOperators`: classical coarsening and checked direct
  interpolation, producing one Galerkin coarse level.

## Main results

* Equation (2.49), `ElmanSilvesterWathen.Chapter02.algorithm_2_5_error`: the basic error operator
  factors into the presmoother and the coarse correction.
* Equations (2.51)–(2.52), `ElmanSilvesterWathen.Chapter02.algorithm_2_6_error` and
  `ElmanSilvesterWathen.Chapter02.algorithm_2_6_inverse_defect`: the post-smoother and the
  residual-coordinate inverse defect.
* Theorem 2.9, `ElmanSilvesterWathen.Chapter02.theorem_2_9_p1`: nested conforming $P_1$
  approximations with common homogeneous trace data, a uniform angle bound, stiffness coercivity and
  the fine mass bound satisfy (2.54). Equation (2.58) follows from the analogous three-dimensional
  gradient and mass estimates.
* Theorem 2.7, `ElmanSilvesterWathen.Chapter02.theorem_2_7`: uniform smoothing and approximation
  imply a mesh-independent basic two-grid contraction.
* Remark 2.6, `ElmanSilvesterWathen.Chapter02.remark_2_6`: an equal-sweep energy-contractive
  two-grid cycle gives an SPD response after any positive number of cycles.
* Problem 2.14, `ElmanSilvesterWathen.Chapter02.poissonMultigridRepeatedResponse_posDef`: the
  Galerkin V- and W-cycle errors with paired sweeps are positive semidefinite and self-adjoint in
  energy. Strict energy contraction gives an SPD response after any positive fixed number of cycles.
* Theorem 2.14, `ElmanSilvesterWathen.Chapter02.theorem_2_14`: two recursive W-cycle corrections
  square the coarse-level error factor. A two-grid factor $a ≤ 1/5$ gives the bound $5a/3 ≤ 1/3$ at
  every level. The Jacobi specialization assumes Galerkin stiffness, the approximation property, and
  a common smoothing scale.
* Theorem 2.15, `ElmanSilvesterWathen.Chapter02.theorem_2_15`: paired damped Jacobi sweeps give the
  level-independent factor $K/(K+k)$ under uniform spectral, parameter, and approximation bounds.
* The square-grid specialization `ElmanSilvesterWathen.Chapter02.theorem_2_15_uniformSquareQ1` uses
  the actual dyadic bilinear transfer, scalar damping denominator $3$, and level-independent
  spectral enclosure. It assumes the approximation property (2.54). The square mass lower bound and
  the conforming-basis bridge reduce that property to the uniform gradient estimate and continuous
  $H^2$ regularity.
* Lemmas 2.8 and 2.13, `ElmanSilvesterWathen.Chapter02.lemma_2_8` and
  `ElmanSilvesterWathen.Chapter02.lemma_2_13`: the lower mass bound controls the volume norm of a
  finite element source through its load vector.
* Theorem 2.10, `ElmanSilvesterWathen.Chapter02.theorem_2_10`: a common spectral enclosure and
  scaled Jacobi parameter bound give mesh-uniform smoothing.
* Proposition 2.12, `ElmanSilvesterWathen.Chapter02.proposition_2_12`: the least uniform bound over
  high-frequency square-stencil modes is $1/3$, at damping denominator $3$.
* Equation (2.55), `ElmanSilvesterWathen.Chapter02.q1_squareJacobi_spectrum`: scalar Jacobi on the
  square $Q_1$ tensor stencil acts on each sine mode by the stated cosine factor.
* Equations (1.123)–(1.124) and Problem 1.37,
  `ElmanSilvesterWathen.Chapter02.uniformSquareQ1Spectrum`: the assembled interior stiffness and the
  Jacobi smoother have complete orthogonal tensor sine bases. The stiffness extrema are attained at
  the frequencies stated in §1.6.
* Section 2.5.3, `ElmanSilvesterWathen.Chapter02.amgCoarsening_partition`: the first pass terminates
  with a disjoint coarse/fine partition.

## Deviations from the source

* **Paragraph after (2.49)** (correction). With a positive-definite fine operator and an exact
  Galerkin solve, the kernel of the coarse correction is the range of prolongation, as stated in
  `ElmanSilvesterWathen.Chapter02.poissonCoarseCorrection_ker`.
* **Remark 2.6** (reading). A statement of positive definiteness needs a contraction or a suitable
  smoothing hypothesis in addition to equal sweep counts.
* **Theorem 2.10** (implicit hypothesis). Uniformity uses a common upper bound on the Jacobi
  denominator in two dimensions, and an upper bound proportional to $h$ for the scaling in (2.57).
* **Theorem 2.15** (scope). The estimate assumes an explicit common spectral enclosure and
  denominator scaling, and the scaled Galerkin approximation bound.
* **Proposition 2.12** (reading). The optimum is for a common bound across the square grid family,
  as in Problem 2.16 and the footnote to the proposition.
* **Section 2.5.3** (reading). Strength excludes self edges and absent entries. The zero-importance
  branch empties the undecided class after assigning it to the fine class. Direct interpolation
  retains the full row sum printed in the source, including the diagonal. Its existence requires
  fine-row coverage for M-matrices.

## Not formalized

* For the physical square hierarchy, construct the conforming nodal bases, identify the stiffness,
  mass and inclusion with their explicit matrices, and supply the homogeneous interpolant and
  continuous $H^2$ regularity. Other physical W- and V-cycle instances, the concrete P₁ refinement
  theorem, the mesh estimates for (2.58), and the full multigrid work and accuracy estimates remain
  open.
* The geometric realization of the uniform square nodal basis and the Neumann transfer kernel in
  (2.50) remain open, along with the three-dimensional stencil.
* AMG coverage repair, automatic multilevel construction with a stopping policy, and convergence
  estimates for algebraically smooth error are pending.

* **Theorems 2.14–2.15, general geometric multigrid.** The mesh-independent rates on general
  quasi-uniform hierarchies require physical transfer bounds and approximation estimates.
* **Remark 2.17, higher-order geometric multigrid.** The comparison with low-order cycles requires
  stable transfers between polynomial degrees.
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix
open scoped Matrix Kronecker

section TwoGrid

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

local notation "L" => Matrix.toEuclideanLin

/-- **Equations (2.42)–(2.44)** of [elman2014finite]. The coefficient prolongation is
$P$ and restriction of the fine load or residual is by $P^T$. -/
def poissonGridTransfer (P : Matrix n m ℝ) : Multigrid.TransferPair ℝ (n → ℝ) (m → ℝ) :=
  { restrict := Pᵀ.mulVecLin, prolong := P.mulVecLin }

omit [DecidableEq n] [DecidableEq m] in
/-- Prolonging the coarse vector uses the coefficient interpolation matrix. -/
@[simp] theorem poissonGridTransfer_prolong (P : Matrix n m ℝ) (u : m → ℝ) :
    (poissonGridTransfer P).prolong u = P *ᵥ u := rfl

omit [DecidableEq n] [DecidableEq m] in
/-- Restricting a fine load uses the transpose, with no full-weighting factor. -/
@[simp] theorem poissonGridTransfer_restrict (P : Matrix n m ℝ) (r : n → ℝ) :
    (poissonGridTransfer P).restrict r = Pᵀ *ᵥ r := rfl

/-- **Equation (2.48)** of [elman2014finite]. The coarse stiffness is $P^TAP$. -/
def poissonCoarseMatrix (A : Matrix n n ℝ) (P : Matrix n m ℝ) : Matrix m m ℝ :=
  Pᵀ * A * P

omit [DecidableEq n] [DecidableEq m] in
/-- Full-column-rank prolongation gives a positive-definite Galerkin coarse matrix. -/
theorem poissonCoarseMatrix_posDef {A : Matrix n n ℝ} (hA : A.PosDef)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec) :
    (poissonCoarseMatrix A P).PosDef := by
  simpa [poissonCoarseMatrix, conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same hP

omit [DecidableEq n] in
/-- The inverse used in the two-grid step solves the restricted coarse equation
when the Galerkin matrix is invertible. -/
theorem poissonCoarseMatrix_mulVec_correction (A : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hC : IsUnit (poissonCoarseMatrix A P)) (r : n → ℝ) :
    poissonCoarseMatrix A P *ᵥ ((poissonCoarseMatrix A P)⁻¹ *ᵥ (Pᵀ *ᵥ r)) = Pᵀ *ᵥ r := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hC), one_mulVec]

/-- The coarse response sends a residual to the prolonged solution of the restricted
coarse equation. With an invertible coarse matrix it is $P(P^TAP)^{-1}P^T$. -/
noncomputable def poissonCoarseResponse (A : Matrix n n ℝ) (P : Matrix n m ℝ) :
    Matrix n n ℝ := P * (poissonCoarseMatrix A P)⁻¹ * Pᵀ

/-- The coarse-correction error matrix $I-P(P^TAP)^{-1}P^TA$. -/
noncomputable def poissonCoarseCorrection (A : Matrix n n ℝ) (P : Matrix n m ℝ) :
    Matrix n n ℝ := 1 - poissonCoarseResponse A P * A

/-- An exact Galerkin coarse correction leaves zero restricted residual. -/
theorem poissonCoarseCorrection_restrict (A : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hC : IsUnit (poissonCoarseMatrix A P)) :
    Pᵀ * A * poissonCoarseCorrection A P = 0 := by
  let Ac := poissonCoarseMatrix A P
  have hc : Ac * Ac⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hC)
  rw [poissonCoarseCorrection, Matrix.mul_sub, Matrix.mul_one, poissonCoarseResponse]
  have hmul : Pᵀ * A * (P * Ac⁻¹ * Pᵀ * A) = Ac * Ac⁻¹ * (Pᵀ * A) := by
    dsimp only [Ac, poissonCoarseMatrix]
    simp only [Matrix.mul_assoc]
  rw [hmul, hc, Matrix.one_mul, sub_self]

/-- The matrix form of coarse correction agrees with the energy-orthogonal
projector onto the complement of the prolongation range. -/
theorem poissonCoarseCorrection_eq_coarseCorrection (A : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : A.PosDef) (hC : IsUnit (poissonCoarseMatrix A P)) :
    L (poissonCoarseCorrection A P) =
      Multigrid.coarseCorrection (L A) hA.isSymmetricCoercive_toEuclideanLin (L P) := by
  let Ac := poissonCoarseMatrix A P
  have hc : Ac * Ac⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hC)
  ext1 x
  have hsolve : Multigrid.galerkinCoarse (L A) (L P) (L Ac⁻¹ (L Pᵀ (L A x))) =
      LinearMap.adjoint (L P) (L A x) := by
    rw [Multigrid.galerkinCoarse_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    simp only [← toEuclideanLin_mul_apply]
    have key : Pᵀ * (A * (P * (Ac⁻¹ * (Pᵀ * A)))) = Pᵀ * A := by
      rw [show Pᵀ * (A * (P * (Ac⁻¹ * (Pᵀ * A)))) = (Ac * Ac⁻¹) * (Pᵀ * A) by
        simp only [Ac, poissonCoarseMatrix, Matrix.mul_assoc], hc, Matrix.one_mul]
    rw [key]
  rw [Multigrid.coarseCorrection_apply, Multigrid.coarseProjection_apply_eq _ _ _ hsolve]
  simp only [Ac, poissonCoarseCorrection, poissonCoarseResponse, map_sub, toEuclideanLin_one,
    LinearMap.sub_apply, LinearMap.id_apply, toEuclideanLin_mul_apply]

/-- **Correction to the paragraph after (2.49)** of [elman2014finite].
The exact coarse-correction kernel is the prolongated coarse space. -/
theorem poissonCoarseCorrection_ker (A : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : A.PosDef) (hC : IsUnit (poissonCoarseMatrix A P)) :
    LinearMap.ker (L (poissonCoarseCorrection A P)) = LinearMap.range (L P) := by
  rw [poissonCoarseCorrection_eq_coarseCorrection A P hA hC, Multigrid.ker_coarseCorrection]

/-- **Algorithm 2.6** of [elman2014finite]. Apply $k$ pre-sweeps, the Galerkin
coarse inverse, and $s$ post-sweeps with the transposed response. The coarse
response solves the restricted equation when the coarse matrix is invertible.
Here $B=M^{-1}$ is the action of the stationary solver. -/
noncomputable def algorithm_2_6 (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (k s : ℕ) (b x : n → ℝ) : n → ℝ :=
  Multigrid.twoGridStep A.mulVecLin (poissonGridTransfer P)
    (poissonCoarseMatrix A P)⁻¹.mulVecLin 1 B.mulVecLin Bᵀ.mulVecLin k s b x

/-- **Algorithm 2.5** of [elman2014finite]. The basic two-grid step has no post-sweeps. -/
noncomputable def algorithm_2_5 (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (k : ℕ) (b x : n → ℝ) : n → ℝ :=
  algorithm_2_6 A B P k 0 b x

omit [DecidableEq n] in
private theorem coarseResponse_mulVecLin (A : Matrix n n ℝ) (P : Matrix n m ℝ) :
    (poissonGridTransfer P).coarseResponse (poissonCoarseMatrix A P)⁻¹.mulVecLin 1 =
      (poissonCoarseResponse A P).mulVecLin := by
  apply LinearMap.ext
  intro r
  simp only [Multigrid.TransferPair.coarseResponse_apply, poissonGridTransfer_prolong, one_smul,
    poissonGridTransfer_restrict, mulVecLin_apply, poissonCoarseResponse, mulVec_mulVec,
    Matrix.mul_assoc]

private theorem residualError_mulVecLin (A B : Matrix n n ℝ) :
    Multigrid.residualError A.mulVecLin B.mulVecLin = (1 - B * A).mulVecLin := by
  apply LinearMap.ext
  intro x
  simp only [Multigrid.residualError_apply, mulVecLin_apply, sub_mulVec, one_mulVec, mulVec_mulVec]

/-- **Equation (2.51)** of [elman2014finite]. An error in a solution of $Ax=b$
is propagated by $(I-B^TA)^s Q_c (I-BA)^k$. -/
theorem algorithm_2_6_error (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (k s : ℕ) {b u : n → ℝ} (hu : A *ᵥ u = b) (x : n → ℝ) :
    u - algorithm_2_6 A B P k s b x =
      ((1 - Bᵀ * A) ^ s * poissonCoarseCorrection A P * (1 - B * A) ^ k) *ᵥ (u - x) := by
  have h := Multigrid.twoGridStep_error A.mulVecLin (poissonGridTransfer P)
    (poissonCoarseMatrix A P)⁻¹.mulVecLin 1 B.mulVecLin Bᵀ.mulVecLin k s
    (show A.mulVecLin u = b from hu) x
  rw [coarseResponse_mulVecLin, residualError_mulVecLin A Bᵀ,
    residualError_mulVecLin A (poissonCoarseResponse A P), residualError_mulVecLin A B] at h
  have hpow (D : Matrix n n ℝ) (k : ℕ) : D.mulVecLin ^ k = (D ^ k).mulVecLin := by
    simpa only [toLin'_apply'] using (toLin'_pow D k).symm
  have hmul (D E : Matrix n n ℝ) : D.mulVecLin * E.mulVecLin = (D * E).mulVecLin :=
    (Matrix.mulVecLin_mul D E).symm
  simp only [hpow, hmul, mulVecLin_apply] at h
  exact h

/-- **Equation (2.49)** of [elman2014finite]. Without post-sweeps the error
matrix is $Q_c(I-BA)^k$. -/
theorem algorithm_2_5_error (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (k : ℕ) {b u : n → ℝ} (hu : A *ᵥ u = b) (x : n → ℝ) :
    u - algorithm_2_5 A B P k b x =
      (poissonCoarseCorrection A P * (1 - B * A) ^ k) *ᵥ (u - x) := by
  simpa [algorithm_2_5] using algorithm_2_6_error A B P k 0 hu x

/-- A sweep propagates the residual by $I-AB$ and the error by $I-BA$. -/
theorem poissonSmoother_intertwine (A B : Matrix n n ℝ) (k : ℕ) :
    A * (1 - B * A) ^ k = (1 - A * B) ^ k * A := by
  have h : SemiconjBy A (1 - B * A) (1 - A * B) := by
    change A * (1 - B * A) = (1 - A * B) * A
    noncomm_ring
  exact (h.pow_right k).eq

/-- **Equation (2.52)** of [elman2014finite]. The defect of one zero-start two-grid
application from the exact inverse is expressed in residual coordinates. -/
theorem algorithm_2_6_inverse_defect (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : IsUnit A) (k s : ℕ) (b : n → ℝ) :
    A⁻¹ *ᵥ b - algorithm_2_6 A B P k s b 0 =
      ((1 - Bᵀ * A) ^ s * (A⁻¹ - poissonCoarseResponse A P) * (1 - A * B) ^ k) *ᵥ b := by
  have hA' := (isUnit_iff_isUnit_det _).1 hA
  have hu : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv A hA', one_mulVec]
  have hQ : poissonCoarseCorrection A P = (A⁻¹ - poissonCoarseResponse A P) * A := by
    rw [poissonCoarseCorrection, Matrix.sub_mul, nonsing_inv_mul A hA']
  rw [algorithm_2_6_error A B P k s hu, sub_zero, mulVec_mulVec, hQ]
  rw [show (1 - Bᵀ * A) ^ s * ((A⁻¹ - poissonCoarseResponse A P) * A) *
      (1 - B * A) ^ k * A⁻¹ =
      (1 - Bᵀ * A) ^ s * (A⁻¹ - poissonCoarseResponse A P) *
        ((A * (1 - B * A) ^ k) * A⁻¹) by simp only [Matrix.mul_assoc],
    poissonSmoother_intertwine, Matrix.mul_assoc ((1 - A * B) ^ k),
    mul_nonsing_inv A hA', Matrix.mul_one]

end TwoGrid

/-! ### Nested bases and coefficient transfer -/

section BasisTransfer

variable {n m U W : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  [AddCommGroup U] [AddCommGroup W] [Module ℝ U] [Module ℝ W]

/-- **Equation (2.43)** of [elman2014finite]. The columns of prolongation are the
fine coefficients of the included coarse basis functions. If the fine basis is
nodal, its coordinate evaluations are the fine nodal values. -/
noncomputable def poissonBasisProlongation (coarse : Module.Basis m ℝ U)
    (fine : Module.Basis n ℝ W) (incl : U →ₗ[ℝ] W) : Matrix n m ℝ :=
  LinearMap.toMatrix coarse fine incl

omit [DecidableEq n] in
/-- The prolongated coefficients represent the included coarse function. -/
theorem poissonBasisProlongation_mulVec (coarse : Module.Basis m ℝ U)
    (fine : Module.Basis n ℝ W) (incl : U →ₗ[ℝ] W) (u : U) :
    poissonBasisProlongation coarse fine incl *ᵥ coarse.repr u = fine.repr (incl u) :=
  LinearMap.toMatrix_mulVec_repr _ _ _ _

omit [DecidableEq n] in
/-- **Equation (2.44)** of [elman2014finite]. The same load functional evaluated in
the coarse basis gives the transpose of prolongation applied to the fine load. -/
theorem poissonBasisProlongation_transpose_load (coarse : Module.Basis m ℝ U)
    (fine : Module.Basis n ℝ W) (incl : U →ₗ[ℝ] W) (ell : W →ₗ[ℝ] ℝ) :
    (poissonBasisProlongation coarse fine incl)ᵀ *ᵥ (fun i => ell (fine i)) =
      fun j => ell (incl (coarse j)) := by
  funext j
  calc
    _ = ∑ i, fine.repr (incl (coarse j)) i * ell (fine i) := by
      simp only [Matrix.mulVec, dotProduct, transpose_apply, poissonBasisProlongation,
        LinearMap.toMatrix_apply]
    _ = ell (∑ i, fine.repr (incl (coarse j)) i • fine i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [fine.sum_repr]

end BasisTransfer

/-! ### Uniform transfers and the square-grid stencil -/

section UniformTransfer

/-- **Equation (2.43)** of [elman2014finite]. A coarse interior nodal value is copied
at its fine-grid location. Indices here are zero based among interior nodes. -/
theorem poissonLinearProlong_coarseNode (m : ℕ) (u : Fin m → ℝ) (j : Fin m) :
    (Multigrid.linearInterpolation m *ᵥ u) ⟨2 * j + 1, by omega⟩ = u j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [Multigrid.linearInterpolation_apply]
  · intro k _ hk
    have hne : (k : ℕ) ≠ (j : ℕ) := fun h => hk (Fin.ext h)
    rw [Multigrid.linearInterpolation_apply]
    norm_num
    split_ifs <;> first | omega | simp
  · simp

/-- **Equations (2.45)–(2.47)** of [elman2014finite]. On the uniform one-dimensional
Dirichlet grid, subtracting the interpolant of the coarse nodal samples leaves
a detail that vanishes at every coarse node. -/
theorem poissonGridErrorDecomposition (m : ℕ) (e : Fin (2 * m + 1) → ℝ) :
    let J : Fin m → Fin (2 * m + 1) := fun j => ⟨2 * j + 1, by omega⟩
    let coarse := Multigrid.linearInterpolation m *ᵥ (e ∘ J)
    let detail := e - coarse
    e = coarse + detail ∧ ∀ j, detail (J j) = 0 := by
  intro J coarse detail
  constructor
  · dsimp [detail]
    abel
  · intro j
    change e (J j) - (Multigrid.linearInterpolation m *ᵥ (e ∘ J)) (J j) = 0
    rw [poissonLinearProlong_coarseNode m (e ∘ J) j, Function.comp_apply, sub_self]

/-- **Equation (2.44)** of [elman2014finite] on the one-dimensional interior grid.
The Galerkin residual restriction stencil is $(1/2,1,1/2)$. -/
theorem poissonLinearRestrict_apply (m : ℕ) (r : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    ((Multigrid.linearInterpolation m)ᵀ *ᵥ r) j =
      (r ⟨2 * j, by omega⟩ + 2 * r ⟨2 * j + 1, by omega⟩ +
        r ⟨2 * j + 2, by omega⟩) / 2 := by
  have hp : (Multigrid.linearInterpolation m)ᵀ = (2 : ℝ) • Multigrid.fullWeighting m := by
    rw [Multigrid.fullWeighting, smul_smul]
    norm_num
  rw [hp, smul_mulVec, Pi.smul_apply, Multigrid.fullWeighting_mulVec_apply]
  ring

/-- For the unscaled one-dimensional second-difference stencil, Galerkin coarsening
with unscaled transpose restriction yields one half of the coarse stencil. -/
theorem poissonLinear_coarseStencil (m : ℕ) :
    poissonCoarseMatrix (symmTridiagonalToeplitz (2 * m + 1) (-1) 2)
      (Multigrid.linearInterpolation m) = (1 / 2 : ℝ) • symmTridiagonalToeplitz m (-1) 2 := by
  have hp : (Multigrid.linearInterpolation m)ᵀ = (2 : ℝ) • Multigrid.fullWeighting m := by
    rw [Multigrid.fullWeighting, smul_smul]
    norm_num
  rw [poissonCoarseMatrix, hp, Matrix.smul_mul, Matrix.smul_mul,
    Multigrid.fullWeighting_mul_mul_linearInterpolation, smul_smul]
  norm_num

/-- Bilinear transfer applies the two one-dimensional prolongations to an elementary
tensor of coarse nodal values. -/
theorem poissonBilinearProlong_tensors (m : ℕ) (u v : Fin m → ℝ) :
    (Multigrid.linearInterpolation m ⊗ₖ Multigrid.linearInterpolation m) *ᵥ
      kroneckerVec u v =
    kroneckerVec (Multigrid.linearInterpolation m *ᵥ u)
      (Multigrid.linearInterpolation m *ᵥ v) :=
  kronecker_mulVec _ _ _ _

end UniformTransfer

section SquareStencil

open scoped InnerProductSpace

/-- The uniform square $Q_1$ Poisson stiffness stencil with $n$ interior nodes in each
direction. It is the sum of the one-dimensional stiffness–mass and mass–stiffness tensors,
with the mesh factors canceled. -/
noncomputable def poissonSquareQ1Stencil (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  let T := symmTridiagonalToeplitz n (-1) 2
  let Q := symmTridiagonalToeplitz n (1 / 6) (2 / 3)
  T ⊗ₖ Q + Q ⊗ₖ T

/-- The cosine of the sine-mode angle on the interior Dirichlet grid. -/
noncomputable def poissonSineCos {n : ℕ} (i : Fin n) : ℝ :=
  Real.cos ((((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

/-- The tensor sine modes diagonalize the nine-point square $Q_1$ stiffness stencil. -/
theorem poissonSquareQ1Stencil_sine (n : ℕ) (i j : Fin n) :
    poissonSquareQ1Stencil n *ᵥ kroneckerVec (sineVec n i) (sineVec n j) =
      ((8 - 2 * (poissonSineCos i + poissonSineCos j) - 4 * poissonSineCos i * poissonSineCos j) /
      3) •
        kroneckerVec (sineVec n i) (sineVec n j) := by
  simp only [poissonSquareQ1Stencil, add_mulVec, kronecker_mulVec,
    symmTridiagonalToeplitz_mulVec_sineVec]
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kroneckerVec, poissonSineCos]
  ring

/-- **Equation (2.55)** of [elman2014finite]. Scalar Jacobi smoothing damps each square
$Q_1$ sine mode by the stated cosine factor. The book's number of cells is $n+1$. -/
theorem q1_squareJacobi_spectrum (n : ℕ) {θ : ℝ} (hθ : θ ≠ 0) (i j : Fin n) :
    (1 - θ⁻¹ • poissonSquareQ1Stencil n) *ᵥ kroneckerVec (sineVec n i) (sineVec n j) =
      (1 - 8 / (3 * θ) + 2 * (poissonSineCos i + poissonSineCos j) / (3 * θ) +
        4 * poissonSineCos i * poissonSineCos j / (3 * θ)) •
        kroneckerVec (sineVec n i) (sineVec n j) := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, poissonSquareQ1Stencil_sine]
  funext q
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem squareHighMode_interval {c d : ℝ}
    (hc₀ : -1 ≤ c) (hc₁ : c ≤ 0) (hd₀ : -1 ≤ d) (hd₁ : d ≤ 1) :
    2 ≤ (8 - 2 * (c + d) - 4 * c * d) / 3 ∧
      (8 - 2 * (c + d) - 4 * c * d) / 3 ≤ 4 := by
  rcases le_total 0 (2 + 4 * c) with hc | hc
  · constructor
    · nlinarith [mul_nonneg hc (sub_nonneg.mpr hd₁)]
    · nlinarith [mul_nonneg hc (show 0 ≤ d + 1 by linarith)]
  · constructor
    · nlinarith [mul_nonneg (neg_nonneg.mpr hc) (show 0 ≤ d + 1 by linarith)]
    · nlinarith [mul_nonneg (neg_nonneg.mpr hc) (sub_nonneg.mpr hd₁)]

private theorem poissonSineCos_nonpos {n : ℕ} (i : Fin n)
    (hi : ((n : ℝ) + 1) / 2 ≤ ((i : ℕ) : ℝ) + 1) : poissonSineCos i ≤ 0 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hi' : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · apply (le_div_iff₀ hn).2
    nlinarith [mul_le_mul_of_nonneg_right hi Real.pi_pos.le]
  · apply (div_le_iff₀ hn).2
    nlinarith [mul_le_mul_of_nonneg_right (show ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 by linarith)
      Real.pi_pos.le, mul_nonneg hn.le Real.pi_pos.le]

/-- **Proposition 2.12**, finite-grid bound. At the damping denominator $θ=3$,
the absolute Jacobi factor of any tensor sine mode with a frequency at least half
the one-dimensional cell count is at most $1/3$. -/
theorem poissonSquareQ1_highFrequency_bound {n : ℕ} (i j : Fin n)
    (hhigh : ((n : ℝ) + 1) / 2 ≤ ((i : ℕ) : ℝ) + 1 ∨
      ((n : ℝ) + 1) / 2 ≤ ((j : ℕ) : ℝ) + 1) :
    |1 - 8 / (3 * 3 : ℝ) + 2 * (poissonSineCos i + poissonSineCos j) / (3 * 3) +
      4 * poissonSineCos i * poissonSineCos j / (3 * 3)| ≤ 1 / 3 := by
  have hlo (r : Fin n) : -1 ≤ poissonSineCos r := Real.neg_one_le_cos _
  have hhi (r : Fin n) : poissonSineCos r ≤ 1 := Real.cos_le_one _
  have hb : 2 ≤ (8 - 2 * (poissonSineCos i + poissonSineCos j) -
      4 * poissonSineCos i * poissonSineCos j) / 3 ∧
      (8 - 2 * (poissonSineCos i + poissonSineCos j) -
        4 * poissonSineCos i * poissonSineCos j) / 3 ≤ 4 := by
    rcases hhigh with hi | hj
    · exact squareHighMode_interval (hlo i) (poissonSineCos_nonpos i hi) (hlo j) (hhi j)
    · have h := squareHighMode_interval (hlo j) (poissonSineCos_nonpos j hj) (hlo i) (hhi i)
      constructor <;> nlinarith [h.1, h.2]
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

/-- The mesh-uniform bound for scalar Jacobi on strict high-frequency sine
modes of the square $Q_1$ stencil. Here $n+1$ is the number of cells. -/
def poissonSquareQ1HighFrequencyBound (θ β : ℝ) : Prop :=
  ∀ (n : ℕ) (i j : Fin n),
    ((n : ℝ) + 1) / 2 < ((i : ℕ) : ℝ) + 1 ∨ ((n : ℝ) + 1) / 2 < ((j : ℕ) : ℝ) + 1 →
    |1 - ((8 - 2 * (poissonSineCos i + poissonSineCos j) -
      4 * poissonSineCos i * poissonSineCos j) / 3) / θ| ≤ β

/-- The optimal damping denominator is $9/8$ times each diagonal entry. -/
theorem poissonSquareQ1Stencil_optimalDamping_eq_diag (n : ℕ) (i : Fin n × Fin n) :
    (3 : ℝ) = 9 / 8 * poissonSquareQ1Stencil n i i := by
  norm_num [poissonSquareQ1Stencil, Matrix.kronecker_apply,
    symmTridiagonalToeplitz_apply_self]

section SquareSharpness

open Filter
open scoped Topology

private def poissonSquareNearHalf (k : ℕ) : Fin (2 * k + 3) := ⟨k + 2, by omega⟩

private def poissonSquareLast (k : ℕ) : Fin (2 * k + 3) := ⟨2 * k + 2, by omega⟩

private theorem poissonSquareLimits :
    Tendsto (fun k : ℕ => poissonSineCos (0 : Fin (2 * k + 3))) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => poissonSineCos (poissonSquareNearHalf k)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => poissonSineCos (poissonSquareLast k)) atTop (𝓝 (-1)) := by
  let δ (k : ℕ) := Real.pi / (2 * (k : ℝ) + 4)
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 4) atTop atTop :=
    (hnat.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hden).const_mul Real.pi
    simpa [δ, Function.comp_def, div_eq_mul_inv] using h
  have hhalf : Tendsto (fun k => Real.pi / 2 + δ k) atTop (𝓝 (Real.pi / 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδ
  have hlast : Tendsto (fun k => Real.pi - δ k) atTop (𝓝 Real.pi) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hδ
  refine ⟨?_, ?_, ?_⟩
  · have hh := (Real.continuous_cos.tendsto 0).comp hδ
    rw [Real.cos_zero] at hh
    apply hh.congr
    intro k
    change Real.cos (δ k) = Real.cos
      ((((0 : Fin (2 * k + 3)) : ℕ) + 1 : ℝ) * Real.pi / (((2 * k + 3 : ℕ) : ℝ) + 1))
    congr 1
    simp [δ, Nat.cast_add, Nat.cast_mul]
    ring
  · have hh := (Real.continuous_cos.tendsto (Real.pi / 2)).comp hhalf
    rw [Real.cos_pi_div_two] at hh
    apply hh.congr
    intro k
    change Real.cos _ = Real.cos _
    congr 1
    simp only [poissonSquareNearHalf, δ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hk : 0 < (2 : ℝ) * (k : ℝ) + 4 := by positivity
    have hk' : 0 < (2 : ℝ) * (k : ℝ) + 3 + 1 := by positivity
    field_simp [hk.ne', hk'.ne']
    ring
  · have hh := (Real.continuous_cos.tendsto Real.pi).comp hlast
    rw [Real.cos_pi] at hh
    apply hh.congr
    intro k
    change Real.cos _ = Real.cos _
    congr 1
    simp only [poissonSquareLast, δ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hk : 0 < (2 : ℝ) * (k : ℝ) + 4 := by positivity
    have hk' : 0 < (2 : ℝ) * (k : ℝ) + 3 + 1 := by positivity
    field_simp [hk.ne', hk'.ne']
    ring

private theorem poissonSquareEndpointBounds {θ β : ℝ}
    (hb : poissonSquareQ1HighFrequencyBound θ β) : |1 - 2 / θ| ≤ β ∧ |1 - 4 / θ| ≤ β := by
  obtain ⟨hzero, hhalf, hlast⟩ := poissonSquareLimits
  have hendpoint (m : (k : ℕ) → Fin (2 * k + 3)) (c : ℝ)
      (hm : Tendsto (fun k => poissonSineCos (m k)) atTop (𝓝 c))
      (hhigh : ∀ k : ℕ, (((2 * k + 3 : ℕ) : ℝ) + 1) / 2 <
        (((m k : Fin (2 * k + 3)) : ℕ) : ℝ) + 1) :
      |1 - ((8 - 2 * (c + 1) - 4 * c * 1) / 3) / θ| ≤ β := by
    have hsum := (hm.add hzero).const_mul (2 : ℝ)
    have hprod := (hm.const_mul (4 : ℝ)).mul hzero
    have h8 : Tendsto (fun _ : ℕ => (8 : ℝ)) atTop (𝓝 8) := tendsto_const_nhds
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hq := ((h8.sub hsum).sub hprod).div_const (3 : ℝ)
    have hfac := (h1.sub (hq.div_const θ)).abs
    exact le_of_tendsto hfac (Eventually.of_forall fun k => hb _ _ _ (Or.inl (hhigh k)))
  have h₁ := hendpoint poissonSquareNearHalf 0 hhalf (fun k => by
    simp only [poissonSquareNearHalf, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith)
  have h₂ := hendpoint poissonSquareLast (-1) hlast (fun k => by
    simp only [poissonSquareLast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) k])
  constructor
  · convert h₁ using 3; norm_num
  · convert h₂ using 3; norm_num

/-- **Proposition 2.12** and **Problem 2.16** of [elman2014finite].
The smallest bound valid across all grids is $1/3$, attained only at $θ=3$.
Two sequences of strict high modes yield the limiting stiffness factors $2$ and $4$. -/
theorem proposition_2_12 :
    poissonSquareQ1HighFrequencyBound 3 (1 / 3) ∧
      ∀ {θ β : ℝ}, 0 < θ → poissonSquareQ1HighFrequencyBound θ β →
        1 / 3 ≤ β ∧ (β ≤ 1 / 3 → θ = 3) := by
  constructor
  · intro n i j hhigh
    have hh := poissonSquareQ1_highFrequency_bound i j (hhigh.elim
      (fun h => Or.inl h.le) (fun h => Or.inr h.le))
    convert hh using 2; ring
  intro θ β hθ hb
  obtain ⟨h₂, h₄⟩ := poissonSquareEndpointBounds hb
  have hupper := (abs_le.mp h₂).2
  have hlower := (abs_le.mp h₄).1
  constructor
  · by_contra! hβ
    have h₁ : (2 / 3 : ℝ) < 2 / θ := by linarith
    have h₂' : (4 / θ : ℝ) < 4 / 3 := by linarith
    have h₃ := (lt_div_iff₀ hθ).1 h₁
    have h₄' := (div_lt_iff₀ hθ).1 h₂'
    linarith
  · intro hβ
    have h₁ : (2 / 3 : ℝ) ≤ 2 / θ := by linarith
    have h₂' : (4 / θ : ℝ) ≤ 4 / 3 := by linarith
    have h₃ := (le_div_iff₀ hθ).1 h₁
    have h₄' := (div_le_iff₀ hθ).1 h₂'
    linarith

end SquareSharpness

private theorem linearIndependent_of_orthogonal_dot {I J : Type*} [Fintype J]
    (v : I → J → ℝ) (hne : ∀ i, v i ≠ 0)
    (hortho : Pairwise fun i j => v i ⬝ᵥ v j = 0) : LinearIndependent ℝ v := by
  let e := WithLp.linearEquiv 2 ℝ (J → ℝ)
  have h : LinearIndependent ℝ (fun i => e.symm (v i)) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
    · intro i hi
      apply hne i
      simpa using congrArg e hi
    · intro i j hij
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [e] using hortho hij.symm
  have hm := h.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  change LinearIndependent ℝ (e ∘ fun i => e.symm (v i)) at hm
  rwa [show (e ∘ fun i => e.symm (v i)) = v from funext fun i => e.apply_symm_apply _] at hm

/-- The Dirichlet sine vectors form a basis on the one-dimensional interior grid.
Their dot products are given by `Matrix.dotProduct_sineVec`. -/
noncomputable def poissonSineBasis (n : ℕ) : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (sineVec n)
    (linearIndependent_of_orthogonal_dot _ (fun i hi => by
      have h : (0 : ℝ) = ((n : ℝ) + 1) / 2 := by
        simpa [hi] using dotProduct_sineVec i i
      exact (ne_of_lt (by positivity)) h) (fun i j hij => by simp [dotProduct_sineVec, hij]))
    (Module.finrank_fintype_fun_eq_card ℝ).symm

/-- The $i$th vector of `poissonSineBasis` is the sine vector indexed by $i$. -/
@[simp]
theorem poissonSineBasis_apply (n : ℕ) (i : Fin n) : poissonSineBasis n i = sineVec n i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i

/-- Tensor sine modes on the interior nodes of the square Dirichlet grid. -/
noncomputable def poissonSquareSineMode (n : ℕ) (k : Fin n × Fin n) : Fin n × Fin n → ℝ :=
  kroneckerVec (sineVec n k.1) (sineVec n k.2)

/-- The exact dot products of the square-grid modes, including their normalization. -/
theorem poissonSquareSineMode_dot (n : ℕ) (i j : Fin n × Fin n) :
    poissonSquareSineMode n i ⬝ᵥ poissonSquareSineMode n j =
      if i = j then (((n : ℝ) + 1) / 2) ^ 2 else 0 := by
  rw [poissonSquareSineMode, poissonSquareSineMode, kroneckerVec_dotProduct_kroneckerVec,
    dotProduct_sineVec, dotProduct_sineVec]
  simp only [Prod.ext_iff]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [h₁, h₂, pow_two]

/-- The tensor sine modes form a complete orthogonal basis on a square Dirichlet grid. -/
noncomputable def poissonSquareSineBasis (n : ℕ) :
    Module.Basis (Fin n × Fin n) ℝ (Fin n × Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (poissonSquareSineMode n)
    (linearIndependent_of_orthogonal_dot _ (fun i hi => by
      have h : (0 : ℝ) = (((n : ℝ) + 1) / 2) ^ 2 := by
        simpa [hi] using poissonSquareSineMode_dot n i i
      exact (ne_of_lt (by positivity)) h) (fun i j hij => by simp [poissonSquareSineMode_dot, hij]))
    (Module.finrank_fintype_fun_eq_card ℝ).symm

/-- The square sine basis at $(i,j)$ is the tensor product sine mode indexed by $(i,j)$. -/
@[simp]
theorem poissonSquareSineBasis_apply (n : ℕ) (i : Fin n × Fin n) :
    poissonSquareSineBasis n i = poissonSquareSineMode n i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i

/-- **Equation (1.123)** of [elman2014finite]. The stiffness eigenvalue of a square sine mode. -/
noncomputable def poissonSquareQ1Eigenvalue (n : ℕ) (i : Fin n × Fin n) : ℝ :=
  (8 - 2 * (poissonSineCos i.1 + poissonSineCos i.2) -
    4 * poissonSineCos i.1 * poissonSineCos i.2) / 3

private theorem hasEigenvalue_iff_of_eigenbasis {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis I ℝ V) (A : Module.End ℝ V) (ev : I → ℝ)
    (h : ∀ i, A (b i) = ev i • b i) (μ : ℝ) :
    A.HasEigenvalue μ ↔ ∃ i, ev i = μ := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hcoord (i : I) : (b.coord i).comp A = ev i • b.coord i := by
      classical
      apply b.ext
      intro j
      simp only [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with hij
      · rw [hij]
      · simp
    by_contra hn
    apply (Module.End.hasEigenvector_iff.mp hv).2
    apply b.repr.injective
    ext i
    have he := DFunLike.congr_fun (hcoord i) v
    simp only [LinearMap.comp_apply, hv.apply_eq_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Module.Basis.coord_apply] at he
    have hz := (mul_eq_zero.mp (show (μ - ev i) * b.repr v i = 0 by
      rw [sub_mul, sub_eq_zero]; exact he)).resolve_left
        (sub_ne_zero.mpr (fun hEq => hn ⟨i, hEq.symm⟩))
    simpa using hz
  · rintro ⟨i, rfl⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := b i)
    exact Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (h i), b.ne_zero i⟩

/-- **Equations (1.123)–(1.124)** of [elman2014finite]. The complete square Dirichlet
stiffness spectrum is indexed by pairs of interior sine frequencies. -/
theorem poissonSquareQ1_hasEigenvalue_iff (n : ℕ) (μ : ℝ) :
    Module.End.HasEigenvalue (poissonSquareQ1Stencil n).mulVecLin μ ↔
      ∃ i : Fin n × Fin n, poissonSquareQ1Eigenvalue n i = μ := by
  refine hasEigenvalue_iff_of_eigenbasis (poissonSquareSineBasis n) _ _ (fun i => ?_) μ
  simpa only [poissonSquareSineBasis_apply, Matrix.mulVecLin_apply, poissonSquareSineMode,
    poissonSquareQ1Eigenvalue] using
    poissonSquareQ1Stencil_sine n i.1 i.2

/-- **Equation (2.55)** of [elman2014finite]. A real scalar $\mu$ is an eigenvalue of the square
Dirichlet Jacobi error operator exactly when $\mu=1-\theta^{-1}\lambda_{ij}$ for some stiffness
eigenvalue $\lambda_{ij}$ indexed by the tensor sine basis. At $\theta=0$ the error operator is
the identity under Lean's convention for inversion. -/
theorem poissonSquareJacobi_hasEigenvalue_iff (n : ℕ) (θ μ : ℝ) :
    Module.End.HasEigenvalue (1 - θ⁻¹ • poissonSquareQ1Stencil n : Matrix _ _ ℝ).mulVecLin μ ↔
      ∃ i : Fin n × Fin n, 1 - θ⁻¹ * poissonSquareQ1Eigenvalue n i = μ := by
  refine hasEigenvalue_iff_of_eigenbasis (poissonSquareSineBasis n) _ _ (fun i => ?_) μ
  simp only [poissonSquareSineBasis_apply, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec,
    smul_mulVec]
  change poissonSquareSineMode n i - θ⁻¹ •
    (poissonSquareQ1Stencil n *ᵥ poissonSquareSineMode n i) = _
  have he : poissonSquareQ1Stencil n *ᵥ poissonSquareSineMode n i =
      poissonSquareQ1Eigenvalue n i • poissonSquareSineMode n i :=
    poissonSquareQ1Stencil_sine n i.1 i.2
  rw [he, smul_smul, sub_smul, one_smul]
private noncomputable def poissonSquareSymbol (x y : ℝ) : ℝ := (8 - 2 * (x + y) - 4 * x * y) / 3

private theorem affine_mem_Icc_of_endpoints {l r x a b L U : ℝ}
    (hx : x ∈ Set.Icc l r) (hl : a * l + b ∈ Set.Icc L U) (hr : a * r + b ∈ Set.Icc L U) :
    a * x + b ∈ Set.Icc L U := by
  rcases le_or_gt 0 a with ha | ha
  · exact ⟨hl.1.trans (add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (le_refl b)),
      (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (le_refl b)).trans hr.2⟩
  · exact ⟨hr.1.trans (add_le_add (mul_le_mul_of_nonpos_left hx.2 ha.le) (le_refl b)),
      (add_le_add (mul_le_mul_of_nonpos_left hx.1 ha.le) (le_refl b)).trans hl.2⟩

private theorem square_symbol_mem_Icc {a x y : ℝ} (ha : 0 ≤ a) (ha' : a = 0 ∨ 1 / 2 ≤ a)
    (hx : x ∈ Set.Icc (-a) a) (hy : y ∈ Set.Icc (-a) a) :
    poissonSquareSymbol x y ∈ Set.Icc (poissonSquareSymbol a a) (poissonSquareSymbol a (-a)) := by
  let L := poissonSquareSymbol a a
  let U := poissonSquareSymbol a (-a)
  have hLU : L ≤ U := by
    dsimp [L, U, poissonSquareSymbol]
    nlinarith [sq_nonneg a]
  have hcorner : poissonSquareSymbol (-a) (-a) ∈ Set.Icc L U := by
    constructor
    · dsimp [L, poissonSquareSymbol]
      nlinarith
    · dsimp [U, poissonSquareSymbol]
      rcases ha' with rfl | h
      · norm_num
      · nlinarith [mul_nonneg ha (sub_nonneg.mpr (show 1 ≤ 2 * a by linarith))]
  have hswap : poissonSquareSymbol (-a) a = U := by dsimp [U, poissonSquareSymbol]; ring
  have hone (t : ℝ) (ht₁ : poissonSquareSymbol t (-a) ∈ Set.Icc L U)
      (ht₂ : poissonSquareSymbol t a ∈ Set.Icc L U) :
      poissonSquareSymbol t y ∈ Set.Icc L U := by
    have he (s : ℝ) : poissonSquareSymbol t s = ((-2 - 4 * t) / 3) * s + (8 - 2 * t) / 3 := by
      unfold poissonSquareSymbol
      ring
    rw [he] at ht₁ ht₂ ⊢
    exact affine_mem_Icc_of_endpoints hy ht₁ ht₂
  have hminus := hone (-a) hcorner (by rw [hswap]; exact ⟨hLU, le_rfl⟩)
  have hplus := hone a ⟨hLU, le_rfl⟩ ⟨le_rfl, hLU⟩
  have he (s : ℝ) : poissonSquareSymbol s y = ((-2 - 4 * y) / 3) * s + (8 - 2 * y) / 3 := by
    unfold poissonSquareSymbol
    ring
  rw [he] at hminus hplus ⊢
  exact affine_mem_Icc_of_endpoints hx hminus hplus

private theorem poissonSineCos_antitone (n : ℕ) : Antitone (@poissonSineCos n) := by
  intro i j hij
  apply Real.strictAntiOn_cos.antitoneOn
  · exact ⟨(angle_pos n i).le, (angle_lt_pi n i).le⟩
  · exact ⟨(angle_pos n j).le, (angle_lt_pi n j).le⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hij) Real.pi_pos.le

private theorem poissonSineCos_first (n : ℕ) :
    poissonSineCos (0 : Fin (n + 1)) = Real.cos (Real.pi / ((n : ℝ) + 2)) := by
  unfold poissonSineCos
  apply congrArg Real.cos
  norm_num [Fin.val_zero, Nat.cast_add, add_assoc]

private theorem poissonSineCos_last (n : ℕ) :
    poissonSineCos (Fin.last n) = -Real.cos (Real.pi / ((n : ℝ) + 2)) := by
  rw [← Real.cos_pi_sub, poissonSineCos]
  congr 1
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem poissonSineCos_first_lower (n : ℕ) :
    let a := Real.cos (Real.pi / ((n : ℝ) + 2))
    0 ≤ a ∧ (a = 0 ∨ 1 / 2 ≤ a) := by
  cases n with
  | zero =>
      norm_num [Real.cos_pi_div_two]
  | succ n =>
      have hden : (3 : ℝ) ≤ (n.succ : ℝ) + 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hangle : Real.pi / ((n.succ : ℝ) + 2) ≤ Real.pi / 3 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hden
      have hhalf : 1 / 2 ≤ Real.cos (Real.pi / ((n.succ : ℝ) + 2)) := by
        rw [← Real.cos_pi_div_three]
        apply Real.strictAntiOn_cos.antitoneOn _ _ hangle
        · exact ⟨by positivity, hangle.trans (by linarith [Real.pi_pos])⟩
        · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
      exact ⟨by linarith, Or.inr hhalf⟩

/-- The exact smallest and largest eigenvalues in §1.6. Here `n + 1` is the number
of interior nodes per axis, and one more cell lies along each axis. -/
theorem poissonSquareQ1Eigenvalue_extrema (n : ℕ) :
    let a := Real.cos (Real.pi / ((n : ℝ) + 2))
    let lower := (8 - 4 * a - 4 * a ^ 2) / 3
    let upper := (8 + 4 * a ^ 2) / 3
    poissonSquareQ1Eigenvalue (n + 1) (0, 0) = lower ∧
      poissonSquareQ1Eigenvalue (n + 1) (0, Fin.last n) = upper ∧
      poissonSquareQ1Eigenvalue (n + 1) (Fin.last n, 0) = upper ∧
      ∀ i, poissonSquareQ1Eigenvalue (n + 1) i ∈ Set.Icc lower upper := by
  dsimp only
  let a := Real.cos (Real.pi / ((n : ℝ) + 2))
  have hmin : poissonSquareSymbol a a = (8 - 4 * a - 4 * a ^ 2) / 3 := by
    unfold poissonSquareSymbol
    ring
  have hmax : poissonSquareSymbol a (-a) = (8 + 4 * a ^ 2) / 3 := by
    unfold poissonSquareSymbol
    ring
  have hmax' : poissonSquareSymbol (-a) a = (8 + 4 * a ^ 2) / 3 := by
    unfold poissonSquareSymbol
    ring
  have hcos (i : Fin (n + 1)) : poissonSineCos i ∈ Set.Icc (-a) a := by
    constructor
    · change -Real.cos (Real.pi / ((n : ℝ) + 2)) ≤ poissonSineCos i
      rw [← poissonSineCos_last n]
      exact poissonSineCos_antitone _ (Fin.le_last i)
    · change poissonSineCos i ≤ Real.cos (Real.pi / ((n : ℝ) + 2))
      rw [← poissonSineCos_first n]
      exact poissonSineCos_antitone _ (Fin.zero_le i)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · change poissonSquareSymbol (poissonSineCos (0 : Fin (n + 1)))
      (poissonSineCos (0 : Fin (n + 1))) = _
    rw [poissonSineCos_first]
    exact hmin
  · change poissonSquareSymbol (poissonSineCos (0 : Fin (n + 1)))
      (poissonSineCos (Fin.last n)) = _
    rw [poissonSineCos_first, poissonSineCos_last]
    exact hmax
  · change poissonSquareSymbol (poissonSineCos (Fin.last n))
      (poissonSineCos (0 : Fin (n + 1))) = _
    rw [poissonSineCos_first, poissonSineCos_last]
    exact hmax'
  · have ha := poissonSineCos_first_lower n
    change _ ∈ Set.Icc ((8 - 4 * a - 4 * a ^ 2) / 3) ((8 + 4 * a ^ 2) / 3)
    rw [← hmin, ← hmax]
    exact square_symbol_mem_Icc ha.1 ha.2 (hcos i.1) (hcos i.2)

/-- The scatter from the two nodes of a uniform interval cell into interior
degrees of freedom. Boundary nodes have zero columns in this scatter. -/
def poissonInteriorAxisScatter (n : ℕ) (cell : Fin (n + 1)) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i p => if (cell : ℕ) + (p : ℕ) = (i : ℕ) + 1 then 1 else 0

private theorem poissonAxisScatter_sum_slots {n : ℕ} (i j : Fin n) (p q : Fin 2) (z : ℝ) :
    (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c i p * z *
      poissonInteriorAxisScatter n c j q) =
      if (i : ℕ) + (q : ℕ) = (j : ℕ) + (p : ℕ) then z else 0 := by
  let c₀ : Fin (n + 1) := if p = 0 then i.succ else i.castSucc
  have hc : (c₀ : ℕ) + (p : ℕ) = (i : ℕ) + 1 := by
    fin_cases p <;> simp [c₀]
  have he (c : Fin (n + 1)) : (c : ℕ) + (p : ℕ) = (i : ℕ) + 1 ↔ c = c₀ := by
    rw [Fin.ext_iff]
    omega
  have hj : (c₀ : ℕ) + (q : ℕ) = (j : ℕ) + 1 ↔
      (i : ℕ) + (q : ℕ) = (j : ℕ) + (p : ℕ) := by omega
  classical
  rw [Finset.sum_eq_single c₀]
  · simp only [poissonInteriorAxisScatter, Matrix.of_apply, hc, hj, ite_true, one_mul]
    split_ifs <;> simp
  · intro c _ hne
    simp [poissonInteriorAxisScatter, he c, hne]
  · simp

/-- A two-slot element block scatters to the two adjacent off-diagonals and
the sum of its diagonal entries at each free interior node. -/
theorem poissonAxisScatter_entry {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin n) :
    (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * M *
      (poissonInteriorAxisScatter n c)ᵀ) i j =
      (if i = j then M 0 0 + M 1 1 else 0) +
      (if (i : ℕ) + 1 = j then M 0 1 else 0) +
      (if (j : ℕ) + 1 = i then M 1 0 else 0) := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply]
  simp only [Fin.sum_univ_two, add_mul]
  simp only [Finset.sum_add_distrib, poissonAxisScatter_sum_slots, Fin.val_zero, Fin.val_one,
    Nat.add_zero, Nat.add_right_cancel_iff]
  have he : ((i : ℕ) = (j : ℕ) + 1) ↔ (j : ℕ) + 1 = i := eq_comm
  simp only [Fin.ext_iff, he]
  split_ifs <;> ring

/-- Uniform interval scatter of a symmetric two-slot Toeplitz element
matrix doubles its diagonal and retains its adjacent coupling. -/
theorem poissonAxisScatter_toeplitz (n : ℕ) (a b : ℝ) :
    (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c *
      symmTridiagonalToeplitz 2 a b * (poissonInteriorAxisScatter n c)ᵀ) =
      symmTridiagonalToeplitz n a (2 * b) := by
  ext i j
  rw [poissonAxisScatter_entry]
  simp only [Fin.ext_iff, symmTridiagonalToeplitz_apply', Fin.val_zero, Fin.val_one]
  norm_num
  split_ifs <;> first | omega | ring

/-- The unit-square element stiffness matrix in tensor corner order.
The one-dimensional stiffness and mass matrices are for the unit interval.
On a square of any positive side length the two length factors cancel. -/
noncomputable def poissonSquareQ1ElementStiffness :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  let K := symmTridiagonalToeplitz 2 (-1) 1
  let M := symmTridiagonalToeplitz 2 (1 / 6) (1 / 3)
  K ⊗ₖ M + M ⊗ₖ K

/-- The square-grid interior stiffness assembled by scattering its four-corner
local blocks. The grid has `n + 1` cells and `n` interior nodes along each axis. -/
noncomputable def poissonSquareQ1AssembledStiffness (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  ∑ c : Fin (n + 1) × Fin (n + 1),
    let S := poissonInteriorAxisScatter n c.1 ⊗ₖ poissonInteriorAxisScatter n c.2
    S * poissonSquareQ1ElementStiffness * Sᵀ

/-- Tensor-product element blocks scatter as a tensor product of interval
assemblies on the free square grid. -/
theorem poissonSquareQ1Assemble_tensor (n : ℕ) (K M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ c : Fin (n + 1) × Fin (n + 1),
      let S := poissonInteriorAxisScatter n c.1 ⊗ₖ poissonInteriorAxisScatter n c.2
      S * (K ⊗ₖ M) * Sᵀ) =
      (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * K *
        (poissonInteriorAxisScatter n c)ᵀ) ⊗ₖ
      (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * M *
        (poissonInteriorAxisScatter n c)ᵀ) := by
  simp only [← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul]
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_mul_sum]

/-- **Problem 1.37** of [elman2014finite]. Explicit tensor-cell assembly with
homogeneous Dirichlet boundary columns deleted gives the square stencil. -/
theorem poissonSquareQ1AssembledStiffness_eq (n : ℕ) :
    poissonSquareQ1AssembledStiffness n = poissonSquareQ1Stencil n := by
  unfold poissonSquareQ1AssembledStiffness poissonSquareQ1ElementStiffness poissonSquareQ1Stencil
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
    poissonSquareQ1Assemble_tensor, poissonAxisScatter_toeplitz]
  norm_num

/-- Pointwise nine-point stencil of Problem 1.37, after deleting the boundary columns. -/
theorem poissonSquareQ1Stencil_apply (n : ℕ) (i j : Fin n × Fin n) :
    poissonSquareQ1Stencil n i j =
      if i = j then 8 / 3 else
        if ((i.1 : ℕ) ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) ≤ (i.1 : ℕ) + 1) ∧
          ((i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1) then -1 / 3 else 0 := by
  simp only [poissonSquareQ1Stencil, Matrix.add_apply, Matrix.kroneckerMap_apply,
    symmTridiagonalToeplitz_apply', Prod.ext_iff, Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

/-- **Equations (1.123) and (1.124)** of [elman2014finite], for the explicitly
assembled square grid. The tensor sine basis provides every stiffness eigenvalue,
with the source's indexing shifted by one in each direction. -/
theorem uniformSquareQ1Spectrum (n : ℕ) (μ : ℝ) :
    Module.End.HasEigenvalue (poissonSquareQ1AssembledStiffness n).mulVecLin μ ↔
      ∃ i : Fin n × Fin n, poissonSquareQ1Eigenvalue n i = μ := by
  rw [poissonSquareQ1AssembledStiffness_eq, poissonSquareQ1_hasEigenvalue_iff]

section SquareElementForms

open MeasureTheory

private noncomputable def poissonHatIntercept (i : Fin 2) : ℝ := if i = 0 then 1 else 0
private noncomputable def poissonHatSlope (i : Fin 2) : ℝ := if i = 0 then -1 else 1

/-- The two linear nodal shapes on the unit interval. -/
noncomputable def poissonUnitIntervalHat (i : Fin 2) (x : ℝ) : ℝ :=
  poissonHatIntercept i + poissonHatSlope i * x

private theorem poissonUnitIntervalHat_deriv (i : Fin 2) (x : ℝ) :
    deriv (poissonUnitIntervalHat i) x = poissonHatSlope i := by
  have h := ((hasDerivAt_id x).const_mul (poissonHatSlope i)).const_add (poissonHatIntercept i)
  have h' : HasDerivAt (poissonUnitIntervalHat i) (poissonHatSlope i) x := by
    convert h using 1 <;> first | rfl | simp
  exact h'.deriv

/-- The entries of the one-dimensional stiffness of the unit-interval $Q_1$ element. -/
theorem poissonUnitIntervalHat_stiffness (i j : Fin 2) :
    (∫ x in (0 : ℝ)..1, deriv (poissonUnitIntervalHat i) x *
        deriv (poissonUnitIntervalHat j) x) = symmTridiagonalToeplitz 2 (-1) 1 i j := by
  simp_rw [poissonUnitIntervalHat_deriv]
  rw [intervalIntegral.integral_const]
  fin_cases i <;> fin_cases j <;>
    norm_num [poissonHatSlope, symmTridiagonalToeplitz_apply', Fin.val_zero, Fin.val_one]

/-- The entries of the one-dimensional mass of the unit-interval $Q_1$ element. -/
theorem poissonUnitIntervalHat_mass (i j : Fin 2) :
    (∫ x in (0 : ℝ)..1, poissonUnitIntervalHat i x * poissonUnitIntervalHat j x) =
      symmTridiagonalToeplitz 2 (1 / 6) (1 / 3) i j := by
  let a := poissonHatIntercept i
  let b := poissonHatSlope i
  let c := poissonHatIntercept j
  let d := poissonHatSlope j
  let F := fun x : ℝ => (a * c) * x + ((a * d + b * c) / 2) * x ^ 2 +
    (b * d / 3) * x ^ 3
  have hd (x : ℝ) :
      HasDerivAt F (poissonUnitIntervalHat i x * poissonUnitIntervalHat j x) x := by
    have h := (((hasDerivAt_id x).const_mul (a * c)).add
      ((hasDerivAt_pow 2 x).const_mul ((a * d + b * c) / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (b * d / 3))
    refine h.congr_deriv ?_
    unfold poissonUnitIntervalHat
    change _ = (a + b * x) * (c + d * x)
    push_cast
    ring
  have hc : Continuous (fun x => poissonUnitIntervalHat i x * poissonUnitIntervalHat j x) := by
    unfold poissonUnitIntervalHat
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  fin_cases i <;> fin_cases j <;>
    norm_num [F, a, b, c, d, poissonHatIntercept, poissonHatSlope,
      symmTridiagonalToeplitz_apply', Fin.val_zero, Fin.val_one]

/-- The two separated Dirichlet energy terms of the tensor $Q_1$ shapes on a
unit square give the cell block used by the assembly. -/
theorem poissonSquareQ1ElementStiffness_integrals (i j : Fin 2 × Fin 2) :
    poissonSquareQ1ElementStiffness i j =
      (∫ x in (0 : ℝ)..1, deriv (poissonUnitIntervalHat i.1) x *
        deriv (poissonUnitIntervalHat j.1) x) *
        (∫ y in (0 : ℝ)..1, poissonUnitIntervalHat i.2 y * poissonUnitIntervalHat j.2 y) +
      (∫ x in (0 : ℝ)..1, poissonUnitIntervalHat i.1 x * poissonUnitIntervalHat j.1 x) *
        (∫ y in (0 : ℝ)..1, deriv (poissonUnitIntervalHat i.2) y *
          deriv (poissonUnitIntervalHat j.2) y) := by
  simp only [poissonUnitIntervalHat_stiffness, poissonUnitIntervalHat_mass,
    poissonSquareQ1ElementStiffness, Matrix.add_apply, Matrix.kroneckerMap_apply]

end SquareElementForms

/-- The explicitly assembled stiffness is diagonal in the square sine basis.
This also records the frequencies with multiplicity when eigenvalues coincide. -/
theorem poissonSquareQ1AssembledStiffness_toMatrix (n : ℕ) :
    let b := poissonSquareSineBasis n
    LinearMap.toMatrix b b (poissonSquareQ1AssembledStiffness n).mulVecLin =
      diagonal (poissonSquareQ1Eigenvalue n) := by
  intro b
  ext i j
  have he : (poissonSquareQ1AssembledStiffness n).mulVecLin (b j) =
      poissonSquareQ1Eigenvalue n j • b j := by
    change (poissonSquareQ1AssembledStiffness n).mulVecLin (poissonSquareSineBasis n j) =
      poissonSquareQ1Eigenvalue n j • poissonSquareSineBasis n j
    rw [poissonSquareQ1AssembledStiffness_eq, poissonSquareSineBasis_apply, Matrix.mulVecLin_apply]
    exact poissonSquareQ1Stencil_sine n j.1 j.2
  rw [LinearMap.toMatrix_apply, he, map_smul, Module.Basis.repr_self]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The exact extremal eigenvalues, attained on the nonempty square interior grid. -/
theorem uniformSquareQ1Spectrum_extrema (n : ℕ) :
    let A := (poissonSquareQ1AssembledStiffness (n + 1)).mulVecLin
    let a := Real.cos (Real.pi / ((n : ℝ) + 2))
    let lower := (8 - 4 * a - 4 * a ^ 2) / 3
    let upper := (8 + 4 * a ^ 2) / 3
    Module.End.HasEigenvalue A lower ∧ Module.End.HasEigenvalue A upper ∧
      ∀ μ, Module.End.HasEigenvalue A μ → μ ∈ Set.Icc lower upper := by
  intro A a lower upper
  obtain ⟨hmin, hmax, _, hb⟩ := poissonSquareQ1Eigenvalue_extrema n
  refine ⟨(uniformSquareQ1Spectrum (n + 1) lower).2 ⟨(0, 0), hmin⟩,
    (uniformSquareQ1Spectrum (n + 1) upper).2 ⟨(0, Fin.last n), hmax⟩, ?_⟩
  intro μ hμ
  obtain ⟨i, rfl⟩ := (uniformSquareQ1Spectrum (n + 1) μ).1 hμ
  exact hb i

end SquareStencil

/-! ### Mesh-uniform two-grid estimate -/

section UniformEstimate

open Filter
open scoped Topology

variable {ι : Type*} {Fine Coarse : ι → Type*}
  [∀ i, Fintype (Fine i)] [∀ i, Fintype (Coarse i)]
  [∀ i, DecidableEq (Fine i)] [∀ i, DecidableEq (Coarse i)]

local notation "L" => Matrix.toEuclideanLin

/-- **Equations (2.53) and (2.57)** of [elman2014finite]. The smoothing bound uses a single
null sequence for all grids. The positive scale is $1$ in two dimensions and $\sqrt h$ in
three dimensions. -/
def poissonSmoothingProperty (A B : ∀ i, Matrix (Fine i) (Fine i) ℝ)
    (scale : ι → ℝ) (η : ℕ → ℝ) : Prop :=
  Tendsto η atTop (𝓝 0) ∧
    ∀ i k (y : EuclideanSpace ℝ (Fine i)),
      ‖L (A i) (L ((1 - B i * A i) ^ k) y)‖ ≤ η k * scale i * energyNorm (L (A i)) y

/-- **Equations (2.54) and (2.58)** of [elman2014finite]. The approximation property controls
the inverse defect in the energy norm, with the reciprocal of the smoothing scale. -/
noncomputable def poissonApproximationProperty (A : ∀ i, Matrix (Fine i) (Fine i) ℝ)
    (P : ∀ i, Matrix (Fine i) (Coarse i) ℝ) (scale : ι → ℝ) (C : ℝ) : Prop :=
  ∀ i (r : EuclideanSpace ℝ (Fine i)),
    energyNorm (L (A i)) (L ((A i)⁻¹ - poissonCoarseResponse (A i) (P i)) r)
      ≤ (C / scale i) * ‖r‖

/-- The scaling factors in the smoothing and approximation bounds cancel. The basic
two-grid energy error is at most $C\eta(k)$ times the previous energy error. -/
theorem poissonTwoGrid_energy_le (A B : ∀ i, Matrix (Fine i) (Fine i) ℝ)
    (P : ∀ i, Matrix (Fine i) (Coarse i) ℝ) (scale : ι → ℝ)
    (hA : ∀ i, IsUnit (A i)) (hscale : ∀ i, 0 < scale i) {η : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hs : poissonSmoothingProperty A B scale η)
    (ha : poissonApproximationProperty A P scale C) (i : ι) (k : ℕ)
    (y : EuclideanSpace ℝ (Fine i)) :
    energyNorm (L (A i))
      (L (poissonCoarseCorrection (A i) (P i) * (1 - B i * A i) ^ k) y)
      ≤ C * η k * energyNorm (L (A i)) y := by
  have hQ : poissonCoarseCorrection (A i) (P i) =
      ((A i)⁻¹ - poissonCoarseResponse (A i) (P i)) * A i := by
    rw [poissonCoarseCorrection, Matrix.sub_mul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hA i))]
  rw [hQ, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  refine (ha i _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hs.2 i k y) (div_nonneg hC (hscale i).le)).trans_eq ?_
  field_simp [ne_of_gt (hscale i)]

/-- **Theorem 2.7** of [elman2014finite]. With uniform smoothing and approximation
bounds there is a grid-independent sweep count after which every basic two-grid
error operator contracts in the energy norm by at most one half. -/
theorem theorem_2_7 (A B : ∀ i, Matrix (Fine i) (Fine i) ℝ)
    (P : ∀ i, Matrix (Fine i) (Coarse i) ℝ) (scale : ι → ℝ)
    (hA : ∀ i, IsUnit (A i)) (hscale : ∀ i, 0 < scale i) {η : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hs : poissonSmoothingProperty A B scale η)
    (ha : poissonApproximationProperty A P scale C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i (y : EuclideanSpace ℝ (Fine i)),
      energyNorm (L (A i))
        (L (poissonCoarseCorrection (A i) (P i) * (1 - B i * A i) ^ k) y)
        ≤ (1 / 2 : ℝ) * energyNorm (L (A i)) y := by
  have ht : Tendsto (fun k => C * η k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.1.const_mul C
  have hev := (tendsto_order.1 ht).2 (1 / 2) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨k₀, fun k hk i y =>
    (poissonTwoGrid_energy_le A B P scale hA hscale hC hs ha i k y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hk₀ k hk).le (energyNorm_nonneg _ _)

end UniformEstimate

/-! ### Recursive cycles and nested iteration -/

section Cycles

variable {Grid : ℕ → Type*} [∀ l, AddCommGroup (Grid l)] [∀ l, Module ℝ (Grid l)]

/-- **Algorithm 2.7** of [elman2014finite]. This is the V-cycle response from zero, with
one recursive correction and the supplied coarsest response. In the Poisson
hierarchy, the base response solves the coarsest equation, the coarse stiffness
is Galerkin, and the postsmoother is the transpose of the presmoother. Each
transfer prolongs from level $l$ to $l+1$ and restricts residuals in reverse. -/
def algorithm_2_7 (A pre post : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (k s : ℕ) (base : Module.End ℝ (Grid 0)) (l : ℕ) : Module.End ℝ (Grid l) :=
  Multigrid.vCycleResponse A pre post transfer (fun _ => 1) (fun _ => k) (fun _ => s) base l

/-- An exact base response solves the coarsest equation of the V-cycle. -/
theorem algorithm_2_7_base (A pre post : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (k s : ℕ) (base : Module.End ℝ (Grid 0)) (hbase : ∀ b, A 0 (base b) = b)
    (b : Grid 0) : A 0 (algorithm_2_7 A pre post transfer k s base 0 b) = b := by
  rw [algorithm_2_7, Multigrid.vCycleResponse_zero]
  exact hbase b

/-- A V-cycle on the next finer level uses the previous level's V-cycle as its coarse solve. -/
theorem algorithm_2_7_step (A pre post : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (k s : ℕ) (base : Module.End ℝ (Grid 0)) (l : ℕ) (b x : Grid (l + 1)) :
    Multigrid.residualCorrection (A (l + 1))
      (algorithm_2_7 A pre post transfer k s base (l + 1)) b x =
      Multigrid.twoGridStep (A (l + 1)) (transfer l)
        (algorithm_2_7 A pre post transfer k s base l) 1 (pre (l + 1)) (post (l + 1)) k s b x :=
  Multigrid.residualCorrection_vCycleResponse_succ _ _ _ _ _ _ _ _ _ _ _

/-- **Section 2.5.2** of [elman2014finite]. The W-cycle uses two successive coarse W-cycles
on the coarse residual. The second coarse cycle starts from the first correction. -/
def poissonWCycle (A pre post : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (k s : ℕ) (base : Module.End ℝ (Grid 0)) : (l : ℕ) → Module.End ℝ (Grid l)
  | 0 => base
  | l + 1 =>
    Multigrid.combineResponses (A (l + 1))
      (Multigrid.combineResponses (A (l + 1))
        (Multigrid.repeatResponse (A (l + 1)) (pre (l + 1)) k)
        ((transfer l).coarseResponse
          (Multigrid.repeatResponse (A l) (poissonWCycle A pre post transfer k s base l) 2) 1))
      (Multigrid.repeatResponse (A (l + 1)) (post (l + 1)) s)

/-- A W-cycle at the next finer level is a two-grid step whose coarse solver executes
two corrections to the same coarse right-hand side. -/
theorem poissonWCycle_step (A pre post : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (k s : ℕ) (base : Module.End ℝ (Grid 0)) (l : ℕ) (b x : Grid (l + 1)) :
    Multigrid.residualCorrection (A (l + 1))
      (poissonWCycle A pre post transfer k s base (l + 1)) b x =
      Multigrid.twoGridStep (A (l + 1)) (transfer l)
        (Multigrid.repeatResponse (A l) (poissonWCycle A pre post transfer k s base l) 2)
        1 (pre (l + 1)) (post (l + 1)) k s b x := by
  rw [poissonWCycle, Multigrid.residualCorrection_combineResponses,
    Multigrid.residualCorrection_combineResponses, Multigrid.residualCorrection_repeatResponse,
    Multigrid.residualCorrection_repeatResponse, Multigrid.twoGridStep]

/-- **Figure 2.6** of [elman2014finite]. Full multigrid starts from the coarsest solution.
On each finer level it prolongs the previous approximation and applies the prescribed
number of cycles to the fine right-hand side. -/
def poissonFullMultigrid (A cycle : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (b : ∀ l, Grid l) (count : ℕ → ℕ) (base : Grid 0) : (l : ℕ) → Grid l
  | 0 => base
  | l + 1 =>
    (Multigrid.residualCorrection (A (l + 1)) (cycle (l + 1)) (b (l + 1)))^[count (l + 1)]
      ((transfer l).prolong (poissonFullMultigrid A cycle transfer b count base l))

/-- With a solution at level $l+1$, the error after full multigrid on that level is
the cycle error operator to the prescribed power, applied to the prolongation error. -/
theorem poissonFullMultigrid_error (A cycle : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (b : ∀ l, Grid l) (count : ℕ → ℕ) (base : Grid 0) (l : ℕ)
    {u : Grid (l + 1)} (hu : A (l + 1) u = b (l + 1)) :
    u - poissonFullMultigrid A cycle transfer b count base (l + 1) =
      (Multigrid.residualError (A (l + 1)) (cycle (l + 1)) ^ count (l + 1))
        (u - (transfer l).prolong (poissonFullMultigrid A cycle transfer b count base l)) := by
  rw [poissonFullMultigrid, Multigrid.residualCorrection_iterate_error _ _ hu]

end Cycles

/-! ### W-cycle energy estimates -/

section WCycleEnergy

variable {Grid : ℕ → Type*} [∀ l, NormedAddCommGroup (Grid l)]
  [∀ l, InnerProductSpace ℝ (Grid l)]

open Multigrid

private theorem poissonEnergyNorm_add_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Module.End ℝ E} (hA : A.IsSymmetricCoercive) (x y : E) :
    energyNorm A (x + y) ≤ energyNorm A x + energyNorm A y := by
  simpa only [← (WithEnergy.equiv A hA).map_add, WithEnergy.norm_equiv] using
    norm_add_le (WithEnergy.equiv A hA x) (WithEnergy.equiv A hA y)

private theorem poissonEnergyNorm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Module.End ℝ E} (hA : A.IsSymmetricCoercive) (x y : E) :
    energyNorm A (x - y) ≤ energyNorm A x + energyNorm A y := by
  simpa only [sub_eq_add_neg, energyNorm_neg] using poissonEnergyNorm_add_le hA x (-y)

private theorem poissonRepeatError {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A M : Module.End ℝ E) (j : ℕ) (x : E) :
    residualError A (repeatResponse A M j) x = (residualError A M ^ j) x := by
  have h₁ := residualCorrection_error A (repeatResponse A M j) (rfl : A x = A x) 0
  rw [residualCorrection_repeatResponse, residualCorrection_iterate_error A M rfl] at h₁
  simpa only [sub_zero] using h₁.symm

/-- **Equation (2.67)** of [elman2014finite]. A W-cycle uses two successive
coarse corrections, so their energy error bound contributes the square of the
coarse-level factor. Exact two-grid presmoothing contributes the factor $a$.
An energy-nonexpansive postsmoother preserves the estimate. -/
theorem poissonWCycle_energy_succ
    (A pre post solve : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, TransferPair ℝ (Grid (l + 1)) (Grid l))
    (k s : ℕ) (base : Module.End ℝ (Grid 0)) (l : ℕ) (a q : ℝ) (hq : 0 ≤ q)
    (hA : (A (l + 1)).IsSymmetricCoercive) (hsolve : ∀ b, A l (solve l b) = b)
    (hP : ∀ v, energyNorm (A (l + 1)) ((transfer l).prolong v) = energyNorm (A l) v)
    (hpre : ∀ y, energyNorm (A (l + 1))
      ((residualError (A (l + 1)) (pre (l + 1)) ^ k) y) ≤ energyNorm (A (l + 1)) y)
    (hpost : ∀ y, energyNorm (A (l + 1))
      ((residualError (A (l + 1)) (post (l + 1)) ^ s) y) ≤ energyNorm (A (l + 1)) y)
    (hTG : ∀ y, energyNorm (A (l + 1))
      (residualError (A (l + 1)) ((transfer l).coarseResponse (solve l) 1)
        ((residualError (A (l + 1)) (pre (l + 1)) ^ k) y)) ≤ a * energyNorm (A (l + 1)) y)
    (hW : ∀ y, energyNorm (A l)
      (residualError (A l) (poissonWCycle A pre post transfer k s base l) y) ≤
        q * energyNorm (A l) y)
    (y : Grid (l + 1)) :
    energyNorm (A (l + 1))
      (residualError (A (l + 1)) (poissonWCycle A pre post transfer k s base (l + 1)) y) ≤
        (a + q ^ 2 * (1 + a)) * energyNorm (A (l + 1)) y := by
  let Af := A (l + 1)
  let Ac := A l
  let P := (transfer l).prolong
  let z := (residualError Af (pre (l + 1)) ^ k) y
  let r := (transfer l).restrict (Af z)
  let c := solve l r
  let W := poissonWCycle A pre post transfer k s base l
  let e := residualError Ac W
  let c' := repeatResponse Ac W 2 r
  have hstep := poissonWCycle_step A pre post transfer k s base l (Af y) 0
  have hw := residualCorrection_error Af (poissonWCycle A pre post transfer k s base (l + 1))
    (rfl : Af y = Af y) 0
  rw [hstep, twoGridStep_error _ _ _ _ _ _ _ _ rfl, sub_zero] at hw
  have hw' : residualError Af (poissonWCycle A pre post transfer k s base (l + 1)) y =
      (residualError Af (post (l + 1)) ^ s) (z - P c') := by
    simpa only [sub_zero, Module.End.mul_apply, residualError_apply,
      TransferPair.coarseResponse_apply, one_smul] using hw.symm
  have hc : c - c' = (e ^ 2) c := by
    have h := residualCorrection_error Ac (repeatResponse Ac W 2) (hsolve r) 0
    rw [poissonRepeatError] at h
    simpa only [residualCorrection, map_zero, sub_zero, zero_add] using h
  have hsplit : z - P c' = (z - P c) + P ((e ^ 2) c) := by
    rw [← hc, map_sub]
    abel
  have htwo : energyNorm Af (z - P c) ≤ a * energyNorm Af y := by
    simpa only [residualError_apply, TransferPair.coarseResponse_apply, one_smul] using hTG y
  have hcoarse : energyNorm Ac c ≤ (1 + a) * energyNorm Af y := calc
    _ = energyNorm Af (P c) := (hP c).symm
    _ = energyNorm Af (z - (z - P c)) := by rw [sub_sub_cancel]
    _ ≤ energyNorm Af z + energyNorm Af (z - P c) := poissonEnergyNorm_sub_le hA _ _
    _ ≤ energyNorm Af y + a * energyNorm Af y := add_le_add (hpre y) htwo
    _ = _ := by ring
  have hrepeated : energyNorm Ac ((e ^ 2) c) ≤ q ^ 2 * energyNorm Ac c := calc
    _ ≤ q * energyNorm Ac (e c) := by
      rw [pow_two, Module.End.mul_apply]
      exact hW (e c)
    _ ≤ q * (q * energyNorm Ac c) := mul_le_mul_of_nonneg_left (hW c) hq
    _ = _ := by ring
  rw [hw']
  calc
    _ ≤ energyNorm Af (z - P c') := hpost _
    _ ≤ energyNorm Af (z - P c) + energyNorm Ac ((e ^ 2) c) := by
      rw [hsplit, ← hP]
      exact poissonEnergyNorm_add_le hA _ _
    _ ≤ a * energyNorm Af y + q ^ 2 * ((1 + a) * energyNorm Af y) :=
      add_le_add htwo (hrepeated.trans (mul_le_mul_of_nonneg_left hcoarse (sq_nonneg q)))
    _ = _ := by ring

/-- The recursively propagated majorant, with level zero solved exactly. -/
def poissonWCycleBound (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => a + (poissonWCycleBound a l) ^ 2 * (1 + a)

/-- The recursively defined W-cycle bound is nonnegative whenever its parameter is
nonnegative. -/
theorem poissonWCycleBound_nonneg {a : ℝ} (ha : 0 ≤ a) (l : ℕ) :
    0 ≤ poissonWCycleBound a l := by
  cases l with
  | zero => rfl
  | succ l =>
    rw [poissonWCycleBound]
    exact add_nonneg ha (mul_nonneg (sq_nonneg _) (by linarith))

/-- **Problem 2.18** of [elman2014finite]. Starting with a factor at most $a$,
any nonnegative sequence satisfying the upper recurrence (2.67) is bounded
at every subsequent level by $5a/3 ≤ 1/3$ if $a ≤ 1/5$. -/
theorem problem_2_18 {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 5)
    (q : ℕ → ℝ) (hq : ∀ l, 0 ≤ q l) (h₀ : q 0 ≤ a)
    (hstep : ∀ l, q (l + 1) ≤ a + q l ^ 2 * (1 + a)) (l : ℕ) :
    q l ≤ 5 / 3 * a ∧ (5 / 3 : ℝ) * a ≤ 1 / 3 := by
  have hthird : (5 / 3 : ℝ) * a ≤ 1 / 3 := by linarith
  refine ⟨?_, hthird⟩
  induction l with
  | zero => linarith
  | succ l ih =>
    have hq' : q l ≤ 1 / 3 := ih.trans hthird
    have hprod : q l ^ 2 ≤ (1 / 3) * (5 / 3 * a) := by
      rw [pow_two]
      exact mul_le_mul hq' ih (hq l) (by norm_num)
    have hmul : (1 / 3 : ℝ) * (5 / 3 * a) * (1 + a) ≤ 2 / 3 * a := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
    have hb := mul_le_mul_of_nonneg_right hprod (show 0 ≤ 1 + a by linarith)
    linarith [hstep l]

/-- **Theorem 2.14** of [elman2014finite], in terms of the grid-independent
two-grid estimate and the energy identities it uses. For each positive
level, the same presweep count is used. Level zero is solved exactly. -/
theorem theorem_2_14
    (A pre post solve : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, TransferPair ℝ (Grid (l + 1)) (Grid l)) (k s : ℕ)
    (hA : ∀ l, (A l).IsSymmetricCoercive) (hsolve : ∀ l b, A l (solve l b) = b)
    (hP : ∀ l v, energyNorm (A (l + 1)) ((transfer l).prolong v) = energyNorm (A l) v)
    (hpre : ∀ l y, energyNorm (A (l + 1))
      ((residualError (A (l + 1)) (pre (l + 1)) ^ k) y) ≤ energyNorm (A (l + 1)) y)
    (hpost : ∀ l y, energyNorm (A (l + 1))
      ((residualError (A (l + 1)) (post (l + 1)) ^ s) y) ≤ energyNorm (A (l + 1)) y)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 5)
    (hTG : ∀ l y, energyNorm (A (l + 1))
      (residualError (A (l + 1)) ((transfer l).coarseResponse (solve l) 1)
        ((residualError (A (l + 1)) (pre (l + 1)) ^ k) y)) ≤ a * energyNorm (A (l + 1)) y)
    (l : ℕ) {solution rhs : Grid l} (hsol : A l solution = rhs) (x : Grid l) :
    energyNorm (A l) (solution -
        residualCorrection (A l) (poissonWCycle A pre post transfer k s (solve 0) l) rhs x)
      ≤ poissonWCycleBound a l * energyNorm (A l) (solution - x) ∧
      poissonWCycleBound a l ≤ 5 / 3 * a ∧ (5 / 3 : ℝ) * a ≤ 1 / 3 := by
  have hbase (y : Grid 0) : solve 0 (A 0 y) = y :=
    (hA 0).isCoercive.injective (hsolve 0 (A 0 y))
  have hW (i : ℕ) (y : Grid i) : energyNorm (A i)
      (residualError (A i) (poissonWCycle A pre post transfer k s (solve 0) i) y) ≤
        poissonWCycleBound a i * energyNorm (A i) y := by
    induction i with
    | zero =>
      simp only [poissonWCycle, residualError_apply, hbase, sub_self, poissonWCycleBound, zero_mul]
      simp [energyNorm]
    | succ i ih =>
      exact poissonWCycle_energy_succ A pre post solve transfer k s _ i a _
        (poissonWCycleBound_nonneg ha i) (hA _) (hsolve i) (hP i) (hpre i) (hpost i)
        (hTG i) ih y
  rw [residualCorrection_error _ _ hsol]
  have hq := problem_2_18 ha ha' (poissonWCycleBound a) (poissonWCycleBound_nonneg ha)
    ha (fun _ => le_rfl) l
  exact ⟨hW l (solution - x), hq⟩

end WCycleEnergy

/-! ### Symmetric recursive cycles -/

section SymmetricCycles

open Multigrid

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A real error operator is positive semidefinite in the energy inner product
when it is self-adjoint in that inner product and has nonnegative quadratic form. -/
structure PoissonEnergyPosSemidefinite (A K : Module.End ℝ E) : Prop where
  /-- Energy self-adjointness. -/
  symmetric : ∀ x y, energyInner A (K x) y = energyInner A x (K y)
  /-- Nonnegativity of the quadratic form. -/
  nonneg : ∀ x, 0 ≤ energyInner A (K x) x

private theorem poissonEnergyInner_symm {A : Module.End ℝ E} (hA : A.IsSymmetric)
    (x y : E) : energyInner A x y = energyInner A y x := by
  rw [energyInner, hA x y, real_inner_comm]
  rfl

private theorem poissonEnergyInner_self {A : Module.End ℝ E} (hA : A.IsSymmetricCoercive)
    (x : E) : energyInner A x x = energyNorm A x ^ 2 :=
  (hA.energyNorm_sq x).symm

private theorem poissonAdjointEnergy_pow (A K L : Module.End ℝ E)
    (h : ∀ x y, energyInner A (K x) y = energyInner A x (L y)) (j : ℕ) (x y : E) :
    energyInner A ((K ^ j) x) y = energyInner A x ((L ^ j) y) := by
  induction j generalizing x y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' K, pow_succ L, Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- Every natural power of an energy-positive-semidefinite operator remains
energy-positive-semidefinite. -/
theorem PoissonEnergyPosSemidefinite.pow {A K : Module.End ℝ E}
    (hA : A.IsSymmetricCoercive) (h : PoissonEnergyPosSemidefinite A K) (j : ℕ) :
    PoissonEnergyPosSemidefinite A (K ^ j) := by
  refine ⟨poissonAdjointEnergy_pow A K K h.symmetric j, ?_⟩
  induction j using Nat.twoStepInduction with
  | zero =>
    intro x
    simpa only [pow_zero, Module.End.one_apply, poissonEnergyInner_self hA] using
      sq_nonneg (energyNorm A x)
  | one => simpa only [pow_one] using h.nonneg
  | more j ih _ =>
    intro x
    rw [show K ^ (j + 2) = K * (K ^ j * K) by
      rw [← pow_succ, ← pow_succ'], Module.End.mul_apply, Module.End.mul_apply, h.symmetric]
    exact ih (K x)

private theorem poissonSmoother_energy_adjoint {A : Module.End ℝ E}
    (hA : A.IsSymmetric) (pre post : Module.End ℝ E)
    (hPair : ∀ x y, inner ℝ (post x) y = inner ℝ x (pre y)) (x y : E) :
    energyInner A (residualError A post x) y = energyInner A x (residualError A pre y) := by
  simp only [energyInner, residualError_apply, map_sub, inner_sub_left, inner_sub_right]
  rw [hA (post (A x)) y, hPair]

private theorem poissonRepeatResponse_apply_system (A M : Module.End ℝ E) (j : ℕ) (x : E) :
    repeatResponse A M j (A x) = x - (residualError A M ^ j) x := by
  have he := poissonRepeatError A M j x
  rw [residualError_apply] at he
  rw [← he, sub_sub_cancel]

/-- Galerkin prolongation is adjoint to the exact coarse coordinates in the
fine and coarse energy inner products. -/
theorem poissonCoarseCoordinates_adjoint (A : Module.End ℝ E) (Ac solve : Module.End ℝ F)
    (tr : TransferPair ℝ E F) (hA : A.IsSymmetric) (hAc : Ac.IsSymmetric)
    (hR : ∀ x y, inner ℝ (tr.prolong x) y = inner ℝ x (tr.restrict y))
    (hsolve : ∀ r, Ac (solve r) = r) (u : F) (x : E) :
    energyInner A (tr.prolong u) x = energyInner Ac u (solve (tr.restrict (A x))) := by
  simp only [energyInner]
  rw [hA, hR, hAc, hsolve]

/-- The inexact Galerkin correction splits its energy bilinear form into
the exact coarse complement and the repeated coarse error. -/
theorem poissonInexactCoarse_energyInner (A : Module.End ℝ E) (Ac solve M : Module.End ℝ F)
    (tr : TransferPair ℝ E F) (hA : A.IsSymmetricCoercive) (hAc : Ac.IsSymmetricCoercive)
    (hR : ∀ x y, inner ℝ (tr.prolong x) y = inner ℝ x (tr.restrict y))
    (hgal : ∀ x, tr.restrict (A (tr.prolong x)) = Ac x)
    (hsolve : ∀ r, Ac (solve r) = r) (j : ℕ) (x y : E) :
    let J := fun v => solve (tr.restrict (A v))
    let Q := fun v => v - tr.prolong (J v)
    energyInner A (residualError A (tr.coarseResponse (repeatResponse Ac M j) 1) x) y =
      energyInner A (Q x) (Q y) + energyInner Ac ((residualError Ac M ^ j) (J x)) (J y) := by
  intro J Q
  have hJ (v : F) : J (tr.prolong v) = v := by
    change solve (tr.restrict (A (tr.prolong v))) = v
    rw [hgal]
    exact hAc.isCoercive.injective (hsolve (Ac v))
  have hQ (v : E) : J (Q v) = 0 := by
    change solve (tr.restrict (A (v - tr.prolong (J v)))) = 0
    rw [map_sub, map_sub, map_sub]
    change J v - J (tr.prolong (J v)) = 0
    rw [hJ, sub_self]
  have hs (v : E) : v = Q v + tr.prolong (J v) := by dsimp only [Q]; abel
  have hCx : residualError A (tr.coarseResponse (repeatResponse Ac M j) 1) x =
      Q x + tr.prolong ((residualError Ac M ^ j) (J x)) := by
    simp only [residualError_apply, TransferPair.coarseResponse_apply, one_smul]
    have hr : tr.restrict (A x) = Ac (J x) := (hsolve _).symm
    rw [hr, poissonRepeatResponse_apply_system, map_sub]
    dsimp only [Q]
    abel
  have horth : energyInner A (Q x) (tr.prolong (J y)) = 0 := by
    rw [poissonEnergyInner_symm hA.isSymmetric (Q x),
      poissonCoarseCoordinates_adjoint A Ac solve tr hA.isSymmetric hAc.isSymmetric hR hsolve,
      ← show J (Q x) = solve (tr.restrict (A (Q x))) from rfl, hQ, energyInner, inner_zero_right]
  have hAdj (z : F) : energyInner A (tr.prolong z) y = energyInner Ac z (J y) :=
    poissonCoarseCoordinates_adjoint A Ac solve tr hA.isSymmetric hAc.isSymmetric hR hsolve z y
  have hQxy : energyInner A (Q x) y = energyInner A (Q x) (Q y) := calc
    _ = energyInner A (Q x) (Q y + tr.prolong (J y)) := congrArg _ (hs y)
    _ = _ := by
      have he : energyInner A (Q x) (Q y + tr.prolong (J y)) =
          energyInner A (Q x) (Q y) + energyInner A (Q x) (tr.prolong (J y)) :=
        inner_add_right _ _ _
      rw [he, horth, add_zero]
  rw [hCx]
  calc
    _ = energyInner A (Q x) y + energyInner A
        (tr.prolong ((residualError Ac M ^ j) (J x))) y := by
      simp only [energyInner, map_add, inner_add_left]
    _ = _ := by rw [hQxy, hAdj]

private theorem poissonCoarseStep_energyInner (A : Module.End ℝ E) (Ac solve M : Module.End ℝ F)
    (tr : TransferPair ℝ E F) (hA : A.IsSymmetricCoercive) (hAc : Ac.IsSymmetricCoercive)
    (hR : ∀ x y, inner ℝ (tr.prolong x) y = inner ℝ x (tr.restrict y))
    (hgal : ∀ x, tr.restrict (A (tr.prolong x)) = Ac x)
    (hsolve : ∀ r, Ac (solve r) = r)
    (pre post : Module.End ℝ E) (hPair : ∀ x y, inner ℝ (post x) y = inner ℝ x (pre y))
    (k j : ℕ) (x y : E) :
    let S := residualError A pre ^ k
    let J := fun v => solve (tr.restrict (A v))
    let Q := fun v => v - tr.prolong (J v)
    energyInner A ((residualError A post ^ k *
        residualError A (tr.coarseResponse (repeatResponse Ac M j) 1) * S) x) y =
      energyInner A (Q (S x)) (Q (S y)) +
        energyInner Ac ((residualError Ac M ^ j) (J (S x))) (J (S y)) := by
  dsimp only
  simp only [Module.End.mul_apply]
  rw [poissonAdjointEnergy_pow A _ _ (poissonSmoother_energy_adjoint hA.isSymmetric pre post hPair)]
  exact poissonInexactCoarse_energyInner A Ac solve M tr hA hAc hR hgal hsolve j _ _

private theorem poissonCoarseStep_posSemidefinite (A : Module.End ℝ E) (Ac solve M : Module.End ℝ F)
    (tr : TransferPair ℝ E F) (hA : A.IsSymmetricCoercive) (hAc : Ac.IsSymmetricCoercive)
    (hR : ∀ x y, inner ℝ (tr.prolong x) y = inner ℝ x (tr.restrict y))
    (hgal : ∀ x, tr.restrict (A (tr.prolong x)) = Ac x)
    (hsolve : ∀ r, Ac (solve r) = r)
    (pre post : Module.End ℝ E) (hPair : ∀ x y, inner ℝ (post x) y = inner ℝ x (pre y))
    (k j : ℕ) (hc : PoissonEnergyPosSemidefinite Ac (residualError Ac M)) :
    PoissonEnergyPosSemidefinite A (residualError A post ^ k *
      residualError A (tr.coarseResponse (repeatResponse Ac M j) 1) *
      residualError A pre ^ k) := by
  have he := poissonCoarseStep_energyInner A Ac solve M tr hA hAc hR hgal hsolve pre post hPair k j
  have hp := hc.pow hAc j
  constructor
  · intro x y
    let K := residualError A post ^ k *
      residualError A (tr.coarseResponse (repeatResponse Ac M j) 1) * residualError A pre ^ k
    change energyInner A (K x) y = energyInner A x (K y)
    rw [poissonEnergyInner_symm hA.isSymmetric x (K y), he x y, he y x]
    congr 1
    · exact poissonEnergyInner_symm hA.isSymmetric _ _
    · rw [hp.symmetric, poissonEnergyInner_symm hAc.isSymmetric]
  · intro x
    rw [he x x, poissonEnergyInner_self hA]
    exact add_nonneg (sq_nonneg _) (hp.nonneg _)

private theorem poissonCycleError_eq_factor (A : Module.End ℝ E) (Ac M : Module.End ℝ F)
    (tr : TransferPair ℝ E F) (pre post cycle : Module.End ℝ E) (k j : ℕ)
    (hstep : ∀ x, residualCorrection A cycle (A x) 0 =
      twoGridStep A tr (repeatResponse Ac M j) 1 pre post k k (A x) 0) :
    residualError A cycle = residualError A post ^ k *
      residualError A (tr.coarseResponse (repeatResponse Ac M j) 1) *
      residualError A pre ^ k := by
  apply LinearMap.ext
  intro x
  have he := residualCorrection_error A cycle (rfl : A x = A x) 0
  rw [hstep x, twoGridStep_error _ _ _ _ _ _ _ _ rfl, sub_zero] at he
  exact he.symm

private theorem poissonRepeatResponse_one (A M : Module.End ℝ F) :
    repeatResponse A M 1 = M := by
  simp [repeatResponse, combineResponses]

section RecursiveHierarchy

variable {Grid : ℕ → Type*} [∀ l, NormedAddCommGroup (Grid l)]
  [∀ l, InnerProductSpace ℝ (Grid l)]
  (A pre post solve : ∀ l, Module.End ℝ (Grid l))
  (tr : ∀ l, TransferPair ℝ (Grid (l + 1)) (Grid l)) (k : ℕ)

private theorem poissonVCycle_error_factor (l : ℕ) :
    residualError (A (l + 1)) (algorithm_2_7 A pre post tr k k (solve 0) (l + 1)) =
      residualError (A (l + 1)) (post (l + 1)) ^ k *
        residualError (A (l + 1))
          ((tr l).coarseResponse
            (repeatResponse (A l) (algorithm_2_7 A pre post tr k k (solve 0) l) 1) 1) *
        residualError (A (l + 1)) (pre (l + 1)) ^ k := by
  apply poissonCycleError_eq_factor
  intro x
  rw [poissonRepeatResponse_one, algorithm_2_7_step]

private theorem poissonWCycle_error_factor (l : ℕ) :
    residualError (A (l + 1)) (poissonWCycle A pre post tr k k (solve 0) (l + 1)) =
      residualError (A (l + 1)) (post (l + 1)) ^ k *
        residualError (A (l + 1))
          ((tr l).coarseResponse
            (repeatResponse (A l) (poissonWCycle A pre post tr k k (solve 0) l) 2) 1) *
        residualError (A (l + 1)) (pre (l + 1)) ^ k := by
  apply poissonCycleError_eq_factor
  intro x
  rw [poissonWCycle_step]

variable (hA : ∀ l, (A l).IsSymmetricCoercive)
  (hR : ∀ l x y, inner ℝ ((tr l).prolong x) y = inner ℝ x ((tr l).restrict y))
  (hgal : ∀ l x, (tr l).restrict (A (l + 1) ((tr l).prolong x)) = A l x)
  (hsolve : ∀ l r, A l (solve l r) = r)
  (hPair : ∀ l x y, inner ℝ (post l x) y = inner ℝ x (pre l y))

include hA hR hgal hsolve hPair

/-- Exact Galerkin transfer and paired sweeps give energy-self-adjoint,
nonnegative errors for both recursive cycles of §2.5.2. -/
theorem poissonMultigrid_error_posSemidefinite (l : ℕ) :
    PoissonEnergyPosSemidefinite (A l)
      (residualError (A l) (algorithm_2_7 A pre post tr k k (solve 0) l)) ∧
    PoissonEnergyPosSemidefinite (A l)
      (residualError (A l) (poissonWCycle A pre post tr k k (solve 0) l)) := by
  induction l with
  | zero =>
    have h₀ (x : Grid 0) : solve 0 (A 0 x) = x :=
      (hA 0).isCoercive.injective (hsolve 0 (A 0 x))
    have hz : PoissonEnergyPosSemidefinite (A 0) (residualError (A 0) (solve 0)) := by
      constructor
      · intro x y
        simp [residualError_apply, h₀, energyInner]
      · intro x
        simp [residualError_apply, h₀, energyInner]
    exact ⟨hz, hz⟩
  | succ l ih =>
    constructor
    · rw [poissonVCycle_error_factor]
      exact poissonCoarseStep_posSemidefinite _ _ _ _ _ (hA _) (hA _) (hR _) (hgal _)
        (hsolve _) _ _ (hPair _) k 1 ih.1
    · rw [poissonWCycle_error_factor]
      exact poissonCoarseStep_posSemidefinite _ _ _ _ _ (hA _) (hA _) (hR _) (hgal _)
        (hsolve _) _ _ (hPair _) k 2 ih.2

end RecursiveHierarchy

private theorem poissonEnergyNorm_pow_le (A K : Module.End ℝ E) {q : ℝ} (hq : 0 ≤ q)
    (hK : ∀ x, energyNorm A (K x) ≤ q * energyNorm A x) (j : ℕ) (x : E) :
    energyNorm A ((K ^ j) x) ≤ q ^ j * energyNorm A x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' K, Module.End.mul_apply, pow_succ' q]
    exact (hK _).trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (mul_assoc _ _ _).symm)

/-- A positive number of repeated residual corrections is an SPD response
when the single-cycle error is energy-self-adjoint and strictly contracting. -/
theorem poissonRepeatResponse_isSymmetricCoercive [FiniteDimensional ℝ E]
    (A M : Module.End ℝ E) (hA : A.IsSymmetricCoercive)
    (hM : PoissonEnergyPosSemidefinite A (residualError A M))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hK : ∀ x, energyNorm A (residualError A M x) ≤ q * energyNorm A x)
    (j : ℕ) (hj : 0 < j) :
    (repeatResponse A M j).IsSymmetricCoercive := by
  let K := residualError A M
  let R := repeatResponse A M j
  have hsurj : Function.Surjective A :=
    LinearMap.injective_iff_surjective.mp hA.isCoercive.injective
  have hr (x : E) : R (A x) = x - (K ^ j) x := poissonRepeatResponse_apply_system A M j x
  have hpow := hM.pow hA j
  refine ⟨?_, (LinearMap.isCoercive_iff_forall_pos R).2 ?_⟩
  · intro b c
    obtain ⟨x, rfl⟩ := hsurj b
    obtain ⟨y, rfl⟩ := hsurj c
    change inner ℝ (R (A x)) (A y) = inner ℝ (A x) (R (A y))
    rw [hr x, hr y, inner_sub_left, inner_sub_right, ← hA.isSymmetric x y,
      ← hA.isSymmetric ((K ^ j) x) y]
    exact congrArg (fun z => energyInner A x y - z) (hpow.symmetric x y)
  · rintro b hb
    obtain ⟨x, rfl⟩ := hsurj b
    have hx : x ≠ 0 := fun hz => hb (by rw [hz, map_zero])
    have hp : 0 < energyNorm A x := hA.energyNorm_pos hx
    have hcs : energyInner A ((K ^ j) x) x ≤ q ^ j * energyNorm A x ^ 2 := calc
      _ ≤ ‖energyInner A ((K ^ j) x) x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ energyNorm A ((K ^ j) x) * energyNorm A x := hA.abs_energyInner_le _ _
      _ ≤ _ := by
        rw [pow_two (energyNorm A x), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (poissonEnergyNorm_pow_le A K hq hK j x) hp.le
    have ht : q ^ j * energyNorm A x ^ 2 < energyNorm A x ^ 2 := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right
        (pow_lt_one₀ hq hq' hj.ne') (pow_pos hp 2)
    have he : RCLike.re (inner ℝ (R (A x)) (A x)) =
        energyNorm A x ^ 2 - energyInner A ((K ^ j) x) x := by
      rw [hr x, inner_sub_left, ← hA.isSymmetric x x, ← hA.isSymmetric ((K ^ j) x) x]
      change energyInner A x x - energyInner A ((K ^ j) x) x = _
      rw [poissonEnergyInner_self hA x]
    rw [he]
    exact sub_pos.mpr (hcs.trans_lt ht)

/-- **Problem 2.14** of [elman2014finite], the recursive fixed-repeat
response. Galerkin transfer and paired sweeps give the symmetric energy
error. A strict energy contraction gives an SPD response for every positive
fixed number of V- or W-cycles. -/
theorem poissonMultigridRepeatedResponse_posDef {Grid : ℕ → Type*}
    [∀ l, NormedAddCommGroup (Grid l)] [∀ l, InnerProductSpace ℝ (Grid l)]
    (A pre post solve : ∀ l, Module.End ℝ (Grid l))
    (tr : ∀ l, TransferPair ℝ (Grid (l + 1)) (Grid l)) (k l : ℕ)
    [FiniteDimensional ℝ (Grid l)] (hA : ∀ l, (A l).IsSymmetricCoercive)
    (hR : ∀ l x y, inner ℝ ((tr l).prolong x) y = inner ℝ x ((tr l).restrict y))
    (hgal : ∀ l x, (tr l).restrict (A (l + 1) ((tr l).prolong x)) = A l x)
    (hsolve : ∀ l r, A l (solve l r) = r)
    (hPair : ∀ l x y, inner ℝ (post l x) y = inner ℝ x (pre l y))
    (useW : Bool) (j : ℕ) (hj : 0 < j) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hcontract : ∀ x, energyNorm (A l) (residualError (A l)
      (if useW then poissonWCycle A pre post tr k k (solve 0) l
        else algorithm_2_7 A pre post tr k k (solve 0) l) x) ≤ q * energyNorm (A l) x) :
    (repeatResponse (A l)
      (if useW then poissonWCycle A pre post tr k k (solve 0) l
        else algorithm_2_7 A pre post tr k k (solve 0) l) j).IsSymmetricCoercive := by
  have h := poissonMultigrid_error_posSemidefinite A pre post solve tr k hA hR hgal hsolve hPair l
  apply poissonRepeatResponse_isSymmetricCoercive _ _ (hA l) _ hq hq' hcontract j hj
  cases useW
  · exact h.1
  · exact h.2

private theorem poissonEnergyNorm_le_of_quadratic [FiniteDimensional ℝ E]
    {A K : Module.End ℝ E} (hA : A.IsSymmetricCoercive)
    (hK : PoissonEnergyPosSemidefinite A K) {q : ℝ} (hq : 0 ≤ q)
    (hquad : ∀ x, energyInner A (K x) x ≤ q * energyNorm A x ^ 2)
    (x : E) : energyNorm A (K x) ≤ q * energyNorm A x := by
  let e := WithEnergy.equiv A hA
  let T : WithEnergy A hA →L[ℝ] WithEnergy A hA :=
    (e.toLinearMap.comp (K.comp e.symm.toLinearMap)).toContinuousLinearMap
  have hs : T.IsSymmetric := by
    intro u v
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    change inner ℝ (e (K (e.symm (e u)))) (e v) = inner ℝ (e u) (e (K (e.symm (e v))))
    rw [e.symm_apply_apply, e.symm_apply_apply, WithEnergy.inner_equiv, WithEnergy.inner_equiv]
    exact hK.symmetric u v
  have hT : ‖T‖ ≤ q := by
    rw [T.norm_eq_iSup_rayleighQuotient hs]
    apply ciSup_le
    intro v
    obtain ⟨y, rfl⟩ := e.surjective v
    by_cases hy : y = 0
    · subst y
      simpa using hq
    have hd : 0 < energyNorm A y ^ 2 := pow_pos (hA.energyNorm_pos hy) 2
    change |RCLike.re (inner ℝ (e (K (e.symm (e y)))) (e y)) / ‖e y‖ ^ 2| ≤ q
    rw [e.symm_apply_apply, WithEnergy.inner_equiv, WithEnergy.norm_equiv, RCLike.re_to_real,
      abs_of_nonneg (div_nonneg (hK.nonneg y) hd.le), div_le_iff₀ hd]
    exact hquad y
  have h := (T.le_opNorm (e x)).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  change ‖e (K (e.symm (e x)))‖ ≤ q * ‖e x‖ at h
  rwa [e.symm_apply_apply, WithEnergy.norm_equiv, WithEnergy.norm_equiv] at h

section VCycleLoss

variable {Grid : ℕ → Type*} [∀ l, NormedAddCommGroup (Grid l)]
  [∀ l, InnerProductSpace ℝ (Grid l)] [∀ l, FiniteDimensional ℝ (Grid l)]

/-- The symmetric V-cycle bound from the smoothing energy loss. The local
hypothesis controls the exact coarse-complement error by the energy spent on
the $k$ presweeps. The contraction factor $C/(C+k)$ then holds uniformly
across the recursive Galerkin hierarchy. -/
theorem poissonVCycle_energy_le_of_smoothingLoss
    (A pre post solve : ∀ l, Module.End ℝ (Grid l))
    (tr : ∀ l, TransferPair ℝ (Grid (l + 1)) (Grid l)) (k : ℕ) (hk : 0 < k)
    (hA : ∀ l, (A l).IsSymmetricCoercive)
    (hR : ∀ l x y, inner ℝ ((tr l).prolong x) y = inner ℝ x ((tr l).restrict y))
    (hgal : ∀ l x, (tr l).restrict (A (l + 1) ((tr l).prolong x)) = A l x)
    (hsolve : ∀ l r, A l (solve l r) = r)
    (hPair : ∀ l x y, inner ℝ (post l x) y = inner ℝ x (pre l y))
    {C : ℝ} (hC : 0 ≤ C)
    (hLoss : ∀ l x,
      let z := (residualError (A (l + 1)) (pre (l + 1)) ^ k) x
      let c := solve l ((tr l).restrict (A (l + 1) z))
      energyNorm (A (l + 1)) (z - (tr l).prolong c) ^ 2 ≤
        C / (k : ℝ) * (energyNorm (A (l + 1)) x ^ 2 - energyNorm (A (l + 1)) z ^ 2)) :
    ∀ l x, energyNorm (A l)
        (residualError (A l) (algorithm_2_7 A pre post tr k k (solve 0) l) x) ≤
      C / (C + (k : ℝ)) * energyNorm (A l) x := by
  let q := C / (C + (k : ℝ))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < C + (k : ℝ) := by positivity
  have hq : 0 ≤ q := div_nonneg hC hd.le
  have hq1 : q ≤ 1 := (div_le_one hd).2 (by linarith)
  have hcoef : (1 - q) * (C / (k : ℝ)) = q := by
    dsimp only [q]
    field_simp
    ring
  intro l
  induction l with
  | zero =>
    intro x
    have h₀ := (hA 0).isCoercive.injective (hsolve 0 (A 0 x))
    change energyNorm (A 0) (residualError (A 0) (solve 0) x) ≤ _
    rw [residualError_apply, h₀, sub_self]
    simpa [energyNorm] using mul_nonneg hq (energyNorm_nonneg (A 0) x)
  | succ l ih =>
    let Af := A (l + 1)
    let Ac := A l
    let M := algorithm_2_7 A pre post tr k k (solve 0) l
    let K := residualError Af (algorithm_2_7 A pre post tr k k (solve 0) (l + 1))
    have hK : PoissonEnergyPosSemidefinite Af K :=
      (poissonMultigrid_error_posSemidefinite A pre post solve tr k hA hR hgal hsolve hPair _).1
    apply poissonEnergyNorm_le_of_quadratic (hA _) hK hq
    intro x
    let z := (residualError Af (pre (l + 1)) ^ k) x
    let c := solve l ((tr l).restrict (Af z))
    let e := z - (tr l).prolong c
    have hform : energyInner Af (K x) x =
        energyNorm Af e ^ 2 + energyInner Ac (residualError Ac M c) c := by
      dsimp only [K, Af, Ac, M]
      rw [poissonVCycle_error_factor A pre post solve tr k l]
      have he := poissonCoarseStep_energyInner Af Ac (solve l) M (tr l)
        (hA _) (hA _) (hR l) (hgal l) (hsolve l)
        (pre (l + 1)) (post (l + 1)) (hPair _) k 1 x x
      dsimp only at he
      rw [pow_one] at he
      rw [← poissonEnergyInner_self (hA (l + 1)) e]
      exact he
    have hpyth : energyNorm Af z ^ 2 = energyNorm Af e ^ 2 + energyNorm Ac c ^ 2 := by
      have he := poissonInexactCoarse_energyInner Af Ac (solve l) M (tr l) (hA _) (hA _)
        (hR l) (hgal l) (hsolve l) 0 z z
      simp only [repeatResponse, pow_zero, Module.End.one_apply, residualError_apply,
        TransferPair.coarseResponse_apply, one_smul, LinearMap.zero_apply, map_zero, sub_zero] at he
      change energyInner Af z z = energyInner Af e e + energyInner Ac c c at he
      rw [poissonEnergyInner_self (hA (l + 1)) z, poissonEnergyInner_self (hA (l + 1)) e,
        poissonEnergyInner_self (hA l) c] at he
      exact he
    have hc : energyInner Ac (residualError Ac M c) c ≤ q * energyNorm Ac c ^ 2 := calc
      _ ≤ ‖energyInner Ac (residualError Ac M c) c‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ energyNorm Ac (residualError Ac M c) * energyNorm Ac c :=
        (hA l).abs_energyInner_le _ _
      _ ≤ _ := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih c) (energyNorm_nonneg _ _)
    have hlocal : energyNorm Af e ^ 2 ≤
        C / (k : ℝ) * (energyNorm Af x ^ 2 - energyNorm Af z ^ 2) := hLoss l x
    have hloss := mul_le_mul_of_nonneg_left hlocal (sub_nonneg.mpr hq1)
    rw [← mul_assoc, hcoef] at hloss
    rw [hform]
    have hsum := congrArg (q * ·) hpyth
    linarith only [hc, hloss, hsum]

end VCycleLoss

end SymmetricCycles

/-! ### Scalar Jacobi smoothing -/

section Jacobi

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "L" => Matrix.toEuclideanLin

/-- **Corollary 2.11** of [elman2014finite]. If the scalar Jacobi factors have magnitude
at most one, any number of scalar Jacobi sweeps is energy nonexpansive. Its pre- and
post-smoothing matrices coincide because the scalar response is symmetric. -/
theorem corollary_2_11 (A : Matrix n n ℝ) (hA : A.PosDef) (ω : ℝ)
    (hs : ∀ μ : ℝ, Module.End.HasEigenvalue (L A) μ → |1 - ω * μ| ≤ 1)
    (k : ℕ) (y : EuclideanSpace ℝ n) :
    energyNorm (L A) (L ((1 - ω • A) ^ k) y) ≤ energyNorm (L A) y := by
  let p : ℝ[X] := (1 - C ω * X) ^ k
  have hA' := hA.isSymmetricCoercive_toEuclideanLin
  have hbound := hA'.isSymmetric.energyNorm_aeval_apply_le hA' (C := (1 : ℝ)) p
    (fun μ hμ => by
      simp only [p, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, Real.norm_eq_abs,
        abs_pow]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hs μ hμ) k) y
  have hp : aeval (L A) p = L ((1 - ω • A) ^ k) := by
    simp only [p, map_pow, map_sub, map_one, map_mul, aeval_C, aeval_X, ← Algebra.smul_def,
      toEuclideanLin_pow, map_smul, toEuclideanLin_one]
    rfl
  simpa only [hp, one_mul] using hbound

end Jacobi

/-! ### Symmetry of the response -/

section SymmetricResponse

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The zero-start response of Algorithm 2.6 as a matrix, in the coordinates of
the right-hand side. -/
noncomputable def poissonTwoGridResponse (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (k s : ℕ) : Matrix n n ℝ :=
  A⁻¹ - (1 - Bᵀ * A) ^ s * (A⁻¹ - poissonCoarseResponse A P) * (1 - A * B) ^ k

/-- For invertible fine stiffness, the response matrix applies Algorithm 2.6 from zero. -/
theorem poissonTwoGridResponse_mulVec (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : IsUnit A) (k s : ℕ) (b : n → ℝ) :
    poissonTwoGridResponse A B P k s *ᵥ b = algorithm_2_6 A B P k s b 0 := by
  rw [poissonTwoGridResponse, sub_mulVec, ← algorithm_2_6_inverse_defect A B P hA]
  abel

/-- **Equation (2.52)** and **Remark 2.6** of [elman2014finite]. Equal pre- and post-sweep
counts make the two-grid response symmetric. -/
theorem poissonTwoGridResponse_transpose (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : Aᵀ = A) (k : ℕ) :
    (poissonTwoGridResponse A B P k k)ᵀ = poissonTwoGridResponse A B P k k := by
  have hC : (poissonCoarseMatrix A P)ᵀ = poissonCoarseMatrix A P := by
    simp only [poissonCoarseMatrix, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]
  have hD : (poissonCoarseResponse A P)ᵀ = poissonCoarseResponse A P := by
    simp only [poissonCoarseResponse, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      hC, Matrix.mul_assoc]
  simp only [poissonTwoGridResponse, transpose_sub, transpose_mul, transpose_pow,
    transpose_one, transpose_transpose, transpose_nonsing_inv, hA, hD, Matrix.mul_assoc]

local notation "L" => Matrix.toEuclideanLin

private theorem poissonResidualError_toEuclideanLin (A M : Matrix n n ℝ) :
    Multigrid.residualError (L A) (L M) = L (1 - M * A) := by
  rw [Multigrid.residualError, map_sub, toEuclideanLin_mul, toEuclideanLin_one]
  rfl

/-- The response of $j$ successive symmetric two-grid iterations started from zero. -/
noncomputable def poissonTwoGridRepeatedResponse (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (k j : ℕ) : Matrix n n ℝ :=
  (1 - (1 - poissonTwoGridResponse A B P k k * A) ^ j) * A⁻¹

/-- The fixed-repeat matrix implements successive corrections to the same
right-hand side, carrying each iterate into the next correction. -/
theorem poissonTwoGridRepeatedResponse_toEuclideanLin (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : IsUnit A) (k j : ℕ) :
    L (poissonTwoGridRepeatedResponse A B P k j) =
      Multigrid.repeatResponse (L A) (L (poissonTwoGridResponse A B P k k)) j := by
  let M := poissonTwoGridResponse A B P k k
  let E := 1 - M * A
  apply LinearMap.ext
  intro b
  let x := L A⁻¹ b
  have hx : L A x = b := toEuclideanLin_mul_nonsing_inv_apply hA b
  have he := poissonRepeatError (L A) (L M) j x
  rw [poissonResidualError_toEuclideanLin, Multigrid.residualError_apply, hx] at he
  change L ((1 - E ^ j) * A⁻¹) b = _
  rw [toEuclideanLin_mul_apply, map_sub, toEuclideanLin_one, toEuclideanLin_pow,
    LinearMap.sub_apply, LinearMap.id_apply]
  change x - (L E ^ j) x = _
  rw [← he]
  abel

private theorem poissonRepeatResponse_transpose (A M : Matrix n n ℝ) (hA : IsUnit A)
    (hAt : Aᵀ = A) (hMt : Mᵀ = M) (j : ℕ) :
    ((1 - (1 - M * A) ^ j) * A⁻¹)ᵀ = (1 - (1 - M * A) ^ j) * A⁻¹ := by
  let E := 1 - M * A
  have hu := (isUnit_iff_isUnit_det _).1 hA
  have hcomm : E * A⁻¹ = A⁻¹ * Eᵀ := by
    dsimp [E]
    rw [transpose_sub, transpose_one, transpose_mul, hAt, hMt, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one,
      ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  have hp (i : ℕ) : E ^ i * A⁻¹ = A⁻¹ * Eᵀ ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = E * (E ^ i * A⁻¹) := by rw [pow_succ', Matrix.mul_assoc]
        _ = (E * A⁻¹) * Eᵀ ^ i := by rw [ih, Matrix.mul_assoc]
        _ = _ := by rw [hcomm, Matrix.mul_assoc, ← pow_succ']
  change ((1 - E ^ j) * A⁻¹)ᵀ = _
  rw [transpose_mul, transpose_nonsing_inv, hAt, transpose_sub, transpose_pow, transpose_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hp]

/-- The equal-sweep error of Algorithm 2.6 has the presmoother, exact coarse
correction, and transpose-smoother factors in error coordinates. -/
theorem poissonTwoGridResponse_error_factor (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : IsUnit A) (k : ℕ) :
    1 - poissonTwoGridResponse A B P k k * A =
      (1 - Bᵀ * A) ^ k * poissonCoarseCorrection A P * (1 - B * A) ^ k := by
  have hu := (isUnit_iff_isUnit_det _).1 hA
  rw [poissonTwoGridResponse, Matrix.sub_mul, nonsing_inv_mul _ hu, sub_sub_cancel]
  simp only [Matrix.mul_assoc]
  rw [← poissonSmoother_intertwine, ← Matrix.mul_assoc (A⁻¹ - poissonCoarseResponse A P) A,
    Matrix.sub_mul, nonsing_inv_mul _ hu, ← poissonCoarseCorrection]

/-- The equal-sweep error is a Gram operator in the fine energy inner product.
The Gram factor is presmoothing followed by the exact Galerkin correction. -/
theorem poissonTwoGridError_energyInner (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : A.PosDef) (hC : IsUnit (poissonCoarseMatrix A P)) (k : ℕ)
    (x y : EuclideanSpace ℝ n) :
    let E := 1 - poissonTwoGridResponse A B P k k * A
    let F := poissonCoarseCorrection A P * (1 - B * A) ^ k
    energyInner (L A) (L E x) y = energyInner (L A) (L F x) (L F y) := by
  let G := (1 - B * A) ^ k
  let Gpost := (1 - Bᵀ * A) ^ k
  let Q := poissonCoarseCorrection A P
  have hAt : Aᵀ = A := by
    simpa only [← conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hcomm : A * Gpost = Gᵀ * A := by
    have hG : Gᵀ = (1 - A * Bᵀ) ^ k := by
      simp only [G, transpose_pow, transpose_sub, transpose_one, transpose_mul, hAt]
    rw [hG]
    exact poissonSmoother_intertwine A Bᵀ k
  have hE : 1 - poissonTwoGridResponse A B P k k * A = Gpost * Q * G :=
    poissonTwoGridResponse_error_factor A B P hA.isUnit k
  change energyInner (L A) (L (1 - poissonTwoGridResponse A B P k k * A) x) y =
    energyInner (L A) (L (Q * G) x) (L (Q * G) y)
  rw [hE]
  simp only [energyInner, toEuclideanLin_mul_apply]
  rw [← toEuclideanLin_mul_apply A Gpost, hcomm, toEuclideanLin_mul_apply,
    toEuclideanLin_transpose_inner_left]
  change energyInner (L A) (L Q (L G x)) (L G y) =
    energyInner (L A) (L Q (L G x)) (L Q (L G y))
  let h := hA.isSymmetricCoercive_toEuclideanLin
  let e := WithEnergy.equiv (L A) h
  let K := WithEnergy.submoduleMap (L A) h (LinearMap.range (L P))
  have hQ (v : EuclideanSpace ℝ n) : e (L Q v) = Kᗮ.starProjection (e v) := by
    dsimp only [e, K, Q]
    rw [poissonCoarseCorrection_eq_coarseCorrection A P hA hC, Multigrid.coarseCorrection_apply,
      map_sub, Multigrid.equiv_coarseProjection, Submodule.starProjection_orthogonal_val]
  simp only [← WithEnergy.inner_equiv (L A) h]
  change inner ℝ (e (L Q (L G x))) (e (L G y)) =
    inner ℝ (e (L Q (L G x))) (e (L Q (L G y)))
  have hy : Kᗮ.starProjection (Kᗮ.starProjection (e (L G y))) =
      Kᗮ.starProjection (e (L G y)) := Kᗮ.starProjection_eq_self_iff.2 (by simp)
  rw [hQ (L G x), hQ (L G y), Kᗮ.inner_starProjection_left_eq_right (e (L G x)) (e (L G y)),
    Kᗮ.inner_starProjection_left_eq_right (e (L G x)) (Kᗮ.starProjection (e (L G y))), hy]

/-- The real spectrum of the equal-sweep two-grid error lies in $[0,q]$ when
the error is an energy contraction by $q$. The energy Gram identity also
gives self-adjointness in the fine energy inner product. -/
theorem poissonTwoGridError_spectrum (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : A.PosDef) (hC : IsUnit (poissonCoarseMatrix A P)) (k : ℕ) (q : ℝ)
    (hE : ∀ y : EuclideanSpace ℝ n,
      energyNorm (L A) (L (1 - poissonTwoGridResponse A B P k k * A) y) ≤
        q * energyNorm (L A) y) :
    let E := L (1 - poissonTwoGridResponse A B P k k * A)
    (∀ x y, energyInner (L A) (E x) y = energyInner (L A) x (E y)) ∧
    ∀ μ : ℝ, Module.End.HasEigenvalue E μ → μ ∈ Set.Icc 0 q := by
  let E := L (1 - poissonTwoGridResponse A B P k k * A)
  let F := L (poissonCoarseCorrection A P * (1 - B * A) ^ k)
  let h := hA.isSymmetricCoercive_toEuclideanLin
  have hsymm (x y : EuclideanSpace ℝ n) :
      energyInner (L A) x y = energyInner (L A) y x := by
    rw [energyInner, h.isSymmetric x y, real_inner_comm]
    rfl
  have hform (x y : EuclideanSpace ℝ n) :
      energyInner (L A) (E x) y = energyInner (L A) (F x) (F y) :=
    poissonTwoGridError_energyInner A B P hA hC k x y
  constructor
  · intro x y
    change energyInner (L A) (E x) y = energyInner (L A) x (E y)
    rw [hform, hsymm x (E y), hform, hsymm (F y) (F x)]
  · intro μ hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx' : E x = μ • x := Module.End.mem_eigenspace_iff.mp hx.1
    have hp := h.energyNorm_pos hx.2
    have hxE : 0 < energyInner (L A) x x := by
      have hsq := h.energyNorm_sq x
      change energyNorm (L A) x ^ 2 = energyInner (L A) x x at hsq
      rw [← hsq]
      positivity
    have hnonneg : 0 ≤ energyInner (L A) (E x) x := by
      rw [hform]
      exact h.isPositive.re_inner_nonneg_left (F x)
    have hmul : energyInner (L A) (E x) x = μ * energyInner (L A) x x := by
      rw [hx', energyInner, map_smul, real_inner_smul_left]
      rfl
    rw [hmul] at hnonneg
    have hm₀ := nonneg_of_mul_nonneg_left hnonneg hxE
    have hnorm : energyNorm (L A) (E x) = |μ| * energyNorm (L A) x := by
      rw [hx', ← WithEnergy.norm_equiv (L A) h, map_smul, norm_smul,
        WithEnergy.norm_equiv, Real.norm_eq_abs]
    have hb : |μ| ≤ q := by
      have hb' := hE x
      change energyNorm (L A) (E x) ≤ _ at hb'
      rw [hnorm] at hb'
      exact le_of_mul_le_mul_right hb' hp
    exact ⟨hm₀, (le_abs_self μ).trans hb⟩

/-- Strict energy contraction of the presmoothing block is sufficient for a
strict equal-sweep two-grid contraction when the Galerkin solve is exact. -/
theorem poissonTwoGridError_energy_le_of_smoother (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : A.PosDef) (hC : IsUnit (poissonCoarseMatrix A P)) (k : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hG : ∀ y : EuclideanSpace ℝ n,
      energyNorm (L A) (L ((1 - B * A) ^ k) y) ≤ γ * energyNorm (L A) y)
    (x : EuclideanSpace ℝ n) :
    energyNorm (L A) (L (1 - poissonTwoGridResponse A B P k k * A) x) ≤
      γ ^ 2 * energyNorm (L A) x := by
  let E := L (1 - poissonTwoGridResponse A B P k k * A)
  let F := L (poissonCoarseCorrection A P * (1 - B * A) ^ k)
  let h := hA.isSymmetricCoercive_toEuclideanLin
  have hF (y : EuclideanSpace ℝ n) : energyNorm (L A) (F y) ≤ γ * energyNorm (L A) y := by
    dsimp only [F]
    rw [toEuclideanLin_mul_apply, poissonCoarseCorrection_eq_coarseCorrection A P hA hC]
    exact (Multigrid.energyNorm_coarseCorrection_le (L A) h (L P) _).trans (hG y)
  change energyNorm (L A) (E x) ≤ _
  rcases (energyNorm_nonneg (L A) (E x)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (sq_nonneg _) (energyNorm_nonneg _ _)
  have hcs : energyNorm (L A) (E x) ^ 2 ≤
      (γ ^ 2 * energyNorm (L A) x) * energyNorm (L A) (E x) := calc
    _ = energyInner (L A) (F x) (F (E x)) := by
      have hsq : energyNorm (L A) (E x) ^ 2 = energyInner (L A) (E x) (E x) :=
        h.energyNorm_sq (E x)
      exact hsq.trans (poissonTwoGridError_energyInner A B P hA hC k x (E x))
    _ ≤ ‖energyInner (L A) (F x) (F (E x))‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ energyNorm (L A) (F x) * energyNorm (L A) (F (E x)) := h.abs_energyInner_le _ _
    _ ≤ (γ * energyNorm (L A) x) * (γ * energyNorm (L A) (E x)) :=
      mul_le_mul (hF x) (hF (E x)) (energyNorm_nonneg _ _) (mul_nonneg hγ (energyNorm_nonneg _ _))
    _ = _ := by ring
  rw [pow_two] at hcs
  exact le_of_mul_le_mul_right hcs hz

/-- With an invertible fine operator, the error of the fixed-repeat response
is exactly the power of the single-cycle error. -/
theorem poissonTwoGridRepeatedResponse_error (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (hA : IsUnit A) (k j : ℕ) :
    1 - poissonTwoGridRepeatedResponse A B P k j * A =
      (1 - poissonTwoGridResponse A B P k k * A) ^ j := by
  rw [poissonTwoGridRepeatedResponse, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA), Matrix.mul_one, sub_sub_cancel]

/-- **Remark 2.6** and **Problem 2.14** of [elman2014finite].
For an SPD fine matrix and an energy contraction of the equal-sweep
two-grid iteration, every positive fixed number of cycles gives an SPD
response, and its inverse is an SPD preconditioner. -/
theorem remark_2_6 (A B : Matrix n n ℝ) (P : Matrix n m ℝ) (hA : A.PosDef) (k j : ℕ)
    (hj : 0 < j) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hE : ∀ y : EuclideanSpace ℝ n,
      energyNorm (L A) (L (1 - poissonTwoGridResponse A B P k k * A) y) ≤
        q * energyNorm (L A) y) :
    (poissonTwoGridRepeatedResponse A B P k j).PosDef ∧
      (poissonTwoGridRepeatedResponse A B P k j)⁻¹.PosDef := by
  let M := poissonTwoGridResponse A B P k k
  let E := 1 - M * A
  let R := poissonTwoGridRepeatedResponse A B P k j
  have hAt : Aᵀ = A := by
    simpa only [← conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hRt : Rᵀ = R := poissonRepeatResponse_transpose A M hA.isUnit hAt
    (poissonTwoGridResponse_transpose A B P hAt k) j
  have hAc := hA.isSymmetricCoercive_toEuclideanLin
  have hp (i : ℕ) (x : EuclideanSpace ℝ n) :
      energyNorm (L A) ((L E ^ i) x) ≤ q ^ i * energyNorm (L A) x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' (L E), Module.End.mul_apply, pow_succ' q]
      exact (hE _).trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (mul_assoc _ _ _).symm)
  have hR : R.PosDef := by
    refine (Matrix.posDef_iff_isSymmetricCoercive R).2
      ⟨Matrix.IsSymm.isSymmetric_toEuclideanLin hRt, ?_⟩
    rw [LinearMap.isCoercive_iff_forall_pos]
    intro b hb
    let x := L A⁻¹ b
    let u := (L E ^ j) x
    have hx : L A x = b := toEuclideanLin_mul_nonsing_inv_apply hA.isUnit b
    have hx₀ : x ≠ 0 := by
      intro h
      exact hb (by rw [← hx, h, map_zero])
    have hu : L R b = x - u := by
      change L ((1 - E ^ j) * A⁻¹) b = _
      rw [toEuclideanLin_mul_apply, map_sub, toEuclideanLin_one, toEuclideanLin_pow,
        LinearMap.sub_apply, LinearMap.id_apply]
    have hcs : energyInner (L A) u x ≤ q ^ j * energyNorm (L A) x ^ 2 := calc
      _ ≤ ‖energyInner (L A) u x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ energyNorm (L A) u * energyNorm (L A) x := hAc.abs_energyInner_le u x
      _ ≤ _ := by
        rw [pow_two (energyNorm (L A) x), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hp j x) (energyNorm_nonneg _ _)
    have hstrict : q ^ j * energyNorm (L A) x ^ 2 < energyNorm (L A) x ^ 2 := by
      have hv : q ^ j < 1 := pow_lt_one₀ hq hq' hj.ne'
      simpa only [one_mul] using mul_lt_mul_of_pos_right hv (pow_pos (hAc.energyNorm_pos hx₀) 2)
    calc
      RCLike.re (inner ℝ (L R b) b) = energyNorm (L A) x ^ 2 - energyInner (L A) u x := by
        rw [hu, ← hx, inner_sub_left, hAc.energyNorm_sq]
        simp only [RCLike.re_to_real, energyInner, hAc.isSymmetric x x, hAc.isSymmetric u x]
      _ > 0 := sub_pos.mpr (hcs.trans_lt hstrict)
  exact ⟨hR, hR.inv⟩

end SymmetricResponse

/-! ### Mass-to-load estimates -/

section MassToLoad

open Chapter01
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : TopologicalSpace.Opens (FlowSpace d)} {I : Type*}
  [Fintype I]
variable {S : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}

private theorem poissonMassLoad_eq (φ : Module.Basis I ℝ S) (a : I → ℝ) :
    (fun i => inner ℝ (poissonVolumeValue (∑ j, a j • (φ j : SobolevEuclidean d 1 2 Ω)))
      (poissonVolumeValue (φ i : SobolevEuclidean d 1 2 Ω))) = poissonMassMatrix φ *ᵥ a := by
  classical
  funext i
  have h := poissonMassMatrix_bilinear φ a (Pi.single i (1 : ℝ))
  simpa [dotProduct, Pi.single_apply, eq_comm] using h.symm

/-- The mass-to-load inequality at an arbitrary positive scale. The mass
quadratic form bounds the coefficient norm with constant $c s^2$. -/
theorem poissonMass_to_load (φ : Module.Basis I ℝ S) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hmass : ∀ a : I → ℝ, c * s ^ 2 * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ I)‖ ^ 2 ≤
      a ⬝ᵥ (poissonMassMatrix φ *ᵥ a)) (a : I → ℝ) :
    let fₕ := poissonVolumeValue (∑ j, a j • (φ j : SobolevEuclidean d 1 2 Ω))
    let f : I → ℝ := fun i => inner ℝ fₕ (poissonVolumeValue (φ i : SobolevEuclidean d 1 2 Ω))
    s * ‖fₕ‖ ≤ ‖(WithLp.toLp 2 f : EuclideanSpace ℝ I)‖ / Real.sqrt c := by
  dsimp only
  let fₕ := poissonVolumeValue (∑ j, a j • (φ j : SobolevEuclidean d 1 2 Ω))
  let f := poissonMassMatrix φ *ᵥ a
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 a
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 f
  rw [poissonMassLoad_eq φ a]
  change s * ‖fₕ‖ ≤ ‖y‖ / Real.sqrt c
  have hq : a ⬝ᵥ f = ‖fₕ‖ ^ 2 := poissonMassMatrix_quadratic φ a
  have hm := hmass a
  rw [hq] at hm
  have hcoef : Real.sqrt c * s * ‖x‖ ≤ ‖fₕ‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le]
    exact hm
  have hi : ⟪y, x⟫ = a ⬝ᵥ f := by
    simp [x, y, EuclideanSpace.real_inner_eq_sum, dotProduct, mul_comm]
  have hcs : ‖fₕ‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    simpa only [hi, hq, mul_comm] using
      (le_abs_self ⟪y, x⟫).trans (abs_real_inner_le_norm y x)
  rcases eq_or_lt_of_le (norm_nonneg fₕ) with hz | hz
  · rw [← hz, mul_zero]
    positivity
  have htotal : Real.sqrt c * s * ‖fₕ‖ ^ 2 ≤ ‖fₕ‖ * ‖y‖ := calc
    _ ≤ (Real.sqrt c * s) * (‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Real.sqrt c * s * ‖x‖) * ‖y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr
  apply le_of_mul_le_mul_right _ hz
  calc
    _ = Real.sqrt c * s * ‖fₕ‖ ^ 2 := by ring
    _ ≤ ‖fₕ‖ * ‖y‖ := htotal
    _ = _ := by ring

/-- **Lemma 2.8** of [elman2014finite]. The assumed uniform lower mass bound
is (1.116), and the Euclidean norm uses the assembled volume load, with
entries $(f_h, φ_i)_{L^2}$. -/
theorem lemma_2_8 {Ω : TopologicalSpace.Opens (FlowSpace 2)}
    {S : Submodule ℝ (SobolevEuclidean 2 1 2 Ω)} (φ : Module.Basis I ℝ S)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hmass : ∀ a : I → ℝ, c * h ^ 2 * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ I)‖ ^ 2 ≤
      a ⬝ᵥ (poissonMassMatrix φ *ᵥ a)) (a : I → ℝ) :
    let fₕ := poissonVolumeValue (∑ j, a j • (φ j : SobolevEuclidean 2 1 2 Ω))
    let f : I → ℝ := fun i => inner ℝ fₕ (poissonVolumeValue (φ i : SobolevEuclidean 2 1 2 Ω))
    h * ‖fₕ‖ ≤ ‖(WithLp.toLp 2 f : EuclideanSpace ℝ I)‖ / Real.sqrt c :=
  poissonMass_to_load φ hc hh hmass a

/-- **Lemma 2.13** of [elman2014finite]. The three-dimensional mass-to-load
estimate uses the cubic lower mass bound (1.117). -/
theorem lemma_2_13 {Ω : TopologicalSpace.Opens (FlowSpace 3)}
    {S : Submodule ℝ (SobolevEuclidean 3 1 2 Ω)} (φ : Module.Basis I ℝ S)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hmass : ∀ a : I → ℝ, c * h ^ 3 * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ I)‖ ^ 2 ≤
      a ⬝ᵥ (poissonMassMatrix φ *ᵥ a)) (a : I → ℝ) :
    let fₕ := poissonVolumeValue (∑ j, a j • (φ j : SobolevEuclidean 3 1 2 Ω))
    let f : I → ℝ := fun i => inner ℝ fₕ (poissonVolumeValue (φ i : SobolevEuclidean 3 1 2 Ω))
    (h * Real.sqrt h) * ‖fₕ‖ ≤ ‖(WithLp.toLp 2 f : EuclideanSpace ℝ I)‖ / Real.sqrt c := by
  have hscale : (h * Real.sqrt h) ^ 2 = h ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    ring
  apply poissonMass_to_load φ hc (by positivity : 0 < h * Real.sqrt h) ?_ a
  simpa only [hscale] using hmass

/-- A uniform lower bound on the assembled mass diagonal supplies the
quadratic-form input to the volume load estimate. The diagonal equivalence
is the one established from cell blocks in Chapter 1. -/
theorem poissonMassLower_of_diagonal [DecidableEq I] (φ : Module.Basis I ℝ S)
    {m M lo hi : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hdiag : MassDiagonalBounds m M (poissonMassMatrix φ))
    (hlo : ∀ i, lo ≤ poissonMassMatrix φ i i)
    (hhi : ∀ i, poissonMassMatrix φ i i ≤ hi) (a : I → ℝ) :
    (m * lo) * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ I)‖ ^ 2 ≤
      a ⬝ᵥ (poissonMassMatrix φ *ᵥ a) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simpa only [Real.norm_eq_abs, sq_abs] using (hdiag.of_entrywise_diag hm hM hlo hhi a).1

end MassToLoad

/-! ### Nested Poisson Galerkin approximation -/

section NestedGalerkin

open Chapter01 MeasureTheory SobolevMultiIndex TopologicalSpace

local notation "L" => Matrix.toEuclideanLin
local notation "H₁[" Ω "]" => SobolevEuclidean _ 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean _ 2 2 Ω

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {I J : Type*} [Fintype I] [Fintype J]
  {S T : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}

/-- The ambient energy-space function represented by a vector in a free basis. -/
noncomputable def poissonBasisExpansion (φ : Module.Basis I ℝ S) : (I → ℝ) →ₗ[ℝ] H₁[Ω] :=
  S.subtype.comp φ.equivFun.symm.toLinearMap

private theorem poissonBasisExpansion_apply (φ : Module.Basis I ℝ S) (a : I → ℝ) :
    poissonBasisExpansion φ a = ∑ i, a i • (φ i : H₁[Ω]) := by
  change (φ.equivFun.symm a : H₁[Ω]) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul]

/-- The fine coefficients obtained by prolongation expand to the same ambient
function as the original coarse coefficients. -/
theorem poissonBasisProlongation_expand [DecidableEq J] (fine : Module.Basis I ℝ S)
    (coarse : Module.Basis J ℝ T) (hTS : T ≤ S) (a : J → ℝ) :
    poissonBasisExpansion fine
      (poissonBasisProlongation coarse fine (Submodule.inclusion hTS) *ᵥ a) =
      poissonBasisExpansion coarse a := by
  let v := coarse.equivFun.symm a
  have ha : (coarse.repr v : J → ℝ) = a := coarse.equivFun.apply_symm_apply a
  rw [← ha, poissonBasisProlongation_mulVec]
  change (fine.equivFun.symm (fine.equivFun (Submodule.inclusion hTS v)) : H₁[Ω]) =
    (coarse.equivFun.symm (coarse.equivFun v) : H₁[Ω])
  rw [fine.equivFun.symm_apply_apply, coarse.equivFun.symm_apply_apply]
  rfl

/-- **Equation (2.48)** of [elman2014finite]. Assembling the same Poisson
Dirichlet form on a nested coarse space gives $P^T A P$. -/
theorem poissonCoarseMatrix_assembly [DecidableEq J] (fine : Module.Basis I ℝ S)
    (coarse : Module.Basis J ℝ T) (hTS : T ≤ S) :
    poissonCoarseMatrix (poissonStiffness fine)
      (poissonBasisProlongation coarse fine (Submodule.inclusion hTS)) =
        poissonStiffness coarse := by
  let P := poissonBasisProlongation coarse fine (Submodule.inclusion hTS)
  change poissonCoarseMatrix (poissonStiffness fine) P = poissonStiffness coarse
  have hbilin (a b : J → ℝ) :
      b ⬝ᵥ (poissonCoarseMatrix (poissonStiffness fine) P *ᵥ a) =
        b ⬝ᵥ (poissonStiffness coarse *ᵥ a) := calc
    _ = (P *ᵥ b) ⬝ᵥ (poissonStiffness fine *ᵥ (P *ᵥ a)) := by
      rw [poissonCoarseMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
        dotProduct_comm]
    _ = _ := by
      rw [poissonStiffness_bilinear fine, poissonStiffness_bilinear coarse]
      simp only [← poissonBasisExpansion_apply]
      rw [poissonBasisProlongation_expand fine coarse hTS a,
        poissonBasisProlongation_expand fine coarse hTS b]
  apply Matrix.ext
  intro i j
  have hb := hbilin (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
  simp only [mulVec_single_one, single_dotProduct, one_mul] at hb
  exact hb

/-- The homogeneous Galerkin function obtained from a supplied coefficient load
when the stiffness matrix is invertible. -/
noncomputable def poissonGalerkinFromLoad [DecidableEq I]
    (φ : Module.Basis I ℝ S) (r : I → ℝ) : H₁[Ω] :=
  poissonBasisExpansion φ ((poissonStiffness φ)⁻¹ *ᵥ r)

/-- In a positive definite free basis, solving the stiffness system with
the physical load entries satisfies the homogeneous Galerkin equations. -/
theorem poissonGalerkinFromLoad_isSolution [DecidableEq I]
    (φ : Module.Basis I ℝ S) (hA : (poissonStiffness φ).PosDef) (f : poissonL2 Ω) :
    isPoissonGalerkinSolution S 0 (Elliptic.load Ω f)
      (poissonGalerkinFromLoad φ (fun i => Elliptic.load Ω f (φ i))) := by
  let a := (poissonStiffness φ)⁻¹ *ᵥ (fun i => Elliptic.load Ω f (φ i))
  have hA' := (isUnit_iff_isUnit_det _).1 hA.isUnit
  have hs := (poissonGalerkinIffMatrix φ 0 (Elliptic.load Ω f) a).2 (by
    dsimp only [a]
    rw [mulVec_mulVec, mul_nonsing_inv _ hA', one_mulVec]
    simp only [map_zero, zero_apply, sub_zero])
  simpa only [zero_add, poissonGalerkinFromLoad, poissonBasisExpansion_apply, a] using hs

/-- The algebraic stiffness energy norm equals the gradient norm of the
corresponding conforming finite element function. -/
theorem poissonStiffness_energyNorm [DecidableEq I]
    (φ : Module.Basis I ℝ S) (a : I → ℝ) :
    energyNorm (L (poissonStiffness φ)) (WithLp.toLp 2 a) =
      gradNorm (poissonBasisExpansion φ a) := by
  have hi : RCLike.re
      (inner ℝ (L (poissonStiffness φ) (WithLp.toLp 2 a)) (WithLp.toLp 2 a)) =
        a ⬝ᵥ (poissonStiffness φ *ᵥ a) := by
    simp only [RCLike.re_to_real, toEuclideanLin_toLp, EuclideanSpace.real_inner_eq_sum,
      dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [energyNorm, hi, poissonStiffness_quadratic, poissonBasisExpansion_apply,
    Real.sqrt_sq (gradNorm_nonneg _)]

/-- **Equation (2.54)** of [elman2014finite], before applying an estimate.
The inverse defect has the gradient norm of the difference between the fine
and coarse Galerkin functions for the same load. -/
theorem poissonTwoGridDefect_gradNorm [DecidableEq I] [DecidableEq J]
    (fine : Module.Basis I ℝ S) (coarse : Module.Basis J ℝ T) (hTS : T ≤ S) (r : I → ℝ) :
    let A := poissonStiffness fine
    let P := poissonBasisProlongation coarse fine (Submodule.inclusion hTS)
    energyNorm (L A) (L (A⁻¹ - poissonCoarseResponse A P) (WithLp.toLp 2 r)) =
      gradNorm (poissonGalerkinFromLoad fine r - poissonGalerkinFromLoad coarse (Pᵀ *ᵥ r)) := by
  intro A P
  let a := A⁻¹ *ᵥ r
  let b := (poissonStiffness coarse)⁻¹ *ᵥ (Pᵀ *ᵥ r)
  have hc : poissonCoarseMatrix A P = poissonStiffness coarse :=
    poissonCoarseMatrix_assembly fine coarse hTS
  have hmat : (A⁻¹ - poissonCoarseResponse A P) *ᵥ r = a - P *ᵥ b := by
    rw [sub_mulVec, poissonCoarseResponse, hc, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [toEuclideanLin_toLp, hmat, poissonStiffness_energyNorm, map_sub]
  change gradNorm (poissonBasisExpansion fine a - poissonBasisExpansion fine (P *ᵥ b)) = _
  rw [poissonBasisProlongation_expand fine coarse hTS b]
  rfl

private theorem poissonLoad_zeroNatural {σ : Measure (FlowSpace d)}
    (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σ) (f : poissonL2 Ω) :
    poissonLoad traceN f 0 = Elliptic.load Ω f := by
  ext v
  simp [poissonLoad]

private theorem poissonWeakSolution_zero_traceKer {σD σD' σN : Measure (FlowSpace d)}
    {traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD} {traceD' : H₁[Ω] →L[ℝ] Lp ℝ 2 σD'}
    {traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN} {f : poissonL2 Ω} {u : H₁[Ω]}
    (hker : traceD'.ker = traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN 0 0 f u) :
    isWeakPoissonSolution Ω traceD' traceN 0 0 f u := by
  refine ⟨(mem_poissonEssentialTraceSpaces Ω).2 ?_, fun v => ?_⟩
  · have h : u ∈ traceD.ker := (mem_poissonEssentialTraceSpaces Ω).1 hu.1
    change u ∈ traceD'.ker
    rwa [hker]
  · have hv : (v : H₁[Ω]) ∈ traceD.ker := by
      rw [← hker]
      exact v.property
    exact hu.2 ⟨v, hv⟩

end NestedGalerkin

section NestedApproximation

open Chapter01 MeasureTheory SobolevMultiIndex TopologicalSpace

local notation "L" => Matrix.toEuclideanLin
local notation "H₁[" Ω "]" => SobolevEuclidean _ 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean _ 2 2 Ω

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {σD σN : Measure (FlowSpace d)}

/-- The energy-space representative of a weak $H^2$ function. -/
noncomputable abbrev poissonH2InEnergy (u : H₂[Ω]) : H₁[Ω] :=
  toLowerOrder ℝ _ 2 Ω volume (by decide : 1 ≤ 2) u

/-- The first-order gradient bound for homogeneous conforming Galerkin
solutions, with mesh size $h$ and coefficient $C$. This is a discretization
estimate for a single space and the same continuous load. -/
def poissonGalerkinGradientEstimate
    (traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD) (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN)
    (S : Submodule ℝ H₁[Ω]) (h C : ℝ) : Prop :=
  ∀ (f : poissonL2 Ω) (u : H₂[Ω]) (uh : H₁[Ω]),
    isWeakPoissonSolution Ω traceD traceN 0 0 f (poissonH2InEnergy u) →
    isPoissonGalerkinSolution S 0 (poissonLoad traceN f 0) uh →
    gradNorm (poissonH2InEnergy u - uh) ≤ C * h * ‖u‖

private theorem poissonGradNorm_sub_rev (x y : H₁[Ω]) :
    gradNorm (x - y) = gradNorm (y - x) := by
  rw [← neg_sub, ← neg_one_smul ℝ, gradNorm_smul]
  simp

private theorem poissonNestedStiffness_posDef {I J : Type*} [Finite I] [Finite J]
    {S T : Submodule ℝ H₁[Ω]} (fine : Module.Basis I ℝ S)
    (coarse : Module.Basis J ℝ T) (inc : T ≤ S) (hA : (poissonStiffness fine).PosDef) :
    (poissonStiffness coarse).PosDef := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  rw [← poissonCoarseMatrix_assembly fine coarse inc]
  apply poissonCoarseMatrix_posDef hA
  intro x y hxy
  have he : poissonBasisExpansion coarse x = poissonBasisExpansion coarse y := by
    rw [← poissonBasisProlongation_expand fine coarse inc x,
      ← poissonBasisProlongation_expand fine coarse inc y, hxy]
  exact coarse.equivFun.symm.injective (Subtype.val_injective he)

variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {S T : ι → Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
  (fine : ∀ i, Module.Basis (I i) ℝ (S i)) (coarse : ∀ i, Module.Basis (J i) ℝ (T i))
  (inc : ∀ i, T i ≤ S i)
  (traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD) (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN)
  (h : ι → ℝ) (hh : ∀ i, 0 < h i)
  {c C₁ CΩ : ℝ} (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hCΩ : 0 < CΩ)
  (hA : ∀ i, (poissonStiffness (fine i)).PosDef)
  (hreg : ∀ f : poissonL2 Ω, ∃ u : H₂[Ω],
    isWeakPoissonSolution Ω traceD traceN 0 0 f (poissonH2InEnergy u) ∧ ‖u‖ ≤ CΩ * ‖f‖)
  (hF : ∀ i, poissonGalerkinGradientEstimate traceD traceN (S i) (h i) C₁)
  (hC : ∀ i, poissonGalerkinGradientEstimate traceD traceN (T i) (2 * h i) C₁)

local notation "A" => (fun i => poissonStiffness (fine i))
local notation "P" => (fun i => poissonBasisProlongation (coarse i) (fine i)
  (Submodule.inclusion (inc i)))

include hh hc hC₁ hCΩ hA hreg hF hC

/-- The argument common to (2.54) and (2.58). The fine discrete source realizes
every fine load vector. The coarse system restricts the same source, so the
two gradient estimates compare to one homogeneous continuous solution. -/
theorem poissonNestedApproximation_of_estimates (scale : ι → ℝ) (hs : ∀ i, 0 < scale i)
    (hmass : ∀ i (a : I i → ℝ), c * (h i * scale i) ^ 2 *
      ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (I i))‖ ^ 2 ≤
        a ⬝ᵥ (poissonMassMatrix (fine i) *ᵥ a)) :
    poissonApproximationProperty A P scale (3 * C₁ * CΩ / Real.sqrt c) := by
  intro i y
  let r := WithLp.ofLp y
  let a := (poissonMassMatrix (fine i))⁻¹ *ᵥ r
  let f : poissonL2 Ω := poissonVolumeValue (∑ j, a j • (fine i j : H₁[Ω]))
  have hmUnit := (isUnit_iff_isUnit_det _).1 (poissonMassMatrix_posDef (fine i)).isUnit
  have hmVec : poissonMassMatrix (fine i) *ᵥ a = r := by
    dsimp only [a]
    rw [mulVec_mulVec, mul_nonsing_inv _ hmUnit, one_mulVec]
  have hload : (fun j => Elliptic.load Ω f (fine i j)) = r := by
    change (fun j => inner ℝ f (poissonVolumeValue (fine i j : H₁[Ω]))) = r
    exact (poissonMassLoad_eq (fine i) a).trans hmVec
  let prolong := poissonBasisProlongation (coarse i) (fine i) (Submodule.inclusion (inc i))
  have hloadC : prolongᵀ *ᵥ r = fun j => Elliptic.load Ω f (coarse i j) := by
    rw [← hload]
    exact poissonBasisProlongation_transpose_load (coarse i) (fine i)
      (Submodule.inclusion (inc i)) ((Elliptic.load Ω f).toLinearMap.comp (S i).subtype)
  let uf := poissonGalerkinFromLoad (fine i) r
  let uc := poissonGalerkinFromLoad (coarse i) (prolongᵀ *ᵥ r)
  have hf : isPoissonGalerkinSolution (S i) 0 (poissonLoad traceN f 0) uf := by
    change isPoissonGalerkinSolution (S i) 0 _ (poissonGalerkinFromLoad (fine i) r)
    rw [poissonLoad_zeroNatural, ← hload]
    exact poissonGalerkinFromLoad_isSolution (fine i) (hA i) f
  have hcSol : isPoissonGalerkinSolution (T i) 0 (poissonLoad traceN f 0) uc := by
    change isPoissonGalerkinSolution (T i) 0 _
      (poissonGalerkinFromLoad (coarse i) (prolongᵀ *ᵥ r))
    rw [poissonLoad_zeroNatural, hloadC]
    exact poissonGalerkinFromLoad_isSolution (coarse i)
      (poissonNestedStiffness_posDef (fine i) (coarse i) (inc i) (hA i)) f
  obtain ⟨u, hu, huBound⟩ := hreg f
  have hgrad : gradNorm (uf - uc) ≤ (3 * C₁ * CΩ) * (h i * ‖f‖) := calc
    _ = gradNorm ((uf - poissonH2InEnergy u) + (poissonH2InEnergy u - uc)) := by
      congr 1
      abel
    _ ≤ gradNorm (uf - poissonH2InEnergy u) + gradNorm (poissonH2InEnergy u - uc) :=
      gradNorm_add_le _ _
    _ ≤ C₁ * h i * ‖u‖ + C₁ * (2 * h i) * ‖u‖ := by
      rw [poissonGradNorm_sub_rev uf]
      exact add_le_add (hF i f u uf hu hf) (hC i f u uc hu hcSol)
    _ = (3 * C₁ * h i) * ‖u‖ := by ring
    _ ≤ (3 * C₁ * h i) * (CΩ * ‖f‖) :=
      mul_le_mul_of_nonneg_left huBound
        (mul_nonneg (mul_nonneg (by norm_num) hC₁) (hh i).le)
    _ = _ := by ring
  have hvol := poissonMass_to_load (fine i) hc (mul_pos (hh i) (hs i)) (hmass i) a
  dsimp only at hvol
  rw [poissonMassLoad_eq, hmVec, WithLp.toLp_ofLp] at hvol
  have hscaled : h i * ‖f‖ ≤ (‖y‖ / Real.sqrt c) / scale i := by
    apply (le_div_iff₀ (hs i)).2
    calc
      _ = (h i * scale i) * ‖f‖ := by ring
      _ ≤ _ := hvol
  have hdef := poissonTwoGridDefect_gradNorm (fine i) (coarse i) (inc i) r
  change energyNorm (L (poissonStiffness (fine i)))
    (L ((poissonStiffness (fine i))⁻¹ - poissonCoarseResponse (poissonStiffness (fine i))
      prolong) y) = gradNorm (uf - uc) at hdef
  rw [hdef]
  calc
    _ ≤ (3 * C₁ * CΩ) * (h i * ‖f‖) := hgrad
    _ ≤ (3 * C₁ * CΩ) * ((‖y‖ / Real.sqrt c) / scale i) :=
      mul_le_mul_of_nonneg_left hscaled
        (mul_nonneg (mul_nonneg (by norm_num) hC₁) hCΩ.le)
    _ = _ := by ring

/-- **Theorem 2.9** of [elman2014finite]. In two dimensions the nested
gradient estimates and quadratic lower mass bound give a uniform
approximation constant $3C_1 C_Ω/\sqrt c$. -/
theorem theorem_2_9
    (hd : d = 2)
    (hmass : ∀ i (a : I i → ℝ), c * (h i) ^ 2 *
      ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (I i))‖ ^ 2 ≤
        a ⬝ᵥ (poissonMassMatrix (fine i) *ᵥ a)) :
    poissonApproximationProperty A P (fun _ => 1) (3 * C₁ * CΩ / Real.sqrt c) := by
  subst d
  apply poissonNestedApproximation_of_estimates fine coarse inc traceD traceN h hh
    hc hC₁ hCΩ hA hreg hF hC (fun _ => 1) (fun _ => zero_lt_one)
  simpa only [mul_one] using hmass

/-- **Equation (2.58)** of [elman2014finite]. With the cubic lower mass
bound and the two global gradient estimates in three dimensions, the
inverse-defect bound carries the factor $h^{-1/2}$. -/
theorem poissonApproximationProperty_threeDimensional
    (hd : d = 3)
    (hmass : ∀ i (a : I i → ℝ), c * (h i) ^ 3 *
      ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (I i))‖ ^ 2 ≤
        a ⬝ᵥ (poissonMassMatrix (fine i) *ᵥ a)) :
    poissonApproximationProperty A P (fun i => Real.sqrt (h i))
      (3 * C₁ * CΩ / Real.sqrt c) := by
  subst d
  apply poissonNestedApproximation_of_estimates fine coarse inc traceD traceN h hh
    hc hC₁ hCΩ hA hreg hF hC _ (fun i => Real.sqrt_pos.mpr (hh i))
  intro i a
  have he : (h i * Real.sqrt (h i)) ^ 2 = (h i) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (hh i).le]
    ring
  simpa only [he] using hmass i a

end NestedApproximation

section NestedP1

open Chapter01 MeasureTheory SobolevMultiIndex TopologicalSpace

local notation "L" => Matrix.toEuclideanLin
local notation "H₁[" Ω "]" => SobolevEuclidean _ 1 2 Ω

/-- A planar conforming triangulation with a selected union of closed
Dirichlet boundary edges. -/
structure PoissonP1MeshData (Ω : Opens (FlowSpace 2)) where
  /-- The conforming planar triangulation. -/
  mesh : Triangulation Ω
  /-- Interior edges have the neighborhood property used to build the trace. -/
  interiorEdges : mesh.InteriorEdgesSubset
  /-- The edges on which the homogeneous Dirichlet data are prescribed. -/
  essentialEdges : Finset (mesh.elems × Fin 3)
  /-- Every designated edge is a boundary edge. -/
  boundaryEdges : ∀ e ∈ essentialEdges, mesh.IsBoundaryEdge e.1 e.2

variable {Ω : Opens (FlowSpace 2)}

/-- The physical conforming P₁ subspace with zero values at the essential nodes. -/
noncomputable abbrev PoissonP1MeshData.free (D : PoissonP1MeshData Ω) : Submodule ℝ H₁[Ω] :=
  (triangleFreeNodalSpace (conformingTriangleP1 D.mesh)
    (poissonP1EssentialEdges D.mesh D.essentialEdges)).map (D.mesh.polySpace 2 1).subtype

/-- The trace on the selected union of Dirichlet edges. -/
noncomputable abbrev PoissonP1MeshData.traceD (D : PoissonP1MeshData Ω) :=
  poissonBoundaryTrace (D.mesh.traceFamily D.interiorEdges)
    (poissonP1EssentialEdges D.mesh D.essentialEdges)

/-- The homogeneous-edge Chapter 1 estimate supplies the single-grid
gradient estimate with any upper bound on the mesh size. Equality of trace
kernels expresses that the meshes discretize the same essential condition. -/
theorem poissonP1_galerkinGradientEstimate :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Opens (FlowSpace 2)}
      (D : PoissonP1MeshData Ω) (_hExt : IsSobolevExtensionDomainAll 2 Ω)
      {σD σN : Measure (FlowSpace 2)}
      (traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD) (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN),
      D.traceD.ker = traceD.ker →
      ∀ {θ h : ℝ}, 0 < θ → θ ≤ Real.pi / 3 → 0 ≤ h → D.mesh.meshSize ≤ h →
      (∀ e : D.mesh.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex D.mesh e)) →
      poissonGalerkinGradientEstimate traceD traceN D.free h (K / Real.sin θ) := by
  obtain ⟨K, hK, hrate⟩ := theorem_1_10_homogeneous_edges
  refine ⟨K, hK, fun {Ω} D hExt {σD σN} traceD traceN hker {θ h} hθ hθ' hh hsize
    hAngle f u uh hu hhSol => ?_⟩
  have hp := hrate D.mesh hExt D.interiorEdges D.essentialEdges D.boundaryEdges
    u θ hθ hθ' hAngle traceN (poissonWeakSolution_zero_traceKer hker hu) hhSol
  have hHess : Real.sqrt (poissonHessianSq u) ≤ ‖u‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
    have hn : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hn, definition_1_8]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hSin : 0 ≤ K / Real.sin θ :=
    div_nonneg hK (Real.sin_pos_of_pos_of_lt_pi hθ (hθ'.trans_lt (by linarith [Real.pi_pos]))).le
  calc
    _ ≤ K / Real.sin θ * D.mesh.meshSize * Real.sqrt (poissonHessianSq u) := hp
    _ ≤ K / Real.sin θ * h * Real.sqrt (poissonHessianSq u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hSin) (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hHess (mul_nonneg hSin hh)

/-- **Theorem 2.9** on conforming nested P₁ meshes. The homogeneous-side
conditions and common angle bound allow Theorem 1.10 on both meshes.
The supplied fine basis must have positive definite stiffness and a uniform
lower mass comparison. The coarse mesh size is at most twice the fine scale. -/
theorem theorem_2_9_p1 {ι : Type*} {I J : ι → Type*}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
    {σD σN : Measure (FlowSpace 2)}
    (traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD) (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN)
    (hExt : IsSobolevExtensionDomainAll 2 Ω)
    (F C : ι → PoissonP1MeshData Ω)
    (fine : ∀ i, Module.Basis (I i) ℝ (F i).free)
    (coarse : ∀ i, Module.Basis (J i) ℝ (C i).free)
    (inc : ∀ i, (C i).free ≤ (F i).free)
    (hTraceF : ∀ i, (F i).traceD.ker = traceD.ker)
    (hTraceC : ∀ i, (C i).traceD.ker = traceD.ker)
    (h : ι → ℝ) (hh : ∀ i, 0 < h i)
    (hSizeF : ∀ i, (F i).mesh.meshSize ≤ h i) (hSizeC : ∀ i, (C i).mesh.meshSize ≤ 2 * h i)
    {θ c : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) (hc : 0 < c)
    (hAngleF : ∀ i (e : (F i).mesh.elems),
      θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex (F i).mesh e))
    (hAngleC : ∀ i (e : (C i).mesh.elems),
      θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex (C i).mesh e))
    (hA : ∀ i, (poissonStiffness (fine i)).PosDef)
    (hmass : ∀ i (a : I i → ℝ), c * (h i) ^ 2 *
      ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (I i))‖ ^ 2 ≤
        a ⬝ᵥ (poissonMassMatrix (fine i) *ᵥ a))
    (hreg : definition_1_9 traceD traceN) :
    ∃ K : ℝ, 0 ≤ K ∧
      poissonApproximationProperty (fun i => poissonStiffness (fine i))
        (fun i => poissonBasisProlongation (coarse i) (fine i) (Submodule.inclusion (inc i)))
        (fun _ => 1) K := by
  obtain ⟨K, hK, hrate⟩ := poissonP1_galerkinGradientEstimate
  obtain ⟨CΩ, hCΩ, hreg'⟩ := hreg
  have hSin : 0 ≤ K / Real.sin θ :=
    div_nonneg hK (Real.sin_pos_of_pos_of_lt_pi hθ (hθ'.trans_lt (by linarith [Real.pi_pos]))).le
  refine ⟨3 * (K / Real.sin θ) * CΩ / Real.sqrt c,
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hSin) hCΩ.le) (Real.sqrt_nonneg _), ?_⟩
  exact theorem_2_9 fine coarse inc traceD traceN h hh hc hSin hCΩ hA hreg'
    (fun i => hrate (F i) hExt traceD traceN (hTraceF i) hθ hθ' (hh i).le (hSizeF i) (hAngleF i))
    (fun i => hrate (C i) hExt traceD traceN (hTraceC i) hθ hθ'
      (mul_nonneg (by norm_num) (hh i).le) (hSizeC i) (hAngleC i)) rfl hmass

end NestedP1



/-! ### Uniform scalar Jacobi estimates -/

section UniformScalarJacobi

open Filter Polynomial
open scoped Topology

/-- The scalar upper bound for $(1-t)t^{2k}$ on the Jacobi enclosure
$[-σ,1]$. At zero sweeps the bound is $1+σ$. -/
noncomputable def poissonJacobiScalarBound (σ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 + σ
  else max (1 / (2 * (k : ℝ) * Real.exp 1)) (σ ^ (2 * k) * (1 + σ))

/-- The scalar Jacobi convergence bound is nonnegative for every nonnegative spectral
parameter. -/
theorem poissonJacobiScalarBound_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    0 ≤ poissonJacobiScalarBound σ k := by
  unfold poissonJacobiScalarBound
  split
  · linarith
  · exact (by positivity : 0 ≤ 1 / (2 * (k : ℝ) * Real.exp 1)).trans (le_max_left _ _)

/-- The maximum in Theorem 2.10 is bounded by the exponential estimate on
$[0,1]$ and by the endpoint value on $[-σ,0]$. -/
theorem poissonJacobiScalarBound_spec {σ t : ℝ}
    (ht : t ∈ Set.Icc (-σ) 1) (k : ℕ) :
    (1 - t) * t ^ (2 * k) ≤ poissonJacobiScalarBound σ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [poissonJacobiScalarBound]
    linarith [ht.1]
  rw [poissonJacobiScalarBound, ite_eq_right hk.ne']
  by_cases ht₀ : 0 ≤ t
  · let q : ℝ := 1 - t
    let m : ℕ := 2 * k
    have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
    have hq : 0 ≤ q := sub_nonneg.mpr ht.2
    have hpow : t ^ m ≤ Real.exp (-((m : ℝ) * q)) := by
      have h := pow_le_pow_left₀ ht₀ (show t ≤ Real.exp (-q) by
        simpa [q] using Real.one_sub_le_exp_neg q) m
      rw [← Real.exp_natCast_mul] at h
      simpa [mul_neg] using h
    have hmul : q * Real.exp (-((m : ℝ) * q)) ≤ 1 / ((m : ℝ) * Real.exp 1) := by
      have he := Real.mul_exp_neg_le_exp_neg_one ((m : ℝ) * q)
      apply (le_div_iff₀ (by positivity : 0 < (m : ℝ) * Real.exp 1)).2
      have hscaled := mul_le_mul_of_nonneg_right he (Real.exp_pos 1).le
      rw [← Real.exp_add] at hscaled
      norm_num at hscaled
      nlinarith only [hscaled]
    have h : q * t ^ m ≤ 1 / ((m : ℝ) * Real.exp 1) :=
      (mul_le_mul_of_nonneg_left hpow hq).trans hmul
    apply h.trans ?_
    simp [m, Nat.cast_mul]
  · have ha : |t| ≤ σ := by rw [abs_of_neg (lt_of_not_ge ht₀)]; linarith [ht.1]
    have hp : t ^ (2 * k) ≤ σ ^ (2 * k) := by
      have he : t ^ (2 * k) = |t| ^ (2 * k) := by simp only [pow_mul, sq_abs]
      rw [he]
      exact pow_le_pow_left₀ (abs_nonneg t) ha _
    have hh : 1 - t ≤ 1 + σ := by linarith [ht.1]
    apply le_trans _ (le_max_right _ _)
    rw [mul_comm (σ ^ (2 * k))]
    exact mul_le_mul hh hp (by rw [Nat.mul_comm 2 k, pow_mul]; positivity) (by linarith)


/-- For $0\leq\sigma<1$, the scalar Jacobi bound tends to zero as the iteration count tends
to infinity. -/
theorem poissonJacobiScalarBound_tendsto {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1) :
    Tendsto (poissonJacobiScalarBound σ) atTop (𝓝 0) := by
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden := (hnat.const_mul_atTop two_pos).atTop_mul_const (Real.exp_pos 1)
  have hpositive : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) * Real.exp 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  have hp : Tendsto (fun k : ℕ => σ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hσ hσ'
  have hnegative : Tendsto (fun k : ℕ => σ ^ (2 * k) * (1 + σ)) atTop (𝓝 0) := by
    simpa only [Nat.mul_comm 2, pow_mul, zero_pow two_ne_zero, zero_mul] using
      (hp.pow 2).mul_const (1 + σ)
  have hmax := hpositive.max hnegative
  rw [max_self] at hmax
  refine hmax.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  simp [poissonJacobiScalarBound, hk]

section GeometricJacobi

local notation "L" => Matrix.toEuclideanLin

variable {N : Type*} [Fintype N] [DecidableEq N]

private theorem poissonJacobi_hasEigenvalue {A : Matrix N N ℝ} {μ θ : ℝ}
    (he : Module.End.HasEigenvalue (L A) μ) :
    Module.End.HasEigenvalue (L (1 - θ⁻¹ • A)) (1 - μ / θ) := by
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (show Module.End.HasEigenvector _ _ v from ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩)
  have hv' := Module.End.mem_eigenspace_iff.mp hv.1
  rw [map_sub, map_smul, Matrix.toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, hv', smul_smul, sub_smul, one_smul, div_eq_mul_inv, mul_comm θ⁻¹ μ]

private theorem norm_aeval_sq_le_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetricCoercive) (p : ℝ[X]) (y : E) (C₀ : ℝ)
    (hcoeff : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → p.eval μ ^ 2 ≤ C₀ * μ) :
    ‖aeval T p y‖ ^ 2 ≤ C₀ * energyNorm T y ^ 2 := by
  let d := Module.finrank ℝ E
  have hd : Module.finrank ℝ E = d := rfl
  rw [hT.isSymmetric.norm_sq_eq_sum_norm_repr_sq hd, hT.energyNorm_sq,
    hT.isSymmetric.re_inner_apply_self_eq_sum hd, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hT.isSymmetric.repr_aeval_apply hd, norm_mul, mul_pow, ← mul_assoc]
  rw [Real.norm_eq_abs (p.eval _), sq_abs]
  exact mul_le_mul_of_nonneg_right
    (hcoeff _ (hT.isSymmetric.hasEigenvalue_eigenvalues hd i)) (sq_nonneg _)

/-- The squared smoothing bound in the proof of Theorem 2.10 in terms of the eigenvalues of the
scalar Jacobi iteration matrix. -/
theorem poissonJacobi_smoothing_sq (A : Matrix N N ℝ) (hA : A.PosDef) {θ σ : ℝ}
    (hθ : 0 < θ)
    (hs : ∀ t : ℝ, Module.End.HasEigenvalue (L (1 - θ⁻¹ • A)) t → t ∈ Set.Icc (-σ) 1)
    (k : ℕ) (y : EuclideanSpace ℝ N) :
    ‖L A (L ((1 - θ⁻¹ • A) ^ k) y)‖ ^ 2 ≤
      (θ * poissonJacobiScalarBound σ k) * energyNorm (L A) y ^ 2 := by
  let p : ℝ[X] := X * (1 - C θ⁻¹ * X) ^ k
  have hp : aeval A p = A * ((1 - θ⁻¹ • A) ^ k) := by
    simp only [p, map_mul, map_pow, map_sub, map_one, aeval_C, aeval_X, ← Algebra.smul_def]
  have h := hA.isSymmetricCoercive_toEuclideanLin
  rw [← toEuclideanLin_mul_apply, ← hp, toEuclideanLin_aeval]
  apply norm_aeval_sq_le_energy h
  intro μ he
  have hμ : 0 < μ := by simpa using h.re_pos_of_hasEigenvalue he
  let t := 1 - μ / θ
  have ht : θ * (1 - t) = μ := by
    dsimp [t]
    field_simp
    ring
  have hm : μ * t ^ (2 * k) ≤ θ * poissonJacobiScalarBound σ k := calc
    _ = θ * ((1 - t) * t ^ (2 * k)) := by rw [← mul_assoc, ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (poissonJacobiScalarBound_spec (hs t (poissonJacobi_hasEigenvalue he)) k) hθ.le
  have hval : p.eval μ = μ * t ^ k := by
    simp [p, t, div_eq_mul_inv, mul_comm θ⁻¹ μ]
  rw [hval, mul_pow, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ = μ * (μ * t ^ (2 * k)) := by ring
    _ ≤ μ * (θ * poissonJacobiScalarBound σ k) := mul_le_mul_of_nonneg_left hm hμ.le
    _ = _ := mul_comm _ _

end GeometricJacobi

/-- **Theorem 2.10** of [elman2014finite], including the scaling of (2.57).
A common spectral enclosure and a common bound $θ_i ≤ Θ s_i^2$ give one
sequence of smoothing constants for all grids. Use $s_i=1$ in two dimensions
and $s_i=\sqrt{h_i}$ in three dimensions. -/
theorem theorem_2_10 {ι : Type*} {Fine : ι → Type*}
    [∀ i, Fintype (Fine i)] [∀ i, DecidableEq (Fine i)]
    (A : ∀ i, Matrix (Fine i) (Fine i) ℝ) (θ scale : ι → ℝ)
    (hA : ∀ i, (A i).PosDef) (hθ : ∀ i, 0 < θ i) (hscale : ∀ i, 0 ≤ scale i)
    {Θ σ : ℝ} (hΘ : 0 ≤ Θ) (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (hparam : ∀ i, θ i ≤ Θ * (scale i) ^ 2)
    (hs : ∀ i (t : ℝ),
      Module.End.HasEigenvalue (Matrix.toEuclideanLin (1 - (θ i)⁻¹ • A i)) t →
        t ∈ Set.Icc (-σ) 1) :
    poissonSmoothingProperty A (fun i => (θ i)⁻¹ • 1) scale
      (fun k => Real.sqrt (Θ * poissonJacobiScalarBound σ k)) := by
  constructor
  · have h := (poissonJacobiScalarBound_tendsto hσ hσ').const_mul Θ
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto (Θ * 0)).comp h
  intro i k y
  rw [smul_mul_assoc, one_mul]
  have hg := poissonJacobiScalarBound_nonneg hσ k
  have hright : 0 ≤ Real.sqrt (Θ * poissonJacobiScalarBound σ k) * scale i *
      energyNorm (Matrix.toEuclideanLin (A i)) y :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hscale i)) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  calc
    _ ≤ (θ i * poissonJacobiScalarBound σ k) *
        energyNorm (Matrix.toEuclideanLin (A i)) y ^ 2 :=
      poissonJacobi_smoothing_sq (A i) (hA i) (hθ i) (hs i) k y
    _ ≤ (Θ * (scale i) ^ 2 * poissonJacobiScalarBound σ k) *
        energyNorm (Matrix.toEuclideanLin (A i)) y ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hparam i) hg) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hΘ hg)]
      ring

/-- **Corollary 2.11** with the common spectral enclosure used in Theorem 2.10. -/
theorem corollary_2_11_of_spectral_interval {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) (hA : A.PosDef) (θ : ℝ) {σ : ℝ} (hσ : σ ≤ 1)
    (hs : ∀ t : ℝ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (1 - θ⁻¹ • A)) t →
      t ∈ Set.Icc (-σ) 1) (k : ℕ) (y : EuclideanSpace ℝ N) :
    energyNorm (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin ((1 - θ⁻¹ • A) ^ k) y) ≤
      energyNorm (Matrix.toEuclideanLin A) y := by
  refine corollary_2_11 A hA θ⁻¹ (fun μ hμ => ?_) k y
  have ht := hs _ (poissonJacobi_hasEigenvalue (θ := θ) hμ)
  rw [abs_le, mul_comm θ⁻¹ μ, ← div_eq_mul_inv]
  exact ⟨(neg_le_neg hσ).trans ht.1, ht.2⟩

end UniformScalarJacobi

/-! ### W-cycles on a Galerkin matrix hierarchy -/

section GalerkinWCycle

open Filter Multigrid
open scoped Topology

local notation "L" => Matrix.toEuclideanLin

/-- The Euclidean realization of Poisson prolongation and transpose restriction. -/
noncomputable def poissonEuclideanTransfer {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (P : Matrix n m ℝ) :
    TransferPair ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) :=
  ⟨L Pᵀ, L P⟩

/-- **Equation (2.64)** of [elman2014finite]. Prolongation is an isometry in
the fine and Galerkin coarse energy norms. -/
theorem poissonCoarseEnergy_eq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (P : Matrix n m ℝ)
    (v : EuclideanSpace ℝ m) :
    energyNorm (L A) (L P v) = energyNorm (L (poissonCoarseMatrix A P)) v := by
  unfold energyNorm poissonCoarseMatrix
  rw [← conjTranspose_eq_transpose_of_trivial, inner_toEuclideanLin_conjTranspose_mul_mul_apply]

private theorem poissonEuclideanTransfer_coarseResponse {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (P : Matrix n m ℝ) :
    (poissonEuclideanTransfer P).coarseResponse (L (poissonCoarseMatrix A P)⁻¹) 1 =
      L (poissonCoarseResponse A P) := by
  apply LinearMap.ext
  intro y
  simp only [TransferPair.coarseResponse_apply, poissonEuclideanTransfer, one_smul,
    poissonCoarseResponse, toEuclideanLin_mul_apply]

/-- **Theorem 2.14** with damped Jacobi on a finite-dimensional Galerkin hierarchy.
The sole approximation input is (2.54) or (2.58), with the same scale as in
Theorem 2.10. A single sweep threshold works at every level and for every
number of Jacobi postsweeps. -/
theorem theorem_2_14_jacobi {Grid : ℕ → Type*}
    [∀ l, Fintype (Grid l)] [∀ l, DecidableEq (Grid l)]
    (A : ∀ l, Matrix (Grid l) (Grid l) ℝ) (P : ∀ l, Matrix (Grid (l + 1)) (Grid l) ℝ)
    (θ scale : ℕ → ℝ) (hA : ∀ l, (A l).PosDef)
    (hgal : ∀ l, A l = poissonCoarseMatrix (A (l + 1)) (P l))
    (hθ : ∀ l, 0 < θ l) (hscale : ∀ l, 0 < scale l)
    {Θ σ C : ℝ} (hΘ : 0 ≤ Θ) (hσ : 0 ≤ σ) (hσ' : σ < 1) (hC : 0 ≤ C)
    (hparam : ∀ l, θ l ≤ Θ * (scale l) ^ 2)
    (hs : ∀ l (t : ℝ), Module.End.HasEigenvalue (L (1 - (θ l)⁻¹ • A l)) t →
      t ∈ Set.Icc (-σ) 1)
    (ha : poissonApproximationProperty (fun l => A (l + 1)) P (fun l => scale (l + 1)) C) :
    let B : ∀ l, Matrix (Grid l) (Grid l) ℝ := fun l => (θ l)⁻¹ • 1
    let η := fun k => Real.sqrt (Θ * poissonJacobiScalarBound σ k)
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (s l : ℕ) (x u b : EuclideanSpace ℝ (Grid l)),
      L (A l) u = b →
      energyNorm (L (A l)) (u -
          residualCorrection (L (A l))
            (poissonWCycle (fun i => L (A i)) (fun i => L (B i)) (fun i => L (B i))
              (fun i => poissonEuclideanTransfer (P i)) k s (L (A 0)⁻¹) l) b x) ≤
        (5 / 3 * (C * η k)) * energyNorm (L (A l)) (u - x) ∧
      5 / 3 * (C * η k) ≤ 1 / 3 := by
  dsimp only
  let B : ∀ l, Matrix (Grid l) (Grid l) ℝ := fun l => (θ l)⁻¹ • 1
  let η := fun k => Real.sqrt (Θ * poissonJacobiScalarBound σ k)
  have hS : poissonSmoothingProperty (fun l => A (l + 1)) (fun l => B (l + 1))
      (fun l => scale (l + 1)) η :=
    theorem_2_10 _ _ _ (fun l => hA (l + 1)) (fun l => hθ (l + 1))
      (fun l => (hscale (l + 1)).le) hΘ hσ hσ' (fun l => hparam (l + 1)) (fun l => hs (l + 1))
  have hlim : Tendsto (fun k => C * η k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hS.1.const_mul C
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1 / 5) (by norm_num))
  refine ⟨k₀, fun k hk s l x u b hu => ?_⟩
  let T := fun l => L (A l)
  let S := fun l => L (B l)
  let D := fun l => L (A l)⁻¹
  let tr := fun l => poissonEuclideanTransfer (P l)
  have hsweep (i j : ℕ) (y : EuclideanSpace ℝ (Grid i)) :
      energyNorm (T i) ((residualError (T i) (S i) ^ j) y) ≤ energyNorm (T i) y := by
    change energyNorm (L (A i)) ((residualError (L (A i)) (L (B i)) ^ j) y) ≤ _
    rw [poissonResidualError_toEuclideanLin, ← toEuclideanLin_pow]
    dsimp only [B]
    rw [smul_mul_assoc, Matrix.one_mul]
    exact corollary_2_11_of_spectral_interval (A i) (hA i) (θ i) hσ'.le (hs i) j y
  have hTG (i : ℕ) (y : EuclideanSpace ℝ (Grid (i + 1))) :
      energyNorm (T (i + 1))
        (residualError (T (i + 1)) ((tr i).coarseResponse (D i) 1)
          ((residualError (T (i + 1)) (S (i + 1)) ^ k) y)) ≤
        (C * η k) * energyNorm (T (i + 1)) y := by
    have hd : (tr i).coarseResponse (D i) 1 = L (poissonCoarseResponse (A (i + 1)) (P i)) := by
      change (poissonEuclideanTransfer (P i)).coarseResponse (L (A i)⁻¹) 1 = _
      have hc := poissonEuclideanTransfer_coarseResponse (A (i + 1)) (P i)
      rwa [← hgal i] at hc
    rw [hd]
    change energyNorm (L (A (i + 1)))
        (residualError (L (A (i + 1))) (L (poissonCoarseResponse (A (i + 1)) (P i)))
          ((residualError (L (A (i + 1))) (L (B (i + 1))) ^ k) y)) ≤ _
    rw [poissonResidualError_toEuclideanLin, poissonResidualError_toEuclideanLin,
      ← toEuclideanLin_pow, ← toEuclideanLin_mul_apply]
    exact poissonTwoGrid_energy_le (fun i => A (i + 1)) (fun i => B (i + 1)) P
      (fun i => scale (i + 1)) (fun i => (hA (i + 1)).isUnit)
      (fun i => hscale (i + 1)) hC hS ha i k y
  have hiso (i : ℕ) (v : EuclideanSpace ℝ (Grid i)) :
      energyNorm (T (i + 1)) ((tr i).prolong v) = energyNorm (T i) v := by
    have he := poissonCoarseEnergy_eq (A (i + 1)) (P i) v
    simpa only [T, tr, poissonEuclideanTransfer, ← hgal i] using he
  have hnonneg : 0 ≤ C * η k := mul_nonneg hC (Real.sqrt_nonneg _)
  obtain ⟨hw, hW, hthird⟩ := theorem_2_14 T S S D tr k s
    (fun i => (hA i).isSymmetricCoercive_toEuclideanLin)
    (fun i => toEuclideanLin_mul_nonsing_inv_apply (hA i).isUnit)
    hiso (fun i => hsweep (i + 1) k) (fun i => hsweep (i + 1) s) hnonneg (hk₀ k hk).le hTG l hu x
  exact ⟨hw.trans (mul_le_mul_of_nonneg_right hW (energyNorm_nonneg _ _)), hthird⟩

end GalerkinWCycle

/-! ### Jacobi smoothing and energy loss -/

section JacobiEnergyLoss

open Polynomial

local notation "L" => Matrix.toEuclideanLin

/-- A bound on the ratio of the remaining Jacobi residual to the energy
loss, after accounting for the sweep count. -/
noncomputable def poissonJacobiLossConstant (σ : ℝ) : ℝ := (1 + σ) / (2 * (1 - σ))

private theorem poissonJacobi_loss_scalar {σ t : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (ht : t ∈ Set.Icc (-σ) 1) (k : ℕ) :
    (k : ℝ) * ((1 - t) * t ^ (2 * k)) ≤
      poissonJacobiLossConstant σ * (1 - t ^ (2 * k)) := by
  let r := |t|
  let m := 2 * k
  have hr₀ : 0 ≤ r := abs_nonneg _
  have hr₁ : r ≤ 1 := abs_le.mpr ⟨(neg_le_neg hσ'.le).trans ht.1, ht.2⟩
  have hspos : 0 < 1 - σ := sub_pos.mpr hσ'
  have ha : 1 - t ≤ ((1 + σ) / (1 - σ)) * (1 - r) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hspos).2
    by_cases h : 0 ≤ t
    · simp only [r, abs_of_nonneg h]
      nlinarith [mul_nonneg hσ (sub_nonneg.mpr ht.2)]
    · simp only [r, abs_of_neg (lt_of_not_ge h)]
      linarith [ht.1]
  have hsum : (m : ℝ) * r ^ m ≤ ∑ i ∈ Finset.range m, r ^ i := calc
    _ = ∑ _i ∈ Finset.range m, r ^ m := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      pow_le_pow_of_le_one hr₀ hr₁ (Finset.mem_range.mp hi).le
  have hgeom := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hr₁)
  rw [geom_sum_mul_neg] at hgeom
  have he : t ^ (2 * k) = r ^ m := by simp only [r, m, pow_mul, sq_abs]
  rw [he]
  calc
    _ ≤ (k : ℝ) * ((((1 + σ) / (1 - σ)) * (1 - r)) * r ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (pow_nonneg hr₀ _))
        (Nat.cast_nonneg _)
    _ = poissonJacobiLossConstant σ * (((m : ℝ) * r ^ m) * (1 - r)) := by
      simp only [m, Nat.cast_mul, Nat.cast_ofNat, poissonJacobiLossConstant]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (by unfold poissonJacobiLossConstant; positivity)

private theorem polynomial_norm_sq_le_energy_loss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : Module.End ℝ E}
    (hT : T.IsSymmetricCoercive) (p q : ℝ[X]) (k D : ℝ) (x : E)
    (hc : ∀ μ : ℝ, Module.End.HasEigenvalue T μ →
      k * q.eval μ ^ 2 ≤ D * (μ - μ * p.eval μ ^ 2)) :
    k * ‖aeval T q x‖ ^ 2 ≤ D * (energyNorm T x ^ 2 - energyNorm T (aeval T p x) ^ 2) := by
  let n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  let h := hT.isSymmetric
  rw [h.norm_sq_eq_sum_norm_repr_sq hn, hT.energyNorm_sq x, hT.energyNorm_sq (aeval T p x),
    h.re_inner_apply_self_eq_sum hn x, h.re_inner_apply_self_eq_sum hn (aeval T p x),
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h.repr_aeval_apply hn, h.repr_aeval_apply hn, norm_mul, norm_mul, mul_pow, mul_pow]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq]
  calc
    _ = (k * q.eval (h.eigenvalues hn i) ^ 2) * ((h.eigenvectorBasis hn).repr x i) ^ 2 := by ring
    _ ≤ (D * (h.eigenvalues hn i - h.eigenvalues hn i * p.eval (h.eigenvalues hn i) ^ 2)) *
        ((h.eigenvectorBasis hn).repr x i) ^ 2 :=
      mul_le_mul_of_nonneg_right (hc _ (h.hasEigenvalue_eigenvalues hn i)) (sq_nonneg _)
    _ = _ := by ring

/-- For scalar Jacobi, the squared residual after the sweeps is bounded by
the energy expended by smoothing, with a factor of order $1/k$. -/
theorem poissonJacobi_smoothing_loss {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) (hA : A.PosDef) {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (hs : ∀ t, Module.End.HasEigenvalue (L (1 - θ⁻¹ • A)) t → t ∈ Set.Icc (-σ) 1)
    (k : ℕ) (x : EuclideanSpace ℝ N) :
    let z := L ((1 - θ⁻¹ • A) ^ k) x
    (k : ℝ) * ‖L A z‖ ^ 2 ≤ θ * poissonJacobiLossConstant σ *
      (energyNorm (L A) x ^ 2 - energyNorm (L A) z ^ 2) := by
  let p : ℝ[X] := (1 - C θ⁻¹ * X) ^ k
  let q : ℝ[X] := X * p
  have hp : aeval A p = (1 - θ⁻¹ • A) ^ k := by
    simp only [p, map_mul, map_pow, map_sub, map_one, aeval_C, aeval_X, ← Algebra.smul_def]
  have hq : aeval A q = A * (1 - θ⁻¹ • A) ^ k := by
    simp only [q, map_mul, aeval_X, hp]
  have h := hA.isSymmetricCoercive_toEuclideanLin
  dsimp only
  rw [← toEuclideanLin_mul_apply, ← hq, ← hp, toEuclideanLin_aeval, toEuclideanLin_aeval]
  apply polynomial_norm_sq_le_energy_loss h
  intro μ he
  have hμ : 0 < μ := by simpa using h.re_pos_of_hasEigenvalue he
  let t := 1 - μ / θ
  have ht : θ * (1 - t) = μ := by
    dsimp [t]
    field_simp
    ring
  have hv := poissonJacobi_loss_scalar hσ hσ' (hs t (poissonJacobi_hasEigenvalue he)) k
  have hpval : p.eval μ = t ^ k := by simp [p, t, div_eq_mul_inv, mul_comm θ⁻¹ μ]
  have hqval : q.eval μ = μ * t ^ k := by simp [q, hpval]
  rw [hqval, hpval, mul_pow, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ = (θ * μ) * ((k : ℝ) * ((1 - t) * t ^ (2 * k))) := by
      linear_combination -(k : ℝ) * μ * t ^ (2 * k) * ht
    _ ≤ (θ * μ) * (poissonJacobiLossConstant σ * (1 - t ^ (2 * k))) :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg hθ.le hμ.le)
    _ = _ := by ring


/-- **Theorem 2.15** of [elman2014finite], under the scaled approximation
and spectral bounds. Equal scalar Jacobi sweeps give a V-cycle whose energy
contraction is independent of the number of levels. -/
theorem theorem_2_15 {Grid : ℕ → Type*}
    [∀ l, Fintype (Grid l)] [∀ l, DecidableEq (Grid l)]
    (A : ∀ l, Matrix (Grid l) (Grid l) ℝ) (P : ∀ l, Matrix (Grid (l + 1)) (Grid l) ℝ)
    (θ scale : ℕ → ℝ) (hA : ∀ l, (A l).PosDef)
    (hgal : ∀ l, A l = poissonCoarseMatrix (A (l + 1)) (P l))
    (hθ : ∀ l, 0 < θ l) (hscale : ∀ l, 0 < scale l)
    {Θ σ C : ℝ} (hΘ : 0 ≤ Θ) (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (hparam : ∀ l, θ l ≤ Θ * (scale l) ^ 2)
    (hs : ∀ l (t : ℝ), Module.End.HasEigenvalue (L (1 - (θ l)⁻¹ • A l)) t →
      t ∈ Set.Icc (-σ) 1)
    (ha : poissonApproximationProperty (fun l => A (l + 1)) P (fun l => scale (l + 1)) C)
    (k : ℕ) (hk : 0 < k) (l : ℕ) (x : EuclideanSpace ℝ (Grid l)) :
    let B : ∀ l, Matrix (Grid l) (Grid l) ℝ := fun i => (θ i)⁻¹ • 1
    let K := Θ * poissonJacobiLossConstant σ * C ^ 2
    energyNorm (L (A l))
        (Multigrid.residualError (L (A l))
          (algorithm_2_7 (fun i => L (A i)) (fun i => L (B i)) (fun i => L (B i))
            (fun i => poissonEuclideanTransfer (P i)) k k (L (A 0)⁻¹) l) x) ≤
      K / (K + (k : ℝ)) * energyNorm (L (A l)) x := by
  let B : ∀ l, Matrix (Grid l) (Grid l) ℝ := fun i => (θ i)⁻¹ • 1
  let T := fun i => L (A i)
  let S := fun i => L (B i)
  let D := fun i => L (A i)⁻¹
  let tr := fun i => poissonEuclideanTransfer (P i)
  let d := poissonJacobiLossConstant σ
  have hd : 0 ≤ d := by unfold d poissonJacobiLossConstant; positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hR (i : ℕ) (v : EuclideanSpace ℝ (Grid i)) (w : EuclideanSpace ℝ (Grid (i + 1))) :
      inner ℝ ((tr i).prolong v) w = inner ℝ v ((tr i).restrict w) :=
    (Matrix.toEuclideanLin_transpose_inner_right (P i) v w).symm
  have hG (i : ℕ) (v : EuclideanSpace ℝ (Grid i)) :
      (tr i).restrict (T (i + 1) ((tr i).prolong v)) = T i v := by
    change L (P i)ᵀ (L (A (i + 1)) (L (P i) v)) = L (A i) v
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← poissonCoarseMatrix, ← hgal i]
  have hPair (i : ℕ) (v w : EuclideanSpace ℝ (Grid i)) :
      inner ℝ (S i v) w = inner ℝ v (S i w) := by
    have hb : (B i)ᵀ = B i := by simp [B, transpose_smul]
    change inner ℝ (L (B i) v) w = inner ℝ v (L (B i) w)
    nth_rw 1 [← hb]
    exact Matrix.toEuclideanLin_transpose_inner_left (B i) w v
  refine poissonVCycle_energy_le_of_smoothingLoss T S S D tr k hk
    (fun i => (hA i).isSymmetricCoercive_toEuclideanLin) hR hG
    (fun i => toEuclideanLin_mul_nonsing_inv_apply (hA i).isUnit) hPair
    (mul_nonneg (mul_nonneg hΘ hd) (sq_nonneg C)) ?_ l x
  intro i y
  let a := scale (i + 1)
  let z := L ((1 - (θ (i + 1))⁻¹ • A (i + 1)) ^ k) y
  have hz : (Multigrid.residualError (T (i + 1)) (S (i + 1)) ^ k) y = z := by
    change (Multigrid.residualError (L (A (i + 1))) (L (B (i + 1))) ^ k) y = z
    rw [poissonResidualError_toEuclideanLin, ← toEuclideanLin_pow]
    simp only [B, smul_mul_assoc, Matrix.one_mul, z]
  let Q := poissonCoarseResponse (A (i + 1)) (P i)
  let e := z - (tr i).prolong (D i ((tr i).restrict (T (i + 1) z)))
  have hQ : (tr i).coarseResponse (D i) 1 = L Q := by
    have h := poissonEuclideanTransfer_coarseResponse (A (i + 1)) (P i)
    rwa [← hgal i] at h
  have he : L ((A (i + 1))⁻¹ - Q) (T (i + 1) z) = e := by
    rw [map_sub, LinearMap.sub_apply,
      toEuclideanLin_nonsing_inv_mul_apply (hA (i + 1)).isUnit, ← hQ]
    simp only [e, Multigrid.TransferPair.coarseResponse_apply, one_smul]
  have hm : energyNorm (T (i + 1)) e ≤ (C / a) * ‖T (i + 1) z‖ := by
    rw [← he]
    exact ha i (T (i + 1) z)
  let loss := energyNorm (T (i + 1)) y ^ 2 - energyNorm (T (i + 1)) z ^ 2
  have hnonneg : 0 ≤ loss := sub_nonneg.mpr <|
    pow_le_pow_left₀ (energyNorm_nonneg _ _)
      (corollary_2_11_of_spectral_interval _ (hA (i + 1)) _ hσ'.le (hs (i + 1)) k y) 2
  have hj : (k : ℝ) * ‖T (i + 1) z‖ ^ 2 ≤ θ (i + 1) * d * loss :=
    poissonJacobi_smoothing_loss _ (hA (i + 1)) (hθ (i + 1)) hσ hσ' (hs (i + 1)) k y
  have hb : ‖T (i + 1) z‖ ^ 2 ≤ Θ * a ^ 2 * d * loss / (k : ℝ) :=
    (le_div_iff₀ hk').2 <| by
      rw [mul_comm]
      exact hj.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hparam (i + 1)) hd) hnonneg)
  dsimp only
  rw [hz]
  change energyNorm (T (i + 1)) e ^ 2 ≤ (Θ * d * C ^ 2 / (k : ℝ)) * loss
  calc
    _ ≤ (C / a) ^ 2 * ‖T (i + 1) z‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (energyNorm_nonneg _ _) hm 2
    _ ≤ (C / a) ^ 2 * (Θ * a ^ 2 * d * loss / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by
      have ha' : a ≠ 0 := (hscale (i + 1)).ne'
      field_simp [ha', hk'.ne']

end JacobiEnergyLoss



/-! ### The uniform square-grid V-cycle -/

section SquareVCycle

open Multigrid

local notation "L" => Matrix.toEuclideanLin

private theorem square_mulVecLin_eq_of_sine {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, A *ᵥ sineVec n i = B *ᵥ sineVec n i) : A = B := by
  apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
  apply (poissonSineBasis n).ext
  intro i
  rw [poissonSineBasis_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact h i

private theorem poissonLinearInterpolation_gram (m : ℕ) :
    (linearInterpolation m)ᵀ * linearInterpolation m =
      symmTridiagonalToeplitz m (1 / 4) (3 / 2) := by
  apply square_mulVecLin_eq_of_sine
  intro i
  have hP : (linearInterpolation m)ᵀ = (2 : ℝ) • fullWeighting m := by
    rw [fullWeighting, smul_smul]
    norm_num
  rw [← mulVec_mulVec, hP, smul_mulVec, linearInterpolation_mulVec_sineVec, mulVec_sub,
    mulVec_smul, mulVec_smul, fullWeighting_mulVec_sineVec,
    fullWeighting_mulVec_sineVec_aliasIndex, smul_smul, smul_smul, ← sub_smul, smul_smul,
    symmTridiagonalToeplitz_mulVec_sineVec]
  congr 1
  have hangle : ((((i : ℕ) : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) = 2 * modeAngle m i := by
    unfold modeAngle
    field_simp
  rw [hangle, Real.cos_two_mul]
  have hs := Real.sin_sq_add_cos_sq (modeAngle m i / 2)
  have hc : Real.cos (modeAngle m i) =
      2 * Real.cos (modeAngle m i / 2) ^ 2 - 1 := by
    conv_lhs => rw [show modeAngle m i = 2 * (modeAngle m i / 2) by ring]
    rw [Real.cos_two_mul]
  rw [hc]
  nlinarith only [congrArg (fun x : ℝ => x ^ 2) hs,
    congrArg (fun x : ℝ => x * Real.cos (modeAngle m i / 2) ^ 2) hs, hs]

private theorem poissonSquareAxisMass_eq (n : ℕ) :
    symmTridiagonalToeplitz n (1 / 6) (2 / 3) =
      (1 : Matrix (Fin n) (Fin n) ℝ) -
        (1 / 6 : ℝ) • symmTridiagonalToeplitz n (-1) 2 := by
  ext i j
  simp only [symmTridiagonalToeplitz_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> norm_num

/-- Galerkin transfer of the normalized interval $Q_1$ mass from the refined
grid with $2m+1$ interior nodes to the grid with $m$ interior nodes. The factor
of two is the change in physical mesh spacing. -/
theorem poissonLinear_coarseMass (m : ℕ) :
    poissonCoarseMatrix (symmTridiagonalToeplitz (2 * m + 1) (1 / 6) (2 / 3))
      (linearInterpolation m) =
      (2 : ℝ) • symmTridiagonalToeplitz m (1 / 6) (2 / 3) := by
  have hK := poissonLinear_coarseStencil m
  rw [poissonCoarseMatrix] at hK
  rw [poissonSquareAxisMass_eq (2 * m + 1), poissonCoarseMatrix,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
    poissonLinearInterpolation_gram, hK, smul_smul]
  ext i j
  simp only [symmTridiagonalToeplitz_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- Bilinear prolongation from the interior nodes of a square grid with
$m+1$ cells per axis to that grid after halving the cell side lengths. -/
noncomputable def poissonSquareQ1Prolong (m : ℕ) :
    Matrix (Fin (2 * m + 1) × Fin (2 * m + 1)) (Fin m × Fin m) ℝ :=
  linearInterpolation m ⊗ₖ linearInterpolation m

/-- The exact stiffness Galerkin identity for the nested square $Q_1$ stencil.
The mass factor of two cancels the stiffness factor of one half in each tensor. -/
theorem poissonSquareQ1CoarseMatrix (m : ℕ) :
    poissonCoarseMatrix (poissonSquareQ1Stencil (2 * m + 1)) (poissonSquareQ1Prolong m) =
      poissonSquareQ1Stencil m := by
  have hK := poissonLinear_coarseStencil m
  have hM := poissonLinear_coarseMass m
  unfold poissonCoarseMatrix at hK hM ⊢
  simp only [poissonSquareQ1Prolong, poissonSquareQ1Stencil, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul, hK, hM, smul_kronecker, kronecker_smul,
    smul_smul]
  norm_num

/-- The homogeneous square $Q_1$ stiffness is positive definite. -/
theorem poissonSquareQ1Stencil_posDef (n : ℕ) : (poissonSquareQ1Stencil n).PosDef := by
  have hK := posDef_symmTridiagonalToeplitz_neg_one_two n
  have hM : (symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)).PosDef :=
    posDef_symmTridiagonalToeplitz n (by norm_num)
  exact (hK.kronecker hM).add (hM.kronecker hK)

private theorem hasEigenvalue_mulVecLin_iff_euclidean {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (t : ℝ) :
    Module.End.HasEigenvalue A.mulVecLin t ↔ Module.End.HasEigenvalue (L A) t := by
  rw [Matrix.hasEigenvalue_toEuclideanLin_iff, Module.End.hasEigenvalue_iff_mem_spectrum]
  change t ∈ spectrum ℝ A.toLin' ↔ t ∈ spectrum ℝ A
  rw [Matrix.spectrum_toLin']

private theorem poissonSquareQ1Eigenvalue_range (n : ℕ) (i : Fin n × Fin n) :
    poissonSquareQ1Eigenvalue n i ∈ Set.Ioc 0 4 := by
  constructor
  · have he : Module.End.HasEigenvalue (L (poissonSquareQ1Stencil n))
        (poissonSquareQ1Eigenvalue n i) :=
      (hasEigenvalue_mulVecLin_iff_euclidean _ _).mp
        ((poissonSquareQ1_hasEigenvalue_iff _ _).mpr ⟨i, rfl⟩)
    have hA := (poissonSquareQ1Stencil_posDef n).isSymmetricCoercive_toEuclideanLin
    exact hA.re_pos_of_hasEigenvalue he
  · cases n with
    | zero => exact Fin.elim0 i.1
    | succ m =>
      have h := (poissonSquareQ1Eigenvalue_extrema m).2.2.2 i
      have h₁ := Real.cos_le_one (Real.pi / ((m : ℝ) + 2))
      have h₂ := Real.neg_one_le_cos (Real.pi / ((m : ℝ) + 2))
      have hsq : Real.cos (Real.pi / ((m : ℝ) + 2)) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h₁)
          (show 0 ≤ 1 + Real.cos (Real.pi / ((m : ℝ) + 2)) by linarith)]
      exact h.2.trans (by linarith)

/-- The denominator $3$ for damped Jacobi equals $9/8$ times the scalar
diagonal. Every smoothing eigenvalue lies in $[-1/3,1)$, uniformly in level. -/
theorem poissonSquareQ1Jacobi_spectral_interval (n : ℕ) (t : ℝ)
    (ht : Module.End.HasEigenvalue (L (1 - (3 : ℝ)⁻¹ • poissonSquareQ1Stencil n)) t) :
    t ∈ Set.Ico (-(1 / 3 : ℝ)) 1 := by
  obtain ⟨i, rfl⟩ := (poissonSquareJacobi_hasEigenvalue_iff n 3 t).mp
    ((hasEigenvalue_mulVecLin_iff_euclidean _ _).mpr ht)
  obtain ⟨hlo, hhi⟩ := poissonSquareQ1Eigenvalue_range n i
  constructor <;> linarith

end SquareVCycle

section SquareVCycle

open Multigrid

local notation "L" => Matrix.toEuclideanLin

/-- The number of interior vertices on one axis of a square Dirichlet grid.
The coarsest grid has `m + 1` interior vertices and refinement doubles the
number of cells on each axis. -/
def poissonSquareLevelSize (m : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | l + 1 => 2 * poissonSquareLevelSize m l + 1

/-- Interior vertex pairs at a level of the uniform square hierarchy. -/
abbrev poissonSquareLevel (m l : ℕ) :=
  Fin (poissonSquareLevelSize m l) × Fin (poissonSquareLevelSize m l)

/-- For a square of side `s`, the uniform cell side length halves at refinement. -/
theorem poissonSquareLevelSize_meshWidth (m l : ℕ) (s : ℝ) :
    s / ((poissonSquareLevelSize m (l + 1) : ℝ) + 1) =
      (s / ((poissonSquareLevelSize m l : ℝ) + 1)) / 2 := by
  simp only [poissonSquareLevelSize, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have he : 2 * (poissonSquareLevelSize m l : ℝ) + 1 + 1 =
      2 * ((poissonSquareLevelSize m l : ℝ) + 1) := by ring
  rw [he, mul_comm, div_mul_eq_div_div]

/-- The explicitly assembled interior stiffness at a level of the square hierarchy. -/
noncomputable def poissonSquareLevelMatrix (m l : ℕ) :
    Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ :=
  poissonSquareQ1AssembledStiffness (poissonSquareLevelSize m l)

/-- Bilinear nodal prolongation between consecutive square-grid levels. -/
noncomputable def poissonSquareLevelProlong (m l : ℕ) :
    Matrix (poissonSquareLevel m (l + 1)) (poissonSquareLevel m l) ℝ :=
  poissonSquareQ1Prolong (poissonSquareLevelSize m l)

/-- The coarse matrix assembled on the coarser square grid is the exact
Galerkin matrix of the finer assembled grid and the bilinear prolongation. -/
theorem poissonSquareLevel_galerkin (m l : ℕ) :
    poissonSquareLevelMatrix m l =
      poissonCoarseMatrix (poissonSquareLevelMatrix m (l + 1)) (poissonSquareLevelProlong m l) := by
  simp only [poissonSquareLevelMatrix, poissonSquareLevelProlong,
    poissonSquareQ1AssembledStiffness_eq]
  exact (poissonSquareQ1CoarseMatrix (poissonSquareLevelSize m l)).symm

/-- The common Jacobi denominator is $9/8$ times the scalar diagonal at each level. -/
theorem poissonSquareLevel_damping_eq_diag (m l : ℕ) (i : poissonSquareLevel m l) :
    (3 : ℝ) = (9 / 8) * poissonSquareLevelMatrix m l i i := by
  rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
  exact poissonSquareQ1Stencil_optimalDamping_eq_diag _ i

/-- Algorithm 2.7 on the assembled uniform square hierarchy, with `k`
Jacobi sweeps on either side, transpose restriction, and exact coarsest solve. -/
noncomputable def poissonSquareQ1VCycle (m k l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (poissonSquareLevel m l)) :=
  algorithm_2_7 (fun i => L (poissonSquareLevelMatrix m i))
    (fun i => L ((3 : ℝ)⁻¹ • (1 : Matrix (poissonSquareLevel m i) (poissonSquareLevel m i) ℝ)))
    (fun i => L ((3 : ℝ)⁻¹ • (1 : Matrix (poissonSquareLevel m i) (poissonSquareLevel m i) ℝ)))
    (fun i => poissonEuclideanTransfer (poissonSquareLevelProlong m i)) k k
    (L (poissonSquareLevelMatrix m 0)⁻¹) l

/-- **Theorem 2.15, equation (2.68)** of [elman2014finite], on the explicitly
assembled nested square $Q_1$ hierarchy. The only uniform approximation input
is (2.54), with scale one in two dimensions. The stiffness, transfer and
Jacobi bounds are verified for the actual matrices. -/
theorem theorem_2_15_uniformSquareQ1 (m : ℕ) {C : ℝ}
    (ha : poissonApproximationProperty (fun l => poissonSquareLevelMatrix m (l + 1))
      (poissonSquareLevelProlong m) (fun _ => 1) C)
    (k : ℕ) (hk : 0 < k) (l : ℕ)
    (u x b : EuclideanSpace ℝ (poissonSquareLevel m l))
    (hu : L (poissonSquareLevelMatrix m l) u = b) :
    let A := L (poissonSquareLevelMatrix m l)
    let K := 3 * C ^ 2
    energyNorm A (u - residualCorrection A (poissonSquareQ1VCycle m k l) b x) ≤
      K / (K + (k : ℝ)) * energyNorm A (u - x) ∧ K / (K + (k : ℝ)) < 1 := by
  let A := poissonSquareLevelMatrix m
  have hA (i : ℕ) : (A i).PosDef := by
    change (poissonSquareLevelMatrix m i).PosDef
    rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
    exact poissonSquareQ1Stencil_posDef _
  have hs (i : ℕ) (t : ℝ)
      (ht : Module.End.HasEigenvalue (L (1 - (3 : ℝ)⁻¹ • A i)) t) :
      t ∈ Set.Icc (-(1 / 3 : ℝ)) 1 := by
    change Module.End.HasEigenvalue (L (1 - (3 : ℝ)⁻¹ • poissonSquareLevelMatrix m i)) t at ht
    rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq] at ht
    exact Set.Ico_subset_Icc_self (poissonSquareQ1Jacobi_spectral_interval _ _ ht)
  have h := theorem_2_15 A (poissonSquareLevelProlong m) (fun _ => 3) (fun _ => 1) hA
    (poissonSquareLevel_galerkin m) (fun _ => by norm_num) (fun _ => by norm_num)
    (Θ := 3) (σ := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num) hs ha k hk l (u - x)
  have hd : poissonJacobiLossConstant (1 / 3) = 1 := by norm_num [poissonJacobiLossConstant]
  simp only [hd, mul_one] at h
  dsimp only
  rw [residualCorrection_error _ _ hu x]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  exact ⟨h, (div_lt_one (by positivity)).2 (lt_add_of_pos_right _ hk')⟩

end SquareVCycle

section SquareMass

local notation "L" => Matrix.toEuclideanLin

/-- The interior mass from the same four-corner cell scatter, with physical
cell area $h^2$ factored out. -/
noncomputable def poissonSquareQ1AssembledMass (n : ℕ) (h : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  h ^ 2 • ∑ c : Fin (n + 1) × Fin (n + 1),
    let S := poissonInteriorAxisScatter n c.1 ⊗ₖ poissonInteriorAxisScatter n c.2
    let M := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
    S * (M ⊗ₖ M) * Sᵀ

/-- The assembled mass factors into the two normalized interval masses. -/
theorem poissonSquareQ1AssembledMass_eq (n : ℕ) (h : ℝ) :
    let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
    poissonSquareQ1AssembledMass n h = h ^ 2 • (M ⊗ₖ M) := by
  simp only [poissonSquareQ1AssembledMass, poissonSquareQ1Assemble_tensor,
    poissonAxisScatter_toeplitz]
  norm_num

/-- The explicit square mass has the uniform lower bound $h^2/9$ in the
coefficient norm. This gives the mass scaling used in Lemma 2.8. -/
theorem poissonSquareQ1AssembledMass_lower (n : ℕ) (h : ℝ) (a : Fin n × Fin n → ℝ) :
    (1 / 9 : ℝ) * h ^ 2 * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n × Fin n))‖ ^ 2 ≤
      a ⬝ᵥ (poissonSquareQ1AssembledMass n h *ᵥ a) := by
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  let N := M ⊗ₖ M
  let α (i : Fin n) := (2 / 3 : ℝ) + 2 * (1 / 6) * poissonSineCos i
  have hM : M.PosDef := posDef_symmTridiagonalToeplitz n (by norm_num)
  have hs : (L N).IsSymmetric := (hM.kronecker hM).isSymmetricCoercive_toEuclideanLin.isSymmetric
  have he (i : Fin n × Fin n) : N.mulVecLin (poissonSquareSineBasis n i) =
      (α i.1 * α i.2) • poissonSquareSineBasis n i := by
    simp only [poissonSquareSineBasis_apply, poissonSquareSineMode, Matrix.mulVecLin_apply, N,
      kronecker_mulVec, M, symmTridiagonalToeplitz_mulVec_sineVec,
      kroneckerVec_smul_left, kroneckerVec_smul_right, smul_smul, α, poissonSineCos]
    rw [mul_comm]
  have hco : (L N).IsCoerciveWith (1 / 9) := by
    apply (hs.isCoerciveWith_iff_forall_hasEigenvalue _).2
    intro t ht
    obtain ⟨i, rfl⟩ := (hasEigenvalue_iff_of_eigenbasis
      (poissonSquareSineBasis n) N.mulVecLin (fun i => α i.1 * α i.2) he t).mp
      ((hasEigenvalue_mulVecLin_iff_euclidean N t).mpr ht)
    have hb (j : Fin n) : (1 / 3 : ℝ) ≤ α j := by
      dsimp [α, poissonSineCos]
      linarith [Real.neg_one_le_cos ((((j : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))]
    have hv := mul_le_mul (hb i.1) (hb i.2) (by norm_num)
      ((show (0 : ℝ) ≤ 1 / 3 by norm_num).trans (hb i.1))
    simpa only [RCLike.re_to_real] using (show (1 / 9 : ℝ) ≤ α i.1 * α i.2 from by linarith)
  have hb := hco (WithLp.toLp 2 a)
  rw [← Matrix.toQuadraticForm'_ofLp] at hb
  have hq : (1 / 9 : ℝ) * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n × Fin n))‖ ^ 2 ≤
      a ⬝ᵥ (N *ᵥ a) := by
    simpa only [WithLp.ofLp_toLp, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply'] using hb
  rw [poissonSquareQ1AssembledMass_eq, smul_mulVec, dotProduct_smul]
  convert mul_le_mul_of_nonneg_left hq (sq_nonneg h) using 1
  ring

end SquareMass

section SquareGradientEstimate

open Chapter01 MeasureTheory SobolevMultiIndex TopologicalSpace

local notation "H₁[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

/-- The Chapter 1 rectangle interpolation bound supplies the mesh-uniform
homogeneous Galerkin estimate once the cellwise interpolant is realized in the
conforming free space. The aspect bound is one on squares. -/
theorem poissonGalerkinGradientEstimate_q1_of_admissible_interpolant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (FlowSpace 2)} {I : Type*} [Fintype I]
      {σD σN : Measure (FlowSpace 2)}
      (traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD) (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN)
      (mesh : PoissonRectanglePartition Ω I) (V : Submodule ℝ H₁[Ω]) (h : ℝ),
      0 ≤ h → V ≤ traceD.ker →
      (∀ i, (mesh.cells i).aspect ≤ 1) → (∀ i, (mesh.cells i).size ≤ h) →
      (∀ f : poissonL2 Ω, ∀ u : H₂[Ω],
        isWeakPoissonSolution Ω traceD traceN 0 0 f (poissonH2InEnergy u) →
        ∃ v : FlowSpace 2 → ℝ, fn u =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))] v ∧
          ContinuousOn v (closure (Ω : Set (FlowSpace 2))) ∧
          ∃ iv : V, ∀ i, fn (iv : H₁[Ω]) =ᵐ[volume.restrict
            ((mesh.cells i).cell : Set (FlowSpace 2))] (mesh.cells i).interpolate v) →
      poissonGalerkinGradientEstimate traceD traceN V h C := by
  obtain ⟨C, hC, hrate⟩ := theorem_1_19_of_admissible_interpolant
  refine ⟨C, hC, fun {Ω I} _ {σD σN} traceD traceN mesh V h hh hV ha hs hi f u uh hu hg => ?_⟩
  obtain ⟨v, huRep, hv, iv, hiv⟩ := hi f u hu
  have hi' : (iv : H₁[Ω]) ∈ poissonDiscreteSpaces V 0 := by
    simp [poissonDiscreteSpaces]
  have he := hrate mesh u v huRep hv iv hiv 1 h zero_le_one hh ha hs hV hi' hu hg
  have hHess : Real.sqrt (poissonHessianSq u) ≤ ‖u‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
    have hn : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hn, definition_1_8]
    exact le_add_of_nonneg_left (sq_nonneg _)
  change gradNorm (poissonH2ToH1 u - uh) ≤ _
  simpa only [mul_one] using he.trans (mul_le_mul_of_nonneg_left hHess
    (mul_nonneg (mul_nonneg hC zero_le_one) hh))

end SquareGradientEstimate

section SquarePhysicalApproximation

open Chapter01 MeasureTheory SobolevMultiIndex TopologicalSpace

local notation "H₁[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

/-- The physical cell width for a square of side length `s`. -/
noncomputable def poissonSquareLevelWidth (m l : ℕ) (s : ℝ) : ℝ :=
  s / ((poissonSquareLevelSize m l : ℝ) + 1)

/-- For conforming bases realizing the assembled square matrices and the
bilinear transfer, the uniform first-order Galerkin gradient estimate and
continuous $H^2$ regularity imply the square approximation property (2.54).
The fine mass bound and the exact ratio of consecutive widths are proved. -/
theorem poissonSquareQ1Approximation_of_physicalBases
    {Ω : Opens (FlowSpace 2)} {σD σN : Measure (FlowSpace 2)}
    (m : ℕ) {s C₁ CΩ : ℝ} (hs : 0 < s) (hC₁ : 0 ≤ C₁) (hCΩ : 0 < CΩ)
    (traceD : H₁[Ω] →L[ℝ] Lp ℝ 2 σD) (traceN : H₁[Ω] →L[ℝ] Lp ℝ 2 σN)
    {V : ℕ → Submodule ℝ H₁[Ω]}
    (basis : ∀ l, Module.Basis (poissonSquareLevel m l) ℝ (V l))
    (inc : ∀ l, V l ≤ V (l + 1))
    (hA : ∀ l, poissonStiffness (basis l) = poissonSquareLevelMatrix m l)
    (hM : ∀ l, poissonMassMatrix (basis l) =
      poissonSquareQ1AssembledMass (poissonSquareLevelSize m l) (poissonSquareLevelWidth m l s))
    (hP : ∀ l, poissonBasisProlongation (basis l) (basis (l + 1))
      (Submodule.inclusion (inc l)) = poissonSquareLevelProlong m l)
    (hreg : ∀ f : poissonL2 Ω, ∃ u : H₂[Ω],
      isWeakPoissonSolution Ω traceD traceN 0 0 f (poissonH2InEnergy u) ∧ ‖u‖ ≤ CΩ * ‖f‖)
    (hgrad : ∀ l, poissonGalerkinGradientEstimate traceD traceN (V l)
      (poissonSquareLevelWidth m l s) C₁) :
    poissonApproximationProperty (fun l => poissonSquareLevelMatrix m (l + 1))
      (poissonSquareLevelProlong m) (fun _ => 1) (9 * C₁ * CΩ) := by
  let h := fun l => poissonSquareLevelWidth m (l + 1) s
  have hh (l : ℕ) : 0 < h l := by
    unfold h poissonSquareLevelWidth
    positivity
  have hpos (l : ℕ) : (poissonStiffness (basis (l + 1))).PosDef := by
    rw [hA, poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
    exact poissonSquareQ1Stencil_posDef _
  have hcoarse (l : ℕ) : poissonGalerkinGradientEstimate traceD traceN (V l) (2 * h l) C₁ := by
    have hn : h l = poissonSquareLevelWidth m l s / 2 := poissonSquareLevelSize_meshWidth m l s
    have he : 2 * h l = poissonSquareLevelWidth m l s := by linarith only [hn]
    rw [he]
    exact hgrad l
  have hmass (l : ℕ) (a : poissonSquareLevel m (l + 1) → ℝ) :
      (1 / 9 : ℝ) * (h l) ^ 2 * ‖(WithLp.toLp 2 a :
        EuclideanSpace ℝ (poissonSquareLevel m (l + 1)))‖ ^ 2 ≤
        a ⬝ᵥ (poissonMassMatrix (basis (l + 1)) *ᵥ a) := by
    rw [hM]
    exact poissonSquareQ1AssembledMass_lower _ _ a
  have hap := theorem_2_9 (fun l => basis (l + 1)) basis inc traceD traceN h hh
    (by norm_num : (0 : ℝ) < 1 / 9) hC₁ hCΩ hpos hreg (fun l => hgrad (l + 1))
    hcoarse rfl hmass
  have he : (3 * C₁ * CΩ / Real.sqrt (1 / 9 : ℝ)) = 9 * C₁ * CΩ := by
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hA' : (fun l => poissonStiffness (basis (l + 1))) =
      (fun l => poissonSquareLevelMatrix m (l + 1)) := funext fun l => hA (l + 1)
  rw [hA', (funext hP), he] at hap
  exact hap

end SquarePhysicalApproximation

/-! ### Algebraic multigrid -/

section AMGStrength

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest absolute off-diagonal entry in row $i$, with value zero when the
row has no off-diagonal entries. -/
noncomputable def amgOffDiagonalMax (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (insert 0 ((Finset.univ.erase i).image fun k => |A i k|)).max' (Finset.insert_nonempty _ _)

/-- The maximum absolute off-diagonal entry in a row is nonnegative. -/
theorem amgOffDiagonalMax_nonneg (A : Matrix ι ι ℝ) (i : ι) :
    0 ≤ amgOffDiagonalMax A i :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- Every off-diagonal entry magnitude in row $i$ is bounded by the row maximum. -/
theorem amgOffDiagonalMax_ge (A : Matrix ι ι ℝ) {i k : ι} (hki : k ≠ i) :
    |A i k| ≤ amgOffDiagonalMax A i := by
  unfold amgOffDiagonalMax
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun j => |A i j|) (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))

/-- With a nonzero off-diagonal entry, the row maximum is attained off the diagonal. -/
theorem amgOffDiagonalMax_attains (A : Matrix ι ι ℝ) {i k : ι} (hki : k ≠ i)
    (hk : A i k ≠ 0) : ∃ j ≠ i, amgOffDiagonalMax A i = |A i j| := by
  have hm := Finset.max'_mem
    (insert 0 ((Finset.univ.erase i).image fun j => |A i j|)) (Finset.insert_nonempty _ _)
  change amgOffDiagonalMax A i ∈ insert 0 ((Finset.univ.erase i).image fun j => |A i j|) at hm
  rcases Finset.mem_insert.mp hm with h0 | hmem
  · exact ((abs_pos.mpr hk).trans_le (amgOffDiagonalMax_ge A hki)).ne' h0 |>.elim
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmem
    exact ⟨j, (Finset.mem_erase.mp hj).1, he.symm⟩

/-- **Section 2.5.3** of [elman2014finite]. The directed strong connections from a row.
For the source convention $0<θ≤1$, the test is $-a_{ij}≥θmax_{k≠i}|a_{ik}|$ on
negative off-diagonal entries. Self edges and absent entries are excluded. -/
noncomputable def amgStrongConnections (A : Matrix ι ι ℝ) (θ : ℝ) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j =>
    j ≠ i ∧ A i j < 0 ∧ θ * amgOffDiagonalMax A i ≤ -A i j

/-- A column index belongs to the strong-connection set exactly when it is a distinct index
with a negative entry satisfying the threshold test. -/
@[simp]
theorem amgStrongConnections_mem (A : Matrix ι ι ℝ) (θ : ℝ) (i j : ι) :
    j ∈ amgStrongConnections A θ i ↔
      j ≠ i ∧ A i j < 0 ∧ θ * amgOffDiagonalMax A i ≤ -A i j := by
  classical
  simp [amgStrongConnections]

/-- A row with no off-diagonal couplings has an empty strong-connection set. -/
theorem amgStrongConnections_empty_of_offDiagonal_zero (A : Matrix ι ι ℝ) (θ : ℝ) (i : ι)
    (hrow : ∀ j ≠ i, A i j = 0) : amgStrongConnections A θ i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hne, hneg, _⟩ := (amgStrongConnections_mem A θ i j).mp hj
  exact hneg.ne (hrow j hne)

end AMGStrength

section AMGCoarsening

variable {ι : Type*} [DecidableEq ι]

/-- The influence set $S_i^T$ contains the rows that strongly depend on $i$. -/
def amgInfluence [Fintype ι] (strong : ι → Finset ι) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => i ∈ strong j

/-- An index $j$ belongs to the influence set of $i$ exactly when $i$ is in the
strong-connection set of row $j$. -/
@[simp]
theorem amgInfluence_mem [Fintype ι] (strong : ι → Finset ι) (i j : ι) :
    j ∈ amgInfluence strong i ↔ i ∈ strong j := by
  simp [amgInfluence]

/-- The current importance $|S_i^T∩U|+2|S_i^T∩F|$ of a variable. -/
def amgImportance (influence : ι → Finset ι) (U F : Finset ι) (i : ι) : ℕ :=
  (influence i ∩ U).card + 2 * (influence i ∩ F).card

/-- The state of the first coarsening pass. -/
structure AMGCoarseningState (ι : Type*) where
  coarse : Finset ι
  fine : Finset ι
  undecided : Finset ι

/-- The current classes are disjoint and cover all indices. -/
def AMGCoarseningState.IsPartition (s : AMGCoarseningState ι) : Prop :=
  Disjoint s.coarse s.fine ∧ Disjoint s.coarse s.undecided ∧ Disjoint s.fine s.undecided ∧
    ∀ i : ι, i ∈ s.coarse ∨ i ∈ s.fine ∨ i ∈ s.undecided

variable [LinearOrder ι]

private def amgCandidates (influence : ι → Finset ι) (U F : Finset ι) : Finset ι :=
  U.filter fun i => 0 < amgImportance influence U F i ∧
    amgImportance influence U F i = U.sup (amgImportance influence U F)

/-- Among positive maximal-importance undecided indices, choose the least index.
An empty result means every undecided index has zero importance. -/
def amgSelect (influence : ι → Finset ι) (U F : Finset ι) : Option ι :=
  if h : (amgCandidates influence U F).Nonempty then
    some ((amgCandidates influence U F).min' h)
  else none

/-- The selection has positive maximal importance and breaks ties by the index order. -/
theorem amgSelect_some_spec (influence : ι → Finset ι) (U F : Finset ι) {i : ι}
    (hi : amgSelect influence U F = some i) :
    i ∈ U ∧ 0 < amgImportance influence U F i ∧
      (∀ j ∈ U, amgImportance influence U F j ≤ amgImportance influence U F i) ∧
      (∀ j ∈ U, amgImportance influence U F j = amgImportance influence U F i → i ≤ j) := by
  unfold amgSelect at hi
  split at hi
  · next h =>
    obtain rfl := Option.some.inj hi.symm
    let S := amgCandidates influence U F
    have hmin := Finset.min'_mem S h
    have ⟨hm, hp, hmax⟩ := Finset.mem_filter.mp hmin
    refine ⟨hm, hp, ?_, ?_⟩
    · intro j hj
      rw [hmax]
      exact Finset.le_sup hj
    · intro j hj he
      apply Finset.min'_le S
      exact Finset.mem_filter.mpr ⟨hj, he ▸ hp, he.trans hmax⟩
  · simp at hi

/-- The all-zero branch is taken exactly when the remaining scores are zero. -/
theorem amgSelect_none_iff (influence : ι → Finset ι) (U F : Finset ι) :
    amgSelect influence U F = none ↔ ∀ i ∈ U, amgImportance influence U F i = 0 := by
  classical
  constructor
  · intro h i hi
    by_contra hne
    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup U ⟨i, hi⟩ (amgImportance influence U F)
    have hpos : 0 < amgImportance influence U F j := by
      rw [← hmax]
      exact (Nat.pos_of_ne_zero hne).trans_le (Finset.le_sup hi)
    have hc : (amgCandidates influence U F).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨hj, hpos, hmax.symm⟩⟩
    simp [amgSelect, hc] at h
  · intro h
    have hc : ¬ (amgCandidates influence U F).Nonempty := by
      rintro ⟨i, hi⟩
      obtain ⟨hiU, hpos, _⟩ := Finset.mem_filter.mp hi
      rw [h i hiU] at hpos
      exact (lt_irrefl 0) hpos
    simp [amgSelect, hc]

/-- One first-pass step. A selected undecided variable becomes coarse, and all
its still-undecided dependents become fine. If all scores are zero, all remaining
variables become fine and the undecided class is emptied. -/
def amgCoarseningStep (influence : ι → Finset ι) (s : AMGCoarseningState ι) :
    AMGCoarseningState ι :=
  match amgSelect influence s.undecided s.fine with
  | none => ⟨s.coarse, s.fine ∪ s.undecided, ∅⟩
  | some i =>
      ⟨insert i s.coarse, s.fine ∪ (influence i ∩ s.undecided.erase i),
        s.undecided.erase i \ influence i⟩

/-- The positive-importance branch first removes the chosen coarse variable,
then removes its undecided dependents. -/
theorem amgCoarseningStep_of_select (influence : ι → Finset ι)
    (s : AMGCoarseningState ι) {i : ι} (hi : amgSelect influence s.undecided s.fine = some i) :
    amgCoarseningStep influence s =
      ⟨insert i s.coarse, s.fine ∪ (influence i ∩ s.undecided.erase i),
        s.undecided.erase i \ influence i⟩ := by
  simp [amgCoarseningStep, hi]

/-- Under zero importance, every undecided variable is assigned to the fine class. -/
theorem amgCoarseningStep_of_zero (influence : ι → Finset ι) (s : AMGCoarseningState ι)
    (h : ∀ i ∈ s.undecided, amgImportance influence s.undecided s.fine i = 0) :
    amgCoarseningStep influence s = ⟨s.coarse, s.fine ∪ s.undecided, ∅⟩ := by
  simp [amgCoarseningStep, (amgSelect_none_iff _ _ _).mpr h]

/-- A step preserves the partition invariant. -/
theorem amgCoarseningStep_partition (influence : ι → Finset ι)
    {s : AMGCoarseningState ι} (hs : s.IsPartition) :
    (amgCoarseningStep influence s).IsPartition := by
  obtain ⟨hCF, hCU, hFU, hcover⟩ := hs
  simp only [Finset.disjoint_left] at hCF hCU hFU
  unfold amgCoarseningStep
  split
  · simp only [AMGCoarseningState.IsPartition, Finset.disjoint_left, Finset.notMem_empty,
      Finset.mem_union]
    grind
  · next i hi =>
    have hiU := (amgSelect_some_spec _ _ _ hi).1
    simp only [AMGCoarseningState.IsPartition, Finset.disjoint_left, Finset.mem_insert,
      Finset.mem_union, Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff]
    grind

/-- If undecided indices remain, a pass step decreases their cardinality. -/
theorem amgCoarseningStep_card_lt (influence : ι → Finset ι) (s : AMGCoarseningState ι)
    (hs : s.undecided.Nonempty) :
    (amgCoarseningStep influence s).undecided.card < s.undecided.card := by
  unfold amgCoarseningStep
  split
  · exact Finset.card_pos.mpr hs
  · next i hi =>
    exact (Finset.card_le_card Finset.sdiff_subset).trans_lt
      (Finset.card_erase_lt_of_mem (amgSelect_some_spec _ _ _ hi).1)

/-- Run up to the given number of passes, stopping when no variables remain undecided. -/
def amgCoarseningRun (influence : ι → Finset ι) : ℕ → AMGCoarseningState ι → AMGCoarseningState ι
  | 0, s => s
  | k + 1, s =>
      if s.undecided.Nonempty then amgCoarseningRun influence k (amgCoarseningStep influence s)
      else s

/-- The first pass needs at most one iteration for each initially undecided variable. -/
theorem amgCoarseningRun_spec (influence : ι → Finset ι) (k : ℕ) (s : AMGCoarseningState ι)
    (hk : s.undecided.card ≤ k) (hs : s.IsPartition) :
    (amgCoarseningRun influence k s).IsPartition ∧
      (amgCoarseningRun influence k s).undecided = ∅ := by
  induction k generalizing s with
  | zero =>
      exact ⟨hs, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)⟩
  | succ k ih =>
      by_cases h : s.undecided.Nonempty
      · rw [amgCoarseningRun, ite_eq_left h]
        exact ih _ (Nat.le_of_lt_succ ((amgCoarseningStep_card_lt influence s h).trans_le hk))
          (amgCoarseningStep_partition influence hs)
      · exact ⟨by simpa [amgCoarseningRun, h] using hs,
          by simpa [amgCoarseningRun, h] using Finset.not_nonempty_iff_eq_empty.mp h⟩

/-- **Section 2.5.3** of [elman2014finite]. The deterministic first $C/F$
coarsening pass starts with every variable undecided. -/
def amgCoarsening [Fintype ι] (strong : ι → Finset ι) : AMGCoarseningState ι :=
  amgCoarseningRun (amgInfluence strong) (Fintype.card ι) ⟨∅, ∅, Finset.univ⟩

/-- The first pass ends with a disjoint coarse/fine partition. -/
theorem amgCoarsening_partition [Fintype ι] (strong : ι → Finset ι) :
    (amgCoarsening strong).undecided = ∅ ∧
      Disjoint (amgCoarsening strong).coarse (amgCoarsening strong).fine ∧
      (amgCoarsening strong).coarse ∪ (amgCoarsening strong).fine = Finset.univ := by
  have hi : (⟨∅, ∅, Finset.univ⟩ : AMGCoarseningState ι).IsPartition := by
    simp [AMGCoarseningState.IsPartition]
  obtain ⟨⟨hCF, _, _, hcover⟩, hU⟩ :=
    amgCoarseningRun_spec (amgInfluence strong) (Fintype.card ι) _ (by simp) hi
  refine ⟨hU, hCF, Finset.eq_univ_of_forall fun i => ?_⟩
  simpa [amgCoarsening, hU] using hcover i

/-- A coarsening step preserves every index that has already been made fine. -/
theorem amgCoarseningStep_fine_subset (influence : ι → Finset ι) (s : AMGCoarseningState ι) :
    s.fine ⊆ (amgCoarseningStep influence s).fine := by
  unfold amgCoarseningStep
  split <;> exact Finset.subset_union_left

/-- Running the remaining iterations preserves the fine decisions already made. -/
theorem amgCoarseningRun_fine_subset (influence : ι → Finset ι) (k : ℕ)
    (s : AMGCoarseningState ι) : s.fine ⊆ (amgCoarseningRun influence k s).fine := by
  induction k generalizing s with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    by_cases h : s.undecided.Nonempty
    · rw [amgCoarseningRun, ite_eq_left h]
      exact (amgCoarseningStep_fine_subset influence s).trans (ih _)
    · rw [amgCoarseningRun, ite_eq_right h]

/-- On a nonempty loopless graph, the first pass makes at least one variable
fine. A positive first score comes from another undecided index, since no
indices are fine initially. With all scores zero every index is made fine. -/
theorem amgCoarsening_fine_nonempty [Fintype ι] [Nonempty ι] (strong : ι → Finset ι)
    (hloop : ∀ i, i ∉ strong i) : (amgCoarsening strong).fine.Nonempty := by
  let s : AMGCoarseningState ι := ⟨∅, ∅, Finset.univ⟩
  let T := amgInfluence strong
  have hU : s.undecided.Nonempty := Finset.univ_nonempty
  have hf : (amgCoarseningStep T s).fine.Nonempty := by
    cases hselect : amgSelect T s.undecided s.fine with
    | none =>
      have hz := (amgSelect_none_iff _ _ _).mp hselect
      rw [amgCoarseningStep_of_zero T s hz]
      simp [s]
    | some i =>
      have hp := (amgSelect_some_spec _ _ _ hselect).2.1
      have hTi : (T i).Nonempty := by
        apply Finset.card_pos.mp
        simpa [amgImportance, s] using hp
      obtain ⟨j, hj⟩ := hTi
      have hji : j ≠ i := by
        rintro rfl
        exact hloop j ((amgInfluence_mem strong j j).mp hj)
      rw [amgCoarseningStep_of_select T s hselect]
      exact ⟨j, by simp [s, hj, hji]⟩
  cases hc : Fintype.card ι with
  | zero => exact (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card ι) hc).elim
  | succ k =>
    change (amgCoarseningRun T (Fintype.card ι) s).fine.Nonempty
    rw [hc, amgCoarseningRun, ite_eq_left hU]
    exact hf.mono (amgCoarseningRun_fine_subset T k _)

/-- With self edges excluded, any recursive coarse level has strictly fewer
indices than its nonempty parent. -/
theorem amgCoarsening_coarse_card_lt [Fintype ι] [Nonempty ι] (strong : ι → Finset ι)
    (hloop : ∀ i, i ∉ strong i) : (amgCoarsening strong).coarse.card < Fintype.card ι := by
  have hCF := (amgCoarsening_partition strong).2.1
  obtain ⟨i, hi⟩ := amgCoarsening_fine_nonempty strong hloop
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
  intro heq
  exact (Finset.disjoint_left.mp hCF (heq ▸ Finset.mem_univ i)) hi

end AMGCoarsening

section AMGInterpolation

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The denominator in the direct-interpolation scaling is the sum of the
strong coarse-neighbor coefficients. -/
def amgInterpolationDenominator (A : Matrix ι ι ℝ) (strong : ι → Finset ι)
    (C : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ C ∩ strong i, A i j

/-- The textbook's direct-interpolation scaling uses the whole row sum,
including the diagonal, in the numerator. -/
noncomputable def amgInterpolationScale (A : Matrix ι ι ℝ) (strong : ι → Finset ι)
    (C : Finset ι) (i : ι) : ℝ :=
  (∑ j, A i j) / amgInterpolationDenominator A strong C i

/-- Direct interpolation needs a nonzero diagonal and a nonzero scaling
denominator on every fine row. -/
def amgDirectInterpolationAdmissible (A : Matrix ι ι ℝ) (strong : ι → Finset ι)
    (C : Finset ι) : Prop :=
  ∀ i ∉ C, A i i ≠ 0 ∧ amgInterpolationDenominator A strong C i ≠ 0

/-- For the matrix strength sets of an M-matrix, admissibility amounts to each
fine row having a strong coarse neighbor. Every contribution to its denominator is negative. -/
theorem amgDirectInterpolationAdmissible_iff (A : Matrix ι ι ℝ) (hA : A.IsMMatrix)
    (θ : ℝ) (C : Finset ι) :
    amgDirectInterpolationAdmissible A (amgStrongConnections A θ) C ↔
      ∀ i ∉ C, (C ∩ amgStrongConnections A θ i).Nonempty := by
  constructor
  · intro h i hi
    by_contra hne
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    exact (h i hi).2 (by simp [amgInterpolationDenominator, hempty])
  · intro h i hi
    refine ⟨(hA.diag_pos i).ne', ?_⟩
    have hneg : (∑ j ∈ C ∩ amgStrongConnections A θ i, A i j) < 0 :=
      Finset.sum_neg (fun j hj =>
        ((amgStrongConnections_mem A θ i j).mp (Finset.mem_inter.mp hj).2).2.1) (h i hi)
    exact hneg.ne

/-- **Section 2.5.3** of [elman2014finite]. The prolongation matrix has one
column for each coarse variable. Coarse rows copy their own value. A fine row
uses the printed direct-interpolation weight on each strong coarse neighbor.
Use `amgDirectInterpolationChecked` to enforce the division preconditions. -/
noncomputable def amgDirectInterpolation (A : Matrix ι ι ℝ) (strong : ι → Finset ι)
    (C : Finset ι) : Matrix ι (↥C) ℝ :=
  fun i j =>
    if i ∈ C then
      if i = j.val then 1 else 0
    else if j.val ∈ strong i then
      -(amgInterpolationScale A strong C i) * (A i j.val / A i i)
    else 0

/-- The checked constructor rejects a zero diagonal or denominator on any fine row. -/
noncomputable def amgDirectInterpolationChecked (A : Matrix ι ι ℝ) (strong : ι → Finset ι)
    (C : Finset ι) : Option (Matrix ι (↥C) ℝ) := by
  classical
  exact if amgDirectInterpolationAdmissible A strong C then
    some (amgDirectInterpolation A strong C)
  else none

/-- The checked constructor succeeds exactly under the fine-row preconditions. -/
theorem amgDirectInterpolationChecked_eq_some_iff (A : Matrix ι ι ℝ)
    (strong : ι → Finset ι) (C : Finset ι) {P : Matrix ι (↥C) ℝ} :
    amgDirectInterpolationChecked A strong C = some P ↔
      amgDirectInterpolationAdmissible A strong C ∧ P = amgDirectInterpolation A strong C := by
  classical
  by_cases h : amgDirectInterpolationAdmissible A strong C <;>
    simp [amgDirectInterpolationChecked, h, eq_comm]

/-- On a coarse variable the direct-interpolation matrix reproduces the coarse value. -/
@[simp] theorem amgDirectInterpolation_mulVec_coarse (A : Matrix ι ι ℝ)
    (strong : ι → Finset ι) (C : Finset ι) (v : ↥C → ℝ) (i : ↥C) :
    (amgDirectInterpolation A strong C *ᵥ v) i.val = v i := by
  change ∑ j : ↥C, amgDirectInterpolation A strong C i.val j * v j = v i
  rw [Fintype.sum_eq_single i]
  · simp [amgDirectInterpolation, i.property]
  · intro j hji
    have hn : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
    simp [amgDirectInterpolation, i.property, hn]

/-- On a fine variable, direct interpolation uses only its strong coarse dependencies. -/
theorem amgDirectInterpolation_mulVec_fine (A : Matrix ι ι ℝ)
    (strong : ι → Finset ι) (C : Finset ι) (v : ↥C → ℝ) {i : ι} (hi : i ∉ C) :
    (amgDirectInterpolation A strong C *ᵥ v) i =
      ∑ j : ↥C with j.val ∈ strong i,
        -(amgInterpolationScale A strong C i) * (A i j.val / A i i) * v j := by
  simp only [mulVec, dotProduct, amgDirectInterpolation, ite_eq_right hi, Finset.sum_filter,
    ite_mul, zero_mul]

/-- Under the printed all-row convention, interpolating a constant coarse vector
with value one yields the negative row sum divided by the diagonal at each
admissible fine index. -/
theorem amgDirectInterpolation_mulVec_one_fine (A : Matrix ι ι ℝ)
    (strong : ι → Finset ι) (C : Finset ι) (h : amgDirectInterpolationAdmissible A strong C)
    {i : ι} (hi : i ∉ C) :
    (amgDirectInterpolation A strong C *ᵥ (fun _ : ↥C => 1)) i =
      -(∑ j, A i j) / A i i := by
  have hsum : (∑ j : ↥C with j.val ∈ strong i, A i j.val) =
      amgInterpolationDenominator A strong C i := by
    rw [Finset.sum_filter]
    change (∑ j : ↥C, (fun k : ι => if k ∈ strong i then A i k else 0) j.val) = _
    refine (Finset.sum_coe_sort C (fun k : ι => if k ∈ strong i then A i k else 0)).trans ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    rfl
  rw [amgDirectInterpolation_mulVec_fine A strong C _ hi]
  simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_div, hsum, amgInterpolationScale]
  field_simp [(h i hi).1, (h i hi).2]

/-- Direct interpolation has independent columns because the coarse rows form
an identity block. -/
theorem amgDirectInterpolation_injective (A : Matrix ι ι ℝ) (strong : ι → Finset ι)
    (C : Finset ι) : Function.Injective (amgDirectInterpolation A strong C).mulVec := by
  intro u v huv
  funext i
  have h := congrFun huv i.val
  simpa only [amgDirectInterpolation_mulVec_coarse] using h

/-- The Galerkin coarse matrix $P^TAP$ is positive definite for positive
definite fine stiffness. The same $P$ defines restriction by $P^T$ through
`poissonGridTransfer` and may be passed to the existing residual cycles. -/
theorem amgDirectInterpolation_coarse_posDef (A : Matrix ι ι ℝ) (strong : ι → Finset ι)
    (C : Finset ι) (hA : A.PosDef) :
    (poissonCoarseMatrix A (amgDirectInterpolation A strong C)).PosDef :=
  poissonCoarseMatrix_posDef hA (amgDirectInterpolation_injective A strong C)

/-- Apply strength, coarsen, and construct the interpolation matrix when all
fine rows satisfy its preconditions. -/
noncomputable def amgFirstLevelInterpolation [LinearOrder ι] (A : Matrix ι ι ℝ) (θ : ℝ) :
    Option (Matrix ι (↥(amgCoarsening (amgStrongConnections A θ)).coarse) ℝ) :=
  amgDirectInterpolationChecked A (amgStrongConnections A θ)
    (amgCoarsening (amgStrongConnections A θ)).coarse

/-- For an M-matrix, the first-level constructor succeeds exactly when every
fine variable produced by the pass has a strong coarse neighbor. -/
theorem amgFirstLevelInterpolation_exists_iff [LinearOrder ι] (A : Matrix ι ι ℝ)
    (hA : A.IsMMatrix) (θ : ℝ) :
    (∃ P, amgFirstLevelInterpolation A θ = some P) ↔
      let S := amgStrongConnections A θ
      let s := amgCoarsening S
      ∀ i ∈ s.fine, (s.coarse ∩ S i).Nonempty := by
  let S := amgStrongConnections A θ
  let s := amgCoarsening S
  have hcf := (amgCoarsening_partition S).2
  have hpart (i : ι) : i ∈ s.fine ↔ i ∉ s.coarse := by
    refine ⟨fun hf hc => (Finset.disjoint_left.mp hcf.1 hc) hf, ?_⟩
    intro hn
    have hm : i ∈ s.coarse ∪ s.fine := hcf.2.symm ▸ Finset.mem_univ i
    exact (Finset.mem_union.mp hm).resolve_left hn
  change (∃ P : Matrix ι (↥s.coarse) ℝ,
    amgDirectInterpolationChecked A S s.coarse = some P) ↔
    ∀ i ∈ s.fine, (s.coarse ∩ S i).Nonempty
  constructor
  · rintro ⟨P, hP⟩ i hi
    have hv := ((amgDirectInterpolationChecked_eq_some_iff A S s.coarse).mp hP).1
    exact (amgDirectInterpolationAdmissible_iff A hA θ s.coarse).mp hv i ((hpart i).mp hi)
  · intro h
    have hv := (amgDirectInterpolationAdmissible_iff A hA θ s.coarse).mpr
      fun i hi => h i ((hpart i).mpr hi)
    exact ⟨_, (amgDirectInterpolationChecked_eq_some_iff A S s.coarse).mpr ⟨hv, rfl⟩⟩

/-- A successful first level gives a transpose restriction and a Galerkin
coarse matrix for the existing two-grid or recursive residual cycles. -/
noncomputable def amgFirstLevelOperators [LinearOrder ι] (A : Matrix ι ι ℝ) (θ : ℝ) :
    let C := (amgCoarsening (amgStrongConnections A θ)).coarse
    Option (Multigrid.TransferPair ℝ (ι → ℝ) (↥C → ℝ) × Matrix (↥C) (↥C) ℝ) :=
  (amgFirstLevelInterpolation A θ).map fun P => (poissonGridTransfer P, poissonCoarseMatrix A P)

/-- A checked first-level interpolation produces a smaller SPD Galerkin
coarse problem. The next level needs its own verified interpolation coverage. -/
theorem amgFirstLevelInterpolation_recurse [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (θ : ℝ) (hA : A.PosDef)
    {P : Matrix ι (↥(amgCoarsening (amgStrongConnections A θ)).coarse) ℝ}
    (hP : amgFirstLevelInterpolation A θ = some P) :
    let C := (amgCoarsening (amgStrongConnections A θ)).coarse
    0 < C.card ∧ C.card < Fintype.card ι ∧ (poissonCoarseMatrix A P).PosDef := by
  let S := amgStrongConnections A θ
  let C := (amgCoarsening S).coarse
  obtain ⟨hvalid, rfl⟩ := (amgDirectInterpolationChecked_eq_some_iff A S C).mp hP
  refine ⟨?_, amgCoarsening_coarse_card_lt S (fun i hi => ?_),
    amgDirectInterpolation_coarse_posDef A S C hA⟩
  · apply Finset.card_pos.mpr
    by_contra he
    have hC : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hi : i ∉ C := by simp [hC]
    exact (hvalid i hi).2 (by simp [amgInterpolationDenominator, hC])
  · exact ((amgStrongConnections_mem A θ i i).mp hi).1 rfl

/-- The first pass can leave a fine row with no strong coarse neighbor even
for a positive definite M-matrix. For the identity it assigns every index
to the fine set, and the checked interpolation therefore returns none. -/
theorem amgFirstLevelInterpolation_identity [LinearOrder ι] [Nonempty ι] (θ : ℝ) :
    amgFirstLevelInterpolation (1 : Matrix ι ι ℝ) θ = none := by
  let A : Matrix ι ι ℝ := 1
  let S := amgStrongConnections A θ
  let s : AMGCoarseningState ι := ⟨∅, ∅, Finset.univ⟩
  have hstrong (i : ι) : S i = ∅ :=
    amgStrongConnections_empty_of_offDiagonal_zero A θ i (fun j hji => by
      simp [A, Matrix.one_apply_ne hji.symm])
  have hzero (i : ι) : amgImportance (amgInfluence S) s.undecided s.fine i = 0 := by
    simp [amgImportance, amgInfluence, hstrong]
  have hC : (amgCoarsening S).coarse = ∅ := by
    have hcard : 0 < Fintype.card ι := Fintype.card_pos
    obtain ⟨fuel, h⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
    have hU : s.undecided.Nonempty := Finset.univ_nonempty
    change (amgCoarseningRun (amgInfluence S) (Fintype.card ι) s).coarse = ∅
    rw [h, amgCoarseningRun, ite_eq_left hU, amgCoarseningStep_of_zero _ _ (fun i _ => hzero i)]
    cases fuel <;> simp [amgCoarseningRun, s]
  have hbad : ¬ amgDirectInterpolationAdmissible A S (amgCoarsening S).coarse := by
    intro hz
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact (hz i (by simp [hC])).2 (by simp [amgInterpolationDenominator, hstrong])
  classical
  change amgDirectInterpolationChecked A S (amgCoarsening S).coarse = none
  simp [amgDirectInterpolationChecked, hbad]

end AMGInterpolation

end ElmanSilvesterWathen.Chapter02
