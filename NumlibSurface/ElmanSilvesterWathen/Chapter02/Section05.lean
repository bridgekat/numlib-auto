/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Multigrid.ModelProblem
import Numlib.Multigrid.ResidualCycle
import Numlib.Multigrid.TwoGrid
import Numlib.Multigrid.FullMultigrid
import Numlib.Krylov.Convergence.Polynomial
import Numlib.LinearAlgebra.Matrix.KroneckerSum

/-!
# Elman, Silvester and Wathen, Section 2.5: Multigrid

For a discrete Poisson system, interpolation and its transpose give the two grid
transfers. An exact Galerkin coarse solve removes the energy-orthogonal coarse
component. Stationary sweeps before and after this solve give the two-grid error
and inverse-defect formulas [elman2014finite].

## Main definitions

* Equations (2.42)–(2.44), `ElmanSilvesterWathen.Chapter02.poissonGridTransfer`: prolongation
  by a coefficient matrix and restriction by its transpose.
* Equation (2.48), `ElmanSilvesterWathen.Chapter02.poissonCoarseCorrection`: the
  error operator of an exact coarse solve.
* Algorithms 2.5–2.6, `ElmanSilvesterWathen.Chapter02.algorithm_2_5` and
  `ElmanSilvesterWathen.Chapter02.algorithm_2_6`: two-grid iteration with stationary smoothing.
* Algorithm 2.7, `ElmanSilvesterWathen.Chapter02.algorithm_2_7`: the response of a V-cycle.
* Figure 2.6, `ElmanSilvesterWathen.Chapter02.poissonFullMultigrid`: nested iteration on a hierarchy.

## Main results

* Equation (2.49), `ElmanSilvesterWathen.Chapter02.algorithm_2_5_error`: the basic
  error operator factors into the presmoother and the coarse correction.
* Equations (2.51)–(2.52), `ElmanSilvesterWathen.Chapter02.algorithm_2_6_error` and
  `ElmanSilvesterWathen.Chapter02.algorithm_2_6_inverse_defect`: the post-smoother
  and the residual-coordinate inverse defect.
* Theorem 2.7, `ElmanSilvesterWathen.Chapter02.theorem_2_7`: uniform smoothing and approximation
  imply a mesh-independent basic two-grid contraction.
* Equation (2.55), `ElmanSilvesterWathen.Chapter02.q1_squareJacobi_spectrum`: scalar Jacobi
  on the square $Q_1$ tensor stencil acts on each sine mode by the stated cosine factor.

## Deviations from the source

* **Paragraph after (2.49)** (correction). With a positive-definite fine operator
  and an exact Galerkin solve, the kernel of the coarse correction is the range of
  prolongation, as stated in `ElmanSilvesterWathen.Chapter02.poissonCoarseCorrection_ker`.
* **Remark 2.6** (reading). A statement of positive definiteness needs a contraction
  or a suitable smoothing hypothesis in addition to equal sweep counts.

## Not formalized

* The mesh-uniform geometric approximation and scalar smoothing estimates, multilevel
  convergence, and full multigrid work and accuracy estimates require further hypotheses.
* The Neumann transfer kernel in (2.50), the three-dimensional stencil, and the
  algebraic multigrid construction are pending.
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
    poissonGridTransfer_restrict, mulVecLin_apply, poissonCoarseResponse, mulVec_mulVec, Matrix.mul_assoc]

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
      ((8 - 2 * (poissonSineCos i + poissonSineCos j) - 4 * poissonSineCos i * poissonSineCos j) / 3) •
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
        4 * poissonSineCos i * poissonSineCos j / (3 * θ)) • kroneckerVec (sineVec n i) (sineVec n j) := by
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

/-- **Proposition 2.12**, finite-grid bound. At the damping denominator $	heta=3$,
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
  refine ⟨k₀, fun k hk i y => (poissonTwoGrid_energy_le A B P scale hA hscale hC hs ha i k y).trans ?_⟩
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
    Multigrid.residualCorrection (A (l + 1)) (algorithm_2_7 A pre post transfer k s base (l + 1)) b x =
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
    Multigrid.residualCorrection (A (l + 1)) (poissonWCycle A pre post transfer k s base (l + 1)) b x =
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
      simp only [p, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, Real.norm_eq_abs, abs_pow]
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

end SymmetricResponse

end ElmanSilvesterWathen.Chapter02
