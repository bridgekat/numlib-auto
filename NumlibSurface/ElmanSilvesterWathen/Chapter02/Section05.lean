/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import Numlib.Multigrid.ModelProblem
import Numlib.Multigrid.ResidualCycle
import Numlib.Multigrid.TwoGrid
import Numlib.Multigrid.FullMultigrid
import Numlib.Krylov.Convergence.Polynomial
import Numlib.LinearAlgebra.Matrix.KroneckerSum
import Numlib.LinearAlgebra.Matrix.MMatrix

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
* Section 2.5.3, `ElmanSilvesterWathen.Chapter02.amgCoarsening` and
  `ElmanSilvesterWathen.Chapter02.amgFirstLevelOperators`: classical coarsening and checked
  direct interpolation, producing one Galerkin coarse level.

## Main results

* Equation (2.49), `ElmanSilvesterWathen.Chapter02.algorithm_2_5_error`: the basic
  error operator factors into the presmoother and the coarse correction.
* Equations (2.51)–(2.52), `ElmanSilvesterWathen.Chapter02.algorithm_2_6_error` and
  `ElmanSilvesterWathen.Chapter02.algorithm_2_6_inverse_defect`: the post-smoother
  and the residual-coordinate inverse defect.
* Theorem 2.7, `ElmanSilvesterWathen.Chapter02.theorem_2_7`: uniform smoothing and approximation
  imply a mesh-independent basic two-grid contraction.
* Lemmas 2.8 and 2.13, `ElmanSilvesterWathen.Chapter02.lemma_2_8` and
  `ElmanSilvesterWathen.Chapter02.lemma_2_13`: the lower mass bound controls the volume
  norm of a finite element source through its load vector.
* Theorem 2.10, `ElmanSilvesterWathen.Chapter02.theorem_2_10`: a common spectral
  enclosure and scaled Jacobi parameter bound give mesh-uniform smoothing.
* Proposition 2.12, `ElmanSilvesterWathen.Chapter02.proposition_2_12`: the least uniform
  bound over high-frequency square-stencil modes is $1/3$, at damping denominator $3$.
* Equation (2.55), `ElmanSilvesterWathen.Chapter02.q1_squareJacobi_spectrum`: scalar Jacobi
  on the square $Q_1$ tensor stencil acts on each sine mode by the stated cosine factor.
* Section 2.5.3, `ElmanSilvesterWathen.Chapter02.amgCoarsening_partition`: the first pass
  terminates with a disjoint coarse/fine partition.

## Deviations from the source

* **Paragraph after (2.49)** (correction). With a positive-definite fine operator
  and an exact Galerkin solve, the kernel of the coarse correction is the range of
  prolongation, as stated in `ElmanSilvesterWathen.Chapter02.poissonCoarseCorrection_ker`.
* **Remark 2.6** (reading). A statement of positive definiteness needs a contraction
  or a suitable smoothing hypothesis in addition to equal sweep counts.
* **Theorem 2.10** (implicit hypothesis). Uniformity uses a common upper bound on
  the Jacobi denominator in two dimensions, and an upper bound proportional to $h$
  for the scaling in (2.57).
* **Proposition 2.12** (reading). The optimum is for a common bound across the square
  grid family, as in Problem 2.16 and the footnote to the proposition.
* **Section 2.5.3** (reading). Strength excludes self edges and absent entries.
  The zero-importance branch empties the undecided class after assigning it to the fine
  class. Direct interpolation retains the full row sum printed in the source, including
  the diagonal. Its existence requires fine-row coverage for M-matrices.

## Not formalized

* The geometric approximation property on general two- and three-dimensional meshes,
  multilevel convergence, and full multigrid work and accuracy estimates are pending.
* Identification of the square stencil with the assembled matrix and completeness
  of its sine modes, the Neumann transfer kernel in (2.50), and the three-dimensional
  stencil are pending.
* AMG coverage repair, automatic multilevel construction with a stopping policy, and
  convergence estimates for algebraically smooth error are pending.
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

end MassToLoad
/-! ### Uniform scalar Jacobi estimates -/

section UniformScalarJacobi

open Filter Polynomial
open scoped Topology

/-- The scalar upper bound for $(1-t)t^{2k}$ on the Jacobi enclosure
$[-σ,1]$. At zero sweeps the bound is $1+σ$. -/
noncomputable def poissonJacobiScalarBound (σ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 + σ
  else max (1 / (2 * (k : ℝ) * Real.exp 1)) (σ ^ (2 * k) * (1 + σ))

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
      rw [← Real.exp_nat_mul] at h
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

/-! ### Algebraic multigrid -/

section AMGStrength

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest absolute off-diagonal entry in row $i$, with value zero when the
row has no off-diagonal entries. -/
noncomputable def amgOffDiagonalMax (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (insert 0 ((Finset.univ.erase i).image fun k => |A i k|)).max' (Finset.insert_nonempty _ _)

theorem amgOffDiagonalMax_nonneg (A : Matrix ι ι ℝ) (i : ι) :
    0 ≤ amgOffDiagonalMax A i :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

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
