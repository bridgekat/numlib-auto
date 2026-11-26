/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Kronecker.Spectral
import Numlib.LinearAlgebra.Matrix.SchurComplement
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareGeometricApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareStreamlineLevels

/-! # Norm and skew estimates for the physical square convection perturbation -/

open Matrix MeasureTheory SobolevMultiIndex Set
open scoped InnerProductSpace Kronecker Matrix.Norms.L2Operator

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "N[" m "," l "]" => poissonSquareLevel m l
local notation "G" => rectangularCavity 1 1
local notation "L" => Matrix.toEuclideanLin
local notation "A[" m "," l "]" => poissonSquareLevelMatrix m l

private theorem matrix_one_l2_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)

private theorem intervalNormalizedMass_l2_le (n : ℕ) :
    ‖symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)‖ ≤ 1 := by
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  have hM : M.PosDef := posDef_symmTridiagonalToeplitz n (by norm_num)
  have hD : 1 - M = (1 / 6 : ℝ) • symmTridiagonalToeplitz n (-1) 2 := by
    ext i j
    simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      symmTridiagonalToeplitz_apply]
    split_ifs <;> norm_num
  have hdm : (1 - M).PosSemidef := by
    rw [hD]
    exact (posDef_symmTridiagonalToeplitz_neg_one_two n).posSemidef.smul (by norm_num)
  exact (l2_opNorm_le_of_posSemidef_of_posSemidef_sub hM.posSemidef hdm).trans matrix_one_l2_le

private theorem intervalDiffusion_l2_le (n : ℕ) :
    ‖symmTridiagonalToeplitz n (-1 : ℝ) 2‖ ≤ 4 := by
  cases n with
  | zero =>
    rw [Subsingleton.elim (symmTridiagonalToeplitz 0 (-1 : ℝ) 2) 0, norm_zero]
    norm_num
  | succ n =>
    rw [l2_opNorm_symmTridiagonalToeplitz_neg_one_two (Nat.succ_pos _)]
    let t := Real.cos (Real.pi / (2 * ((n.succ : ℝ) + 1)))
    change 4 * t ^ 2 ≤ 4
    have h := (sq_le_sq₀ (abs_nonneg t) zero_le_one).2 (Real.abs_cos_le_one _)
    rw [sq_abs, one_pow] at h
    linarith

/-- The physical square stiffness matrices are positive definite. -/
theorem squarePerturbation_stiffness_posDef (m l : ℕ) : A[m,l].PosDef := by
  rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
  exact poissonSquareQ1Stencil_posDef _

private theorem squareStiffness_l2_le (m l : ℕ) : ‖A[m,l]‖ ≤ 8 := by
  let n := poissonSquareLevelSize m l
  let D := symmTridiagonalToeplitz n (-1 : ℝ) 2
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
  change ‖D ⊗ₖ M + M ⊗ₖ D‖ ≤ 8
  have hD : ‖D‖ ≤ 4 := intervalDiffusion_l2_le n
  have hM : ‖M‖ ≤ 1 := intervalNormalizedMass_l2_le n
  have hp : ‖D‖ * ‖M‖ ≤ 4 := by
    simpa only [mul_one] using mul_le_mul hD hM (norm_nonneg M) (by norm_num : (0 : ℝ) ≤ 4)
  refine (norm_add_le _ _).trans ?_
  rw [l2_opNorm_kronecker, l2_opNorm_kronecker, mul_comm ‖M‖ ‖D‖]
  linarith

/-- A nodal vector has gradient energy at most three times its
Euclidean coefficient norm, uniformly over the dyadic hierarchy. -/
theorem squarePerturbation_energy_le (m l : ℕ) (x : EuclideanSpace ℝ N[m,l]) :
    energyNorm (L A[m,l]) x ≤ 3 * ‖x‖ := by
  have h := (squarePerturbation_stiffness_posDef m l).isSymmetricCoercive_toEuclideanLin
  have hnorm := (norm_toEuclideanLin_apply_le A[m,l] x).trans
    (mul_le_mul_of_nonneg_right (squareStiffness_l2_le m l) (norm_nonneg x))
  have hi := (real_inner_le_norm (L A[m,l] x) x).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))
  apply le_of_sq_le_sq _ (by positivity)
  rw [h.energyNorm_sq, mul_pow]
  change ⟪L A[m,l] x, x⟫_ℝ ≤ _
  nlinarith [sq_nonneg ‖x‖]

private theorem assembledSquareMass_l2_le (n : ℕ) (h : ℝ) :
    ‖poissonSquareQ1AssembledMass n h‖ ≤ h ^ 2 := by
  rw [poissonSquareQ1AssembledMass_eq, norm_smul, Real.norm_of_nonneg (sq_nonneg h),
    l2_opNorm_kronecker]
  have hm := intervalNormalizedMass_l2_le n
  convert mul_le_mul_of_nonneg_left
    (mul_le_mul hm hm (norm_nonneg _) zero_le_one) (sq_nonneg h) using 1
  simp

/-- Reconstruct the homogeneous square finite-element function from its free coefficients. -/
def squareCoefficientFunction (m l : ℕ) (x : EuclideanSpace ℝ N[m,l]) :
    SobolevEuclidean 2 1 2 G := ∑ i, x i • (poissonSquareLevelBasis m l i).val

/-- The reconstructed coefficient function is in the physical free space. -/
theorem squareCoefficientFunction_mem (m l : ℕ) (x : EuclideanSpace ℝ N[m,l]) :
    squareCoefficientFunction m l x ∈ poissonSquareLevelSpace m l :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (poissonSquareLevelBasis m l i).property

private theorem inner_square_coefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪L K x, y⟫_ℝ = WithLp.ofLp y ⬝ᵥ (K *ᵥ WithLp.ofLp x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin, star_trivial]

private theorem squareCoefficientFunction_energy (m l : ℕ) (x : EuclideanSpace ℝ N[m,l]) :
    gradNorm (squareCoefficientFunction m l x) = energyNorm (L A[m,l]) x := by
  have h := (squarePerturbation_stiffness_posDef m l).isSymmetricCoercive_toEuclideanLin
  apply (sq_eq_sq₀ (gradNorm_nonneg _) (energyNorm_nonneg _ _)).mp
  rw [h.energyNorm_sq]
  change gradNorm (squareCoefficientFunction m l x) ^ 2 = ⟪L A[m,l] x, x⟫_ℝ
  rw [inner_square_coefficients, ← poissonSquareLevelBasis_stiffness,
    poissonStiffness_bilinear, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  rfl

/-- Reference stiffness energy is the physical gradient norm of the square finite-element
function represented by the coefficient vector. -/
theorem squarePerturbation_energy_eq_gradient (m l : ℕ) (x : EuclideanSpace ℝ N[m,l]) :
    energyNorm (L A[m,l]) x =
      gradNorm (∑ i, x i • (poissonSquareLevelBasis m l i).val) :=
  (squareCoefficientFunction_energy m l x).symm

/-- The physical volume norm is bounded by the cell width times the coefficient norm. -/
theorem squareCoefficientFunction_volume (m l : ℕ) (x : EuclideanSpace ℝ N[m,l]) :
    ‖poissonVolumeValue (squareCoefficientFunction m l x)‖ ≤
      poissonSquareLevelWidth m l 1 * ‖x‖ := by
  let h := poissonSquareLevelWidth m l 1
  let M := poissonSquareQ1AssembledMass (poissonSquareLevelSize m l) h
  have hm := (norm_toEuclideanLin_apply_le M x).trans
    (mul_le_mul_of_nonneg_right (assembledSquareMass_l2_le _ h) (norm_nonneg x))
  have hi := (real_inner_le_norm (L M x) x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg x))
  rw [inner_square_coefficients] at hi
  change WithLp.ofLp x ⬝ᵥ (poissonSquareQ1AssembledMass (poissonSquareLevelSize m l)
    (poissonSquareLevelWidth m l 1) *ᵥ WithLp.ofLp x) ≤ _ at hi
  rw [← poissonSquareLevelBasis_mass, poissonMassMatrix_quadratic] at hi
  apply le_of_sq_le_sq _ (mul_nonneg (poissonSquareLevelWidth_pos m l).le (norm_nonneg x))
  rw [mul_pow]
  change ‖poissonVolumeValue (squareCoefficientFunction m l x)‖ ^ 2 ≤ h ^ 2 * ‖x‖ ^ 2
  change ‖poissonVolumeValue (squareCoefficientFunction m l x)‖ ^ 2 ≤ _ at hi
  simpa only [pow_two, mul_assoc] using hi

/-- The convection matrix in the physical bilinear basis on a square
level. It is the zero-diffusion, zero-stabilization assembly. -/
def squarePerturbationWindMatrix (m l : ℕ) (speed : ℝ) : Matrix N[m,l] N[m,l] ℝ :=
  squareStreamlineLevelMatrix m l 0 speed 0

/-- The physical Galerkin operator is the sum of scaled stiffness and
the convection perturbation. -/
theorem squarePerturbation_matrix_split (m l : ℕ) (ε speed : ℝ) :
    squareStreamlineLevelMatrix m l ε speed 0 =
      ε • A[m,l] + squarePerturbationWindMatrix m l speed := by
  simp only [squarePerturbationWindMatrix, squareStreamlineLevelMatrix, poissonSquareLevelMatrix,
    poissonSquareQ1AssembledStiffness_eq, zero_smul, zero_add]

/-- The physical horizontal convection matrix is skew-symmetric. -/
theorem squarePerturbationWindMatrix_transpose (m l : ℕ) (speed : ℝ) :
    (squarePerturbationWindMatrix m l speed)ᵀ =
      -squarePerturbationWindMatrix m l speed := by
  let n := poissonSquareLevelSize m l
  let h := poissonSquareLevelWidth m l 1
  let C := tridiagonalToeplitz n (-1 / 2) 0 (1 / 2)
  let M := tridiagonalToeplitz n (h / 6) (2 * h / 3) (h / 6)
  have hc : Cᵀ = -C := by
    simp only [C, tridiagonalToeplitz_transpose, neg_tridiagonalToeplitz, neg_div,
      neg_neg, neg_zero]
  have hm : Mᵀ = M := tridiagonalToeplitz_transpose _ _ _ _
  have he : squarePerturbationWindMatrix m l speed = speed • (C ⊗ₖ M) := by
    simp only [squarePerturbationWindMatrix, squareStreamlineLevelMatrix, squareQ1TransportStencil,
      n, h, C, M, planeVector_zero_coord, planeVector_one_coord, zero_smul, zero_mul, add_zero,
      zero_add]
  rw [he, transpose_smul, ← Matrix.kroneckerMap_transpose, hc, hm, ← smul_neg]
  congr 1
  ext i j
  simp [Matrix.kroneckerMap_apply]

/-- The actual convection form assembled on the square's free (Q_1) nodes. -/
def squareVariationalWindMatrix (m l : ℕ)
    (W : Lp (FlowSpace 2) ⊤ (volume.restrict (G : Set (FlowSpace 2)))) : Matrix N[m,l] N[m,l] ℝ :=
  (convectionForm G W).gramMatrix (fun i => (poissonSquareLevelBasis m l i).val)

/-- The weak convection bilinear form equals its coefficient-space pairing. -/
theorem squareVariationalWindMatrix_pairing (m l : ℕ)
    (W : Lp (FlowSpace 2) ⊤ (volume.restrict (G : Set (FlowSpace 2))))
    (x y : EuclideanSpace ℝ N[m,l]) :
    ⟪L (squareVariationalWindMatrix m l W) x, y⟫_ℝ =
      convectionForm G W (squareCoefficientFunction m l x) (squareCoefficientFunction m l y) := by
  rw [inner_square_coefficients, squareVariationalWindMatrix,
    SesqForm.dotProduct_gramMatrix_mulVec_real]
  rfl

set_option maxHeartbeats 1200000 in
-- Elaborate the weak convection pairing after transport to the square nodal basis.
/-- The Euclidean norm of the convection load is bounded using the physical
assembled mass matrix. No derivatives of the wind enter the bound. -/
theorem squareVariationalWindMatrix_l2_le (m l : ℕ)
    (W : Lp (FlowSpace 2) ⊤ (volume.restrict (G : Set (FlowSpace 2))))
    (x : EuclideanSpace ℝ N[m,l]) :
    ‖L (squareVariationalWindMatrix m l W) x‖ ≤
      (‖W‖ * poissonSquareLevelWidth m l 1) * energyNorm (L A[m,l]) x := by
  let h := poissonSquareLevelWidth m l 1
  let y := L (squareVariationalWindMatrix m l W) x
  have he := abs_convectionForm_le G W (squareCoefficientFunction m l x)
    (squareCoefficientFunction m l y)
  rw [← squareVariationalWindMatrix_pairing m l W, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),
    squareCoefficientFunction_energy] at he
  have hn := (he.trans (mul_le_mul
    le_rfl
    (squareCoefficientFunction_volume m l y) (norm_nonneg _)
      (mul_nonneg (norm_nonneg W) (energyNorm_nonneg _ _))))
  by_cases hy : ‖y‖ = 0
  · rw [show L (squareVariationalWindMatrix m l W) x = y from rfl, hy]
    exact mul_nonneg (mul_nonneg (norm_nonneg W) (poissonSquareLevelWidth_pos m l).le)
      (energyNorm_nonneg _ _)
  · apply le_of_mul_le_mul_right (_ : ‖y‖ * ‖y‖ ≤ _ * ‖y‖)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))
    calc
      _ ≤ (‖W‖ * energyNorm (L A[m,l]) x) * (h * ‖y‖) := by
        simpa only [pow_two, y] using hn
      _ = _ := by ring


/-- The constant horizontal stencil is the variational assembly for the
corresponding constant wind. -/
theorem squarePerturbationWindMatrix_eq_variational (m l : ℕ) (speed : ℝ) :
    squarePerturbationWindMatrix m l speed =
      squareVariationalWindMatrix m l (constantTransportWind G (planeVector speed 0)) := by
  rw [squarePerturbationWindMatrix, squareStreamlineLevelMatrix_gram]
  ext i j
  simp only [squareVariationalWindMatrix, SesqForm.gramMatrix_apply, uniformStreamlineForm_apply,
    convectionDiffusionForm_apply, zero_mul, zero_add, add_zero]

/-- In the physical coefficient norm the constant horizontal convection load
is at most `|s| h` times the gradient energy of its trial function. -/
theorem squarePerturbationWindMatrix_l2_le (m l : ℕ) (speed : ℝ)
    (x : EuclideanSpace ℝ N[m,l]) :
    ‖L (squarePerturbationWindMatrix m l speed) x‖ ≤
      (|speed| * poissonSquareLevelWidth m l 1) * energyNorm (L A[m,l]) x := by
  let W := constantTransportWind G (planeVector speed 0)
  let : IsFiniteMeasure (volume.restrict (G : Set (FlowSpace 2))) :=
    isFiniteMeasure_restrict.mpr
      ((rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded.measure_lt_top.ne)
  have hw : ‖W‖ ≤ |speed| := by
    have hW : ∀ᵐ z ∂volume.restrict (G : Set (FlowSpace 2)), ‖W z‖ ≤ |speed| :=
      (MemLp.coeFn_toLp (memLp_top_const (planeVector speed 0))).mono fun z hz => by
        change W z = planeVector speed 0 at hz
        rw [hz]
        simp [planeVector, norm_smul, Real.norm_eq_abs, PiLp.norm_single]
    simpa using Lp.norm_le_of_ae_bound (abs_nonneg speed) hW
  rw [squarePerturbationWindMatrix_eq_variational]
  exact (squareVariationalWindMatrix_l2_le m l W x).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (poissonSquareLevelWidth_pos m l).le)
      (energyNorm_nonneg _ _))

end

end ElmanSilvesterWathen.Chapter07
