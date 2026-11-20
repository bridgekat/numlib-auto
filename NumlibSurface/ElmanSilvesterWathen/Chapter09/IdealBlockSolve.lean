/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-!
# Exact ideal block solves

The ideal application uses the true velocity block. The selected
pressure approximation enters through its exact inverse. The PCD
and LSC realizations expand that application into their subsidiary solves.
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Section 9.3.1** of [elman2014finite]. The ideal block solve takes
the true velocity block and applies the selected pressure block by an
exact inverse on the discretization's pressure space. -/
def idealNavierStokesBlockSolve (F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (MS : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (navierStokesBlockTriangular F B MS)⁻¹

/-- The ideal preconditioner first solves the pressure equation and then
solves the velocity equation with the pressure contribution removed. -/
theorem idealNavierStokesBlockSolve_mulVec {F : Matrix n n ℝ} (hF : IsUnit F)
    (B : Matrix m n ℝ) {MS : Matrix m m ℝ} (hMS : IsUnit MS) (v : n → ℝ) (q : m → ℝ) :
    let p := -(MS⁻¹ *ᵥ q)
    idealNavierStokesBlockSolve F B MS *ᵥ Sum.elim v q =
      Sum.elim (F⁻¹ *ᵥ (v - Bᵀ *ᵥ p)) p := by
  dsimp only
  rw [idealNavierStokesBlockSolve, inv_fromBlocks_upper Bᵀ hF hMS.neg,
    nonsing_inv_neg_eq_neg, Matrix.mul_neg, neg_neg, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, neg_mulVec,
    Matrix.mulVec_neg, sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- With PCD the ideal pressure solve applies the two exact subsidiary
solves and the pressure convection–diffusion matrix multiplication. -/
theorem idealNavierStokesPCD_mulVec {F : Matrix n n ℝ} (hF : IsUnit F) (B : Matrix m n ℝ)
    {Q Fp Ap : Matrix m m ℝ} (hQ : IsUnit Q) (hFp : IsUnit Fp) (hAp : IsUnit Ap)
    (v : n → ℝ) (q : m → ℝ) :
    let p := -(Ap⁻¹ *ᵥ (Fp *ᵥ (Q⁻¹ *ᵥ q)))
    idealNavierStokesBlockSolve F B (pressureConvectionDiffusionPreconditioner Q Fp Ap) *ᵥ
        Sum.elim v q =
      Sum.elim (F⁻¹ *ᵥ (v - Bᵀ *ᵥ p)) p := by
  have hMS : IsUnit (pressureConvectionDiffusionPreconditioner Q Fp Ap) :=
    (hQ.mul (Matrix.isUnit_nonsing_inv_iff.mpr hFp)).mul hAp
  rw [idealNavierStokesBlockSolve_mulVec hF B hMS,
    pressureConvectionDiffusionPreconditioner_inv _ _ _ hQ hFp hAp]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- With LSC the ideal pressure solve uses two exact inverse applications
of the same pressure Laplacian. -/
theorem idealNavierStokesLSC_mulVec {F : Matrix n n ℝ} (hF : IsUnit F) (T : Matrix n n ℝ)
    (B : Matrix m n ℝ) (hG : IsUnit (pressureDivergenceLaplacian T B))
    (hH : IsUnit (pressureCommutatorCompressed T F B))
    (v : n → ℝ) (q : m → ℝ) :
    let G := pressureDivergenceLaplacian T B
    let H := pressureCommutatorCompressed T F B
    let p := -(G⁻¹ *ᵥ (H *ᵥ (G⁻¹ *ᵥ q)))
    idealNavierStokesBlockSolve F B (leastSquaresCommutatorPreconditioner T F B) *ᵥ Sum.elim v q =
      Sum.elim (F⁻¹ *ᵥ (v - Bᵀ *ᵥ p)) p := by
  have hMS : IsUnit (leastSquaresCommutatorPreconditioner T F B) :=
    (hG.mul (Matrix.isUnit_nonsing_inv_iff.mpr hH)).mul hG
  rw [idealNavierStokesBlockSolve_mulVec hF B hMS,
    leastSquaresCommutatorPreconditioner_inv T F B hG hH]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end
end ElmanSilvesterWathen.Chapter09
