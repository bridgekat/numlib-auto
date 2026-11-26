/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterEnergyNorms

/-! # Exact right triangular Oseen scaling in the fixed Stokes weights -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped Matrix MatrixOrder

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

set_option maxHeartbeats 3200000 in
-- Separate the two factorizations before normalizing the full block matrix.
/-- In the fixed viscous and mass weights the exact right Oseen operator
has identity velocity block. The pressure block is the scaled
divergence, scaled momentum inverse, scaled gradient, and scaled
completed pressure inverse in their actual multiplication order. -/
theorem pcdOuterOseen_right_scaled {F₀ F : Matrix n n ℝ} {P₀ P : Matrix m m ℝ}
    (hF₀ : F₀.PosDef) (hP₀ : P₀.PosDef) (hF : IsUnit F) (hP : IsUnit P)
    (B : Matrix m n ℝ) :
    let K := navierStokesSystemMatrix F B 0
    let M := navierStokesBlockTriangular F B P
    let W := pcdOuterResidualScaling F₀ P₀
    let D := Chapter03.stokesWhitenedDivergence F₀ B P₀
    let G := CFC.sqrt F₀ * F⁻¹ * CFC.sqrt F₀
    let R := CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀
    W * (K * M⁻¹) * W⁻¹ = fromBlocks 1 0 (D * G) (D * G * Dᵀ * R) := by
  intro K M W D G R
  let U := CFC.sqrt F₀
  let V := CFC.sqrt P₀
  let U₀ := U⁻¹
  let V₀ := V⁻¹
  obtain ⟨hU, _, _⟩ := pcdOuterSqrt_spec hF₀
  obtain ⟨hV, _, _⟩ := pcdOuterSqrt_spec hP₀
  obtain ⟨hU₀, hUt, _, _⟩ := pcdOuterInverseSqrt_spec hF₀
  obtain ⟨hV₀, hVt, _, _⟩ := pcdOuterInverseSqrt_spec hP₀
  have hUd := (isUnit_iff_isUnit_det _).mp hU
  have hVd := (isUnit_iff_isUnit_det _).mp hV
  have hUl : U₀ * U = 1 := nonsing_inv_mul U hUd
  have hUr : U * U₀ = 1 := mul_nonsing_inv U hUd
  have hUcancel (A : Matrix n n ℝ) : U₀ * (U * A) = A :=
    nonsing_inv_mul_cancel_left U A hUd
  have hVcancel (A : Matrix m m ℝ) : V₀ * (V * A) = A :=
    nonsing_inv_mul_cancel_left V A hVd
  have hDt : Dᵀ = U₀ * Bᵀ * V₀ := by
    change (V₀ * B * U₀)ᵀ = _
    rw [transpose_mul, transpose_mul, hUt, hVt, Matrix.mul_assoc]
  have hDG : D * G = V₀ * B * F⁻¹ * U := by
    change V₀ * B * U₀ * (U * F⁻¹ * U) = _
    simp only [Matrix.mul_assoc, hUcancel]
  have hDGDR : D * G * Dᵀ * R = V₀ * B * F⁻¹ * Bᵀ * P⁻¹ * V := by
    rw [hDG, hDt]
    change V₀ * B * F⁻¹ * U * (U₀ * Bᵀ * V₀) * (V * P⁻¹ * V) = _
    simp only [Matrix.mul_assoc, hVcancel]
    rw [← Matrix.mul_assoc U U₀, hUr, Matrix.one_mul]
  have hblock :
      K * M⁻¹ = fromBlocks 1 0 (B * F⁻¹) (B * F⁻¹ * Bᵀ * P⁻¹) := by
    simpa only [navierStokesSchurComplement, add_zero] using
      (navierStokes_rightPreconditioned_blockTriangular (C := (0 : Matrix m m ℝ))
        (B := B) hF hP)
  have huw : U₀⁻¹ = U := nonsing_inv_nonsing_inv U hUd
  have hvw : V₀⁻¹ = V := nonsing_inv_nonsing_inv V hVd
  rw [hblock]
  change fromBlocks U₀ 0 0 V₀ *
      fromBlocks 1 0 (B * F⁻¹) (B * F⁻¹ * Bᵀ * P⁻¹) *
      (fromBlocks U₀ 0 0 V₀)⁻¹ = _
  rw [inv_fromBlocks_diag_of_isUnit hU₀ hV₀]
  change fromBlocks U₀ 0 0 V₀ *
      fromBlocks 1 0 (B * F⁻¹) (B * F⁻¹ * Bᵀ * P⁻¹) *
      fromBlocks U₀⁻¹ 0 0 V₀⁻¹ = _
  rw [huw, hvw]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.mul_one, hUl]
  rw [hDGDR, hDG]
  simp only [Matrix.mul_assoc]

end
end ElmanSilvesterWathen.Chapter09
