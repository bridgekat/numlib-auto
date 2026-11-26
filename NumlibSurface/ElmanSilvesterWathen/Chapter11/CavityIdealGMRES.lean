/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.SpectralNorm
import Numlib.Eigen.NumericalRange
import Numlib.LinearAlgebra.Matrix.Cholesky
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityInexactGMRES
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityStripMesh

/-!
# Cavity ideal right preconditioning in a block residual norm

Shearing the momentum residual by the heat residual accounts for the
buoyancy term in (11.30). In inverse-block energy coordinates the remaining
velocity-to-pressure correction has operator norm at most one quarter.

## Deviations from the source

* **Sections 9.4 and 11.3** (reading). The uniform estimate uses an exact
  Schur reference and mesh-dependent residual coordinates. The solve-error
  estimate concerns fixed linear applications to a frozen linear system.
-/

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator Polynomial InnerProductSpace

namespace ElmanSilvesterWathen.Chapter11

noncomputable section

section Algebra

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
variable [DecidableEq v] [DecidableEq p] [DecidableEq t]

local notation "Idx" => (v ⊕ p) ⊕ t

private theorem l2Matrix_one_le {i : Type*} [Fintype i] [DecidableEq i] :
    ‖(1 : Matrix i i ℝ)‖ ≤ 1 := by
  rw [cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem isUnit_cavityUpper {i j : Type*} [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] {A : Matrix i i ℝ} {D : Matrix j j ℝ}
    (C : Matrix i j ℝ) (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (fromBlocks A C 0 D) := by
  rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
  exact ((isUnit_iff_isUnit_det _).mp hA).mul ((isUnit_iff_isUnit_det _).mp hD)

private theorem inverseGram_congruence {i : Type*} [Fintype i] [DecidableEq i]
    {S Q : Matrix i i ℝ} (hS : IsUnit S) (hQ : IsUnit Q) (hGram : Qᵀ * Q = S⁻¹) :
    Q * S * Qᵀ = 1 := by
  have hdet := (isUnit_iff_isUnit_det _).mp hQ
  calc
    Q * S * Qᵀ = Q * S * Qᵀ * Q * Q⁻¹ := (mul_nonsing_inv_cancel_right _ _ hdet).symm
    _ = Q * (S * (Qᵀ * Q)) * Q⁻¹ := by noncomm_ring
    _ = 1 := by rw [hGram, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), mul_one,
      mul_nonsing_inv _ hdet]

private theorem exists_transpose_mul_eq_of_posDef {i : Type*} [Fintype i] [DecidableEq i]
    {S : Matrix i i ℝ} (hS : S.PosDef) : ∃ Q : Matrix i i ℝ, IsUnit Q ∧ Qᵀ * Q = S := by
  let e := Fintype.equivFin i
  let f := reindexAlgEquiv ℝ ℝ e
  have hSf : (f S).PosDef := hS.submatrix e.symm.injective
  obtain ⟨R, hR, hRG⟩ := posDef_iff_exists_isUnit_conjTranspose_mul_self.mp hSf
  rw [conjTranspose_eq_transpose_of_trivial] at hRG
  refine ⟨f.symm R, hR.map f.symm, ?_⟩
  have htr : (f.symm R)ᵀ = f.symm Rᵀ := transpose_reindex e.symm e.symm R
  rw [htr, ← map_mul, hRG, AlgEquiv.symm_apply_apply]

/-- The residual change of coordinates used for ideal right preconditioning.
The velocity coordinate first adds the exact thermal buoyancy load. The
factors are square roots in the sense of Gram matrices of the inverse blocks. -/
def boussinesqShearedResidualCoordinates (V : Matrix v v ℝ) (Q : Matrix p p ℝ)
    (T : Matrix t t ℝ) (U : Matrix v t ℝ) (H : Matrix t t ℝ) :
    Matrix Idx Idx ℝ :=
  fromBlocks (fromBlocks V 0 0 ((1 / 4 : ℝ) • Q)) (fromRows (V * U * H⁻¹) 0) 0 T

omit [DecidableEq v] [DecidableEq p] in
/-- On coefficient vectors the coordinate change adds the physical
heat correction before taking the three inverse-energy factors. -/
theorem boussinesqShearedResidualCoordinates_mulVec (V : Matrix v v ℝ)
    (Q : Matrix p p ℝ) (T : Matrix t t ℝ) (U : Matrix v t ℝ) (H : Matrix t t ℝ)
    (u : v → ℝ) (r : p → ℝ) (θ : t → ℝ) :
    boussinesqShearedResidualCoordinates V Q T U H *ᵥ Sum.elim (Sum.elim u r) θ =
      Sum.elim (Sum.elim (V *ᵥ (u + U *ᵥ (H⁻¹ *ᵥ θ))) ((1 / 4 : ℝ) • (Q *ᵥ r))) (T *ᵥ θ) := by
  simp only [boussinesqShearedResidualCoordinates, fromBlocks_mulVec, fromRows_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero, smul_mulVec]
  ext i
  rcases i with (i | i) | i <;> simp [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]

/-- The right-preconditioned operator expressed in the supplied residual
coordinates. Its Euclidean residual is the original residual measured
after applying the coordinate change. -/
def boussinesqScaledRightMatrix {i : Type*} [Fintype i] [DecidableEq i]
    (K Y W : Matrix i i ℝ) : Matrix i i ℝ :=
  W * (K * Y) * W⁻¹

private theorem norm_pressure_row_le_quarter (J : Matrix p v ℝ) (hJ : ‖J‖ ≤ 1) :
    ‖(fromBlocks (fromBlocks 0 0 ((1 / 4 : ℝ) • J) 0) 0 0 0 : Matrix Idx Idx ℝ)‖ ≤ 1 / 4 := by
  have hscaled : ‖(1 / 4 : ℝ) • J‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact (mul_le_mul_of_nonneg_left hJ (by norm_num)).trans_eq (mul_one _)
  have hsmall : ‖(fromBlocks 0 0 ((1 / 4 : ℝ) • J) 0 : Matrix (v ⊕ p) (v ⊕ p) ℝ)‖ ≤ 1 / 4 := by
    refine (l2_opNorm_fromBlocks_le (μ := 0) (γ := 1 / 4) (δ := 0)
      (by simp) (by simp) hscaled (by simp)).trans_eq ?_
    rw [show (0 - 0) ^ 2 + 4 * (1 / 4) ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  refine (l2_opNorm_fromBlocks_le (μ := 1 / 4) (γ := 0) (δ := 0)
    hsmall (by simp) (by simp) (by simp)).trans_eq ?_
  rw [show (1 / 4 - 0) ^ 2 + 4 * 0 ^ 2 = (1 / 4 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

set_option maxHeartbeats 750000 in
-- The shear and its intertwining relation use three different coefficient spaces.
/-- With positive definite velocity, Schur, and heat blocks, the ideal
right-preconditioned system is within one quarter of the identity in
the sheared inverse-block residual coordinates. -/
theorem boussinesq_ideal_scaledRight_norm (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (U : Matrix v t ℝ) (H : Matrix t t ℝ)
    (hF : F.PosDef) (hS : (boussinesqSchur F B).PosDef) (hH : H.PosDef) :
    ∃ V : Matrix v v ℝ, ∃ Q : Matrix p p ℝ, ∃ T : Matrix t t ℝ,
      Vᵀ * V = F⁻¹ ∧ Qᵀ * Q = (boussinesqSchur F B)⁻¹ ∧ Tᵀ * T = H⁻¹ ∧
      let W := boussinesqShearedResidualCoordinates V Q T U H
      IsUnit W ∧
        ‖1 - boussinesqScaledRightMatrix (boussinesqSystemMatrix F B U H)
          (equation_11_30 F B U H)⁻¹ W‖ ≤ 1 / 4 := by
  obtain ⟨V, hV, hVG⟩ := exists_transpose_mul_eq_of_posDef hF.inv
  obtain ⟨Q, hQ, hQG⟩ := exists_transpose_mul_eq_of_posDef hS.inv
  obtain ⟨T, hT, hTG⟩ := exists_transpose_mul_eq_of_posDef hH.inv
  let W := boussinesqShearedResidualCoordinates V Q T U H
  let J := Q * B * Vᵀ
  let Δ : Matrix Idx Idx ℝ := fromBlocks (fromBlocks 0 0 ((1 / 4 : ℝ) • J) 0) 0 0 0
  have hW : IsUnit W := by
    have hscaled : IsUnit ((1 / 4 : ℝ) • Q) := by
      rw [Algebra.smul_def]
      exact (IsUnit.map _ (isUnit_iff_ne_zero.mpr (by norm_num : (1 / 4 : ℝ) ≠ 0))).mul hQ
    exact isUnit_cavityUpper _ (isUnit_cavityUpper _ hV hscaled) hT
  have hJJ : J * Jᵀ = 1 := by
    dsimp only [J]
    simp only [transpose_mul, transpose_transpose]
    calc
      _ = Q * (B * (Vᵀ * V) * Bᵀ) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVG, ← boussinesqSchur, inverseGram_congruence hS.isUnit hQ hQG]
  have hJn : ‖J‖ ≤ 1 := by
    have hJc : Jᵀᴴ * Jᵀ = 1 := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hJJ
    have h := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hJc
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using h
  have hInter : Δ * W = W * boussinesqPressureCorrection F B U H := by
    simp only [Δ, W, boussinesqShearedResidualCoordinates, boussinesqPressureCorrection,
      fromBlocks_multiply, fromBlocks_mul_fromRows, zero_add, add_zero,
      Matrix.zero_mul, Matrix.mul_zero, smul_mul]
    have hJv : J * V = Q * (B * F⁻¹) := by
      dsimp only [J]
      rw [Matrix.mul_assoc (Q * B), hVG, Matrix.mul_assoc]
    have hJu : J * (V * U * H⁻¹) = Q * (B * F⁻¹ * U * H⁻¹) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJv]
      simp only [Matrix.mul_assoc]
    rw [hJv, hJu]
  have hconj :
      boussinesqScaledRightMatrix (boussinesqSystemMatrix F B U H)
        (equation_11_30 F B U H)⁻¹ W = 1 + Δ := by
    have hdet := (isUnit_iff_isUnit_det _).mp hW
    rw [boussinesqScaledRightMatrix, boussinesq_ideal_rightPreconditioned F B U H
      hF.isUnit hS.isUnit hH.isUnit, mul_add, mul_one, ← hInter, add_mul,
      mul_nonsing_inv _ hdet, mul_nonsing_inv_cancel_right _ _ hdet]
  refine ⟨V, Q, T, hVG, hQG, hTG, hW, ?_⟩
  rw [hconj, show (1 : Matrix Idx Idx ℝ) - (1 + Δ) = -Δ by abel, norm_neg]
  exact norm_pressure_row_le_quarter J hJn

end Algebra

section Rates

variable {i : Type*} [Fintype i] [DecidableEq i]

/-- A norm bound around the identity encloses the complex field of values
in the same closed disk. This applies in particular after the residual
coordinate change. -/
theorem boussinesq_scaledRight_numericalRange {A : Matrix i i ℝ} {q : ℝ}
    (hA : ‖1 - A‖ ≤ q) {z : ℂ}
    (hz : z ∈ (toEuclideanLin (complexify A)).numericalRange) : ‖z - 1‖ ≤ q := by
  rcases LinearMap.mem_numericalRange.mp hz with ⟨x, hx, rfl⟩
  have hden : inner ℂ x x ≠ 0 := inner_self_ne_zero.mpr hx
  have hAn : ‖complexify A - 1‖ ≤ q := by
    rw [← complexify_one, ← complexify_sub, l2_opNorm_complexify, norm_sub_rev]
    exact hA
  have hmx : ‖toEuclideanLin (complexify A - 1) x‖ ≤ q * ‖x‖ :=
    (l2_opNorm_mulVec (complexify A - 1) x).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
  have hfrac :
      inner ℂ x (toEuclideanLin (complexify A) x) / inner ℂ x x - 1 =
        inner ℂ x (toEuclideanLin (complexify A - 1) x) / inner ℂ x x := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, inner_sub_right, sub_div,
      div_self hden]
  rw [hfrac, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hden)).mpr
  calc
    _ ≤ ‖x‖ * ‖toEuclideanLin (complexify A - 1) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (q * ‖x‖) := mul_le_mul_of_nonneg_left hmx (norm_nonneg _)
    _ = _ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      ring

set_option maxHeartbeats 750000 in
-- Multiplication of all three assembled factors takes place before conjugation.
/-- A fixed linear inexact application whose transformed preconditioner
residual has norm at most one fifth gives a contraction by one half
around the identity in the same coordinates. -/
theorem boussinesq_scaledRight_inexact_norm (K P Y W : Matrix i i ℝ)
    (hP : IsUnit P) (hW : IsUnit W)
    (hA : ‖1 - boussinesqScaledRightMatrix K P⁻¹ W‖ ≤ 1 / 4)
    (hY : ‖1 - W * (P * Y) * W⁻¹‖ ≤ 1 / 5) :
    ‖1 - boussinesqScaledRightMatrix K Y W‖ ≤ 1 / 2 := by
  let A := boussinesqScaledRightMatrix K P⁻¹ W
  let C := W * (P * Y) * W⁻¹
  let e := (similarityAlgEquiv W hW).symm
  have he (L : Matrix i i ℝ) : e L = W * L * W⁻¹ := similarityAlgEquiv_symm_apply W hW L
  have hprod : boussinesqScaledRightMatrix K Y W = A * C := by
    have hcancel : K * Y = (K * P⁻¹) * (P * Y) := by
      rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hP)]
    calc
      boussinesqScaledRightMatrix K Y W = e (K * Y) := (he _).symm
      _ = e ((K * P⁻¹) * (P * Y)) := congrArg e hcancel
      _ = e (K * P⁻¹) * e (P * Y) := map_mul e _ _
      _ = A * C := congrArg₂ (· * ·) (he (K * P⁻¹)) (he (P * Y))
  have hAn : ‖A‖ ≤ 5 / 4 := by
    calc
      ‖A‖ = ‖1 - (1 - A)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(1 : Matrix i i ℝ)‖ + ‖1 - A‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 4 := add_le_add l2Matrix_one_le hA
      _ = 5 / 4 := by norm_num
  rw [hprod, show (1 : Matrix i i ℝ) - A * C = (1 - A) + A * (1 - C) by noncomm_ring]
  calc
    _ ≤ ‖1 - A‖ + ‖A * (1 - C)‖ := norm_add_le _ _
    _ ≤ ‖1 - A‖ + ‖A‖ * ‖1 - C‖ := add_le_add le_rfl (l2_opNorm_mul _ _)
    _ ≤ 1 / 4 + (5 / 4) * (1 / 5) :=
      add_le_add hA (mul_le_mul hAn hY (norm_nonneg _) (by norm_num))
    _ = _ := by norm_num

private theorem norm_one_sub_pow_le (A : Matrix i i ℝ) {q : ℝ}
    (hA : ‖1 - A‖ ≤ q) (m : ℕ) : ‖(1 - A) ^ m‖ ≤ q ^ m := by
  cases m with
  | zero => simpa only [pow_zero] using (l2Matrix_one_le (i := i))
  | succ m =>
    exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)

private theorem norm_residual_le_of_matrix_contraction (A : Matrix i i ℝ) {q : ℝ}
    (hA : ‖1 - A‖ ≤ q) (b x₀ x : EuclideanSpace ℝ i) (m : ℕ)
    (hx : Krylov.IsMinResidualIterate (toEuclideanLin A) b x₀ m x) :
    ‖b - toEuclideanLin A x‖ ≤ q ^ m * ‖b - toEuclideanLin A x₀‖ := by
  let p : ℝ[X] := (1 - X) ^ m
  have hpd : p.degree ≤ m := natDegree_le_iff_degree_le.mp (by
    dsimp only [p]
    rw [natDegree_pow]
    have hbase : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    simpa only [mul_one] using Nat.mul_le_mul_left m hbase)
  have hp₀ : p.eval 0 = 1 := by simp [p]
  have hpa : aeval A p = (1 - A) ^ m := by simp [p]
  let r := b - toEuclideanLin A x₀
  have hmv : ‖toEuclideanLin (aeval A p) r‖ ≤ q ^ m * ‖r‖ :=
    (l2_opNorm_mulVec (aeval A p) r).trans
      (mul_le_mul_of_nonneg_right (by rw [hpa]; exact norm_one_sub_pow_le A hA m) (norm_nonneg _))
  rw [toEuclideanLin_aeval] at hmv
  exact (hx.norm_residual_le_norm_aeval p hpd hp₀).trans hmv

/-- GMRES on the scaled right system minimizes the norm of the physical
residual after applying `W`. The physical iterate is obtained by applying
`Y W⁻¹` to the computed iterate. -/
theorem boussinesq_scaledRight_gmres (K Y W : Matrix i i ℝ) {q : ℝ}
    (hA : ‖1 - boussinesqScaledRightMatrix K Y W‖ ≤ q)
    (b z₀ z : EuclideanSpace ℝ i) (m : ℕ)
    (hz : Krylov.IsMinResidualIterate (toEuclideanLin (boussinesqScaledRightMatrix K Y W))
      (toEuclideanLin W b) z₀ m z) :
    let r (x : EuclideanSpace ℝ i) :=
      b - toEuclideanLin K (toEuclideanLin Y (toEuclideanLin W⁻¹ x))
    ‖toEuclideanLin W (r z)‖ ≤ q ^ m * ‖toEuclideanLin W (r z₀)‖ := by
  intro r
  have hh (x : EuclideanSpace ℝ i) :
      toEuclideanLin W (r x) =
        toEuclideanLin W b - toEuclideanLin (boussinesqScaledRightMatrix K Y W) x := by
    simp only [r, map_sub, boussinesqScaledRightMatrix, toEuclideanLin_mul_apply]
  rw [hh, hh]
  exact norm_residual_le_of_matrix_contraction _ hA _ _ _ m hz

set_option maxHeartbeats 750000 in
-- Compare a polynomial of the Euclidean operator with the same polynomial of its conjugate.
/-- For Euclidean GMRES on the original right system the same polynomial
gives a separate bound with the coefficient condition factor of `W`. -/
theorem boussinesq_euclideanRight_gmres (K Y W : Matrix i i ℝ) {q : ℝ}
    (hW : IsUnit W) (hA : ‖1 - boussinesqScaledRightMatrix K Y W‖ ≤ q)
    (b y₀ y : EuclideanSpace ℝ i) (m : ℕ)
    (hy : Krylov.IsMinResidualIterate (toEuclideanLin (K * Y)) b y₀ m y) :
    ‖b - toEuclideanLin K (toEuclideanLin Y y)‖ ≤
      (‖W⁻¹‖ * ‖W‖) * q ^ m * ‖b - toEuclideanLin K (toEuclideanLin Y y₀)‖ := by
  let A := K * Y
  let A' := boussinesqScaledRightMatrix K Y W
  let e := similarityAlgEquiv W hW
  have he : e A' = A := by
    rw [← (show e.symm A = A' from similarityAlgEquiv_symm_apply W hW A),
      AlgEquiv.apply_symm_apply]
  let p : ℝ[X] := (1 - X) ^ m
  have hp : p.degree ≤ m := natDegree_le_iff_degree_le.mp (by
    dsimp only [p]
    rw [natDegree_pow]
    have hbase : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    simpa only [mul_one] using Nat.mul_le_mul_left m hbase)
  have hp₀ : p.eval 0 = 1 := by simp [p]
  have hpa : aeval A' p = (1 - A') ^ m := by simp [p]
  have hpol : aeval A p = W⁻¹ * aeval A' p * W := by
    rw [← he, aeval_algHom_apply e, similarityAlgEquiv_apply]
  have hb : ‖aeval A p‖ ≤ (‖W⁻¹‖ * ‖W‖) * q ^ m := by
    rw [hpol]
    calc
      _ ≤ ‖W⁻¹‖ * ‖aeval A' p‖ * ‖W‖ := (l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ‖W⁻¹‖ * q ^ m * ‖W‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by rw [hpa]; exact norm_one_sub_pow_le A' hA m) (norm_nonneg _))
        (norm_nonneg _)
      _ = _ := by ring
  let r := b - toEuclideanLin A y₀
  have hmv : ‖toEuclideanLin (aeval A p) r‖ ≤ (‖W⁻¹‖ * ‖W‖) * q ^ m * ‖r‖ :=
    (l2_opNorm_mulVec (aeval A p) r).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [toEuclideanLin_aeval] at hmv
  simpa only [r, A, toEuclideanLin_mul_apply] using
    (hy.norm_residual_le_norm_aeval p hp hp₀).trans hmv

/-- The exact reference and its fixed linear perturbations in the same
sheared residual coordinates. The first three equalities identify the
coordinates with the inverse velocity, Schur, and heat energies. -/
def BoussinesqIdealShearedBounds
    {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
    [DecidableEq v] [DecidableEq p] [DecidableEq t]
    (K : Matrix ((v ⊕ p) ⊕ t) ((v ⊕ p) ⊕ t) ℝ)
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ) (H : Matrix t t ℝ) : Prop :=
  let P := equation_11_30 F B U H
  ∃ V : Matrix v v ℝ, ∃ Q : Matrix p p ℝ, ∃ T : Matrix t t ℝ,
    Vᵀ * V = F⁻¹ ∧ Qᵀ * Q = (boussinesqSchur F B)⁻¹ ∧ Tᵀ * T = H⁻¹ ∧
      let W := boussinesqShearedResidualCoordinates V Q T U H
      IsUnit W ∧ IsUnit P ∧
        ‖1 - boussinesqScaledRightMatrix K P⁻¹ W‖ ≤ 1 / 4 ∧
        (∀ z ∈ (toEuclideanLin (complexify (boussinesqScaledRightMatrix K P⁻¹ W))).numericalRange,
          ‖z - 1‖ ≤ 1 / 4) ∧
        (∀ Y, ‖1 - W * (P * Y) * W⁻¹‖ ≤ 1 / 5 →
          ‖1 - boussinesqScaledRightMatrix K Y W‖ ≤ 1 / 2)

private theorem idealShearedBounds_of_posDef
    {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
    [DecidableEq v] [DecidableEq p] [DecidableEq t]
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ) (H : Matrix t t ℝ)
    (hF : F.PosDef) (hS : (boussinesqSchur F B).PosDef) (hH : H.PosDef) :
    BoussinesqIdealShearedBounds (boussinesqSystemMatrix F B U H) F B U H := by
  obtain ⟨V, Q, T, hV, hQ, hT, hW, hA⟩ := boussinesq_ideal_scaledRight_norm F B U H hF hS hH
  have hP := boussinesqTriangularApproximation_isUnit F B U H _ hF.isUnit hS.isUnit hH.isUnit
  exact ⟨V, Q, T, hV, hQ, hT, hW, hP, hA,
    fun _ hz => boussinesq_scaledRight_numericalRange hA hz,
    fun Y hY => boussinesq_scaledRight_inexact_norm _ _ Y _ hP hW hA hY⟩

end Rates

section StagedSolves

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
variable [DecidableEq v] [DecidableEq p] [DecidableEq t]

local notation "Idx" => (v ⊕ p) ⊕ t

private theorem inexact_staged_defect (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (U : Matrix v t ℝ) (H : Matrix t t ℝ) (S : Matrix p p ℝ)
    (XF : Matrix v v ℝ) (XS : Matrix p p ℝ) (XH : Matrix t t ℝ) :
    let P := boussinesqTriangularApproximation F B U H S
    let D := boussinesqSolveDiagonal F S H
    let R := boussinesqSolveCoupling B U
    let X := boussinesqSolveDiagonal XF XS XH
    1 - P * boussinesqInexactRightSolve B U XF XS XH = (1 - D * X) * (1 - R * X) := by
  intro P D R X
  have hR : R * X * R = 0 := by
    simp [R, X, boussinesqSolveCoupling, boussinesqSolveDiagonal, fromBlocks_multiply,
      fromBlocks_mul_fromRows]
  have hP : P = D + R := by
    simp [P, D, R, boussinesqTriangularApproximation, boussinesqSolveDiagonal,
      boussinesqSolveCoupling, fromBlocks_add]
  change 1 - P * (X - X * R * X) = _
  rw [hP]
  calc
    _ = (1 - D * X) * (1 - R * X) + (R * X * R) * X := by noncomm_ring
    _ = _ := by rw [hR, zero_mul, add_zero]

set_option maxHeartbeats 1200000 in
-- Keep the error in the same coordinates throughout the triangular application.
/-- A sufficient real tolerance on the signed diagonal solve defect.
The additional factor measures amplification by the verified
couplings in the same residual coordinates. -/
theorem boussinesq_scaledRight_staged_defect
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (S : Matrix p p ℝ)
    (hF : IsUnit F) (hS : IsUnit S) (hH : IsUnit H)
    (XF : Matrix v v ℝ) (XS : Matrix p p ℝ) (XH : Matrix t t ℝ)
    (W : Matrix Idx Idx ℝ) (hW : IsUnit W) :
    let P := boussinesqTriangularApproximation F B U H S
    let D := boussinesqSolveDiagonal F S H
    let R := boussinesqSolveCoupling B U
    let X := boussinesqSolveDiagonal XF XS XH
    let γ := ‖W * (R * D⁻¹) * W⁻¹‖
    let Y := boussinesqInexactRightSolve B U XF XS XH
    ‖1 - W * (D * X) * W⁻¹‖ ≤ (5 * (1 + 2 * γ))⁻¹ →
    ‖1 - W * (P * Y) * W⁻¹‖ ≤ 1 / 5 := by
  intro P D R X γ Y hsolve
  let e := (similarityAlgEquiv W hW).symm
  have he (A : Matrix Idx Idx ℝ) : e A = W * A * W⁻¹ := similarityAlgEquiv_symm_apply W hW A
  have hD : IsUnit D := isUnit_cavityUpper _ (isUnit_cavityUpper _ hF hS.neg) hH
  let δ := (5 * (1 + 2 * γ))⁻¹
  have hγ : 0 ≤ γ := norm_nonneg _
  have hδ : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hγ])
  have hE : ‖1 - e (D * X)‖ ≤ δ := by rw [he]; exact hsolve
  have hDX : ‖e (D * X)‖ ≤ 2 := by
    calc
      _ = ‖1 - (1 - e (D * X))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(1 : Matrix Idx Idx ℝ)‖ + ‖1 - e (D * X)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add l2Matrix_one_le (hE.trans hδ)
      _ = 2 := by norm_num
  have hRX : e (R * X) = e (R * D⁻¹) * e (D * X) := by
    rw [← map_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      ((isUnit_iff_isUnit_det _).mp hD)]
  have hgNorm : ‖e (R * D⁻¹)‖ = γ := congrArg norm (he _)
  have hinner : ‖1 - e (R * X)‖ ≤ 1 + 2 * γ := by
    rw [hRX]
    calc
      _ ≤ ‖(1 : Matrix Idx Idx ℝ)‖ + ‖e (R * D⁻¹) * e (D * X)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖e (R * D⁻¹)‖ * 2 := add_le_add l2Matrix_one_le
        ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hDX (norm_nonneg _)))
      _ = 1 + γ * 2 := by rw [hgNorm]
      _ = _ := by ring
  have hprod : 1 - e (P * Y) = (1 - e (D * X)) * (1 - e (R * X)) := by
    rw [← map_one e, ← map_sub, inexact_staged_defect F B U H S XF XS XH,
      map_mul, map_sub, map_sub, map_one]
  rw [← he, hprod]
  calc
    _ ≤ ‖1 - e (D * X)‖ * ‖1 - e (R * X)‖ := l2_opNorm_mul _ _
    _ ≤ δ * (1 + 2 * γ) := mul_le_mul hE hinner (norm_nonneg _) (by positivity)
    _ = (1 + 2 * γ) / (5 * (1 + 2 * γ)) := by
      rw [div_eq_mul_inv, mul_comm]
    _ = 1 / 5 := by
      have hγ' : 0 < 1 + 2 * γ := by positivity
      rw [mul_comm (5 : ℝ), div_mul_cancel_left₀ hγ'.ne', one_div]

end StagedSolves

section ZeroWind

open MeasureTheory Module SobolevMultiIndex TopologicalSpace
open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10

variable {Ω : Opens (FlowSpace 2)} {v t : Type*} [Finite v] [Finite t]
variable {Xv : Submodule ℝ (StokesVelocity Ω)} {Xt : Submodule ℝ (BoussinesqTemperature Ω)}
variable (φ : Basis v ℝ Xv) (χ : Basis t ℝ Xt)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
-- Use symmetry of the assembled forms and positivity of their physical quadratic forms.
/-- Without convection, the time-shifted velocity and heat blocks in
(11.27) are symmetric positive definite on the actual discrete spaces. -/
theorem boussinesq_zeroWind_blocks_posDef
    (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω)
    (hw : D.wind = 0) (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity) :
    (boussinesqVelocityMatrix E D Xv φ).PosDef ∧
      (boussinesqTemperatureMatrix E D Xt χ).PosDef := by
  let _ := Fintype.ofFinite v
  let _ := Fintype.ofFinite t
  have hvz (u v : StokesVelocity Ω) : navierStokesConvection Ω E D.wind u v = 0 := by
    rw [hw]
    simp
  have htz (u v : BoussinesqTemperature Ω) :
      boussinesqTemperatureConvection Ω E D.wind u v = 0 := by
    rw [hw, boussinesqTemperatureConvection_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hzero : fn (0 : BoussinesqTemperature Ω) =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))]
        (0 : FlowSpace 2 → ℝ) := fn_zero
    trans ∫ _x in (Ω : Set (FlowSpace 2)), (0 : ℝ)
    · apply integral_congr_ae
      filter_upwards [hzero] with x hz
      change fn (0 : BoussinesqTemperature Ω) x = 0 at hz
      simp [hz]
    · simp
  constructor
  · have hM : (fun i j => boussinesqVelocityMass Ω (φ j) (φ i) : Matrix v v ℝ) =
        unsteadyVelocityMass Ω φ := by
      ext i j
      exact boussinesqVelocityMass_eq_unsteady _ _
    have hA : (mixedStokesStiffness Ω φ).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j
        simp only [mixedStokesStiffness, conjTranspose_apply, star_trivial]
        exact stokesVelocityForm_symmetric Ω _ _
      · intro x
        rw [star_trivial]
        change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j => stokesVelocityForm Ω (φ j) (φ i)) *ᵥ x)
        rw [boussinesq_basis_form_pair φ (stokesVelocityForm Ω) x x]
        exact stokesVelocityForm_self_nonneg Ω _
    rw [boussinesqVelocityMatrix_eq_equation_10_40, equation_10_40, hM]
    simp only [hvz]
    change ((2 : ℝ) • unsteadyVelocityMass Ω φ + (D.viscosity * D.step) •
      mixedStokesStiffness Ω φ + D.step • (0 : Matrix v v ℝ)).PosDef
    simp only [smul_zero, add_zero]
    exact ((unsteadyVelocityMass_posDef Ω φ).smul (by norm_num : (0 : ℝ) < 2)).add_posSemidef
      (hA.smul (mul_nonneg hν hk))
  · rw [boussinesqTemperatureMatrix_eq_equation_11_28, equation_11_28]
    simp only [htz]
    let Q : Matrix t t ℝ := Matrix.of (fun i j => boussinesqTemperatureMass Ω (χ j) (χ i))
    let A : Matrix t t ℝ := Matrix.of (fun i j => Elliptic.dirichletForm Ω (χ j) (χ i))
    change (Q + (D.diffusivity * D.step / 2) • A + (D.step / 2) • (0 : Matrix t t ℝ)).PosDef
    simp only [smul_zero, add_zero]
    have hQ : Q.PosDef := boussinesqHeatMass_posDef Xt χ
    have hA : A.PosSemidef := boussinesqHeatDiffusion_posSemidef Xt χ
    exact hQ.add_posSemidef (hA.smul (by positivity))

end ZeroWind

section FittedCavity

open MeasureTheory Module SobolevMultiIndex TopologicalSpace
open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
variable {I : Type} [Finite I] [Nontrivial I]

private theorem cavityIdeal_bounded (L H : ℝ) :
    Bornology.IsBounded (rectangularCavity L H : Set (FlowSpace 2)) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance cavityIdealMeasureFinite :
    IsFiniteMeasure (volume.restrict (rectangularCavity L H : Set (FlowSpace 2))) :=
  isFiniteMeasure_restrict.mpr (cavityIdeal_bounded L H).measure_lt_top.ne

local instance cavityIdealGMRESVertexDecidableEq
    (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq M.Vertex :=
  Classical.decEq _

variable (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
  (R : PoissonRectangleSideRefinement M) (heating : CavityHeating) (anchor : M.Vertex)

local notation "G" => rectangularCavity L H
local notation "Xv" => stokesRectangleQ2VelocitySpace M
local notation "Qp" => stokesRectangleQ1MeanZero M
local notation "Xt" => cavityFittedTemperatureSpace M hL hH heating
local notation "φ" => cavityQ2NodalVelocityBasis hL hH M R
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M anchor
local notation "χ" => cavityFittedTemperatureBasis M hL hH heating
local notation "E" => cavityL4Embedding hL hH
local notation "υ" => CavityQ2FreeNode M × Fin 2
local notation "πF" => {x : M.Vertex // x ≠ anchor}
local notation "τF" => Fin (finrank ℝ Xt)
local notation "B" => mixedStokesDivergence G φ ψ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
-- Assemble symmetric momentum, heat and pressure matrices at zero frozen wind.
private theorem cavityQ2Nodal_ideal_zeroWind_positive
    (D : BoussinesqStepData (rectangularCavity L H))
    (hw : D.wind = 0) (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity) :
    let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
    let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D Xt χ
    F.PosDef ∧ (boussinesqSchur F B).PosDef ∧ Ht.PosDef := by
  intro F Ht
  obtain ⟨hF, hH'⟩ := boussinesq_zeroWind_blocks_posDef φ χ E D hw hk hν hε
  let a : I → ℝ := fun i => (M.cells i).aspect
  obtain ⟨b, hb⟩ := (Set.finite_range a).bddAbove
  have hB : Function.Injective (Bᵀ).mulVec :=
    cavityQ2NodalDivergence_transpose_injective hL hH M R anchor
      (show 1 ≤ max 1 b from le_max_left _ _)
      (fun i => (hb (Set.mem_range_self i)).trans (le_max_right _ _))
  have hS : (boussinesqSchur F B).PosDef := by
    simpa only [boussinesqSchur, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hF.conjTranspose_mul_inv_mul hB
  exact ⟨hF, hS, hH'⟩

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- The nodal, pressure, and temperature coefficient spaces are independent.
set_option maxHeartbeats 1500000 in
-- Instantiate the assembled zero-wind blocks in the sheared residual coordinates.
/-- **Section 11.3** of [elman2014finite]. The ideal right-preconditioned
matrix for the actual fitted zero-wind cavity has a complex field of
values within one quarter of the identity in sheared inverse-block
energy coordinates. The radius is independent of the cell count,
aspect ratios, viscosity, diffusivity, time step and buoyancy direction. -/
theorem cavityQ2Nodal_ideal_zeroWind_FoV
    (D : BoussinesqStepData (rectangularCavity L H))
    (hw : D.wind = 0) (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity) :
    let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
    let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D Xt χ
    let U : Matrix υ τF ℝ := (D.step / 2) • equation_11_29 Xv Xt φ χ D
    let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D
    BoussinesqIdealShearedBounds (v := υ) (p := πF) (t := τF) K F B U Ht := by
  intro F Ht U K
  obtain ⟨hF, hS, hH'⟩ := cavityQ2Nodal_ideal_zeroWind_positive hL hH M R heating anchor
    D hw hk hν hε
  have hK : K = boussinesqSystemMatrix F B U Ht :=
    boussinesqBlockMatrix_eq_systemMatrix E D Xv Qp Xt φ ψ χ
  rw [hK]
  exact idealShearedBounds_of_posDef F B U Ht hF hS hH'

end FittedCavity

section StripFamily

open MeasureTheory Module SobolevMultiIndex
open Chapter01 Chapter03 Chapter04

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

local instance cavityStripIdealMeasureFinite :
    IsFiniteMeasure (MeasureTheory.volume.restrict
      (rectangularCavity 1 1 : Set (FlowSpace 2))) :=
  MeasureTheory.isFiniteMeasure_restrict.mpr (cavityIdeal_bounded 1 1).measure_lt_top.ne

local instance cavityStripIdealGMRESVertexDecidableEq (n : ℕ) :
    DecidableEq (cavityStripMesh n).Vertex :=
  Classical.decEq _

variable (n : ℕ) (heating : CavityHeating)

local notation "G" => rectangularCavity 1 1
local notation "h" => (zero_lt_one : (0 : ℝ) < 1)
local notation "M" => cavityStripMesh n
local notation "R" => cavityStripRefinement n
local notation "anchor" => cavityStripPressureAnchor n
local notation "Xv" => stokesRectangleQ2VelocitySpace M
local notation "Xt" => cavityFittedTemperatureSpace M h h heating
local notation "φ" => cavityQ2NodalVelocityBasis h h M R
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M anchor
local notation "χ" => cavityFittedTemperatureBasis M h h heating

set_option synthInstance.maxHeartbeats 450000 in
-- The three finite coefficient spaces depend on the strip count.
set_option maxHeartbeats 3000000 in
-- Use the exact physical assembly at every level of the strip family.
/-- The explicit unit-cavity strip family has the same ideal field-of-values
disk at every strip count. In the same coordinates, a fixed linear
application with defect at most one fifth is within one half of the
identity. Both constants also hold at positive time steps. -/
theorem cavityStrip_ideal_zeroWind_uniform
    (D : BoussinesqStepData (rectangularCavity 1 1))
    (hw : D.wind = 0) (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity) :
    let F := boussinesqVelocityMatrix (cavityL4Embedding h h) D Xv φ
    let Ht := boussinesqTemperatureMatrix (cavityL4Embedding h h) D Xt χ
    let U := (D.step / 2) • equation_11_29 Xv Xt φ χ D
    let K := cavityQ2NodalBoussinesqMatrix h h M R heating anchor D
    BoussinesqIdealShearedBounds K F (mixedStokesDivergence G φ ψ) U Ht :=
  cavityQ2Nodal_ideal_zeroWind_FoV h h M R heating anchor D hw hk hν hε

end StripFamily

end

end ElmanSilvesterWathen.Chapter11
