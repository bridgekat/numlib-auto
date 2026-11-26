/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Ring.Inverse
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityLSCGMRES

/-! # A perturbation estimate for the nodal LSC pressure row -/

namespace ElmanSilvesterWathen.Chapter11

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]

private theorem norm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A

private theorem norm_one_add_le (E : Matrix v v ℝ) : ‖1 + E‖ ≤ 1 + ‖E‖ := by
  have h : ‖(1 : Matrix v v ℝ)‖ ≤ 1 := by
    rw [cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  exact (norm_add_le _ _).trans (add_le_add h le_rfl)

/-- In inverse-energy coordinates, the velocity row and pressure diagonal of
the nodal LSC operator vary continuously with a normalized momentum
perturbation. The bounds are independent of both coefficient dimensions. -/
theorem cavityLSC_normalized_pressure_perturbation
    (J : Matrix p v ℝ) (Y : Matrix v p ℝ) (E : Matrix v v ℝ) {κ : ℝ}
    (hJ : J * Jᵀ = 1) (hY : ‖Y‖ ^ 2 ≤ κ) (hE : ‖E‖ < 1) :
    let R := (1 : Matrix v v ℝ) + E
    ‖J * R⁻¹ - J‖ ≤ ‖E‖ / (1 - ‖E‖) ∧
      ‖(J * R⁻¹ * Jᵀ) * (Yᵀ * R * Y) - Yᵀ * Y‖ ≤
        (2 * κ) * (‖E‖ / (1 - ‖E‖)) := by
  intro R
  let ε := ‖E‖
  let δ := ε / (1 - ε)
  have he₀ : 0 ≤ ε := norm_nonneg _
  have hden : 0 < 1 - ε := sub_pos.mpr hE
  have hδ : 0 ≤ δ := div_nonneg he₀ hden.le
  have hκ : 0 ≤ κ := (sq_nonneg _).trans hY
  have hJ' : ‖J‖ ≤ 1 := by
    have h : Jᵀᴴ * Jᵀ = 1 := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hJ
    simpa only [norm_transpose_eq] using l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one h
  have hInv : ‖R⁻¹ - 1‖ ≤ δ := by
    have hneg : ‖-E‖ < 1 := by rwa [norm_neg]
    simpa only [nonsing_inv_eq_ringInverse, sub_neg_eq_add, norm_neg] using
      NormedRing.norm_inverse_one_sub_sub_one_le hneg
  have hRow : ‖J * R⁻¹ - J‖ ≤ δ := by
    rw [show J * R⁻¹ - J = J * (R⁻¹ - 1) by rw [Matrix.mul_sub, Matrix.mul_one]]
    exact (l2_opNorm_mul _ _).trans
      ((mul_le_mul hJ' hInv (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine ⟨hRow, ?_⟩
  let A := J * R⁻¹ * Jᵀ
  let Z := Yᵀ * R * Y
  have hA : ‖A - 1‖ ≤ δ := by
    have h : A - 1 = (J * R⁻¹ - J) * Jᵀ := by
      rw [Matrix.sub_mul, hJ]
    rw [h]
    exact (l2_opNorm_mul _ _).trans
      ((mul_le_mul hRow (by simpa only [norm_transpose_eq] using hJ')
        (norm_nonneg _) hδ).trans_eq (mul_one _))
  have hmul (P : Matrix v v ℝ) : ‖Yᵀ * P * Y‖ ≤ κ * ‖P‖ := by
    calc
      _ ≤ ‖Yᵀ‖ * ‖P‖ * ‖Y‖ := (l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ = ‖Y‖ ^ 2 * ‖P‖ := by rw [norm_transpose_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hY (norm_nonneg _)
  have hZ : ‖Z‖ ≤ κ * (1 + ε) :=
    (hmul R).trans (mul_le_mul_of_nonneg_left (norm_one_add_le E) hκ)
  have hdecomp : A * Z - Yᵀ * Y = (A - 1) * Z + Yᵀ * E * Y := by
    dsimp only [Z, R]
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]
    abel
  change ‖A * Z - Yᵀ * Y‖ ≤ 2 * κ * δ
  rw [hdecomp]
  calc
    _ ≤ ‖(A - 1) * Z‖ + ‖Yᵀ * E * Y‖ := norm_add_le _ _
    _ ≤ δ * (κ * (1 + ε)) + κ * ε := add_le_add
      ((l2_opNorm_mul _ _).trans (mul_le_mul hA hZ (norm_nonneg _) hδ)) (hmul E)
    _ = 2 * κ * δ := by
      dsimp only [δ]
      field_simp [hden.ne']
      ring

section Shear

variable {t : Type*} [Fintype t] [DecidableEq t]
local notation "Idx" => (v ⊕ p) ⊕ t

set_option maxHeartbeats 2000000 in
-- Exact heat elimination is independent of symmetry of the momentum block.
/-- The sheared residual coordinates eliminate the thermal off-diagonal
block of the exact right-preconditioned operator. This identity permits
nonsymmetric invertible momentum and heat blocks. -/
theorem boussinesq_shearedRight_eq_pressureBlocks
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (L : Matrix p p ℝ)
    (V : Matrix v v ℝ) (Q : Matrix p p ℝ) (Jt : Matrix t t ℝ)
    (hF : IsUnit F) (hH : IsUnit H) (hL : IsUnit L)
    (hV : IsUnit V) (hQ : IsUnit Q) (hJt : IsUnit Jt) :
    let K := boussinesqSystemMatrix F B U H
    let P := boussinesqTriangularApproximation F B U H L
    let W := boussinesqShearedResidualCoordinates V Q Jt U H
    let M := (1 / 4 : ℝ) • (Q * B * F⁻¹ * V⁻¹)
    let Z := Q * (boussinesqSchur F B * L⁻¹) * Q⁻¹
    IsUnit W ∧ IsUnit P ∧
      boussinesqScaledRightMatrix K P⁻¹ W = fromBlocks (fromBlocks 1 0 M Z) 0 0 1 := by
  intro K P W M Z
  have hquarter : IsUnit ((1 / 4 : ℝ) • Q) := by
    rw [Algebra.smul_def]
    exact (IsUnit.map _ (isUnit_iff_ne_zero.mpr (by norm_num : (1 / 4 : ℝ) ≠ 0))).mul hQ
  have hW : IsUnit W := isUnit_fromBlocks_zero₂₁.mpr
    ⟨isUnit_fromBlocks_zero₂₁.mpr ⟨hV, hquarter⟩, hJt⟩
  have hP : IsUnit P := boussinesqTriangularApproximation_isUnit F B U H L hF hL hH
  have hMV : M * V = (1 / 4 : ℝ) • (Q * (B * F⁻¹)) := by
    dsimp only [M]
    rw [Matrix.smul_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hV),
      Matrix.mul_assoc]
  have hMU : M * (V * U * H⁻¹) = (1 / 4 : ℝ) • (Q * (B * F⁻¹ * U * H⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMV]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hZ : Z * ((1 / 4 : ℝ) • Q) =
      (1 / 4 : ℝ) • (Q * (boussinesqSchur F B * L⁻¹)) := by
    rw [Matrix.mul_smul]
    dsimp only [Z]
    rw [nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hQ)]
  have hInter :
      (fromBlocks (fromBlocks 1 0 M Z) 0 0 1 : Matrix Idx Idx ℝ) * W =
        W * boussinesqRightFactor F B U H L := by
    simp only [W, boussinesqShearedResidualCoordinates, boussinesqRightFactor,
      fromBlocks_multiply, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.smul_mul, hMV, hZ, hMU,
      fromRows_add]
  refine ⟨hW, hP, ?_⟩
  change W * (boussinesqSystemMatrix F B U H *
    (boussinesqTriangularApproximation F B U H L)⁻¹) * W⁻¹ = _
  rw [boussinesq_rightPreconditioned F B U H L hF hL hH, ← hInter,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hW)]

end Shear

open Chapter09

set_option maxHeartbeats 3500000 in
-- Both normalized factors are written in the same velocity and pressure coordinates.
/-- The pressure row and pressure diagonal of the actual nodal LSC factor
have the normalized forms used in the perturbation estimate. -/
theorem cavityLSC_normalized_factors
    (F T V : Matrix v v ℝ) (B : Matrix p v ℝ) (Q : Matrix p p ℝ)
    (hT : T.PosDef) (hB : Function.Injective Bᵀ.mulVec)
    (hV : IsUnit V) (hQ : IsUnit Q)
    (hC : IsUnit (pressureCommutatorCompressed T F B)) :
    let G := pressureDivergenceLaplacian T B
    let L := leastSquaresCommutatorPreconditioner T F B
    let R := V * F * Vᵀ
    let J := Q * B * Vᵀ
    let Y := V⁻¹ᵀ * (T⁻¹ * Bᵀ * G⁻¹ * Q⁻¹)
    Q * B * F⁻¹ * V⁻¹ = J * R⁻¹ ∧
      Q * (boussinesqSchur F B * L⁻¹) * Q⁻¹ =
        (J * R⁻¹ * Jᵀ) * (Yᵀ * R * Y) ∧
      Yᵀ * R * Y = Q⁻¹ᵀ * L⁻¹ * Q⁻¹ := by
  intro G L R J Y
  have hG : G.PosDef := pressureDivergenceLaplacian_posDef_of_injective hT B hB
  have hv := (isUnit_iff_isUnit_det _).mp hV
  have hvt : IsUnit Vᵀ.det := by rwa [det_transpose]
  have hqt : IsUnit Qᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hQ
  have hFinv : Vᵀ * R⁻¹ * V = F⁻¹ := by
    dsimp only [R]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc Vᵀ,
      mul_nonsing_inv _ hvt, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hv, Matrix.mul_one]
  have hRinv : Vᵀ * R⁻¹ = F⁻¹ * V⁻¹ := by
    rw [← hFinv, mul_nonsing_inv_cancel_right _ _ hv]
  have hrow : Q * B * F⁻¹ * V⁻¹ = J * R⁻¹ := by
    dsimp only [J]
    simp only [Matrix.mul_assoc, hRinv]
  refine ⟨hrow, ?_⟩
  have hS : J * R⁻¹ * Jᵀ = Q * boussinesqSchur F B * Qᵀ := by
    dsimp only [J, boussinesqSchur, Chapter03.stokesPressureSchur]
    rw [transpose_mul, transpose_mul, transpose_transpose]
    calc
      _ = (Q * B) * (Vᵀ * R⁻¹ * V) * (Bᵀ * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hFinv]; simp only [Matrix.mul_assoc]
  let X := T⁻¹ * Bᵀ * G⁻¹ * Q⁻¹
  have hR : V⁻¹ * R * V⁻¹ᵀ = F := by
    dsimp only [R]
    calc
      _ = (V⁻¹ * V) * F * (Vᵀ * V⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
      _ = F := by
        rw [nonsing_inv_mul _ hv, Matrix.one_mul, transpose_nonsing_inv,
          mul_nonsing_inv _ hvt, Matrix.mul_one]
  have hY : Yᵀ * R * Y = Xᵀ * F * X := by
    change (V⁻¹ᵀ * X)ᵀ * R * (V⁻¹ᵀ * X) = _
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc _ V⁻¹ᵀ,
      Matrix.mul_assoc (Xᵀ * V⁻¹), Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc V⁻¹, hR]
  have hZ : Yᵀ * R * Y = Q⁻¹ᵀ * L⁻¹ * Q⁻¹ := by
    rw [hY, leastSquaresCommutatorPreconditioner_inv T F B hG.isUnit hC]
    simp only [X, pressureCommutatorCompressed, transpose_mul, transpose_transpose,
      hT.inv.isSymm.eq, hG.inv.isSymm.eq, Matrix.mul_assoc]
    rfl
  refine ⟨?_, hZ⟩
  rw [hS, hZ]
  symm
  calc
    _ = Q * boussinesqSchur F B * (Qᵀ * Q⁻¹ᵀ) * L⁻¹ * Q⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [transpose_nonsing_inv, mul_nonsing_inv _ hqt, Matrix.mul_one, Matrix.mul_assoc Q]

section RowNorm

variable {t : Type*} [Fintype t] [DecidableEq t]
local notation "Idx" => (v ⊕ p) ⊕ t

private theorem pressureRow_norm (A : Matrix p v ℝ) (B : Matrix p p ℝ) :
    ‖(fromBlocks (fromBlocks 0 0 A B) 0 0 0 : Matrix Idx Idx ℝ)‖ ≤ ‖A‖ + ‖B‖ := by
  have hδ : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  have hsqrt : Real.sqrt (‖B‖ ^ 2 + 4 * ‖A‖ ^ 2) ≤ ‖B‖ + 2 * ‖A‖ := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg B)]
  have hcore : ‖(fromBlocks 0 0 A B : Matrix (v ⊕ p) (v ⊕ p) ℝ)‖ ≤ ‖A‖ + ‖B‖ := by
    refine (l2_opNorm_fromBlocks_le (μ := 0) (γ := ‖A‖) (δ := ‖B‖)
      (by simp) (by simp) le_rfl le_rfl).trans ?_
    simp only [zero_add, zero_sub, neg_sq]
    linarith
  refine (l2_opNorm_fromBlocks_le (μ := ‖A‖ + ‖B‖) (γ := 0) (δ := 0)
    hcore (by simp) (by simp) (by simp)).trans ?_
  simp [Real.sqrt_sq hδ]

/-- Bounds on the perturbed pressure row and diagonal give a uniform
Lipschitz bound on the full right-preconditioned factor after the shear. -/
theorem boussinesq_shearedRight_pressureBlocks_sub_norm
    (A₀ A₁ : Matrix p v ℝ) (B₀ B₁ : Matrix p p ℝ) :
    ‖((fromBlocks (fromBlocks 1 0 A₁ B₁) 0 0 1 -
      fromBlocks (fromBlocks 1 0 A₀ B₀) 0 0 1) : Matrix Idx Idx ℝ)‖ ≤
        ‖A₁ - A₀‖ + ‖B₁ - B₀‖ := by
  have he : (fromBlocks (fromBlocks 1 0 A₁ B₁) 0 0 1 -
      fromBlocks (fromBlocks 1 0 A₀ B₀) 0 0 1 : Matrix Idx Idx ℝ) =
      fromBlocks (fromBlocks 0 0 (A₁ - A₀) (B₁ - B₀)) 0 0 0 := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, sub_self]
  rw [he]
  exact pressureRow_norm (t := t) (A₁ - A₀) (B₁ - B₀)

end RowNorm

end

end ElmanSilvesterWathen.Chapter11
