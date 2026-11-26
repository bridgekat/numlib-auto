/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.LSCVariationalSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityIdealGMRES

/-!
# Fitted cavity LSC in sheared residual coordinates

At zero wind, the pressure part of exact right preconditioning with the
actual diagonal-mass LSC factor is symmetric in the inverse exact-Schur
metric. The fitted velocity mass and inverse inequalities give a
mesh-independent rate at timesteps bounded by a multiple of the squared
mesh size. The heat and buoyancy terms are included through the sheared
residual coordinates for (11.30).

## Deviations from the source

* **Section 11.3** (reading). The estimate is for the diagonal-mass
  operator (9.45), at zero frozen wind, in the specified residual norm.
  The experiments in Figure 11.11 use boundary-adjusted LSC.
-/

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator Polynomial

namespace ElmanSilvesterWathen.Chapter11

open Chapter09

noncomputable section

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

private theorem lsc_norm_one_le {i : Type*} [Fintype i] [DecidableEq i] :
    ‖(1 : Matrix i i ℝ)‖ ≤ 1 := by
  rw [cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem lsc_scalar_eye_norm_le {i : Type*} [Fintype i] [DecidableEq i]
    {a : ℝ} (ha : 0 ≤ a) : ‖a • (1 : Matrix i i ℝ)‖ ≤ a := by
  rw [norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left lsc_norm_one_le ha).trans_eq (mul_one _)

private theorem lsc_diag_norm_le {i j : Type*} [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] (A : Matrix i i ℝ) (B : Matrix j j ℝ)
    {q : ℝ} (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) :
    ‖fromBlocks A 0 0 B‖ ≤ q := by
  refine (l2_opNorm_fromBlocks_le (μ := q) (γ := 0) (δ := q) hA (by simp) (by simp) hB).trans_eq ?_
  simp

private theorem lsc_relaxed_pressure_norm {i : Type*} [Fintype i] [DecidableEq i]
    {Z : Matrix i i ℝ} (hZ : Z.IsHermitian) {κ : ℝ} (hκ : 1 ≤ κ)
    (hlo : ∀ x, x ⬝ᵥ x ≤ energy Z x) (hhi : ∀ x, energy Z x ≤ κ * (x ⬝ᵥ x)) :
    ‖1 - κ⁻¹ • Z‖ ≤ 1 - κ⁻¹ := by
  have hk : 0 < κ := zero_lt_one.trans_le hκ
  have hi : 0 ≤ κ⁻¹ := inv_nonneg.mpr hk.le
  have hr : 0 ≤ 1 - κ⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hκ)
  have he : (1 - κ⁻¹ • Z).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.sub isHermitian_one (hZ.smul (IsSelfAdjoint.all _)))
    intro x
    rw [star_trivial, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]
    apply sub_nonneg.mpr
    calc
      _ ≤ κ⁻¹ * (κ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (hhi x) hi
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have hlo' : (Z - 1).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hZ.sub isHermitian_one)
    intro x
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub]
    exact sub_nonneg.mpr (hlo x)
  have hdiff : (((1 - κ⁻¹) • (1 : Matrix i i ℝ)) - (1 - κ⁻¹ • Z)).PosSemidef := by
    rw [show (1 - κ⁻¹) • (1 : Matrix i i ℝ) - (1 - κ⁻¹ • Z) = κ⁻¹ • (Z - 1) by module]
    exact hlo'.smul hi
  calc
    _ ≤ ‖(1 - κ⁻¹) • (1 : Matrix i i ℝ)‖ := l2_opNorm_le_of_posSemidef_of_posSemidef_sub he hdiff
    _ ≤ _ := by
      rw [norm_smul, Real.norm_of_nonneg hr]
      exact (mul_le_mul_of_nonneg_left lsc_norm_one_le hr).trans_eq (mul_one _)

section Blocks

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
variable [DecidableEq v] [DecidableEq p] [DecidableEq t]

local notation "Idx" => (v ⊕ p) ⊕ t

/-- Bounds for the actual right LSC operator in sheared inverse-velocity,
inverse-Schur, and inverse-heat coordinates. The factor `κ⁻¹` will be
used in the GMRES residual polynomial. -/
def BoussinesqLSCShearedBounds (K : Matrix Idx Idx ℝ)
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (T : Matrix v v ℝ) (κ : ℝ) : Prop :=
  let P := boussinesqTriangularApproximation F B U H (leastSquaresCommutatorPreconditioner T F B)
  ∃ V : Matrix v v ℝ, ∃ Q : Matrix p p ℝ, ∃ J : Matrix t t ℝ,
    Vᵀ * V = F⁻¹ ∧ Qᵀ * Q = (boussinesqSchur F B)⁻¹ ∧ Jᵀ * J = H⁻¹ ∧
      let W := boussinesqShearedResidualCoordinates V Q J U H
      IsUnit W ∧ IsUnit P ∧
        ‖1 - κ⁻¹ • boussinesqScaledRightMatrix K P⁻¹ W‖ ≤ 1 - (3 / 4) * κ⁻¹

private def lscPressureEmbed (Z : Matrix p p ℝ) : Matrix Idx Idx ℝ :=
  fromBlocks (fromBlocks 0 0 0 Z) 0 0 0

private theorem lscConjugate_pressure {S Q R : Matrix p p ℝ} (hS : S.PosDef)
    (hGram : Qᵀ * Q = S⁻¹) (hR : R.PosDef)
    {κ : ℝ} (h : ∀ x, energy S⁻¹ x ≤ energy R x ∧ energy R x ≤ κ * energy S⁻¹ x) :
    let Z := Q⁻¹ᵀ * R * Q⁻¹
    IsUnit Q ∧ Z * Q = Q * (S * R) ∧ Z.PosDef ∧
      ∀ x, x ⬝ᵥ x ≤ energy Z x ∧ energy Z x ≤ κ * (x ⬝ᵥ x) := by
  intro Z
  have hQ : IsUnit Q :=
    isUnit_of_mul_isUnit_right (show IsUnit (Qᵀ * Q) from hGram ▸ hS.inv.isUnit)
  have hQt : IsUnit Qᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hQ
  have hQS : Q * S = Q⁻¹ᵀ := by
    have hl : Qᵀ * (Q * S) = 1 := by
      rw [← Matrix.mul_assoc, hGram, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS.isUnit)]
    rw [transpose_nonsing_inv, ← mul_one (Qᵀ⁻¹), ← hl,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hQt)]
  refine ⟨hQ, ?_, ?_, ?_⟩
  · dsimp only [Z]
    rw [nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hQ),
      ← hQS, Matrix.mul_assoc]
  · simpa only [Z, conjTranspose_eq_transpose_of_trivial] using
      hR.conjTranspose_mul_mul_same
        (mulVec_injective_iff_isUnit.mpr (isUnit_nonsing_inv_iff.mpr hQ))
  · intro x
    let y := Q⁻¹ *ᵥ x
    have hQy : Q *ᵥ y = x := mulVec_nonsing_inv_mulVec hQ x
    have hSenergy : energy S⁻¹ y = x ⬝ᵥ x := by
      rw [← hGram, ← mulVec_mulVec, dotProduct_transpose_mulVec, hQy]
    have hZenergy : energy Z x = energy R y := by
      change energy (Q⁻¹ᵀ * R * Q⁻¹) x = _
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec, ← mulVec_mulVec]
      exact dotProduct_comm _ _
    simpa only [hSenergy, ← hZenergy] using h y

set_option maxHeartbeats 1800000 in
-- Compare the full right factors in the same coordinates before taking norms.
/-- For SPD momentum and heat, a comparison of the momentum energy with
the LSC velocity weight gives a contraction for the full exact-block
right LSC operator, with the buoyancy block retained. -/
theorem boussinesq_lsc_scaledRight_norm (F T : Matrix v v ℝ) (B : Matrix p v ℝ)
    (U : Matrix v t ℝ) (H : Matrix t t ℝ) (hF : F.PosDef) (hT : T.PosDef) (hH : H.PosDef)
    (hB : Function.Injective Bᵀ.mulVec) {η κ : ℝ} (hη : 0 ≤ η) (hκ : 1 ≤ κ)
    (hlo : ∀ x, η * energy T x ≤ energy F x)
    (hhi : ∀ x, energy F x ≤ (κ * η) * energy T x) :
    BoussinesqLSCShearedBounds (boussinesqSystemMatrix F B U H) F B U H T κ := by
  let S := boussinesqSchur F B
  let L := leastSquaresCommutatorPreconditioner T F B
  let K := boussinesqSystemMatrix F B U H
  let P := boussinesqTriangularApproximation F B U H L
  let P₀ := equation_11_30 F B U H
  let ω := κ⁻¹
  have hω : 0 ≤ ω := inv_nonneg.mpr (zero_le_one.trans hκ)
  have hω₁ : ω ≤ 1 := inv_le_one_of_one_le₀ hκ
  have hS : S.PosDef := pressureDivergenceLaplacian_posDef_of_injective hF B hB
  obtain ⟨hLinv, hcompare⟩ :=
    leastSquaresCommutator_inv_compare_schur hF hT B hB hη (zero_le_one.trans hκ) hlo hhi
  have hL := isUnit_nonsing_inv_iff.mp hLinv.isUnit
  have hP : IsUnit P :=
    boussinesqTriangularApproximation_isUnit F B U H L hF.isUnit hL hH.isUnit
  obtain ⟨V, Q, J, hV, hQ, hJ, hW, hbase⟩ :=
    boussinesq_ideal_scaledRight_norm F B U H hF hS hH
  let W := boussinesqShearedResidualCoordinates V Q J U H
  let Z := Q⁻¹ᵀ * L⁻¹ * Q⁻¹
  obtain ⟨_, hZQ, hZ, hz⟩ := lscConjugate_pressure hS hQ hLinv hcompare
  change Z * Q = Q * (S * L⁻¹) at hZQ
  change Z.PosDef at hZ
  change ∀ x, x ⬝ᵥ x ≤ energy Z x ∧ energy Z x ≤ κ * (x ⬝ᵥ x) at hz
  have hsep : K * P⁻¹ = K * P₀⁻¹ + lscPressureEmbed (v := v) (t := t) (S * L⁻¹ - 1) := by
    dsimp only [K, P, P₀, equation_11_30, S]
    rw [boussinesq_rightPreconditioned F B U H L hF.isUnit hL hH.isUnit,
      boussinesq_rightPreconditioned F B U H _ hF.isUnit hS.isUnit hH.isUnit]
    have hp : boussinesqSchur F B * S⁻¹ + (boussinesqSchur F B * L⁻¹ - 1) =
        boussinesqSchur F B * L⁻¹ := by
      change S * S⁻¹ + (S * L⁻¹ - 1) = S * L⁻¹
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS.isUnit)]
      abel
    simp [boussinesqRightFactor, lscPressureEmbed, fromBlocks_add, hp]
  have hInter : lscPressureEmbed (Z - 1) * W = W * lscPressureEmbed (S * L⁻¹ - 1) := by
    have hq : (Z - 1) * Q = Q * (S * L⁻¹ - 1) := by
      rw [sub_mul, mul_sub, hZQ, Matrix.one_mul, Matrix.mul_one]
    simp [W, boussinesqShearedResidualCoordinates, lscPressureEmbed, fromBlocks_multiply,
      fromBlocks_mul_fromRows, hq]
  let A := boussinesqScaledRightMatrix K P⁻¹ W
  let A₀ := boussinesqScaledRightMatrix K P₀⁻¹ W
  let E : Matrix Idx Idx ℝ := lscPressureEmbed (Z - 1)
  have hconj : A = A₀ + E := by
    dsimp only [A, A₀, E, boussinesqScaledRightMatrix]
    rw [hsep, mul_add, add_mul, ← hInter,
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hW)]
  let D : Matrix Idx Idx ℝ :=
    fromBlocks (fromBlocks ((1 - ω) • 1) 0 0 (1 - ω • Z)) 0 0 ((1 - ω) • 1)
  have hD : ‖D‖ ≤ 1 - ω := by
    have hp : ‖1 - ω • Z‖ ≤ 1 - ω :=
      lsc_relaxed_pressure_norm (Z := Z) hZ.isHermitian hκ (fun x => (hz x).1) (fun x => (hz x).2)
    have hh : ‖fromBlocks ((1 - ω) • (1 : Matrix v v ℝ)) 0 0 (1 - ω • Z)‖ ≤ 1 - ω :=
      lsc_diag_norm_le _ _ (lsc_scalar_eye_norm_le (sub_nonneg.mpr hω₁)) hp
    exact lsc_diag_norm_le _ _ hh (lsc_scalar_eye_norm_le (sub_nonneg.mpr hω₁))
  have hDform : D = (1 - ω) • (1 : Matrix Idx Idx ℝ) - ω • E := by
    dsimp only [D, E, lscPressureEmbed]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [Matrix.one_apply]
    split <;> ring
  have hsplit : 1 - ω • A = D + ω • (1 - A₀) := by rw [hconj, hDform]; module
  refine ⟨V, Q, J, hV, hQ, hJ, hW, hP, ?_⟩
  change ‖1 - ω • A‖ ≤ 1 - (3 / 4) * ω
  rw [hsplit]
  calc
    _ ≤ ‖D‖ + ‖ω • (1 - A₀)‖ := norm_add_le _ _
    _ ≤ (1 - ω) + ω * (1 / 4) := by
      rw [norm_smul, Real.norm_of_nonneg hω]
      exact add_le_add hD (mul_le_mul_of_nonneg_left hbase hω)
    _ = _ := by ring

end Blocks

section GMRES

variable {i : Type*} [Fintype i] [DecidableEq i]

/-- A bound on the relaxed operator gives a GMRES bound for the original
right-preconditioned matrix in the specified residual coordinates. The
relaxation parameter is used only in the residual polynomial. -/
theorem boussinesq_scaledRight_gmres_relaxed (K Y W : Matrix i i ℝ) {ω q : ℝ}
    (hA : ‖1 - ω • boussinesqScaledRightMatrix K Y W‖ ≤ q)
    (b z₀ z : EuclideanSpace ℝ i) (m : ℕ)
    (hz : Krylov.IsMinResidualIterate (toEuclideanLin (boussinesqScaledRightMatrix K Y W))
      (toEuclideanLin W b) z₀ m z) :
    let r (x : EuclideanSpace ℝ i) :=
      b - toEuclideanLin K (toEuclideanLin Y (toEuclideanLin W⁻¹ x))
    ‖toEuclideanLin W (r z)‖ ≤ q ^ m * ‖toEuclideanLin W (r z₀)‖ := by
  intro r
  let A := boussinesqScaledRightMatrix K Y W
  let p : ℝ[X] := (1 - C ω * X) ^ m
  have hp : p.degree ≤ m := natDegree_le_iff_degree_le.mp (by
    dsimp only [p]
    rw [natDegree_pow]
    have hcx : (C ω * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans_eq natDegree_X
    have hd : ((1 : ℝ[X]) - C ω * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) hcx)
    simpa only [mul_one] using Nat.mul_le_mul_left m hd)
  have h0 : p.eval 0 = 1 := by simp [p]
  have hpol : aeval A p = (1 - ω • A) ^ m := by
    simp only [p, map_pow, map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.smul_def]
  have hn : ‖aeval A p‖ ≤ q ^ m := by
    rw [hpol]
    cases m with
    | zero => simpa only [pow_zero] using (lsc_norm_one_le (i := i))
    | succ m =>
      exact (norm_pow_le' _ (Nat.succ_pos _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hA _)
  have hr (x : EuclideanSpace ℝ i) :
      toEuclideanLin W (r x) = toEuclideanLin W b - toEuclideanLin A x := by
    simp only [r, A, map_sub, boussinesqScaledRightMatrix, toEuclideanLin_mul_apply]
  rw [hr, hr]
  let v := toEuclideanLin W b - toEuclideanLin A z₀
  have hmv : ‖toEuclideanLin (aeval A p) v‖ ≤ q ^ m * ‖v‖ :=
    (l2_opNorm_mulVec (aeval A p) v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [toEuclideanLin_aeval] at hmv
  exact (hz.norm_residual_le_norm_aeval p hp h0).trans hmv


set_option maxHeartbeats 900000 in
-- Preserve the order of the right factor and of the inexact application defect.
/-- A fixed linear inverse application with scaled defect at most `tol`
increases the residual polynomial bound by at most `2 * tol`. -/
theorem boussinesq_scaledRight_inexact_of_defect (K P Y W : Matrix i i ℝ)
    (hP : IsUnit P) (hW : IsUnit W) {ω q tol : ℝ} (hq : q ≤ 1)
    (hA : ‖1 - ω • boussinesqScaledRightMatrix K P⁻¹ W‖ ≤ q)
    (hY : ‖1 - W * (P * Y) * W⁻¹‖ ≤ tol) :
    ‖1 - ω • boussinesqScaledRightMatrix K Y W‖ ≤ q + 2 * tol := by
  let A := ω • boussinesqScaledRightMatrix K P⁻¹ W
  let C := W * (P * Y) * W⁻¹
  let e := (similarityAlgEquiv W hW).symm
  have he (L : Matrix i i ℝ) : e L = W * L * W⁻¹ := similarityAlgEquiv_symm_apply W hW L
  have hp : boussinesqScaledRightMatrix K Y W =
      boussinesqScaledRightMatrix K P⁻¹ W * C := by
    have hcancel : K * Y = (K * P⁻¹) * (P * Y) := by
      rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hP)]
    calc
      _ = e (K * Y) := (he _).symm
      _ = e ((K * P⁻¹) * (P * Y)) := congrArg e hcancel
      _ = e (K * P⁻¹) * e (P * Y) := map_mul e _ _
      _ = _ := congrArg₂ (· * ·) (he (K * P⁻¹)) (he (P * Y))
  have hAn : ‖A‖ ≤ 2 := by
    calc
      ‖A‖ = ‖1 - (1 - A)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(1 : Matrix i i ℝ)‖ + ‖1 - A‖ := norm_sub_le _ _
      _ ≤ 1 + q := add_le_add lsc_norm_one_le hA
      _ ≤ 2 := by linarith only [hq]
  rw [hp, ← smul_mul]
  change ‖1 - A * C‖ ≤ _
  rw [show (1 : Matrix i i ℝ) - A * C = (1 - A) + A * (1 - C) by noncomm_ring]
  calc
    _ ≤ ‖1 - A‖ + ‖A * (1 - C)‖ := norm_add_le _ _
    _ ≤ ‖1 - A‖ + ‖A‖ * ‖1 - C‖ := add_le_add le_rfl (l2_opNorm_mul _ _)
    _ ≤ q + 2 * tol := add_le_add hA (mul_le_mul hAn hY (norm_nonneg _) (by norm_num))

/-- An error of at most `3/(16κ)` in the fixed linear inverse application
in the same residual coordinates preserves a contraction for the LSC
residual polynomial, with factor `1 - 3/(8κ)`. -/
theorem boussinesq_lsc_inexact_scaledRight_norm (K P Y W : Matrix i i ℝ)
    (hP : IsUnit P) (hW : IsUnit W) {κ : ℝ} (hκ : 1 ≤ κ)
    (hA : ‖1 - κ⁻¹ • boussinesqScaledRightMatrix K P⁻¹ W‖ ≤ 1 - (3 / 4) * κ⁻¹)
    (hY : ‖1 - W * (P * Y) * W⁻¹‖ ≤ (3 / 16) * κ⁻¹) :
    ‖1 - κ⁻¹ • boussinesqScaledRightMatrix K Y W‖ ≤ 1 - (3 / 8) * κ⁻¹ := by
  have hq : 1 - (3 / 4 : ℝ) * κ⁻¹ ≤ 1 :=
    sub_le_self _ (mul_nonneg (by norm_num) (inv_nonneg.mpr (zero_le_one.trans hκ)))
  refine (boussinesq_scaledRight_inexact_of_defect K P Y W hP hW hq hA hY).trans_eq ?_
  ring

/-- The unrelaxed right operator in the sheared coordinates has its
complex field of values in the disk centered at `κ` of radius
`κ - 3/4`. In particular the real part is bounded below by `3/4`. -/
theorem boussinesq_lsc_scaledRight_numericalRange {A : Matrix i i ℝ} {κ : ℝ}
    (hκ : 1 ≤ κ) (hA : ‖1 - κ⁻¹ • A‖ ≤ 1 - (3 / 4) * κ⁻¹) {z : ℂ}
    (hz : z ∈ (toEuclideanLin (complexify A)).numericalRange) :
    ‖z - (κ : ℂ)‖ ≤ κ - 3 / 4 ∧ 3 / 4 ≤ z.re := by
  have hk : 0 < κ := zero_lt_one.trans_le hκ
  let c : ℂ := (κ⁻¹ : ℝ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (inv_ne_zero hk.ne')
  have hcz : c * z ∈ (toEuclideanLin (complexify (κ⁻¹ • A))).numericalRange := by
    simpa only [c, zero_smul, add_zero, complexify_smul, map_smul] using
      (LinearMap.mem_numericalRange_smul_add hc 0 z).mpr hz
  have hs := boussinesq_scaledRight_numericalRange hA hcz
  have hmul : (κ : ℂ) * c = 1 := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hk.ne', Complex.ofReal_one]
  have he : z - (κ : ℂ) = (κ : ℂ) * (c * z - 1) := by
    rw [mul_sub, ← mul_assoc, hmul, one_mul, mul_one]
  have hb : ‖z - (κ : ℂ)‖ ≤ κ - 3 / 4 := by
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    calc
      _ ≤ κ * (1 - (3 / 4) * κ⁻¹) := mul_le_mul_of_nonneg_left hs hk.le
      _ = _ := by rw [mul_sub, mul_one, mul_left_comm κ, mul_inv_cancel₀ hk.ne', mul_one]
  refine ⟨hb, ?_⟩
  have hr : -(z.re - κ) ≤ |z.re - κ| := neg_le_abs _
  have hn : |z.re - κ| ≤ ‖z - (κ : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (κ : ℂ))
  linarith only [hr, hn, hb]

end GMRES

section FittedCavity

open MeasureTheory Module SobolevMultiIndex TopologicalSpace
open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

private theorem cavityLSCGMRES_bounded (L H : ℝ) :
    Bornology.IsBounded (rectangularCavity L H : Set (FlowSpace 2)) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance cavityLSCGMRESMeasureFinite :
    IsFiniteMeasure (volume.restrict (rectangularCavity L H : Set (FlowSpace 2))) :=
  isFiniteMeasure_restrict.mpr (cavityLSCGMRES_bounded L H).measure_lt_top.ne

local instance cavityLSCGMRESVertexDecidableEq {I : Type}
    (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq M.Vertex :=
  Classical.decEq _

local notation "G" => rectangularCavity L H
local notation "E" => cavityL4Embedding hL hH

section FixedMesh

variable {I : Type} [Finite I] [Nontrivial I]
variable (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
  (R : PoissonRectangleSideRefinement M) (heating : CavityHeating) (anchor : M.Vertex)

local notation "Xv" => stokesRectangleQ2VelocitySpace M
local notation "Qp" => stokesRectangleQ1MeanZero M
local notation "Xt" => cavityFittedTemperatureSpace M hL hH heating
local notation "φ" => cavityQ2NodalVelocityBasis hL hH M R
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M anchor
local notation "χ" => cavityFittedTemperatureBasis M hL hH heating
local notation "υ" => CavityQ2FreeNode M × Fin 2
local notation "πF" => {x : M.Vertex // x ≠ anchor}
local notation "τF" => Fin (finrank ℝ Xt)
local notation "B" => mixedStokesDivergence G φ ψ
local notation "T" => cavityQ2NodalLSCWeight hL hH M R

omit [Nontrivial I] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
-- Assemble the zero-wind momentum form before comparing its quadratic energies.
/-- The actual nodal momentum quadratic form is twice the velocity mass
plus the physical viscous stiffness contribution at zero frozen wind. -/
theorem cavityQ2Nodal_zeroWind_momentum_energy
    (D : BoussinesqStepData (rectangularCavity L H)) (hw : D.wind = 0) (x : υ → ℝ) :
    energy (boussinesqVelocityMatrix E D Xv φ) x =
      2 * energy (unsteadyVelocityMass G φ) x +
        (D.viscosity * D.step) * energy (mixedStokesStiffness G φ) x := by
  have hvz (u v : StokesVelocity G) : navierStokesConvection G E D.wind u v = 0 := by
    rw [hw]
    simp
  have hm : (fun i j => boussinesqVelocityMass G (φ j) (φ i) : Matrix υ υ ℝ) =
      unsteadyVelocityMass G φ := by
    ext i j
    exact boussinesqVelocityMass_eq_unsteady _ _
  rw [boussinesqVelocityMatrix_eq_equation_10_40, equation_10_40, hm]
  simp only [hvz]
  change energy ((2 : ℝ) • unsteadyVelocityMass G φ + (D.viscosity * D.step) •
      mixedStokesStiffness G φ + D.step • (0 : Matrix υ υ ℝ)) x = _
  simp only [smul_zero, add_zero, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]

omit [Nontrivial I] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
-- Compare the actual mass and stiffness forms in the nodal mass coordinates.
/-- Energy comparison for the fitted zero-wind momentum block in the
actual diagonal nodal mass. -/
theorem cavityQ2Nodal_zeroWind_momentum_comparison
    (D : BoussinesqStepData (rectangularCavity L H)) (hw : D.wind = 0)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) {a κ : ℝ}
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a * energy T x)
    (hstep : D.viscosity * D.step * a ≤ κ / 2 - 25 / 8) :
    let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
    (∀ x, (1 / 2 : ℝ) * energy T x ≤ energy F x) ∧
      (∀ x, energy F x ≤ (κ * (1 / 2)) * energy T x) := by
  intro F
  have hT : (T).PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hform (x : υ → ℝ) : energy F x =
      2 * energy (unsteadyVelocityMass G φ) x +
        (D.viscosity * D.step) * energy (mixedStokesStiffness G φ) x :=
    cavityQ2Nodal_zeroWind_momentum_energy hL hH M R D hw x
  have hmass := cavityQ2NodalVelocityMass_diagonalBounds hL hH M R
  have hcoeff : 0 ≤ D.viscosity * D.step := mul_nonneg hν hk
  have hlo (x : υ → ℝ) : (1 / 2 : ℝ) * energy T x ≤ energy F x := by
    have hst : 0 ≤ energy (mixedStokesStiffness G φ) x := by
      change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j => stokesVelocityForm G (φ j) (φ i)) *ᵥ x)
      rw [boussinesq_basis_form_pair φ (stokesVelocityForm G) x x]
      exact stokesVelocityForm_self_nonneg G _
    have hm : (1 / 4 : ℝ) * energy T x ≤ energy (unsteadyVelocityMass G φ) x := (hmass x).1
    rw [hform]
    linarith only [hm, mul_nonneg hcoeff hst]
  have hhi (x : υ → ℝ) : energy F x ≤ (κ * (1 / 2)) * energy T x := by
    have ht : 0 ≤ energy T x := by
      simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg x
    have hm : energy (unsteadyVelocityMass G φ) x ≤ (25 / 16 : ℝ) * energy T x := (hmass x).2
    rw [hform]
    calc
      _ ≤ 2 * ((25 / 16 : ℝ) * energy T x) + (D.viscosity * D.step) * (a * energy T x) :=
        add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
          (mul_le_mul_of_nonneg_left (hstiff x) hcoeff)
      _ = (25 / 8 + D.viscosity * D.step * a) * energy T x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hstep]) ht
  exact ⟨hlo, hhi⟩

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- The momentum, pressure, and heat coefficients have independent finite carriers.
set_option maxHeartbeats 2200000 in
-- Use the actual nodal mass equivalents and the verified stiffness bound.
/-- **Section 11.3** of [elman2014finite]. On the fitted Q₂/Q₁ cavity,
the zero-wind exact-block diagonal-mass LSC preconditioner has a full
right-GMRES contraction in the sheared residual coordinates. A stiffness
bound in the actual diagonal nodal mass gives the explicit step condition. -/
theorem cavityQ2Nodal_lsc_zeroWind_of_stiffness_le
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData (rectangularCavity L H)) (hw : D.wind = 0)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    {a κ : ℝ} (hκ : 1 ≤ κ)
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a * energy T x)
    (hstep : D.viscosity * D.step * a ≤ κ / 2 - 25 / 8) :
    let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
    let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D Xt χ
    let U : Matrix υ τF ℝ := (D.step / 2) • equation_11_29 Xv Xt φ χ D
    let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D
    BoussinesqLSCShearedBounds (v := υ) (p := πF) (t := τF) K F B U Ht T κ := by
  intro F Ht U K
  obtain ⟨hF, hHt⟩ := boussinesq_zeroWind_blocks_posDef φ χ E D hw hk hν hε
  have hT : (T).PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hB : Function.Injective (Bᵀ).mulVec :=
    cavityQ2NodalDivergence_transpose_injective hL hH M R anchor hρ hshape
  obtain ⟨hlo, hhi⟩ :=
    cavityQ2Nodal_zeroWind_momentum_comparison hL hH M R D hw hk hν hstiff hstep
  have hK : K = boussinesqSystemMatrix F B U Ht :=
    boussinesqBlockMatrix_eq_systemMatrix E D Xv Qp Xt φ ψ χ
  rw [hK]
  exact boussinesq_lsc_scaledRight_norm F T B U Ht hF hT hHt hB (by norm_num) hκ hlo hhi


set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- The stiffness bound and rank argument depend on the physical fitted mesh.
set_option maxHeartbeats 2100000 in
-- Choose a positive timestep threshold independent of the wind-free step data.
/-- Every finite fitted cavity mesh in this construction admits a positive
timestep threshold for zero-wind diagonal-mass LSC, with common rate
`10/11` in the sheared coordinates and the indicated viscosity range. The
threshold may depend on the mesh. -/
theorem cavityQ2Nodal_lsc_zeroWind_smallStep {νmax : ℝ} (hνmax : 0 ≤ νmax) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (D : BoussinesqStepData (rectangularCavity L H)),
      D.wind = 0 → 0 ≤ D.step → D.step ≤ k₀ →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
      let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D Xt χ
      let U : Matrix υ τF ℝ := (D.step / 2) • equation_11_29 Xv Xt φ χ D
      let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D
      BoussinesqLSCShearedBounds (v := υ) (p := πF) (t := τF) K F B U Ht T (33 / 4) := by
  have hT : (T).PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  obtain ⟨_, _, _, _, a, ha, _, hstiff⟩ := lsc_weight_energy_comparisons hT
    (unsteadyVelocityMass_posDef G φ) (mixedStokesStiffness G φ)
  let k₀ := (1 + νmax * a)⁻¹
  have hka : 0 < 1 + νmax * a := by positivity
  obtain ⟨ρ, hρ⟩ := (Set.finite_range (fun i => (M.cells i).aspect)).bddAbove
  refine ⟨k₀, inv_pos.mpr hka, fun D hw hk hk₀ hν hνb hε => ?_⟩
  have hstep : D.viscosity * D.step * a ≤ (33 / 4 : ℝ) / 2 - 25 / 8 := by
    calc
      _ ≤ (νmax * k₀) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul hνb hk₀ hk hνmax) ha
      _ = (νmax * a) / (1 + νmax * a) := by dsimp only [k₀]; rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_one hka).mpr (le_add_of_nonneg_left zero_le_one)
      _ = _ := by norm_num
  exact cavityQ2Nodal_lsc_zeroWind_of_stiffness_le hL hH M R heating anchor
    (show 1 ≤ max 1 ρ from le_max_left _ _)
    (fun i => (hρ (Set.mem_range_self i)).trans (le_max_right _ _))
    D hw hk hν hε (by norm_num) hstiff hstep

end FixedMesh

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- The fitted coefficient indices depend on the mesh level and heating class.
set_option maxHeartbeats 3000000 in
-- Choose the uniform velocity inverse constant before selecting the timestep.
/-- On a shape-regular quasi-uniform fitted cavity family, with zero frozen
wind, bounded viscosity and `k ≤ σ h²`, the actual nodal LSC right operator
has a sheared residual GMRES rate with a common constant. -/
theorem cavityQ2Nodal_lsc_zeroWind_quadraticStep
    {J : Type} {I : J → Type} [∀ j, Fintype (I j)] [∀ j, Nontrivial (I j)]
    (N : ∀ j, PoissonRectangleQ1Mesh (rectangularCavity L H) (I j))
    (R : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size)
    {νmax σ : ℝ} (hνmax : 0 ≤ νmax) (hσ : 0 ≤ σ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ j (heating : CavityHeating) (anchor : (N j).Vertex)
      (D : BoussinesqStepData (rectangularCavity L H)),
      D.wind = 0 → 0 ≤ D.step → D.step ≤ σ * (N j).meshSize ^ 2 →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      let Xv := stokesRectangleQ2VelocitySpace (N j)
      let Xt := cavityFittedTemperatureSpace (N j) hL hH heating
      let φ := cavityQ2NodalVelocityBasis hL hH (N j) (R j)
      let ψ := stokesFittedTaylorHoodPressureBasis (N j) anchor
      let χ := cavityFittedTemperatureBasis (N j) hL hH heating
      let F := boussinesqVelocityMatrix E D Xv φ
      let Ht := boussinesqTemperatureMatrix E D Xt χ
      let U := (D.step / 2) • equation_11_29 Xv Xt φ χ D
      let K := cavityQ2NodalBoussinesqMatrix hL hH (N j) (R j) heating anchor D
      BoussinesqLSCShearedBounds K F (mixedStokesDivergence G φ ψ) U Ht
        (cavityQ2NodalLSCWeight hL hH (N j) (R j)) κ := by
  obtain ⟨C, hC, hinv⟩ := cavityQ2NodalVelocity_inverse_family hL hH N R hshape hδ hquasi
  obtain ⟨ρ, hρ⟩ := hshape
  let κ := 25 / 4 + (25 / 8) * (νmax * σ * C ^ 2)
  have hκ : 1 ≤ κ := by
    dsimp only [κ]
    linarith only [show 0 ≤ (25 / 8 : ℝ) * (νmax * σ * C ^ 2) by positivity]
  refine ⟨κ, hκ, fun j heating anchor D hw hk hkMesh hν hνb hε => ?_⟩
  let h := (N j).meshSize
  let a := (25 / 16) * (C / h) ^ 2
  have hh : 0 < h := poissonRectangleMeshSize_pos (N j)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hhSq : h ^ 2 * (C / h) ^ 2 = C ^ 2 := by field_simp
  have hstep : D.viscosity * D.step * a ≤ κ / 2 - 25 / 8 := by
    calc
      _ ≤ (νmax * (σ * h ^ 2)) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul hνb hkMesh hk hνmax) ha
      _ = (25 / 16) * (νmax * σ * (h ^ 2 * (C / h) ^ 2)) := by dsimp only [a]; ring
      _ = _ := by rw [hhSq]; dsimp only [κ]; ring
  exact cavityQ2Nodal_lsc_zeroWind_of_stiffness_le hL hH (N j) (R j) heating anchor
    (show 1 ≤ max 1 ρ from le_max_left _ _)
    (fun i => (hρ j i).2.trans (le_max_right _ _)) D hw hk hν hε hκ
    (fun x => (hinv j x).2) hstep

end FittedCavity

end

end ElmanSilvesterWathen.Chapter11
