/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.BoundaryLSCVariational
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityBoundaryLSC
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityLSCGMRES
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityLSCPhysicalRate
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityStripMesh

/-!
# Weighted GMRES with the fitted cavity boundary-adjusted LSC factor

The boundary-adjustment error occupies only the pressure diagonal after
right preconditioning and the residual shear. The inverse-pressure estimate
from (9.47) gives a full thermofluid contraction for the actual adjusted
factor in symmetric and advective reference metrics.

## Deviations from the source

* **Section 11.3** (reading). The physical bounds concern minimum residual in
  the sheared norm. Bounded conservative tangential winds allow a common
  rate on fine meshes with quadratic timesteps and the stated wall-weight
  margin. The zero-wind comparison also covers fixed linear approximate
  applications with a defect bound. On the all-tagged two-square
  mesh every positive weight gives the ordinary nodal LSC factor. On the
  one-row strip meshes the physical mass comparison also gives a weighted
  residual polynomial bound at the IFISS weight with a short timestep.
-/

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator Polynomial

namespace ElmanSilvesterWathen.Chapter11

open Chapter09

noncomputable section

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

private theorem boundary_l2Norm_of_pair {i : Type*} [Fintype i] [DecidableEq i]
    (D : Matrix i i ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x y, (y ⬝ᵥ (D *ᵥ x)) ^ 2 ≤ a ^ 2 * (y ⬝ᵥ y) * (x ⬝ᵥ x)) :
    ‖D‖ ≤ a := by
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le D ha fun x => ?_
  let y := toEuclideanLin D x
  by_cases hy : ‖y‖ = 0
  · exact hy ▸ mul_nonneg ha (norm_nonneg x)
  have hmul : D *ᵥ WithLp.ofLp x = WithLp.ofLp y := rfl
  have hs := h (WithLp.ofLp x) (WithLp.ofLp y)
  rw [hmul, dotProduct_self_eq_norm_sq, dotProduct_self_eq_norm_sq] at hs
  change (‖y‖ ^ 2) ^ 2 ≤ a ^ 2 * ‖y‖ ^ 2 * ‖x‖ ^ 2 at hs
  have hcancel : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 * ((a * ‖x‖) ^ 2) := by
    convert hs using 1 <;> ring
  have hb := le_of_mul_le_mul_left hcancel (sq_pos_of_ne_zero hy)
  exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg ha (norm_nonneg x))).mp hb

private theorem boundary_conjugate_pressure {p : Type*} [Fintype p] [DecidableEq p]
    {S Q : Matrix p p ℝ} (hS : S.PosDef) (hGram : Qᵀ * Q = S⁻¹)
    (D : Matrix p p ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x y, (y ⬝ᵥ (D *ᵥ x)) ^ 2 ≤ a ^ 2 * energy S⁻¹ y * energy S⁻¹ x) :
    let Z := Q⁻¹ᵀ * D * Q⁻¹
    Z * Q = Q * (S * D) ∧ ‖Z‖ ≤ a := by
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
  constructor
  · dsimp only [Z]
    rw [nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hQ),
      ← hQS, Matrix.mul_assoc]
  · apply boundary_l2Norm_of_pair Z ha
    intro x y
    have he (w : p → ℝ) : energy S⁻¹ (Q⁻¹ *ᵥ w) = w ⬝ᵥ w := by
      rw [← hGram, ← mulVec_mulVec, dotProduct_transpose_mulVec, mulVec_nonsing_inv_mulVec hQ]
    have hz : y ⬝ᵥ (Z *ᵥ x) = (Q⁻¹ *ᵥ y) ⬝ᵥ (D *ᵥ (Q⁻¹ *ᵥ x)) := by
      dsimp only [Z]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
    rw [hz]
    simpa only [he] using h (Q⁻¹ *ᵥ x) (Q⁻¹ *ᵥ y)

private theorem boundary_diag_norm_le {i j : Type*} [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] (A : Matrix i i ℝ) (C : Matrix j j ℝ)
    {q : ℝ} (hA : ‖A‖ ≤ q) (hC : ‖C‖ ≤ q) : ‖fromBlocks A 0 0 C‖ ≤ q := by
  refine (l2_opNorm_fromBlocks_le (μ := q) (γ := 0) (δ := q)
    hA (by simp) (by simp) hC).trans_eq ?_
  simp

section Blocks

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
variable [DecidableEq v] [DecidableEq p] [DecidableEq t]

local notation "Idx" => (v ⊕ p) ⊕ t

/-- Contraction certificate for a full right LSC factor with relaxation
`ω` and rate `q` in sheared inverse-block residual coordinates. -/
def BoussinesqRightLSCContraction (K P : Matrix Idx Idx ℝ)
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (ω q : ℝ) : Prop :=
  ∃ V : Matrix v v ℝ, ∃ Q : Matrix p p ℝ, ∃ J : Matrix t t ℝ,
    Vᵀ * V = F⁻¹ ∧ Qᵀ * Q = (boussinesqSchur F B)⁻¹ ∧ Jᵀ * J = H⁻¹ ∧
      let W := boussinesqShearedResidualCoordinates V Q J U H
      IsUnit W ∧ IsUnit P ∧ ‖1 - ω • boussinesqScaledRightMatrix K P⁻¹ W‖ ≤ q

/-- The contraction certificate using the wall perturbation margin. -/
abbrev BoussinesqBoundaryLSCShearedBounds (K P : Matrix Idx Idx ℝ)
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (κ : ℝ) : Prop :=
  BoussinesqRightLSCContraction K P F B U H κ⁻¹ (1 - (3 / 8) * κ⁻¹)

private def boundaryPressureEmbed (Z : Matrix p p ℝ) : Matrix Idx Idx ℝ :=
  fromBlocks (fromBlocks 0 0 0 Z) 0 0 0

private theorem boundaryPressureEmbed_norm (Z : Matrix p p ℝ) :
    ‖boundaryPressureEmbed (v := v) (t := t) Z‖ ≤ ‖Z‖ := by
  have hInner : ‖fromBlocks (0 : Matrix v v ℝ) 0 0 Z‖ ≤ ‖Z‖ :=
    boundary_diag_norm_le _ _ (by simp) le_rfl
  exact boundary_diag_norm_le _ _ hInner (by simp)

set_option maxHeartbeats 2300000 in
-- Isolate the pressure diagonal before comparing the two right factors.
/-- With positive wall weight and the stated margin, the boundary-adjusted LSC
factor is invertible and gives a contraction for the full right operator. -/
theorem boussinesq_boundaryLSC_scaledRight_norm (d : v → ℝ) (hd : ∀ i, 0 < d i)
    (tag : v → Bool) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ) (H : Matrix t t ℝ)
    (hF : F.PosDef) (hH : H.PosDef) (hB : Function.Injective Bᵀ.mulVec)
    {η κ : ℝ} (hη : 0 < η) (hκ : 1 ≤ κ) (hwall : κ * (ε⁻¹ - 1) ≤ 3 / 8)
    (hlo : ∀ x, η * energy (diagonal d) x ≤ energy F x)
    (hhi : ∀ x, energy F x ≤ (κ * η) * energy (diagonal d) x) :
    let L := boundaryAdjustedLeastSquaresCommutator (diagonal d) F
      (leastSquaresCommutatorBoundaryWeight (diagonal d) tag ε) B
    let P := boussinesqTriangularApproximation F B U H L
    BoussinesqBoundaryLSCShearedBounds (boussinesqSystemMatrix F B U H) P F B U H κ := by
  intro L P
  let T := diagonal d
  let K := boussinesqSystemMatrix F B U H
  let S := boussinesqSchur F B
  let L₀ := leastSquaresCommutatorPreconditioner T F B
  let P₀ := boussinesqTriangularApproximation F B U H L₀
  let D := L⁻¹ - L₀⁻¹
  let a := κ * (ε⁻¹ - 1)
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  have ha : 0 ≤ a := mul_nonneg hκ₀.le (sub_nonneg.mpr ((one_le_inv₀ hε).mpr hε₁))
  have hT : T.PosDef := posDef_diagonal_iff.mpr hd
  have hS : S.PosDef := pressureDivergenceLaplacian_posDef_of_injective hF B hB
  have hFpos (x : v → ℝ) (hx : x ≠ 0) : 0 < energy F x := by
    simpa only [star_trivial] using hF.dotProduct_mulVec_pos hx
  obtain ⟨_, _, hL₀⟩ := leastSquaresCommutator_factors_of_injective hT B hB hFpos
  obtain ⟨hL, hdiff⟩ := boundaryAdjustedLSC_inv_perturbation d hd tag hε hε₁ F hF B hB
    hη hκ (hwall.trans_lt (by norm_num)) hlo hhi
  have hP : IsUnit P :=
    boussinesqTriangularApproximation_isUnit F B U H L hF.isUnit hL hH.isUnit
  obtain ⟨V, Q, J, hV, hQ, hJ, hW, _, hbase⟩ :=
    boussinesq_lsc_scaledRight_norm F T B U H hF hT hH hB hη.le hκ hlo hhi
  let W := boussinesqShearedResidualCoordinates V Q J U H
  let Z := Q⁻¹ᵀ * D * Q⁻¹
  obtain ⟨hZQ, hZ⟩ := boundary_conjugate_pressure hS hQ D ha hdiff
  change Z * Q = Q * (S * D) at hZQ
  change ‖Z‖ ≤ a at hZ
  have hsep : K * P⁻¹ = K * P₀⁻¹ + boundaryPressureEmbed (v := v) (t := t) (S * D) := by
    dsimp only [K, P, P₀]
    rw [boussinesq_rightPreconditioned F B U H L hF.isUnit hL hH.isUnit,
      boussinesq_rightPreconditioned F B U H L₀ hF.isUnit hL₀ hH.isUnit]
    have hp : S * L₀⁻¹ + S * D = S * L⁻¹ := by dsimp only [D]; rw [mul_sub]; abel
    simp only [boussinesqRightFactor, boundaryPressureEmbed, fromBlocks_add, add_zero,
      fromBlocks_inj, and_true, true_and]
    exact hp.symm
  have hInter : boundaryPressureEmbed Z * W = W * boundaryPressureEmbed (S * D) := by
    simp [W, boussinesqShearedResidualCoordinates, boundaryPressureEmbed, fromBlocks_multiply,
      fromBlocks_mul_fromRows, hZQ]
  let A := boussinesqScaledRightMatrix K P⁻¹ W
  let A₀ := boussinesqScaledRightMatrix K P₀⁻¹ W
  let E : Matrix Idx Idx ℝ := boundaryPressureEmbed Z
  have hconj : A = A₀ + E := by
    dsimp only [A, A₀, E, boussinesqScaledRightMatrix]
    rw [hsep, mul_add, add_mul, ← hInter,
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hW)]
  have hEn : ‖E‖ ≤ a := (boundaryPressureEmbed_norm Z).trans hZ
  refine ⟨V, Q, J, hV, hQ, hJ, hW, hP, ?_⟩
  change ‖1 - κ⁻¹ • A‖ ≤ _
  rw [hconj, smul_add, ← sub_sub]
  calc
    _ ≤ ‖1 - κ⁻¹ • A₀‖ + ‖κ⁻¹ • E‖ := norm_sub_le _ _
    _ ≤ (1 - (3 / 4) * κ⁻¹) + κ⁻¹ * (3 / 8) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ₀.le)]
      exact add_le_add hbase (mul_le_mul_of_nonneg_left (hEn.trans hwall)
        (inv_nonneg.mpr hκ₀.le))
    _ = _ := by ring

set_option maxHeartbeats 8500000 in
-- Compare only the pressure diagonal while retaining the exact advective momentum and heat solves.
/-- The boundary-adjusted LSC factor has a uniform weighted convergence
rate under simultaneous small relative wind and wall-weight changes. The
same reference velocity and pressure metrics are used for both changes. -/
theorem boussinesq_boundaryLSC_shearedRate_of_relativeMomentum
    (d : v → ℝ) (hd : ∀ i, 0 < d i) (tag : v → Bool) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (F₀ F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ) (H : Matrix t t ℝ)
    (hF₀ : F₀.PosDef) (hH : IsUnit H) (hB : Function.Injective Bᵀ.mulVec)
    {η κ : ℝ} (hη : 0 < η) (hκ : 1 ≤ κ) (hwall : κ * (ε⁻¹ - 1) ≤ 1 / 16)
    (hlo : ∀ x, η * energy (diagonal d) x ≤ energy F₀ x)
    (hhi : ∀ x, energy F₀ x ≤ (κ * η) * energy (diagonal d) x)
    (hFlo : ∀ x, η * energy (diagonal d) x ≤ energy F x)
    (hwind : ∀ V : Matrix v v ℝ, Vᵀ * V = F₀⁻¹ →
      ‖V * (F - F₀) * Vᵀ‖ ≤ (16 * κ)⁻¹) :
    let L := boundaryAdjustedLeastSquaresCommutator (diagonal d) F
      (leastSquaresCommutatorBoundaryWeight (diagonal d) tag ε) B
    let P := boussinesqTriangularApproximation F B U H L
    BoussinesqRelaxedRightContraction (boussinesqSystemMatrix F B U H) P
      κ⁻¹ (1 - (1 / 4) * κ⁻¹) := by
  intro L P
  let T := diagonal d
  let K := boussinesqSystemMatrix F B U H
  let L₀ := leastSquaresCommutatorPreconditioner T F B
  let P₀ := boussinesqTriangularApproximation F B U H L₀
  let a := 2 * κ * (ε⁻¹ - 1)
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have ha : 0 ≤ a := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((one_le_inv₀ hε).mpr hε₁))
  have hab : a ≤ 1 / 8 := by dsimp only [a]; linarith only [hwall]
  have hT : T.PosDef := posDef_diagonal_iff.mpr hd
  have hS₀ : (boussinesqSchur F₀ B).PosDef :=
    pressureDivergenceLaplacian_posDef_of_injective hF₀ B hB
  have hFenergy (x : v → ℝ) (hx : x ≠ 0) : 0 < energy F x :=
    (mul_pos hη (by simpa only [star_trivial] using hT.dotProduct_mulVec_pos hx)).trans_le (hFlo x)
  have hF : IsUnit F :=
    isUnit_of_posDef_hermitianPart ((posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
      (by simpa only [star_trivial, RCLike.re_to_real] using hFenergy))
  obtain ⟨_, hC₀, hL₀⟩ := leastSquaresCommutator_factors_of_injective hT B hB hFenergy
  obtain ⟨V, Q, Jt, hVG, hQG, hW, _, hbase⟩ :=
    boussinesq_nodalLSC_shearedRate_of_relativeMomentum F₀ F T B U H hF₀ hT hH hB
      hFenergy hη.le hκ hlo hhi hwind
  obtain ⟨hV, hV₀⟩ := boussinesq_inverseGram_normalize hF₀.isUnit hVG
  obtain ⟨hQ, hQ₀⟩ := boussinesq_inverseGram_normalize hS₀.isUnit hQG
  let W := boussinesqShearedResidualCoordinates V Q Jt U H
  have hJt : IsUnit Jt := by
    have hw : IsUnit W := hW
    unfold W boussinesqShearedResidualCoordinates at hw
    exact (isUnit_fromBlocks_zero₂₁.mp hw).2
  let J := Q * B * Vᵀ
  let E := V * (F - F₀) * Vᵀ
  let R := (1 : Matrix v v ℝ) + E
  have hR : V * F * Vᵀ = R := by
    dsimp only [R, E]
    rw [Matrix.mul_sub, Matrix.sub_mul, hV₀]
    abel
  have hJ : J * Jᵀ = 1 := by
    dsimp only [J]
    rw [transpose_mul, transpose_mul, transpose_transpose]
    calc
      _ = Q * (B * (Vᵀ * V) * Bᵀ) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVG, ← boussinesqSchur]; exact hQ₀
  have hJnorm : ‖Jᵀ‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hJ
  have he₁ : ‖E‖ ≤ 1 / 16 := (hwind V hVG).trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hκ]))
  have he : ‖E‖ < 1 := he₁.trans_lt (by norm_num)
  have hFnorm : ‖V * F * Vᵀ‖ ≤ 2 := by
    have hone : ‖(1 : Matrix v v ℝ)‖ ≤ 1 := by
      rw [cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    rw [hR]
    exact (norm_add_le _ _).trans (by linarith only [hone, he₁])
  have hFcont := boussinesqMomentum_pairing_sq_le_of_normalized F₀ F V hF₀ hVG
    (by norm_num : (0 : ℝ) ≤ 2) hFnorm
  obtain ⟨hL, hdiff⟩ := boundaryAdjustedLSC_inv_perturbation_of_reference d hd tag hε hε₁
    F₀ F hF₀ B hB hη hκ (by norm_num : (0 : ℝ) ≤ 2) (hab.trans_lt (by norm_num))
    hlo hhi hFlo hFcont
  have hrow := (cavityLSC_normalized_factors F T V B Q hT hB hV hQ
    (isUnit_of_posDef_hermitianPart hC₀)).1
  change _ = J * (V * F * Vᵀ)⁻¹ at hrow
  rw [hR] at hrow
  have hSchur : Q * boussinesqSchur F B * Qᵀ = (J * R⁻¹) * Jᵀ := by
    rw [← hrow]
    simp only [J, transpose_mul, transpose_transpose]
    change Q * (B * F⁻¹ * Bᵀ) * Qᵀ =
      (Q * B * F⁻¹ * V⁻¹) * (V * (Bᵀ * Qᵀ))
    rw [← Matrix.mul_assoc (Q * B * F⁻¹ * V⁻¹) V,
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hV)]
    simp only [Matrix.mul_assoc]
  have hSnorm : ‖Q * boussinesqSchur F B * Qᵀ‖ ≤ 2 := by
    have hrowdiff := (cavityLSC_normalized_pressure_perturbation J (0 : Matrix v p ℝ) E
      (κ := 0) hJ (by simp) he).1
    change ‖J * R⁻¹ - J‖ ≤ ‖E‖ / (1 - ‖E‖) at hrowdiff
    have hsmall : ‖E‖ / (1 - ‖E‖) ≤ 1 :=
      (div_le_iff₀ (sub_pos.mpr he)).mpr (by linarith only [he₁])
    have hdiff : ‖(J * R⁻¹) * Jᵀ - 1‖ ≤ 1 := by
      rw [← hJ, ← Matrix.sub_mul]
      exact (l2_opNorm_mul _ _).trans
        ((mul_le_mul (hrowdiff.trans hsmall) hJnorm (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _))
    have hone : ‖(1 : Matrix p p ℝ)‖ ≤ 1 := by
      rw [cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    rw [hSchur, ← sub_add_cancel ((J * R⁻¹) * Jᵀ) 1]
    exact (norm_add_le _ _).trans (by linarith only [hdiff, hone])
  let D := L⁻¹ - L₀⁻¹
  let Z := Q⁻¹ᵀ * D * Q⁻¹
  obtain ⟨_, hZ⟩ := boundary_conjugate_pressure hS₀ hQG D ha hdiff
  change ‖Z‖ ≤ a at hZ
  have hdiag : ‖Q * (boussinesqSchur F B * L⁻¹) * Q⁻¹ -
      Q * (boussinesqSchur F B * L₀⁻¹) * Q⁻¹‖ ≤ 1 / 4 := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.mul_sub]
    change ‖Q * (boussinesqSchur F B * D) * Q⁻¹‖ ≤ _
    have hQt : IsUnit Qᵀ.det := by
      rw [det_transpose]
      exact (isUnit_iff_isUnit_det _).mp hQ
    rw [show Q * (boussinesqSchur F B * D) * Q⁻¹ =
        (Q * boussinesqSchur F B * Qᵀ) * Z by
      dsimp only [Z]
      rw [← Matrix.mul_assoc _ (Q⁻¹ᵀ * D), ← Matrix.mul_assoc _ Q⁻¹ᵀ,
        Matrix.mul_assoc (Q * boussinesqSchur F B), transpose_nonsing_inv,
        mul_nonsing_inv _ hQt, Matrix.mul_one]
      simp only [Matrix.mul_assoc]]
    refine (l2_opNorm_mul _ _).trans ?_
    exact (mul_le_mul hSnorm hZ (norm_nonneg _) (by norm_num)).trans
      (by linarith only [hab])
  obtain ⟨_, hP, hA⟩ := boussinesq_shearedRight_eq_pressureBlocks
    F B U H L V Q Jt hF hH hL hV hQ hJt
  obtain ⟨_, _, hA₀⟩ := boussinesq_shearedRight_eq_pressureBlocks
    F B U H L₀ V Q Jt hF hH hL₀ hV hQ hJt
  let A := boussinesqScaledRightMatrix K P⁻¹ W
  let A₀ := boussinesqScaledRightMatrix K P₀⁻¹ W
  have hdiff : ‖A - A₀‖ ≤ 1 / 4 := by
    dsimp only [A, A₀, K, P, P₀, W]
    rw [hA, hA₀]
    exact (boussinesq_shearedRight_pressureBlocks_sub_norm ..).trans
      (by simpa only [sub_self, norm_zero, zero_add] using hdiag)
  refine ⟨W, hW, hP, ?_⟩
  change ‖1 - κ⁻¹ • A‖ ≤ _
  rw [show 1 - κ⁻¹ • A = (1 - κ⁻¹ • A₀) - κ⁻¹ • (A - A₀) by module]
  calc
    _ ≤ ‖1 - κ⁻¹ • A₀‖ + ‖κ⁻¹ • (A - A₀)‖ := norm_sub_le _ _
    _ ≤ (1 - (1 / 2) * κ⁻¹) + κ⁻¹ * (1 / 4) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκpos.le)]
      exact add_le_add hbase (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hκpos.le))
    _ = _ := by ring

/-- A minimum-residual iterate for the unrelaxed right operator gives this
reduction of the physical residual measured in the same sheared coordinates.
The physical iterate corresponding to `z` is `P⁻¹ W⁻¹ z`. -/
theorem BoussinesqRightLSCContraction.gmres {K P : Matrix Idx Idx ℝ}
    {F : Matrix v v ℝ} {B : Matrix p v ℝ} {U : Matrix v t ℝ} {H : Matrix t t ℝ}
    {ω q : ℝ} (h : BoussinesqRightLSCContraction K P F B U H ω q) :
    ∃ W : Matrix Idx Idx ℝ, IsUnit W ∧ IsUnit P ∧
      ∀ (b z₀ z : EuclideanSpace ℝ Idx) (m : ℕ),
        Krylov.IsMinResidualIterate
          (toEuclideanLin (boussinesqScaledRightMatrix K P⁻¹ W))
          (toEuclideanLin W b) z₀ m z →
        let r (x : EuclideanSpace ℝ Idx) :=
          b - toEuclideanLin K (toEuclideanLin P⁻¹ (toEuclideanLin W⁻¹ x))
        ‖toEuclideanLin W (r z)‖ ≤ q ^ m * ‖toEuclideanLin W (r z₀)‖ := by
  obtain ⟨V, Q, J, _, _, _, hW, hP, hn⟩ := h
  exact ⟨boussinesqShearedResidualCoordinates V Q J U H, hW, hP,
    fun b z₀ z m hz => boussinesq_scaledRight_gmres_relaxed K P⁻¹ _ hn b z₀ z m hz⟩

/-- The same wall-adjusted factor gives a weighted right-GMRES
iteration bound for a fixed linear approximate inverse. The tolerance is
a scaled operator defect of the full inverse application. -/
theorem BoussinesqBoundaryLSCShearedBounds.gmres_inexact {K P : Matrix Idx Idx ℝ}
    {F : Matrix v v ℝ} {B : Matrix p v ℝ} {U : Matrix v t ℝ} {H : Matrix t t ℝ}
    {κ : ℝ} (hκ : 0 < κ) (h : BoussinesqBoundaryLSCShearedBounds K P F B U H κ) :
    ∃ W : Matrix Idx Idx ℝ, IsUnit W ∧ IsUnit P ∧
      ∀ Y : Matrix Idx Idx ℝ, ‖1 - W * (P * Y) * W⁻¹‖ ≤ (3 / 32) * κ⁻¹ →
      ∀ (b z₀ z : EuclideanSpace ℝ Idx) (m : ℕ),
        Krylov.IsMinResidualIterate
          (toEuclideanLin (boussinesqScaledRightMatrix K Y W))
          (toEuclideanLin W b) z₀ m z →
        let r (x : EuclideanSpace ℝ Idx) :=
          b - toEuclideanLin K (toEuclideanLin Y (toEuclideanLin W⁻¹ x))
        ‖toEuclideanLin W (r z)‖ ≤
          (1 - (3 / 16) * κ⁻¹) ^ m * ‖toEuclideanLin W (r z₀)‖ := by
  obtain ⟨V, Q, J, _, _, _, hW, hP, hn⟩ := h
  let W := boussinesqShearedResidualCoordinates V Q J U H
  refine ⟨W, hW, hP, fun Y hY b z₀ z m hz => ?_⟩
  have hq : 1 - (3 / 8 : ℝ) * κ⁻¹ ≤ 1 :=
    sub_le_self _ (mul_nonneg (by norm_num) (inv_nonneg.mpr hκ.le))
  have hYn : ‖1 - κ⁻¹ • boussinesqScaledRightMatrix K Y W‖ ≤ 1 - (3 / 16) * κ⁻¹ := by
    refine (boussinesq_scaledRight_inexact_of_defect K P Y W hP hW hq hn hY).trans_eq ?_
    ring
  exact boussinesq_scaledRight_gmres_relaxed K Y W hYn b z₀ z m hz

private theorem boundary_fromBlocks_sub {i j k l : Type*}
    (A A' : Matrix i k ℝ) (B B' : Matrix i l ℝ)
    (C C' : Matrix j k ℝ) (D D' : Matrix j l ℝ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

private theorem boundary_ifiss_pressure_relax {Z : Matrix p p ℝ}
    (hn : ‖Z‖ ≤ 6) (hlo : ∀ x, (1 / 12) * (x ⬝ᵥ x) ≤ energy Z x) :
    ‖1 - (1 / 432 : ℝ) • Z‖ ≤ 1 - (1 / 10368 : ℝ) := by
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (by norm_num) fun x => ?_
  let u : p → ℝ := WithLp.ofLp x
  let z : p → ℝ := Z *ᵥ u
  let a : ℝ := 1 / 432
  let w : p → ℝ := u - a • z
  have h₁ : (1 / 12) * (u ⬝ᵥ u) ≤ u ⬝ᵥ z := hlo u
  have hzn : ‖WithLp.toLp 2 z‖ ≤ 6 * ‖x‖ :=
    (l2_opNorm_mulVec Z x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg x))
  have h₂ : z ⬝ᵥ z ≤ 36 * (u ⬝ᵥ u) := by
    rw [dotProduct_self_eq_norm_sq, dotProduct_self_eq_norm_sq]
    calc
      _ ≤ (6 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
      _ = _ := by change _ = 36 * ‖x‖ ^ 2; ring
  have h₃ : w ⬝ᵥ w = (u ⬝ᵥ u) - 2 * a * (u ⬝ᵥ z) + a ^ 2 * (z ⬝ᵥ z) := by
    simp only [w, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm z u]
    ring
  have h₀ : 0 ≤ u ⬝ᵥ u := by rw [dotProduct_self_eq_norm_sq]; positivity
  have hbound : w ⬝ᵥ w ≤ (1 - (1 / 10368 : ℝ)) ^ 2 * (u ⬝ᵥ u) := by
    dsimp only [a] at h₃
    nlinarith only [h₁, h₂, h₃, h₀]
  rw [dotProduct_self_eq_norm_sq, dotProduct_self_eq_norm_sq, ← mul_pow] at hbound
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp
  have hw : toEuclideanLin (1 - (1 / 432 : ℝ) • Z) x = WithLp.toLp 2 w := by
    rw [show x = WithLp.toLp 2 u from rfl, toEuclideanLin_toLp, sub_mulVec, one_mulVec, smul_mulVec]
  rw [hw]
  exact hbound

private theorem boundary_conjugate_pressure_lower {S Q R : Matrix p p ℝ} (hS : S.PosDef)
    (hGram : Qᵀ * Q = S⁻¹)
    (hlo : ∀ x, (1 / 12) * energy S⁻¹ x ≤ energy R x) :
    ∀ x, (1 / 12) * (x ⬝ᵥ x) ≤ energy (Q⁻¹ᵀ * R * Q⁻¹) x := by
  have hQ : IsUnit Q :=
    isUnit_of_mul_isUnit_right (show IsUnit (Qᵀ * Q) from hGram ▸ hS.inv.isUnit)
  intro x
  let y := Q⁻¹ *ᵥ x
  have hy : energy S⁻¹ y = x ⬝ᵥ x := by
    rw [← hGram, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      show Q *ᵥ y = x from mulVec_nonsing_inv_mulVec hQ x]
  have hz : energy (Q⁻¹ᵀ * R * Q⁻¹) x = energy R y := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
  rw [hz, ← hy]
  exact hlo y

/-- Weighted residual polynomial bound for the boundary-adjusted right
operator at the IFISS weight. The first factor removes the two identity
diagonals, after which the damped factors act only on the pressure row. -/
def BoussinesqIFISSLSCPolynomialBound (K P : Matrix Idx Idx ℝ) : Prop :=
  ∃ W : Matrix Idx Idx ℝ, IsUnit W ∧ IsUnit P ∧
    let A := boussinesqScaledRightMatrix K P⁻¹ W
    ∀ m : ℕ, ‖(1 - (1 / 432 : ℝ) • A) ^ m * (1 - A)‖ ≤
      8 * (1 - (1 / 10368 : ℝ)) ^ m

set_option maxHeartbeats 2700000 in
-- The block calculation retains the whole coupled operator from (11.30).
/-- Pressure inverse coercivity and continuity in the exact Schur metric
give the weighted residual certificate with the IFISS constants. -/
theorem boussinesq_ifiss_lsc_polynomial_of_pressure (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (U : Matrix v t ℝ) (H : Matrix t t ℝ) (Pp : Matrix p p ℝ)
    (hF : F.PosDef) (hS : (boussinesqSchur F B).PosDef) (hH : H.PosDef) (hPp : IsUnit Pp)
    (hlo : ∀ x, (1 / 12) * energy (boussinesqSchur F B)⁻¹ x ≤ energy Pp⁻¹ x)
    (hhi : ∀ x y, (y ⬝ᵥ (Pp⁻¹ *ᵥ x)) ^ 2 ≤
      36 * energy (boussinesqSchur F B)⁻¹ y * energy (boussinesqSchur F B)⁻¹ x) :
    BoussinesqIFISSLSCPolynomialBound (v := v) (p := p) (t := t) (boussinesqSystemMatrix F B U H)
      (boussinesqTriangularApproximation F B U H Pp) := by
  let K := boussinesqSystemMatrix F B U H
  let P := boussinesqTriangularApproximation F B U H Pp
  let S := boussinesqSchur F B
  let R := Pp⁻¹
  let a : ℝ := 1 / 432
  let q : ℝ := 1 - 1 / 10368
  have hP : IsUnit P :=
    boussinesqTriangularApproximation_isUnit F B U H Pp hF.isUnit hPp hH.isUnit
  obtain ⟨V, Q, J, _, hQ, _, hW, hbase⟩ := boussinesq_ideal_scaledRight_norm F B U H hF hS hH
  let W := boussinesqShearedResidualCoordinates V Q J U H
  let A := boussinesqScaledRightMatrix K P⁻¹ W
  let A₀ := boussinesqScaledRightMatrix K (equation_11_30 F B U H)⁻¹ W
  let Z := Q⁻¹ᵀ * R * Q⁻¹
  let emb : Matrix p p ℝ → Matrix Idx Idx ℝ := boundaryPressureEmbed
  let E := emb 1
  obtain ⟨hZQ, hZn⟩ := boundary_conjugate_pressure hS hQ R (show (0 : ℝ) ≤ 6 by norm_num)
    (by simpa only [show (6 : ℝ) ^ 2 = 36 by norm_num] using hhi)
  change Z * Q = Q * (S * R) at hZQ
  change ‖Z‖ ≤ 6 at hZn
  have hZlow : ∀ x, (1 / 12) * (x ⬝ᵥ x) ≤ energy Z x :=
    boundary_conjugate_pressure_lower hS hQ hlo
  have hnZ : ‖1 - a • Z‖ ≤ q := boundary_ifiss_pressure_relax hZn hZlow
  have he_mul (X Y : Matrix p p ℝ) : emb X * emb Y = emb (X * Y) := by
    simp [emb, boundaryPressureEmbed, fromBlocks_multiply]
  have he_sub (X Y : Matrix p p ℝ) : emb (X - Y) = emb X - emb Y := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [emb, boundaryPressureEmbed]
  have he_smul (X : Matrix p p ℝ) (c : ℝ) : emb (c • X) = c • emb X := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [emb, boundaryPressureEmbed]
  have heW : E * W = W * E := by
    simp [E, emb, W, boussinesqShearedResidualCoordinates, boundaryPressureEmbed,
      fromBlocks_multiply, fromBlocks_mul_fromRows]
  have hZInter : emb Z * W = W * emb (S * R) := by
    simp [emb, W, boussinesqShearedResidualCoordinates, boundaryPressureEmbed, fromBlocks_multiply,
      fromBlocks_mul_fromRows, hZQ]
  have hR : K * P⁻¹ = boussinesqRightFactor F B U H Pp :=
    boussinesq_rightPreconditioned F B U H Pp hF.isUnit hPp hH.isUnit
  have hrow : E * (1 - K * P⁻¹) = 1 - K * P⁻¹ := by
    rw [hR]
    simp [E, emb, boundaryPressureEmbed, boussinesqRightFactor, ← fromBlocks_one,
      boundary_fromBlocks_sub, fromBlocks_multiply, fromBlocks_mul_fromRows]
  have hRP : (K * P⁻¹) * E = emb (S * R) := by
    rw [hR]
    simp [E, emb, R, S, boundaryPressureEmbed, boussinesqRightFactor, fromBlocks_multiply]
  have hdet := (isUnit_iff_isUnit_det _).mp hW
  let e := (similarityAlgEquiv W hW).symm
  have he (L : Matrix Idx Idx ℝ) : e L = W * L * W⁻¹ := similarityAlgEquiv_symm_apply W hW L
  have heE : e E = E := by rw [he, ← heW, mul_nonsing_inv_cancel_right _ _ hdet]
  have heA : e (K * P⁻¹) = A := he _
  have heD : e (emb (S * R)) = emb Z := by
    rw [he, ← hZInter, mul_nonsing_inv_cancel_right _ _ hdet]
  have hEA : E * (1 - A) = 1 - A := by
    have h := congrArg e hrow
    rwa [map_mul, map_sub, map_one, heA, heE] at h
  have hAE : A * E = emb Z := by
    have h := congrArg e hRP
    rwa [map_mul, heA, heE, heD] at h
  have hsep : K * P⁻¹ = K * (equation_11_30 F B U H)⁻¹ + emb (S * R - 1) := by
    rw [hR, equation_11_30,
      boussinesq_rightPreconditioned F B U H _ hF.isUnit hS.isUnit hH.isUnit]
    have hs : S * S⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS.isUnit)
    have hp : S * S⁻¹ + (S * R - 1) = S * R := by rw [hs]; abel
    simp only [emb, boundaryPressureEmbed, boussinesqRightFactor, fromBlocks_add, add_zero,
      fromBlocks_inj, and_true, true_and]
    exact hp.symm
  have hAA : A = A₀ + emb (Z - 1) := by
    have h := congrArg e hsep
    have heA₀ : e (K * (equation_11_30 F B U H)⁻¹) = A₀ := he _
    rw [he_sub, map_add, map_sub, heA, heA₀, heD] at h
    change e (emb 1) = emb 1 at heE
    rw [heE] at h
    rw [he_sub]
    exact h
  have hAn : ‖1 - A‖ ≤ 8 := by
    rw [hAA, ← sub_sub]
    have hId : ‖(1 : Matrix p p ℝ)‖ ≤ 1 := by
      rw [cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have hE' : ‖emb (Z - 1)‖ ≤ 7 :=
      (boundaryPressureEmbed_norm _).trans ((norm_sub_le _ _).trans (by linarith [hZn, hId]))
    exact (norm_sub_le _ _).trans ((add_le_add hbase hE').trans (by norm_num))
  let L := 1 - a • A
  let D := 1 - a • Z
  have hLE : L * E = emb D := by
    dsimp only [L, D]
    rw [sub_mul, one_mul, smul_mul, hAE, he_sub, he_smul]
  have hpower (m : ℕ) : L ^ m * (1 - A) = emb (D ^ m) * (1 - A) := by
    induction m with
    | zero => simpa only [pow_zero, one_mul, E] using hEA.symm
    | succ m ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← he_mul D (D ^ m)]
      congr 1
      calc
        _ = L * (E * emb (D ^ m)) := by rw [show E = emb 1 from rfl, he_mul, one_mul]
        _ = _ := by rw [← Matrix.mul_assoc, hLE]
  refine ⟨W, hW, hP, fun m => ?_⟩
  change ‖L ^ m * (1 - A)‖ ≤ 8 * q ^ m
  rw [hpower]
  have hn : ‖D ^ m‖ ≤ q ^ m := by
    cases m with
    | zero =>
      simp only [pow_zero]
      rw [cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    | succ m =>
      exact (norm_pow_le' _ (Nat.succ_pos _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hnZ _)
  calc
    _ ≤ ‖emb (D ^ m)‖ * ‖1 - A‖ := l2_opNorm_mul _ _
    _ ≤ q ^ m * 8 := mul_le_mul ((boundaryPressureEmbed_norm _).trans hn) hAn
      (norm_nonneg _) (pow_nonneg (by norm_num [q]) _)
    _ = _ := mul_comm _ _

set_option maxHeartbeats 1300000 in
-- Use the original right operator in the minimum-residual definition.
/-- The first factor in the pressure-row polynomial costs one GMRES
iteration. All further iterations give the stated geometric reduction
of the weighted physical residual. -/
theorem BoussinesqIFISSLSCPolynomialBound.gmres {K P : Matrix Idx Idx ℝ}
    (hc : BoussinesqIFISSLSCPolynomialBound (v := v) (p := p) (t := t) K P) :
    ∃ W : Matrix Idx Idx ℝ, IsUnit W ∧ IsUnit P ∧
      ∀ (b z₀ z : EuclideanSpace ℝ Idx) (m : ℕ),
        Krylov.IsMinResidualIterate
          (toEuclideanLin (boussinesqScaledRightMatrix K P⁻¹ W))
          (toEuclideanLin W b) z₀ (m + 1) z →
        let r (x : EuclideanSpace ℝ Idx) :=
          b - toEuclideanLin K (toEuclideanLin P⁻¹ (toEuclideanLin W⁻¹ x))
        ‖toEuclideanLin W (r z)‖ ≤
          (8 * (1 - (1 / 10368 : ℝ)) ^ m) * ‖toEuclideanLin W (r z₀)‖ := by
  obtain ⟨W, hW, hP, hpoly⟩ := hc
  refine ⟨W, hW, hP, fun b z₀ z m hz => ?_⟩
  intro r
  let A := boussinesqScaledRightMatrix K P⁻¹ W
  let a : ℝ := 1 / 432
  let f : ℝ[X] := (1 - C a * X) ^ m * (1 - X)
  have hd : f.natDegree ≤ m + 1 := by
    have h₁ : ((1 : ℝ[X]) - C a * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans_eq natDegree_X))
    have h₂ : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact natDegree_mul_le.trans (add_le_add
      (by rw [natDegree_pow]; simpa only [mul_one] using Nat.mul_le_mul_left m h₁) h₂)
  have hzero : f.eval 0 = 1 := by simp [f]
  have hf : aeval A f = (1 - a • A) ^ m * (1 - A) := by
    simp only [f, map_pow, map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.smul_def]
  have hn : ‖aeval A f‖ ≤ 8 * (1 - (1 / 10368 : ℝ)) ^ m := by rw [hf]; exact hpoly m
  have hr (x : EuclideanSpace ℝ Idx) :
      toEuclideanLin W (r x) = toEuclideanLin W b - toEuclideanLin A x := by
    simp only [r, A, map_sub, boussinesqScaledRightMatrix, toEuclideanLin_mul_apply]
  rw [hr, hr]
  let v₀ := toEuclideanLin W b - toEuclideanLin A z₀
  have hmv : ‖toEuclideanLin (aeval A f) v₀‖ ≤
      (8 * (1 - (1 / 10368 : ℝ)) ^ m) * ‖v₀‖ :=
    (l2_opNorm_mulVec (aeval A f) v₀).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [toEuclideanLin_aeval] at hmv
  exact (hz.norm_residual_le_norm_aeval f (natDegree_le_iff_degree_le.mp hd) hzero).trans hmv

end Blocks

section FittedCavity

open MeasureTheory Module SobolevMultiIndex TopologicalSpace
open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

private theorem cavityBoundaryGMRES_bounded (L H : ℝ) :
    Bornology.IsBounded (rectangularCavity L H : Set (FlowSpace 2)) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance cavityBoundaryGMRESMeasureFinite :
    IsFiniteMeasure (volume.restrict (rectangularCavity L H : Set (FlowSpace 2))) :=
  isFiniteMeasure_restrict.mpr (cavityBoundaryGMRES_bounded L H).measure_lt_top.ne

local instance cavityBoundaryGMRESVertexDecidableEq {I : Type}
    (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq M.Vertex :=
  Classical.decEq _

local notation "G" => rectangularCavity L H
local notation "V" => FlowSpace 2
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

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- Assemble the actual velocity, heat, and pressure factors on independent carriers.
set_option maxHeartbeats 2300000 in
-- Use the same physical momentum comparison for both mass-based LSC factors.
/-- **Section 11.3** of [elman2014finite]. The actual (9.47) factor on the
fitted zero-wind cavity is invertible and gives geometric decay for the
full right-preconditioned problem in the sheared residual norm. -/
theorem cavityQ2BoundaryLSC_zeroWind_of_stiffness_le
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData (rectangularCavity L H)) (hw : D.wind = 0)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hdiff : 0 ≤ D.diffusivity)
    {a κ : ℝ} (hκ : 1 ≤ κ)
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a * energy T x)
    (hstep : D.viscosity * D.step * a ≤ κ / 2 - 25 / 8)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hwall : κ * (ε⁻¹ - 1) ≤ 3 / 8) :
    let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
    let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D Xt χ
    let U : Matrix υ τF ℝ := (D.step / 2) • equation_11_29 Xv Xt φ χ D
    let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D
    let P := cavityQ2BoundaryLSCPreconditioner hL hH M R heating anchor D ε
    BoussinesqBoundaryLSCShearedBounds (v := υ) (p := πF) (t := τF) K P F B U Ht κ := by
  intro F Ht U K P
  obtain ⟨hF, hHt⟩ := boussinesq_zeroWind_blocks_posDef φ χ E D hw hk hν hdiff
  have hd (i : υ) : 0 < (unsteadyVelocityMass G φ).diag i :=
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hB : Function.Injective (Bᵀ).mulVec :=
    cavityQ2NodalDivergence_transpose_injective hL hH M R anchor hρ hshape
  obtain ⟨hlo, hhi⟩ :=
    cavityQ2Nodal_zeroWind_momentum_comparison hL hH M R D hw hk hν hstiff hstep
  have hK : K = boussinesqSystemMatrix F B U Ht :=
    boussinesqBlockMatrix_eq_systemMatrix E D Xv Qp Xt φ ψ χ
  rw [hK]
  exact boussinesq_boundaryLSC_scaledRight_norm _ hd (cavityQ2BoundaryTangential M)
    hε hε₁ F B U Ht hF hHt hB (by norm_num) hκ hwall hlo hhi

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- The stiffness bound and rank argument depend on the physical fitted mesh.
set_option maxHeartbeats 2100000 in
-- Choose a positive timestep threshold independent of the wind-free step data.
/-- Every finite fitted cavity mesh in this construction admits a positive
timestep threshold for zero-wind boundary-adjusted LSC. Weights in
`[22/23, 1]` give a common rate `21/22` in the sheared coordinates.
The step threshold may depend on the mesh. -/
theorem cavityQ2BoundaryLSC_zeroWind_smallStep {νmax : ℝ} (hνmax : 0 ≤ νmax) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (D : BoussinesqStepData (rectangularCavity L H)) {ε : ℝ},
      D.wind = 0 → 0 ≤ D.step → D.step ≤ k₀ →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      22 / 23 ≤ ε → ε ≤ 1 →
      let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
      let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D Xt χ
      let U : Matrix υ τF ℝ := (D.step / 2) • equation_11_29 Xv Xt φ χ D
      let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D
      let P := cavityQ2BoundaryLSCPreconditioner hL hH M R heating anchor D ε
      BoussinesqBoundaryLSCShearedBounds (v := υ) (p := πF) (t := τF) K P F B U Ht (33 / 4) := by
  have hT : (T).PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  obtain ⟨_, _, _, _, a, ha, _, hstiff⟩ := lsc_weight_energy_comparisons hT
    (unsteadyVelocityMass_posDef G φ) (mixedStokesStiffness G φ)
  let k₀ := (1 + νmax * a)⁻¹
  have hka : 0 < 1 + νmax * a := by positivity
  obtain ⟨ρ, hρ⟩ := (Set.finite_range (fun i => (M.cells i).aspect)).bddAbove
  refine ⟨k₀, inv_pos.mpr hka, fun D ε hw hk hk₀ hν hνb hdiff hε hε₁ => ?_⟩
  have hstep : D.viscosity * D.step * a ≤ (33 / 4 : ℝ) / 2 - 25 / 8 := by
    calc
      _ ≤ (νmax * k₀) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul hνb hk₀ hk hνmax) ha
      _ = (νmax * a) / (1 + νmax * a) := by dsimp only [k₀]; rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_one hka).mpr (le_add_of_nonneg_left zero_le_one)
      _ = _ := by norm_num
  have hε₀ : 0 < ε := lt_of_lt_of_le (by norm_num) hε
  have hiv : ε⁻¹ ≤ 23 / 22 := by
    have h := (inv_le_inv₀ hε₀ (show (0 : ℝ) < 22 / 23 by norm_num)).mpr hε
    convert h using 1
    norm_num
  have hwall : (33 / 4 : ℝ) * (ε⁻¹ - 1) ≤ 3 / 8 := by linarith
  exact cavityQ2BoundaryLSC_zeroWind_of_stiffness_le hL hH M R heating anchor
    (show 1 ≤ max 1 ρ from le_max_left _ _)
    (fun i => (hρ (Set.mem_range_self i)).trans (le_max_right _ _))
    D hw hk hν hdiff (by norm_num) hstiff hstep hε₀ hε₁ hwall


set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 600000 in
-- Resolve the three independent block carriers.
set_option maxHeartbeats 8000000 in
-- Use the exact physical mass, no-slip coercivity and both matched wind forms.
/-- The actual boundary-adjusted cavity LSC right operator contracts in
a sheared residual norm under the normalized wind and wall-weight bounds. -/
theorem cavityQ2BoundaryLSC_boundedWind_of_stiffness_le
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData G) (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH))
    (hw : ∀ i : Fin 2, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 1 ≤ κ)
    (hinv :
      let basis := cavityQ2NodalVelocityBasis (I := I) hL hH M R
      let S := mixedStokesStiffness G basis
      let Q := unsteadyVelocityMass G basis
      ∀ x : CavityQ2FreeNode M × Fin 2 → ℝ, energy S x ≤ a ^ 2 * energy Q x)
    (hstep : D.viscosity * D.step * ((25 / 16) * a ^ 2) ≤ κ / 2 - 25 / 8)
    (hwindBound : D.step * ‖W.toLp‖ * a ≤ (16 * κ)⁻¹)
    {ε : ℝ} (hεw : 0 < ε) (hεw₁ : ε ≤ 1) (hwall : κ * (ε⁻¹ - 1) ≤ 1 / 16) :
    BoussinesqRelaxedRightContraction
      (cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D)
      (cavityQ2BoundaryLSCPreconditioner hL hH M R heating anchor D ε)
      κ⁻¹ (1 - (1 / 4) * κ⁻¹) := by
  let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
  let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D Xt χ
  let U : Matrix υ τF ℝ := (D.step / 2) • equation_11_29 Xv Xt φ χ D
  let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D
  let D₀ : BoussinesqStepData G := { D with wind := 0 }
  let F₀ := boussinesqVelocityMatrix E D₀ Xv φ
  have hF₀ : F₀.PosDef :=
    (boussinesq_zeroWind_blocks_posDef φ χ E D₀ rfl hk hν hε).1
  let tr := rectangularCavity_traceFamily hL hH
  have hd := rectangularCavity_hasSmoothDensity hL hH
  have hFenergy (x : υ → ℝ) : energy F x = energy F₀ x := by
    let u := (φ).equivFun.symm x
    change x ⬝ᵥ (Matrix.of (fun i k => D.velocityOperator E (φ k) (φ i)) *ᵥ x) =
      x ⬝ᵥ (Matrix.of (fun i k => D₀.velocityOperator E (φ k) (φ i)) *ᵥ x)
    rw [boussinesq_basis_form_pair φ (D.velocityOperator E) x x,
      boussinesq_basis_form_pair φ (D₀.velocityOperator E) x x]
    change 2 * boussinesqVelocityMass G u u + (D.viscosity * D.step) *
      stokesVelocityForm G u u + D.step * navierStokesConvection G E D.wind u u =
      2 * boussinesqVelocityMass G u u + (D.viscosity * D.step) *
      stokesVelocityForm G u u + D.step * navierStokesConvection G E 0 u u
    rw [boussinesqVelocityConvection_enclosed_self E D.wind W tr hd hw u]
    simp only [map_zero, zero_apply, mul_zero, add_zero]
  have hHt : IsUnit Ht := boussinesqTemperatureMatrix_isUnit Xt χ E D hε hk (fun x => by
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun i k =>
      boussinesqTemperatureConvection G E D.wind (χ k) (χ i)) *ᵥ x)
    rw [boussinesq_basis_form_pair χ (boussinesqTemperatureConvection G E D.wind) x x,
      boussinesqTemperatureConvection_enclosed_self E D.wind W tr hd hw])
  have hB : Function.Injective Bᵀ.mulVec :=
    cavityQ2NodalDivergence_transpose_injective hL hH M R anchor hρ hshape
  have hTd (i : υ) : 0 < (unsteadyVelocityMass G φ).diag i :=
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hdiag (x : υ → ℝ) : energy (mixedStokesStiffness G φ) x ≤
      ((25 / 16) * a ^ 2) * energy T x := by
    calc
      _ ≤ a ^ 2 * energy (unsteadyVelocityMass G φ) x := hinv x
      _ ≤ a ^ 2 * ((25 / 16 : ℝ) * energy T x) := mul_le_mul_of_nonneg_left
        (cavityQ2NodalVelocityMass_diagonalBounds hL hH M R x).2 (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨hlo, hhi⟩ := cavityQ2Nodal_zeroWind_momentum_comparison hL hH M R
    D₀ rfl hk hν hdiag hstep
  have hwind (V₀ : Matrix υ υ ℝ) (hV₀ : V₀ᵀ * V₀ = F₀⁻¹) :
      ‖V₀ * (F - F₀) * V₀ᵀ‖ ≤ (16 * κ)⁻¹ :=
    (boussinesqVelocityMatrix_normalizedWind φ E D W hw hk hν ha hinv hF₀ V₀ hV₀).trans
      hwindBound
  have hK : K = boussinesqSystemMatrix F B U Ht :=
    boussinesqBlockMatrix_eq_systemMatrix E D Xv Qp Xt φ ψ χ
  change BoussinesqRelaxedRightContraction K _ _ _
  rw [hK]
  exact boussinesq_boundaryLSC_shearedRate_of_relativeMomentum _ hTd
    (cavityQ2BoundaryTangential M) hεw hεw₁ F₀ F B U Ht hF₀ hHt hB
    (by norm_num : (0 : ℝ) < 1 / 2) hκ hwall hlo hhi
    (fun x => (hFenergy x).symm ▸ hlo x) hwind

end FixedMesh

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- The fitted coefficient indices depend on the mesh level and heating class.
set_option maxHeartbeats 3000000 in
-- Choose the uniform velocity inverse constant before selecting the timestep.
/-- On a shape-regular quasi-uniform fitted cavity family, with zero frozen
wind, bounded viscosity and `k ≤ σ h²`, the fitted boundary-adjusted LSC
right operator has a common sheared residual rate for the given wall margin. -/
theorem cavityQ2BoundaryLSC_zeroWind_quadraticStep
    {J : Type} {I : J → Type} [∀ j, Fintype (I j)] [∀ j, Nontrivial (I j)]
    (N : ∀ j, PoissonRectangleQ1Mesh (rectangularCavity L H) (I j))
    (R : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size)
    {νmax σ : ℝ} (hνmax : 0 ≤ νmax) (hσ : 0 ≤ σ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ j (heating : CavityHeating) (anchor : (N j).Vertex)
      {ε : ℝ}
      (D : BoussinesqStepData (rectangularCavity L H)),
      D.wind = 0 → 0 ≤ D.step → D.step ≤ σ * (N j).meshSize ^ 2 →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      0 < ε → ε ≤ 1 → κ * (ε⁻¹ - 1) ≤ 3 / 8 →
      let Xv := stokesRectangleQ2VelocitySpace (N j)
      let Xt := cavityFittedTemperatureSpace (N j) hL hH heating
      let φ := cavityQ2NodalVelocityBasis hL hH (N j) (R j)
      let ψ := stokesFittedTaylorHoodPressureBasis (N j) anchor
      let χ := cavityFittedTemperatureBasis (N j) hL hH heating
      let F := boussinesqVelocityMatrix E D Xv φ
      let Ht := boussinesqTemperatureMatrix E D Xt χ
      let U := (D.step / 2) • equation_11_29 Xv Xt φ χ D
      let K := cavityQ2NodalBoussinesqMatrix hL hH (N j) (R j) heating anchor D
      let P := cavityQ2BoundaryLSCPreconditioner hL hH (N j) (R j) heating anchor D ε
      BoussinesqBoundaryLSCShearedBounds K P F (mixedStokesDivergence G φ ψ) U Ht κ := by
  obtain ⟨C, hC, hinv⟩ := cavityQ2NodalVelocity_inverse_family hL hH N R hshape hδ hquasi
  obtain ⟨ρ, hρ⟩ := hshape
  let κ := 25 / 4 + (25 / 8) * (νmax * σ * C ^ 2)
  have hκ : 1 ≤ κ := by
    dsimp only [κ]
    linarith only [show 0 ≤ (25 / 8 : ℝ) * (νmax * σ * C ^ 2) by positivity]
  refine ⟨κ, hκ, fun j heating anchor ε D hw hk hkMesh hν hνb hdiff hε hε₁ hwall => ?_⟩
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
  exact cavityQ2BoundaryLSC_zeroWind_of_stiffness_le hL hH (N j) (R j) heating anchor
    (show 1 ≤ max 1 ρ from le_max_left _ _)
    (fun i => (hρ j i).2.trans (le_max_right _ _))
    D hw hk hν hdiff hκ (fun x => (hinv j x).2) hstep hε hε₁ hwall


set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 600000 in
-- The fitted pressure, velocity and heat indices have independent finite carriers.
set_option maxHeartbeats 14000000 in
-- The same inverse bound controls both the viscous reference and the normalized wind.
/-- **Section 11.3** of [elman2014finite]. On sufficiently fine fitted
shape-regular quasi-uniform cavity meshes, bounded conservative tangential
winds and timesteps of order $h^2$ give a mesh-uniform sheared right-GMRES
rate for actual boundary-adjusted LSC (9.47). The wall weight must satisfy
the stated margin in the same reference energy. -/
theorem cavityQ2BoundaryLSC_boundedWind_quadraticStep
    {J : Type} {I : J → Type} [∀ j, Fintype (I j)] [∀ j, Nontrivial (I j)]
    (N : ∀ j, PoissonRectangleQ1Mesh G (I j))
    (R : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size)
    {νmax σ ω : ℝ} (hνmax : 0 ≤ νmax) (hσ : 0 ≤ σ) (hω : 0 ≤ ω) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ h₀ > 0, ∀ j (heating : CavityHeating) (anchor : (N j).Vertex),
      (N j).meshSize ≤ h₀ →
      ∀ (D : BoussinesqStepData G) (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH)),
      (∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i) →
      ‖W.toLp‖ ≤ ω →
      0 ≤ D.step → D.step ≤ σ * (N j).meshSize ^ 2 →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → κ * (ε⁻¹ - 1) ≤ 1 / 16 →
      BoussinesqRelaxedRightContraction
        (cavityQ2NodalBoussinesqMatrix hL hH (N j) (R j) heating anchor D)
        (cavityQ2BoundaryLSCPreconditioner hL hH (N j) (R j) heating anchor D ε)
        κ⁻¹ (1 - (1 / 4) * κ⁻¹) := by
  obtain ⟨C, hC, hinv⟩ := cavityQ2NodalVelocity_inverse_family hL hH N R hshape hδ hquasi
  obtain ⟨ρ, hρ⟩ := hshape
  let κ := 25 / 4 + (25 / 8) * (νmax * σ * C ^ 2)
  have hκ : 1 ≤ κ := by
    dsimp only [κ]
    linarith only [show 0 ≤ (25 / 8 : ℝ) * (νmax * σ * C ^ 2) by positivity]
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  let b := 16 * κ * σ * ω * C
  let h₀ := (1 + b)⁻¹
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hb₀ : 0 < 1 + b := by positivity
  refine ⟨κ, hκ, h₀, inv_pos.mpr hb₀, ?_⟩
  intro j heating anchor hj D W hw hW hk hkMesh hν hνb hε ε hεw hεw₁ hwall
  let h := (N j).meshSize
  have hh : 0 < h := poissonRectangleMeshSize_pos (N j)
  let a := (25 / 16) * (C / h) ^ 2
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hhSq : h ^ 2 * (C / h) ^ 2 = C ^ 2 := by field_simp
  have hstep : D.viscosity * D.step * a ≤ κ / 2 - 25 / 8 := by
    calc
      _ ≤ (νmax * (σ * h ^ 2)) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul hνb hkMesh hk hνmax) ha
      _ = (25 / 16) * (νmax * σ * (h ^ 2 * (C / h) ^ 2)) := by dsimp only [a]; ring
      _ = _ := by rw [hhSq]; dsimp only [κ]; ring
  have hwindBound : D.step * ‖W.toLp‖ * (C / h) ≤ (16 * κ)⁻¹ := by
    have hprod : b * h ≤ 1 := by
      calc
        _ ≤ b * h₀ := mul_le_mul_of_nonneg_left hj hb
        _ = b / (1 + b) := by rw [div_eq_mul_inv]
        _ ≤ 1 := (div_le_one hb₀).mpr (le_add_of_nonneg_left zero_le_one)
    have hmatch : (16 * κ) * (σ * ω * C * h) = b * h := by dsimp only [b]; ring
    have hden : 0 < 16 * κ := by positivity
    calc
      _ ≤ ((σ * h ^ 2) * ω) * (C / h) := mul_le_mul_of_nonneg_right
        (mul_le_mul hkMesh hW (norm_nonneg _) (by positivity)) (by positivity)
      _ = σ * ω * C * h := by field_simp [hh.ne']
      _ ≤ _ := by
        have hmul : (16 * κ) * (σ * ω * C * h) ≤ 1 := hmatch.symm ▸ hprod
        simpa only [mul_one] using (le_inv_mul_iff₀ hden).mpr hmul
  exact cavityQ2BoundaryLSC_boundedWind_of_stiffness_le hL hH (N j) (R j) heating anchor
    (show 1 ≤ max 1 ρ from le_max_left _ _)
    (fun i => (hρ j i).2.trans (le_max_right _ _)) D W hw hk hν hε
    (div_nonneg hC hh.le) hκ (fun x => (hinv j x).1) hstep hwindBound hεw hεw₁ hwall

end FittedCavity

section TwoSquares

open MeasureTheory Module SobolevMultiIndex
open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10

local notation "G" => rectangularCavity 2 1
local notation "M" => cavityTwoSquareMesh
local notation "R" => cavityTwoSquareRefinement
local notation "a₀" => cavityTwoSquarePressureAnchor

private theorem boundaryGMRES_twoSquare_width : (0 : ℝ) < 2 := by norm_num

local notation "hL" => boundaryGMRES_twoSquare_width
local notation "hH" => (zero_lt_one : (0 : ℝ) < 1)
local notation "BD" => rectangularCavityBoundaryData hL hH

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

local instance boundaryGMRES_twoSquare_vertex : DecidableEq (M).Vertex := Classical.decEq _

local instance boundaryGMRES_twoSquare_finiteMeasure :
    IsFiniteMeasure (volume.restrict (G : Set (FlowSpace 2))) :=
  isFiniteMeasure_restrict.mpr (cavityBoundaryGMRES_bounded 2 1).measure_lt_top.ne

private def boundaryGMRES_twoSquare_zeroWind : EnclosedPCDWind BD where
  field := fun _ => 0
  continuousOn := continuousOn_const
  contDiffOnClosure := ContDiffOn.contDiffOnClosure (G).isOpen contDiffOn_const
  divergence_zero := Filter.Eventually.of_forall fun _ => by simp [EuclideanSpace.div]
  normal_zero := Filter.Eventually.of_forall fun _ => by simp

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- Use the same nodal coefficients and mean-zero anchor on the two assembled factors.
set_option maxHeartbeats 2600000 in
-- The physical common positive weight cancels even at the IFISS weight.
/-- At zero wind on the fitted two-square cavity, every positive wall
weight gives the full right-GMRES rate of the ordinary nodal LSC factor.
The resulting rate in sheared residual coordinates is `10/11` per step. -/
theorem cavityTwoSquareBoundaryLSC_zeroWind_gmres (heating : CavityHeating)
    {νmax : ℝ} (hνmax : 0 ≤ νmax) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (D : BoussinesqStepData G),
      D.wind = 0 → 0 ≤ D.step → D.step ≤ k₀ →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      ∀ ε : ℝ, 0 < ε →
      let Xv := stokesRectangleQ2VelocitySpace M
      let Xt := cavityFittedTemperatureSpace M hL hH heating
      let φ := cavityQ2NodalVelocityBasis hL hH M R
      let ψ := stokesFittedTaylorHoodPressureBasis M a₀
      let χ := cavityFittedTemperatureBasis M hL hH heating
      let F := boussinesqVelocityMatrix (cavityL4Embedding hL hH) D Xv φ
      let Ht := boussinesqTemperatureMatrix (cavityL4Embedding hL hH) D Xt χ
      let U := (D.step / 2) • equation_11_29 Xv Xt φ χ D
      let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating a₀ D
      let P := cavityQ2BoundaryLSCPreconditioner hL hH M R heating a₀ D ε
      BoussinesqRightLSCContraction K P F (mixedStokesDivergence G φ ψ) U Ht
        (33 / 4 : ℝ)⁻¹ (10 / 11) := by
  obtain ⟨k₀, hk₀, hg⟩ :=
    cavityQ2Nodal_lsc_zeroWind_smallStep hL hH M R heating a₀ hνmax
  have hshape (i : Bool) : ((M).cells i).aspect ≤ 1 := by
    change max ((1 : ℝ) / 1) (1 / 1) ≤ 1
    norm_num
  refine ⟨k₀, hk₀, fun D hw hk hkStep hν hνb hd ε hε => ?_⟩
  intro Xv Xt φ ψ χ F Ht U K P
  obtain ⟨V, Q, J, hV, hQ, hJ, hW, hP, hA⟩ := hg D hw hk hkStep hν hνb hd
  have hWind (i : Fin 2) :
      fn (D.wind i) =ᵐ[volume.restrict (G : Set (FlowSpace 2))]
        fun x => boundaryGMRES_twoSquare_zeroWind.field x i := by
    rw [hw]
    exact fn_zero
  have hEq : P = cavityQ2NodalLSCPreconditioner hL hH M R heating a₀ D :=
    cavityQ2BoundaryLSCPreconditioner_eq_unweighted_of_all_tagged hL hH M R heating a₀
      cavityTwoSquareBoundaryLSC_all_tagged le_rfl hshape D boundaryGMRES_twoSquare_zeroWind
      hWind hk hν hε
  rw [hEq]
  refine ⟨V, Q, J, hV, hQ, hJ, hW, hP, ?_⟩
  have hrate : 1 - (3 / 4 : ℝ) * (33 / 4 : ℝ)⁻¹ = 10 / 11 := by norm_num
  simpa only [hrate, cavityQ2NodalLSCPreconditioner] using hA

end TwoSquares

section ThreeStrips

open Set SobolevMultiIndex TopologicalSpace
open Chapter01 Chapter03

local notation "M" => cavityStripMesh 1
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

set_option backward.isDefEq.respectTransparency false in
/-- At the center of the middle strip, only the horizontal component receives
the wall weight. Both values of the actual physical tag occur on this mesh. -/
theorem cavityThreeStripBoundaryLSC_has_mixed_tags :
    ∃ i : CavityQ2FreeNode M,
      cavityQ2BoundaryTangential M (i, 0) = true ∧
        cavityQ2BoundaryTangential M (i, 1) = false := by
  let j : Fin 2 → Fin 3 := fun _ => 1
  let x : FlowSpace 2 := planeVector (1 / 2) (1 / 2)
  have hcenter : ((M).cells 1).tensorNode G₂ j = x := by
    have hz : poissonReferenceTensorNode (G₂).axis j = 0 := by
      ext a
      simp [poissonReferenceTensorNode, PoissonRectangleNodalGrid.evenlySpaced_two_axis, j,
        Approximation.TensorLagrange.node, q2Axis]
    rw [PoissonRectangle.tensorNode, hz, map_zero, zero_add]
    rw [(cavityStripMesh_cell_coordinates 1 1).1]
    norm_num [x]
  have hx : x ∈ (rectangularCavity 1 1 : Set (FlowSpace 2)) := by
    change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1)
    norm_num [x, planeVector_zero_coord, planeVector_one_coord]
  have hfree : x ∉ frontier (rectangularCavity 1 1 : Set (FlowSpace 2)) :=
    fun h => Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr
      (rectangularCavity 1 1).isOpen) h hx
  let i : CavityQ2FreeNode M := ⟨⟨x, ⟨(1, j), hcenter⟩⟩, hfree⟩
  have hbot : cavityQ2CellAtWall 1 1 ((M).cells 1) .bottom := by
    exact (cavityStripMesh_cell_coordinates 1 1).2.2.2.1
  have hincident (e : Fin 3) (a : Fin 2 → Fin 3)
      (ha : ((M).cells e).tensorNode G₂ a = x) : e = 1 := by
    have hxcl : x ∈ closure (((M).cells e).cell : Set (FlowSpace 2)) :=
      ha ▸ ((M).cells e).tensorNode_mem_closure_cell G₂ a
    have hxco := (((M).cells e).mem_closure_cell_iff_coords x).mp hxcl 0
    obtain ⟨_, hlow, hupp, _, _⟩ := cavityStripMesh_cell_coordinates 1 e
    rw [hlow, hupp] at hxco
    fin_cases e
    · have hu := hxco.2
      norm_num [x, planeVector_zero_coord] at hu
    · rfl
    · have hl := hxco.1
      norm_num [x, planeVector_zero_coord] at hl
  refine ⟨i, (cavityQ2BoundaryTangential_horizontal_iff M i).mpr
    (Or.inl ⟨1, j, hcenter, hbot⟩), ?_⟩
  rw [Bool.eq_false_iff]
  intro htag
  rcases (cavityQ2BoundaryTangential_vertical_iff M i).mp htag with
    (⟨e, a, ha, hw⟩ | ⟨e, a, ha, hw⟩)
  · have he := hincident e a ha
    subst e
    change ((M).cells 1).coordLower 0 = 0 at hw
    rw [(cavityStripMesh_cell_coordinates 1 1).2.1] at hw
    norm_num at hw
  · have he := hincident e a ha
    subst e
    change ((M).cells 1).coordUpper 0 = 1 at hw
    rw [(cavityStripMesh_cell_coordinates 1 1).2.2.1] at hw
    norm_num at hw


end ThreeStrips

section StripIFISS

open MeasureTheory Module Set SobolevMultiIndex
open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

local notation "G" => rectangularCavity 1 1
local notation "h" => (zero_lt_one : (0 : ℝ) < 1)

local instance ifissVertexDecidableEq (n : ℕ) :
    DecidableEq (cavityStripMesh n).Vertex := Classical.decEq _

local instance ifissFiniteMeasure : IsFiniteMeasure (volume.restrict (G : Set (FlowSpace 2))) :=
  isFiniteMeasure_restrict.mpr (cavityBoundaryGMRES_bounded 1 1).measure_lt_top.ne

variable (n : ℕ)

local notation "M" => (cavityStripMesh n)
local notation "R" => (cavityStripRefinement n)
local notation "a₀" => (cavityStripPressureAnchor n)
local notation "φ" => cavityQ2NodalVelocityBasis h h M R
local notation "υ" => CavityQ2FreeNode M × Fin 2
local notation "T" => cavityQ2NodalLSCWeight h h M R

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
-- Identify the component basis explicitly before passing to the local row.
/-- All free velocity nodes on a one-row cavity strip mesh belong to the
horizontal middle row of every incident physical cell. Consequently the
actual nodal mass inherits the one-axis comparison with its diagonal. -/
theorem cavityStrip_nodalMass_diagonalBounds :
    MassDiagonalBounds (1 / 2) (5 / 4) (unsteadyVelocityMass G φ) := by
  change MassDiagonalBounds (1 / 2) (5 / 4) (unsteadyVelocityMass G
    (unsteadyComponentVelocityBasis G (rectangularQ2FreeScalarBasis M (cavityQ2FreeNodes M))))
  refine rectangularQ2VelocityMass_middleRow_diagonalBounds M (cavityQ2FreeNodes M) ?_
  intro e j
  rintro ⟨i, hi⟩
  change i.val = rectangularQ2Node M e j at hi
  have hc : ((M).cells e).center 1 = 1 / 2 := by
    rw [(cavityStripMesh_cell_coordinates n e).1, planeVector_one_coord]
  have hl := (cavityStripMesh_cell_coordinates n e).2.2.2.1
  change ((M).cells e).center 1 - ((M).cells e).height / 2 = 0 at hl
  have hh : ((M).cells e).height / 2 = 1 / 2 := by linarith only [hl, hc]
  have hn := rectangularQ2Node_vertical M e j
  rw [← hi, hh, hc] at hn
  have hf := cavityQ2FreeNode_mem_cavity M i
  change (0 < i.val.val 0 ∧ i.val.val 0 < 1) ∧ (0 < i.val.val 1 ∧ i.val.val 1 < 1) at hf
  change i.val.val 1 = _ at hn
  have hy₀ := hf.2.1
  have hy₁ := hf.2.2
  rcases j with ⟨j₀, j₁⟩
  fin_cases j₁
  · norm_num [q2Axis] at hn
    linarith only [hn, hy₀]
  · rfl
  · norm_num [q2Axis] at hn
    linarith only [hn, hy₁]

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- The shifted form is on the actual free tensor velocity coefficients.
set_option maxHeartbeats 2000000 in
-- Use the one-axis comparison before estimating the viscous term.
private theorem cavityStrip_ifiss_momentum (D : BoussinesqStepData G) (hw : D.wind = 0)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) {a : ℝ}
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a * energy T x)
    (hstep : D.viscosity * D.step * a ≤ 1 / 2) :
    let F := boussinesqVelocityMatrix (cavityL4Embedding h h) D
      (stokesRectangleQ2VelocitySpace M) φ
    (∀ x, energy T x ≤ energy F x) ∧ (∀ x, energy F x ≤ 3 * energy T x) := by
  intro F
  have hT : (T).PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hcoeff : 0 ≤ D.viscosity * D.step := mul_nonneg hν hk
  have hform (x : υ → ℝ) : energy F x =
      2 * energy (unsteadyVelocityMass G φ) x +
        (D.viscosity * D.step) * energy (mixedStokesStiffness G φ) x :=
    cavityQ2Nodal_zeroWind_momentum_energy h h M R D hw x
  constructor <;> intro x
  · have hmass : (1 / 2) * energy T x ≤ energy (unsteadyVelocityMass G φ) x :=
      (cavityStrip_nodalMass_diagonalBounds n x).1
    have hst : 0 ≤ energy (mixedStokesStiffness G φ) x := by
      change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j => stokesVelocityForm G (φ j) (φ i)) *ᵥ x)
      rw [boussinesq_basis_form_pair φ (stokesVelocityForm G) x x]
      exact stokesVelocityForm_self_nonneg G _
    rw [hform]
    linarith only [hmass, mul_nonneg hcoeff hst]
  · have hmass : energy (unsteadyVelocityMass G φ) x ≤ (5 / 4) * energy T x :=
      (cavityStrip_nodalMass_diagonalBounds n x).2
    have hx : 0 ≤ energy T x := by
      simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg x
    rw [hform]
    calc
      _ ≤ 2 * ((5 / 4) * energy T x) + (D.viscosity * D.step) * (a * energy T x) :=
        add_le_add (mul_le_mul_of_nonneg_left hmass (by norm_num))
          (mul_le_mul_of_nonneg_left (hstiff x) hcoeff)
      _ = (5 / 2 + D.viscosity * D.step * a) * energy T x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hstep]) hx

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 450000 in
-- Assemble the physical pressure gauge, homogeneous nodal velocity, and heat.
set_option maxHeartbeats 3000000 in
-- Choose the positive step threshold using the stiffness of this strip mesh.
/-- **Section 11.3** of [elman2014finite]. On each fitted unit-cavity
strip mesh, the physical boundary-adjusted factor at the IFISS value
gives a weighted right-GMRES bound for zero frozen wind and sufficiently
small timesteps. The actual three-strip mesh is a mixed-tag instance. -/
theorem cavityStrip_ifiss_lsc_zeroWind_smallStep (heating : CavityHeating)
    {νmax : ℝ} (hνmax : 0 ≤ νmax) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (D : BoussinesqStepData G),
      D.wind = 0 → 0 ≤ D.step → D.step ≤ k₀ →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      let K := cavityQ2NodalBoussinesqMatrix h h M R heating a₀ D
      let P := cavityQ2BoundaryLSCPreconditioner h h M R heating a₀ D (1 / 10)
      BoussinesqIFISSLSCPolynomialBound (v := υ) (p := {i : (M).Vertex // i ≠ a₀})
        (t := Fin (finrank ℝ (cavityFittedTemperatureSpace M h h heating))) K P := by
  let Xv := stokesRectangleQ2VelocitySpace M
  let Qp := stokesRectangleQ1MeanZero M
  let Xt := cavityFittedTemperatureSpace M h h heating
  let ψ := stokesFittedTaylorHoodPressureBasis M a₀
  let χ := cavityFittedTemperatureBasis M h h heating
  let B := mixedStokesDivergence G φ ψ
  let E := cavityL4Embedding h h
  have ht (i : υ) : 0 < (unsteadyVelocityMass G φ).diag i :=
    (unsteadyVelocityMass_posDef G φ).diag_pos
  have hT : (T).PosDef := posDef_diagonal_iff.mpr ht
  obtain ⟨_, _, _, _, a, ha, _, hstiff⟩ := lsc_weight_energy_comparisons hT
    (unsteadyVelocityMass_posDef G φ) (mixedStokesStiffness G φ)
  let k₀ := (2 * (1 + νmax * a))⁻¹
  have hka : 0 < 1 + νmax * a := by positivity
  obtain ⟨ρ, hρ⟩ := (Set.finite_range (fun i => ((M).cells i).aspect)).bddAbove
  have hB : Function.Injective Bᵀ.mulVec :=
    cavityQ2NodalDivergence_transpose_injective h h M R a₀ (le_max_left 1 ρ)
      (fun i => (hρ (Set.mem_range_self i)).trans (le_max_right 1 ρ))
  refine ⟨k₀, inv_pos.mpr (mul_pos (by norm_num) hka), fun D hw hk hk₀ hν hνb hdiff => ?_⟩
  intro K P
  let F := boussinesqVelocityMatrix E D Xv φ
  let Ht := boussinesqTemperatureMatrix E D Xt χ
  let U := (D.step / 2) • equation_11_29 Xv Xt φ χ D
  let L := cavityQ2BoundaryLSCPressureBlock h h M R a₀ D (1 / 10)
  have hstep : D.viscosity * D.step * a ≤ 1 / 2 := by
    calc
      _ ≤ (νmax * k₀) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul hνb hk₀ hk hνmax) ha
      _ = (1 / 2) * ((νmax * a) / (1 + νmax * a)) := by
        dsimp only [k₀]
        rw [mul_inv, div_eq_mul_inv]
        ring
      _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hka).mpr (le_add_of_nonneg_left zero_le_one)) (by norm_num)
      _ = _ := mul_one _
  obtain ⟨hF, hHt⟩ := boussinesq_zeroWind_blocks_posDef φ χ E D hw hk hν hdiff
  obtain ⟨hlo, hhi⟩ := cavityStrip_ifiss_momentum n D hw hk hν hstiff hstep
  obtain ⟨hL, hLlo, hLhi⟩ :=
    boundaryAdjustedLSC_ifiss_inv_bounds _ ht (cavityQ2BoundaryTangential M) F hF B hB hlo hhi
  have hS : (boussinesqSchur F B).PosDef := pressureDivergenceLaplacian_posDef_of_injective hF B hB
  have hK : K = boussinesqSystemMatrix F B U Ht :=
    boussinesqBlockMatrix_eq_systemMatrix E D Xv Qp Xt φ ψ χ
  rw [hK]
  exact boussinesq_ifiss_lsc_polynomial_of_pressure F B U Ht L hF hS hHt hL hLlo hLhi

end StripIFISS

end

end ElmanSilvesterWathen.Chapter11
