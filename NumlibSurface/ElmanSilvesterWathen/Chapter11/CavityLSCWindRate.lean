/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityLSCWindPerturbation

/-! # A sheared residual contraction for nodal LSC with a small normalized wind -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter09 EuclideanSpace Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
  [DecidableEq v] [DecidableEq p] [DecidableEq t]

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

/-- An inverse Gram factor normalizes its invertible reference matrix to the identity. -/
theorem boussinesq_inverseGram_normalize {i : Type*} [Fintype i] [DecidableEq i]
    {A V : Matrix i i ℝ} (hA : IsUnit A) (hVG : Vᵀ * V = A⁻¹) :
    IsUnit V ∧ V * A * Vᵀ = 1 := by
  have hV : IsUnit V := isUnit_of_mul_isUnit_right
    (show IsUnit (Vᵀ * V) from hVG ▸ isUnit_nonsing_inv_iff.mpr hA)
  have hdet := (isUnit_iff_isUnit_det _).mp hV
  refine ⟨hV, ?_⟩
  calc
    V * A * Vᵀ = V * A * Vᵀ * V * V⁻¹ := (mul_nonsing_inv_cancel_right _ _ hdet).symm
    _ = V * (A * (Vᵀ * V)) * V⁻¹ := by noncomm_ring
    _ = 1 := by rw [hVG, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), mul_one,
      mul_nonsing_inv _ hdet]

omit [DecidableEq v] in
private theorem normalized_pressureLift_norm {Y : Matrix v p ℝ} {Q S L : Matrix p p ℝ}
    (hQ : IsUnit Q) (hGram : Qᵀ * Q = S⁻¹) (hY : Yᵀ * Y = Q⁻¹ᵀ * L⁻¹ * Q⁻¹)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hhi : ∀ q, energy L⁻¹ q ≤ κ * energy S⁻¹ q) : ‖Y‖ ^ 2 ≤ κ := by
  have hYn : (Yᵀ * Y).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y
  have hd := (isUnit_iff_isUnit_det _).mp hQ
  have hQinv : Q⁻¹ᵀ * S⁻¹ * Q⁻¹ = 1 := by
    rw [← hGram, ← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hd, transpose_one,
      Matrix.one_mul, mul_nonsing_inv _ hd]
  have hp : (κ • (1 : Matrix p p ℝ) - Yᵀ * Y).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_one.smul (IsSelfAdjoint.all κ)).sub hYn.isHermitian)
    intro x
    let q := Q⁻¹ *ᵥ x
    have hl : energy (Yᵀ * Y) x = energy L⁻¹ q := by
      rw [hY, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec,
        ← mulVec_mulVec, dotProduct_comm]
    have hs : x ⬝ᵥ x = energy S⁻¹ q := by
      have he : energy (Q⁻¹ᵀ * S⁻¹ * Q⁻¹) x = energy S⁻¹ q := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec,
          ← mulVec_mulVec, dotProduct_comm]
      simpa only [hQinv, one_mulVec] using he
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      hl, hs, smul_eq_mul]
    exact sub_nonneg.mpr (hhi q)
  have hN : ‖κ • (1 : Matrix p p ℝ)‖ ≤ κ := by
    rw [norm_smul, Real.norm_of_nonneg hκ]
    have hone : ‖(1 : Matrix p p ℝ)‖ ≤ 1 := by
      rw [cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hκ
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial]
  exact (l2_opNorm_le_of_posSemidef_of_posSemidef_sub hYn hp).trans hN

set_option maxHeartbeats 8000000 in
-- Keep the zero-wind reference Grams while using the exact wind-dependent heat shear.
/-- **Section 11.3** of [elman2014finite]. For a sufficiently small momentum
perturbation in the inverse reference-velocity energy, the actual nodal
LSC right operator has a damped contraction in sheared residual coordinates.
The temperature and buoyancy blocks are retained exactly, with no
symmetry requirement on the invertible temperature block. -/
theorem boussinesq_nodalLSC_shearedRate_of_relativeMomentum
    (F₀ F T : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ) (H : Matrix t t ℝ)
    (hF₀ : F₀.PosDef) (hT : T.PosDef) (hH : IsUnit H) (hB : Function.Injective Bᵀ.mulVec)
    (hFenergy : ∀ x, x ≠ 0 → 0 < energy F x)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : 1 ≤ κ)
    (hlo : ∀ x, η * energy T x ≤ energy F₀ x)
    (hhi : ∀ x, energy F₀ x ≤ (κ * η) * energy T x)
    (hwind : ∀ V : Matrix v v ℝ, Vᵀ * V = F₀⁻¹ →
      ‖V * (F - F₀) * Vᵀ‖ ≤ (16 * κ)⁻¹) :
    let K := boussinesqSystemMatrix F B U H
    let L := leastSquaresCommutatorPreconditioner T F B
    let P := boussinesqTriangularApproximation F B U H L
    ∃ V : Matrix v v ℝ, ∃ Q : Matrix p p ℝ, ∃ Jt : Matrix t t ℝ,
      Vᵀ * V = F₀⁻¹ ∧ Qᵀ * Q = (boussinesqSchur F₀ B)⁻¹ ∧
      let W := boussinesqShearedResidualCoordinates V Q Jt U H
      IsUnit W ∧ IsUnit P ∧
        ‖1 - κ⁻¹ • boussinesqScaledRightMatrix K P⁻¹ W‖ ≤ 1 - (1 / 2) * κ⁻¹ := by
  intro K L P
  let S₀ := boussinesqSchur F₀ B
  let L₀ := leastSquaresCommutatorPreconditioner T F₀ B
  let K₀ := boussinesqSystemMatrix F₀ B U (1 : Matrix t t ℝ)
  let P₀ := boussinesqTriangularApproximation F₀ B U (1 : Matrix t t ℝ) L₀
  have hS₀ : S₀.PosDef := pressureDivergenceLaplacian_posDef_of_injective hF₀ B hB
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    simpa only [star_trivial, RCLike.re_to_real] using hFenergy
  have hF₀energy (x : v → ℝ) (hx : x ≠ 0) : 0 < energy F₀ x := by
    simpa only [star_trivial] using hF₀.dotProduct_mulVec_pos hx
  obtain ⟨hG, hC₀, hL₀⟩ := leastSquaresCommutator_factors_of_injective hT B hB hF₀energy
  obtain ⟨_, hC, hL⟩ := leastSquaresCommutator_factors_of_injective hT B hB hFenergy
  obtain ⟨V, Q, Jt, hVG, hQG, hJG, hW₀, _, hbase⟩ :=
    boussinesq_lsc_scaledRight_norm F₀ T B U (1 : Matrix t t ℝ) hF₀ hT PosDef.one
      hB hη hκ hlo hhi
  obtain ⟨hV, hV₀⟩ := boussinesq_inverseGram_normalize hF₀.isUnit hVG
  obtain ⟨hQ, hQ₀⟩ := boussinesq_inverseGram_normalize hS₀.isUnit hQG
  have hJt : IsUnit Jt := isUnit_of_mul_isUnit_right
    (show IsUnit (Jtᵀ * Jt) by rw [hJG, inv_one]; exact isUnit_one)
  let W := boussinesqShearedResidualCoordinates V Q Jt U H
  let W₀ := boussinesqShearedResidualCoordinates V Q Jt U (1 : Matrix t t ℝ)
  let E := V * (F - F₀) * Vᵀ
  let R := (1 : Matrix v v ℝ) + E
  let J := Q * B * Vᵀ
  let Y := V⁻¹ᵀ * (T⁻¹ * Bᵀ * (pressureDivergenceLaplacian T B)⁻¹ * Q⁻¹)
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
  obtain ⟨hrow₀, hp₀, hY₀⟩ := cavityLSC_normalized_factors F₀ T V B Q hT hB hV hQ
    (isUnit_of_posDef_hermitianPart hC₀)
  obtain ⟨hrow, hp, _⟩ := cavityLSC_normalized_factors F T V B Q hT hB hV hQ
    (isUnit_of_posDef_hermitianPart hC)
  change _ = J * (V * F₀ * Vᵀ)⁻¹ at hrow₀
  change _ = J * (V * F₀ * Vᵀ)⁻¹ * Jᵀ * (Yᵀ * (V * F₀ * Vᵀ) * Y) at hp₀
  change Yᵀ * (V * F₀ * Vᵀ) * Y = Q⁻¹ᵀ * L₀⁻¹ * Q⁻¹ at hY₀
  rw [hV₀, inv_one, Matrix.mul_one] at hrow₀ hp₀
  rw [hJ, Matrix.one_mul, Matrix.mul_one] at hp₀
  rw [hV₀, Matrix.mul_one] at hY₀
  change _ = J * (V * F * Vᵀ)⁻¹ at hrow
  change _ = J * (V * F * Vᵀ)⁻¹ * Jᵀ * (Yᵀ * (V * F * Vᵀ) * Y) at hp
  rw [hR] at hrow hp
  obtain ⟨_, hcompare⟩ :=
    leastSquaresCommutator_inv_compare_schur hF₀ hT B hB hη (zero_le_one.trans hκ) hlo hhi
  have hY := normalized_pressureLift_norm hQ hQG hY₀ (zero_le_one.trans hκ)
    (fun x => (hcompare x).2)
  have he := hwind V hVG
  have hk : 0 < κ := zero_lt_one.trans_le hκ
  have h16 : 0 < 16 * κ := by positivity
  have he₁ : ‖E‖ ≤ 1 / 16 := he.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hκ]))
  have hke : κ * ‖E‖ ≤ 1 / 16 := by
    have h := mul_le_mul_of_nonneg_left he h16.le
    rw [mul_inv_cancel₀ h16.ne'] at h
    linarith only [h]
  obtain ⟨hDrow, hDpressure⟩ := cavityLSC_normalized_pressure_perturbation J Y E hJ hY
    (he₁.trans_lt (by norm_num))
  obtain ⟨hW, hP, hA⟩ := boussinesq_shearedRight_eq_pressureBlocks
    F B U H L V Q Jt hF hH hL hV hQ hJt
  obtain ⟨_, _, hA₀⟩ := boussinesq_shearedRight_eq_pressureBlocks
    F₀ B U (1 : Matrix t t ℝ) L₀ V Q Jt hF₀.isUnit isUnit_one hL₀ hV hQ hJt
  have hdiff : ‖boussinesqScaledRightMatrix K P⁻¹ W -
      boussinesqScaledRightMatrix K₀ P₀⁻¹ W₀‖ ≤ 1 / 4 := by
    change boussinesqScaledRightMatrix K P⁻¹ W = _ at hA
    change boussinesqScaledRightMatrix K₀ P₀⁻¹ W₀ = _ at hA₀
    rw [hA, hA₀, hrow, hrow₀, hp, hp₀]
    refine (boussinesq_shearedRight_pressureBlocks_sub_norm ..).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))]
    have hrat : (1 / 4 : ℝ) * (‖E‖ / (1 - ‖E‖)) + (2 * κ) * (‖E‖ / (1 - ‖E‖)) ≤
        1 / 4 := by
      rw [← add_mul, ← mul_div_assoc]
      apply (div_le_iff₀ (sub_pos.mpr (he₁.trans_lt (by norm_num)))).mpr
      nlinarith only [he₁, hke]
    exact (add_le_add (mul_le_mul_of_nonneg_left hDrow (by norm_num)) hDpressure).trans hrat
  let A := boussinesqScaledRightMatrix K P⁻¹ W
  let A₀ := boussinesqScaledRightMatrix K₀ P₀⁻¹ W₀
  refine ⟨V, Q, Jt, hVG, hQG, hW, hP, ?_⟩
  change ‖1 - κ⁻¹ • A‖ ≤ _
  rw [show 1 - κ⁻¹ • A = (1 - κ⁻¹ • A₀) - κ⁻¹ • (A - A₀) by module]
  calc
    _ ≤ ‖1 - κ⁻¹ • A₀‖ + ‖κ⁻¹ • (A - A₀)‖ := norm_sub_le _ _
    _ ≤ (1 - (3 / 4) * κ⁻¹) + κ⁻¹ * (1 / 4) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
      exact add_le_add hbase (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hk.le))
    _ = _ := by ring

set_option maxHeartbeats 2700000 in
-- Inverse reference Grams carry the Euclidean norms to the physical energy.
/-- A bilinear form estimate in the reference momentum energy bounds the
operator norm of the same perturbation in the inverse-energy coordinates. -/
theorem boussinesqRelativeMomentum_norm_le
    (F₀ D V : Matrix v v ℝ) (hF₀ : F₀.PosDef) (hV : Vᵀ * V = F₀⁻¹)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ x y, |y ⬝ᵥ (D *ᵥ x)| ≤ ε * √(energy F₀ x) * √(energy F₀ y)) :
    ‖V * D * Vᵀ‖ ≤ ε := by
  let E := V * D * Vᵀ
  have hFG := (boussinesq_inverseGram_normalize hF₀.isUnit hV).2
  have htranspose (x y : v → ℝ) : (Vᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (V *ᵥ y) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, transpose_transpose]
  have hn (x : EuclideanSpace ℝ v) : √(energy F₀ (Vᵀ *ᵥ x.ofLp)) = ‖x‖ := by
    rw [htranspose, mulVec_mulVec, mulVec_mulVec, hFG, one_mulVec, dotProduct_self_eq_norm_sq]
    exact Real.sqrt_sq (norm_nonneg _)
  apply l2_opNorm_le_of_forall_norm_toEuclideanLin_le E hε
  intro x
  let y := E.toEuclideanLin x
  have he : y.ofLp ⬝ᵥ (E *ᵥ x.ofLp) = ‖y‖ ^ 2 := by
    change y.ofLp ⬝ᵥ y.ofLp = _
    exact dotProduct_self_eq_norm_sq y.ofLp
  have hb := hD (Vᵀ *ᵥ x.ofLp) (Vᵀ *ᵥ y.ofLp)
  rw [hn, hn, htranspose, mulVec_mulVec, mulVec_mulVec,
    ← show E = V * D * Vᵀ from rfl, he, abs_of_nonneg (sq_nonneg _)] at hb
  change ‖y‖ ≤ ε * ‖x‖
  by_cases hy : ‖y‖ = 0
  · rw [hy]
    positivity
  · exact le_of_mul_le_mul_right
      (show ‖y‖ * ‖y‖ ≤ (ε * ‖x‖) * ‖y‖ from by simpa only [pow_two] using hb)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))

set_option maxHeartbeats 2300000 in
-- The inverse Gram gives an isometry from Euclidean variables to reference energy.
/-- A normalized momentum norm bounds the squared bilinear form in the
physical reference energy. -/
theorem boussinesqMomentum_pairing_sq_le_of_normalized
    (F₀ F V : Matrix v v ℝ) (hF₀ : F₀.PosDef) (hV : Vᵀ * V = F₀⁻¹)
    {C : ℝ} (hC : 0 ≤ C) (hR : ‖V * F * Vᵀ‖ ≤ C)
    (x y : v → ℝ) : (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ C ^ 2 * energy F₀ y * energy F₀ x := by
  obtain ⟨hVunit, hnormalize⟩ := boussinesq_inverseGram_normalize hF₀.isUnit hV
  have ht : IsUnit Vᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hVunit
  let a : EuclideanSpace ℝ v := WithLp.toLp 2 (Vᵀ⁻¹ *ᵥ x)
  let b : EuclideanSpace ℝ v := WithLp.toLp 2 (Vᵀ⁻¹ *ᵥ y)
  have ha : Vᵀ *ᵥ a.ofLp = x := mulVec_nonsing_inv_mulVec ht x
  have hb : Vᵀ *ᵥ b.ofLp = y := mulVec_nonsing_inv_mulVec ht y
  have htranspose (u z : v → ℝ) : (Vᵀ *ᵥ u) ⬝ᵥ z = u ⬝ᵥ (V *ᵥ z) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, transpose_transpose]
  have hn (u : EuclideanSpace ℝ v) : energy F₀ (Vᵀ *ᵥ u.ofLp) = ‖u‖ ^ 2 := by
    rw [htranspose, mulVec_mulVec, mulVec_mulVec, hnormalize, one_mulVec,
      dotProduct_self_eq_norm_sq]
  let R := V * F * Vᵀ
  have hpair : y ⬝ᵥ (F *ᵥ x) = ⟪R.toEuclideanLin a, b⟫_ℝ := by
    rw [← ha, ← hb, htranspose, mulVec_mulVec, mulVec_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have han : ‖R.toEuclideanLin a‖ ≤ C * ‖a‖ :=
    (norm_toEuclideanLin_apply_le R a).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hpairBound : |y ⬝ᵥ (F *ᵥ x)| ≤ C * ‖a‖ * ‖b‖ := by
    rw [hpair]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right han (norm_nonneg _))
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hpairBound
  rw [sq_abs, mul_pow, mul_pow] at hsq
  have hnx : energy F₀ x = ‖a‖ ^ 2 := ha ▸ hn a
  have hny : energy F₀ y = ‖b‖ ^ 2 := hb ▸ hn b
  rw [hnx, hny]
  calc
    _ ≤ C ^ 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2 := hsq
    _ = _ := by ring


end

end ElmanSilvesterWathen.Chapter11
