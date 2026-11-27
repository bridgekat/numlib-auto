/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.MMatrix
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterInexactApply
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-!
# Certified outer GMRES under fixed inexact triangular PCD application

The preconditioner application is a fixed linear map. The norm estimates
refer to the existing weighted residual coordinates, and the resulting
residual is that of the original saddle system.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix Polynomial Krylov
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

local notation "E[" ι "]" => EuclideanSpace ℝ ι

omit [Fintype m] [DecidableEq m] in
private theorem gmres_norm_of_scalar_step (L : Matrix n n ℝ) {s q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ z : E[n], ‖z - s • L.toEuclideanLin z‖ ≤ q * ‖z‖)
    {b x₀ x : E[n]} {j : ℕ} (hx : IsMinResidualIterate L.toEuclideanLin b x₀ j x) :
    ‖b - L.toEuclideanLin x‖ ≤ q ^ j * ‖b - L.toEuclideanLin x₀‖ := by
  let p : ℝ[X] := 1 - C s * Polynomial.X
  have hdegree : p.natDegree ≤ 1 := by
    dsimp only [p]
    compute_degree
  have hp : (p ^ j).degree ≤ j :=
    degree_le_of_natDegree_le ((natDegree_pow_le).trans
      (by simpa using Nat.mul_le_mul_left j hdegree))
  refine (hx.norm_residual_le_norm_aeval (p ^ j) hp (by simp [p])).trans ?_
  generalize b - L.toEuclideanLin x₀ = r
  change ‖aeval L.toEuclideanLin (p ^ j) r‖ ≤ q ^ j * ‖r‖
  clear hx hp
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, pow_succ']
    have hval (z : E[n]) : aeval L.toEuclideanLin p z = z - s • L.toEuclideanLin z := by
      simp [p, Algebra.algebraMap_eq_smul_one]
    rw [hval]
    exact (hs _).trans
      ((mul_le_mul_of_nonneg_left ih hq).trans_eq (mul_assoc _ _ _).symm)

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
private theorem real_dot_self_norm (x : n → ℝ) :
    x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  simpa only [EuclideanSpace.inner_toLp_toLp_real] using
    real_inner_self_eq_norm_sq (WithLp.toLp 2 x : E[n])

omit [Fintype m] [DecidableEq m] in
/-- An inexact right application is certified in weighted coordinates,
including its invertibility and the true physical residual at every outer step. -/
def PCDInexactOuterGMRESBound (K W Z : Matrix n n ℝ) (q : ℝ) : Prop :=
  let L := (W * (K * Z) * W⁻¹).toEuclideanLin
  let lift := (Z * W⁻¹).toEuclideanLin
  IsUnit W ∧ IsUnit Z ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ b y₀ y j, IsMinResidualIterate L (W.toEuclideanLin b) y₀ j y →
      ‖W.toEuclideanLin (b - K.toEuclideanLin (lift y))‖ ≤
        q ^ j * ‖W.toEuclideanLin (b - K.toEuclideanLin (lift y₀))‖

set_option maxHeartbeats 3300000 in
-- Transfer both the lower quadratic estimate and the residual in the same weight.
omit [Fintype m] [DecidableEq m] in
/-- A fixed weighted right operator within $a/8$ of a reference with
quadratic lower bound $a/4$ and norm at most seven has a certified
geometric GMRES bound, in terms of the original physical residual. -/
theorem pcdOuterInexactGMRES_of_defect {K W Z L₀ : Matrix n n ℝ} (hW : IsUnit W)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hL₀ : ‖L₀‖ ≤ 7)
    (hc : ∀ x, a / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L₀ *ᵥ x))
    (he : ‖W * (K * Z) * W⁻¹ - L₀‖ ≤ a / 8) :
    PCDInexactOuterGMRESBound K W Z (√(1 - a ^ 2 / 4096)) := by
  let L := W * (K * Z) * W⁻¹
  let Q := √(1 - a ^ 2 / 4096)
  have hL : ‖L‖ ≤ 8 := by
    have h := (norm_add_le (L - L₀) L₀).trans (add_le_add he hL₀)
    rw [sub_add_cancel] at h
    linarith
  have hquad (x : n → ℝ) : a / 8 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L *ᵥ x) := by
    let z : E[n] := WithLp.toLp 2 x
    have hnorm := (norm_toEuclideanLin_apply_le (L - L₀) z).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg z))
    have habs := (abs_real_inner_le_norm ((L - L₀).toEuclideanLin z) z).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z))
    have hneg := neg_le_of_abs_le habs
    change -((a / 8 * ‖z‖) * ‖z‖) ≤ ⟪(L - L₀).toEuclideanLin z, z⟫_ℝ at hneg
    rw [mul_assoc, ← pow_two, ← real_dot_self_norm x] at hneg
    rw [toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp_real,
      dotProduct_comm ((L - L₀) *ᵥ x), sub_mulVec, dotProduct_sub] at hneg
    linarith only [hneg, hc x]
  have hUnit : IsUnit L := by
    apply isUnit_of_forall_dotProduct_mulVec_pos
    intro x hx
    have hn : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr (by
      intro hz
      apply hx
      exact WithLp.toLp_injective 2 (by simpa only [WithLp.toLp_zero] using hz))
    apply lt_of_lt_of_le _ (hquad x)
    rw [real_dot_self_norm]
    positivity
  have hZ : IsUnit Z :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hUnit))
  have h0 : 0 ≤ 1 - a ^ 2 / 4096 := by
    nlinarith only [ha, ha₁, sq_nonneg a, mul_nonneg ha.le (sub_nonneg.mpr ha₁)]
  have hQ : Q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith only [sq_pos_of_pos ha])
  have hstep (z : E[n]) : ‖z - (a / 512) • L.toEuclideanLin z‖ ≤ Q * ‖z‖ := by
    have hnorm := (norm_toEuclideanLin_apply_le L z).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg z))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hz := hquad (WithLp.ofLp z)
    rw [real_dot_self_norm, WithLp.toLp_ofLp, ← EuclideanSpace.inner_toLp_toLp_real,
      ← toEuclideanLin_toLp, WithLp.toLp_ofLp] at hz
    have h1 := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * (a / 512) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (a / 512))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, mul_pow, Real.sq_sqrt h0]
    nlinarith only [h1, h2]
  refine ⟨hW, hZ, Real.sqrt_nonneg _, hQ, ?_⟩
  intro b y₀ y j hy
  have hy' := gmres_norm_of_scalar_step L (Real.sqrt_nonneg _) hstep hy
  have hr (x : E[n]) :
      W.toEuclideanLin b - L.toEuclideanLin x =
        W.toEuclideanLin (b - K.toEuclideanLin ((Z * W⁻¹).toEuclideanLin x)) := by
    rw [map_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    simp only [L, Matrix.mul_assoc]
  rw [hr, hr] at hy'
  exact hy'

omit [Fintype m] [DecidableEq m] in
private theorem matrix_norm_one_le : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  apply l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ zero_le_one
  intro x
  rw [toEuclideanLin_one_apply, one_mul]

/-- The exact normalized pressure inverse has bounded norm in the certified
small-wind regime. -/
theorem PCDOseenOuterInputs.pressure_inv_norm_le {F₀ F : Matrix n n ℝ} {B : Matrix m n ℝ}
    {P₀ P : Matrix m m ℝ} {a δ : ℝ} (h : PCDOseenOuterInputs F₀ F B P₀ P a δ) :
    ‖CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀‖ ≤ 2 := by
  let R := CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀
  have hr := (norm_add_le (R - 1) (1 : Matrix m m ℝ)).trans
    (add_le_add h.pressure_defect (matrix_norm_one_le (n := m)))
  rw [sub_add_cancel] at hr
  linarith only [hr, h.wind_small, Real.sqrt_nonneg (1 - a / 2)]

/-- A velocity solve residual in the weighted load coordinates certifies
the corresponding inverse error, with at most a factor of two. -/
theorem PCDOseenOuterInputs.velocity_inverse_error_of_residual
    {F₀ F : Matrix n n ℝ} {B : Matrix m n ℝ} {P₀ P : Matrix m m ℝ} {a δ : ℝ}
    (h : PCDOseenOuterInputs F₀ F B P₀ P a δ) (X : Matrix n n ℝ) {ε : ℝ}
    (he : ‖(CFC.sqrt F₀)⁻¹ * (F * X - 1) * CFC.sqrt F₀‖ ≤ ε) :
    ‖CFC.sqrt F₀ * (X - F⁻¹) * CFC.sqrt F₀‖ ≤ 2 * ε := by
  let U := CFC.sqrt F₀
  let G := U * F⁻¹ * U
  have hδ : δ ≤ 1 / 2 := by linarith only [h.wind_small, Real.sqrt_nonneg (1 - a / 2)]
  have hG : ‖G‖ ≤ 2 :=
    pcdOuterNormalizedVelocityInverse_norm_le h.viscous_posDef hδ h.momentum_defect
  have hF : IsUnit F := h.weightedBounds.1.1
  have hUd := (isUnit_iff_isUnit_det _).mp (pcdOuterSqrt_spec h.viscous_posDef).1
  have hFd := (isUnit_iff_isUnit_det _).mp hF
  have heq : U * (X - F⁻¹) * U = G * (U⁻¹ * (F * X - 1) * U) := by
    dsimp only [G]
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left U _ hUd, Matrix.sub_mul,
      Matrix.mul_sub, nonsing_inv_mul_cancel_left F _ hFd, Matrix.one_mul]
  change ‖U * (X - F⁻¹) * U‖ ≤ _
  rw [heq]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul hG he (norm_nonneg _) (by norm_num))

/-- Separate tolerances that suffice for the joint velocity and pressure
budget of the fixed inexact application. -/
theorem pcdInexact_separateTolerances {a ev ep : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hev : 0 ≤ ev) (hv : ev ≤ a ^ 2 / 3328) (hp : ep ≤ a / 128) :
    (16 + 192 / a) * ev + 8 * ep ≤ a / 8 := by
  have hC : 16 + 192 / a ≤ 208 / a := by
    apply (le_div_iff₀ ha).mpr
    have hmul : (192 / a) * a = 192 := div_mul_cancel₀ _ ha.ne'
    nlinarith only [hmul, ha₁]
  have hV : (16 + 192 / a) * ev ≤ a / 16 := by
    calc
      _ ≤ (208 / a) * ev := mul_le_mul_of_nonneg_right hC hev
      _ ≤ (208 / a) * (a ^ 2 / 3328) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by field_simp; ring
  linarith only [hV, hp]

set_option maxHeartbeats 4400000 in
-- The same physical normalization is used for the exact and inexact products.
/-- Fixed velocity and pressure applications preserve weighted outer GMRES
when their normalized inverse errors satisfy the explicit joint budget. -/
theorem pcdOuterInexactGMRES_of_factors {F₀ F : Matrix n n ℝ} {B : Matrix m n ℝ}
    {P₀ P : Matrix m m ℝ} {a δ : ℝ} (h : PCDOseenOuterInputs F₀ F B P₀ P a δ)
    (X : Matrix n n ℝ) (Y : Matrix m m ℝ) {ev ep : ℝ}
    (hv : ‖CFC.sqrt F₀ * (X - F⁻¹) * CFC.sqrt F₀‖ ≤ ev)
    (hp : ‖CFC.sqrt P₀ * (Y - P⁻¹) * CFC.sqrt P₀‖ ≤ ep)
    (htol : (16 + 192 / a) * ev + 8 * ep ≤ a / 8) :
    PCDInexactOuterGMRESBound (navierStokesSystemMatrix F B 0)
      (pcdOuterNumericalRangeScaling F₀ P₀ a) (pcdInexactTriangularApply B X Y)
      (√(1 - a ^ 2 / 4096)) := by
  let K := navierStokesSystemMatrix F B 0
  let M := navierStokesBlockTriangular F B P
  let W := pcdOuterNumericalRangeScaling F₀ P₀ a
  let Z := pcdInexactTriangularApply B X Y
  let L₀ := W * (K * M⁻¹) * W⁻¹
  let U := CFC.sqrt F₀
  let V := CFC.sqrt P₀
  let D := Chapter03.stokesWhitenedDivergence F₀ B P₀
  let J := U⁻¹ * F * U⁻¹
  let G := U * F⁻¹ * U
  let Gx := U * X * U
  let R := V * P⁻¹ * V
  let Ry := V * Y * V
  let H := D * G * Dᵀ * R
  let t := a / 16
  have ha := h.lower_pos
  have ha₁ := h.lower_le_one
  have hδ : δ ≤ 1 / 8 := by linarith only [h.wind_small, Real.sqrt_nonneg (1 - a / 2)]
  have hGM := h.weightedBounds.1
  have hDiff : ‖H - D * Dᵀ‖ ≤ 8 * δ := hGM.2.2.2.2.2.2.2.2.1
  have hF : IsUnit F := hGM.1
  obtain ⟨hU, _, _⟩ := pcdOuterSqrt_spec h.viscous_posDef
  have hu := (isUnit_iff_isUnit_det _).mp hU
  have hf := (isUnit_iff_isUnit_det _).mp hF
  have hJG : J * G = 1 := by
    dsimp only [J, G]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left U _ hu,
      mul_nonsing_inv_cancel_left F _ hf, nonsing_inv_mul U hu]
  have hgram := pcdOuter_normalizedSchurBounds h.viscous_posDef h.mass_posDef B h.schur_rayleigh
  have hD : ‖D‖ ≤ 2 :=
    (l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (Real.sqrt_nonneg _)
      (pcdOuter_gram_contract_bounds D ha₁ hgram).2).trans (by norm_num)
  have hDt : ‖Dᵀ‖ ≤ 2 := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hG : ‖G‖ ≤ 2 :=
    pcdOuterNormalizedVelocityInverse_norm_le h.viscous_posDef (hδ.trans (by norm_num))
      h.momentum_defect
  have hJ : ‖J‖ ≤ 2 := by
    have hle : ‖J - 1‖ ≤ δ := h.momentum_defect
    have hj := (norm_add_le (J - 1) (1 : Matrix n n ℝ)).trans
      (add_le_add hle (matrix_norm_one_le (n := n)))
    rw [sub_add_cancel] at hj
    linarith
  have hR : ‖R‖ ≤ 2 := h.pressure_inv_norm_le
  have hX : ‖Gx - G‖ ≤ ev := by
    simpa only [Gx, G, Matrix.mul_sub, Matrix.sub_mul] using hv
  have hY : ‖Ry - R‖ ≤ ep := by
    simpa only [Ry, R, Matrix.mul_sub, Matrix.sub_mul] using hp
  have hnonneg : 0 ≤ (16 + 192 / a) * ev := by
    have hev : 0 ≤ ev := (norm_nonneg _).trans hv
    positivity
  have hep₁ : ep ≤ 1 := by linarith
  have hscale : L₀ = fromBlocks 1 0 (t • (D * G)) H :=
    pcdOuterOseen_weightedBlock_eq h.viscous_posDef h.mass_posDef hF h.pressure_isUnit B ha
  have hscaled : W * (K * Z) * W⁻¹ = fromBlocks (J * Gx)
      (t⁻¹ • ((J * Gx - 1) * Dᵀ * Ry)) (t • (D * Gx)) (D * Gx * Dᵀ * Ry) :=
    pcdInexactTriangularApply_weighted_eq h.viscous_posDef h.mass_posDef B X Y ha
  have hdef : ‖W * (K * Z) * W⁻¹ - L₀‖ ≤ a / 8 := by
    rw [hscaled, hscale]
    exact (pcdInexactTriangularBlock_defect_le J G Gx D R Ry ha ha₁ hJG
      hJ hD hG hR hX hY hep₁).trans htol
  have hnorm : ‖L₀‖ ≤ 7 := by
    have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
    have ht₁ : t ≤ 1 / 16 := by dsimp only [t]; linarith
    have hDG : ‖t • (D * G)‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ht₀]
      have hprod := (l2_opNorm_mul D G).trans (mul_le_mul hD hG (norm_nonneg _) (by norm_num))
      exact (mul_le_mul ht₁ hprod (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hDD : ‖D * Dᵀ‖ ≤ 4 :=
      (l2_opNorm_mul _ _).trans ((mul_le_mul hD hDt (norm_nonneg _) (by norm_num)).trans_eq
        (by norm_num))
    have hH : ‖H‖ ≤ 5 := by
      have hh := (norm_add_le (H - D * Dᵀ) (D * Dᵀ)).trans (add_le_add hDiff hDD)
      rw [sub_add_cancel] at hh
      linarith
    rw [hscale]
    have hh := pcdOuter_blockNorm_le (1 : Matrix n n ℝ) (0 : Matrix n m ℝ) (t • (D * G)) H
    rw [norm_zero] at hh
    linarith only [hh, hDG, hH, matrix_norm_one_le (n := n)]
  exact pcdOuterInexactGMRES_of_defect
    (pcdOuterNumericalRangeScaling_isUnit h.viscous_posDef h.mass_posDef ha) ha ha₁ hnorm
    (pcdOuterOseen_weightedQuadratic h.viscous_posDef h.mass_posDef B ha ha₁ h.wind_small
      h.schur_rayleigh h.momentum_defect hGM) hdef


set_option maxHeartbeats 3200000 in
-- Use the same actual pressure factors in the outer tolerance and in the inverse action.
/-- A fixed approximate application of the diffusion and mass solves can
be used in the outer PCD iteration with separate factor norm tolerances. -/
theorem PCDOseenOuterInputs.inexactPressureFactors
    {F₀ F : Matrix n n ℝ} {B : Matrix m n ℝ}
    {P₀ Q Ap Fp : Matrix m m ℝ} {a δ : ℝ}
    (h : PCDOseenOuterInputs F₀ F B P₀ (pressureConvectionDiffusionPreconditioner Q Fp Ap) a δ)
    (X : Matrix n n ℝ) (Ahat Qhat : Matrix m m ℝ) {ev ea em : ℝ}
    (hv : ‖CFC.sqrt F₀ * (X - F⁻¹) * CFC.sqrt F₀‖ ≤ ev)
    (ha : ‖CFC.sqrt P₀ * Ahat * Ap * (CFC.sqrt P₀)⁻¹ - 1‖ ≤ ea)
    (hm : ‖(CFC.sqrt P₀)⁻¹ * Q * Qhat * CFC.sqrt P₀ - 1‖ ≤ em)
    (htol : (16 + 192 / a) * ev + 16 * (ea + em + ea * em) ≤ a / 8) :
    PCDInexactOuterGMRESBound (navierStokesSystemMatrix F B 0)
      (pcdOuterNumericalRangeScaling F₀ P₀ a)
      (pcdInexactTriangularApply B X (Ahat * Fp * Qhat))
      (√(1 - a ^ 2 / 4096)) := by
  let S := CFC.sqrt P₀
  let P := pressureConvectionDiffusionPreconditioner Q Fp Ap
  have hprod : IsUnit (Q * Fp⁻¹ * Ap) := h.pressure_isUnit
  have hleft : IsUnit (Q * Fp⁻¹) := isUnit_of_mul_isUnit_left hprod
  have hAp : IsUnit Ap := isUnit_of_mul_isUnit_right hprod
  have hFp : IsUnit Fp := isUnit_nonsing_inv_iff.mp (isUnit_of_mul_isUnit_right hleft)
  have hQ : IsUnit Q := isUnit_of_mul_isUnit_left hleft
  have hS : IsUnit S := (pcdOuterSqrt_spec h.mass_posDef).1
  have hInv : P⁻¹ = Ap⁻¹ * Fp * Q⁻¹ :=
    pressureConvectionDiffusionPreconditioner_inv Q Fp Ap hQ hFp hAp
  have hnorm : ‖S * (Ap⁻¹ * Fp * Q⁻¹) * S‖ ≤ 2 := by
    rw [← hInv]
    exact h.pressure_inv_norm_le
  have hP : ‖S * (Ahat * Fp * Qhat - P⁻¹) * S‖ ≤ 2 * (ea + em + ea * em) := by
    rw [hInv]
    exact pcdInexactPressureApply_normalized_bound Ap Fp Q Ahat Qhat S hAp hQ hS ha hm hnorm
  exact pcdOuterInexactGMRES_of_factors h X _ hv hP (by linarith only [htol])

end
end ElmanSilvesterWathen.Chapter09
