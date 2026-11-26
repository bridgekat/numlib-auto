/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.SpectralNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterNumericalRange

/-! # Fixed inexact inverse applications for the right triangular PCD operator -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Apply the pressure approximation with the saddle sign, then apply the
velocity approximation after the original transpose-divergence coupling. -/
def pcdInexactTriangularApply (B : Matrix m n ℝ) (X : Matrix n n ℝ) (Y : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks X (X * Bᵀ * Y) 0 (-Y)

/-- Exact factor solves give the original right triangular inverse. -/
theorem pcdInexactTriangularApply_exact {F : Matrix n n ℝ} {P : Matrix m m ℝ}
    (B : Matrix m n ℝ) (hF : IsUnit F) (hP : IsUnit P) :
    pcdInexactTriangularApply B F⁻¹ P⁻¹ = (navierStokesBlockTriangular F B P)⁻¹ := by
  rw [navierStokesBlockTriangular, inv_fromBlocks_upper Bᵀ hF hP.neg]
  simp only [pcdInexactTriangularApply, nonsing_inv_neg_eq_neg, Matrix.mul_neg, neg_neg]

/-- The spectral norm of a two-by-two block matrix is bounded by the sum
of the four block norms. -/
theorem pcdOuter_blockNorm_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (H : Matrix m m ℝ) :
    ‖fromBlocks A B C H‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖H‖ := by
  let u := ‖A‖
  let v := ‖H‖
  let γ := ‖B‖ + ‖C‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  have hl : √((u - v) ^ 2 + 4 * γ ^ 2) ≤ u + v + 2 * γ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [mul_nonneg hu hv, mul_nonneg hu hγ, mul_nonneg hv hγ]
  have hK := l2_opNorm_fromBlocks_le (le_refl u)
    (show ‖B‖ ≤ γ from le_add_of_nonneg_right (norm_nonneg C))
    (show ‖C‖ ≤ γ from le_add_of_nonneg_left (norm_nonneg B)) (le_refl v)
  change _ ≤ u + ‖B‖ + ‖C‖ + v
  have hK' : ‖fromBlocks A B C H‖ ≤ (u + v + √((u - v) ^ 2 + 4 * γ ^ 2)) / 2 := hK
  dsimp only [γ] at hl hK'
  linarith only [hl, hK']

private theorem scaleFromBlocks (A : Matrix n n ℝ) (E : Matrix n m ℝ) (C : Matrix m n ℝ)
    (H : Matrix m m ℝ) {t : ℝ} (ht : 0 < t) :
    let R := fromBlocks (1 : Matrix n n ℝ) 0 0 (t • (1 : Matrix m m ℝ))
    R * fromBlocks A E C H * R⁻¹ = fromBlocks A (t⁻¹ • E) (t • C) H := by
  intro R
  have hi : (t • (1 : Matrix m m ℝ))⁻¹ = t⁻¹ • (1 : Matrix m m ℝ)⁻¹ :=
    Matrix.inv_smul' (1 : Matrix m m ℝ) (Units.mk0 t ht.ne')
      ((isUnit_iff_isUnit_det _).mp isUnit_one)
  have hR : R⁻¹ = fromBlocks (1 : Matrix n n ℝ) 0 0 (t⁻¹ • (1 : Matrix m m ℝ)) := by
    change (fromBlocks (1 : Matrix n n ℝ) 0 0 (t • (1 : Matrix m m ℝ)))⁻¹ = _
    rw [inv_fromBlocks_diag_of_isUnit isUnit_one (Matrix.PosDef.one.smul ht).isUnit,
      hi, inv_one, inv_one]
  rw [hR]
  dsimp only [R]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht.ne']

set_option maxHeartbeats 4500000 in
-- Normalize the two physical blocks, and then account for the extra pressure weight.
/-- The actual inexact right saddle product in the existing numerical-range
coordinates. The upper coupling contains the momentum solve defect. -/
theorem pcdInexactTriangularApply_weighted_eq
    {F₀ F : Matrix n n ℝ} {P₀ : Matrix m m ℝ} (hF₀ : F₀.PosDef) (hP₀ : P₀.PosDef)
    (B : Matrix m n ℝ) (X : Matrix n n ℝ) (Y : Matrix m m ℝ) {a : ℝ} (ha : 0 < a) :
    let K := navierStokesSystemMatrix F B 0
    let W := pcdOuterNumericalRangeScaling F₀ P₀ a
    let D := Chapter03.stokesWhitenedDivergence F₀ B P₀
    let J := (CFC.sqrt F₀)⁻¹ * F * (CFC.sqrt F₀)⁻¹
    let Gx := CFC.sqrt F₀ * X * CFC.sqrt F₀
    let Ry := CFC.sqrt P₀ * Y * CFC.sqrt P₀
    W * (K * pcdInexactTriangularApply B X Y) * W⁻¹ =
      fromBlocks (J * Gx) ((a / 16)⁻¹ • ((J * Gx - 1) * Dᵀ * Ry))
        ((a / 16) • (D * Gx)) (D * Gx * Dᵀ * Ry) := by
  intro K W D J Gx Ry
  let U := CFC.sqrt F₀
  let V := CFC.sqrt P₀
  let W₀ := pcdOuterResidualScaling F₀ P₀
  let Z := pcdInexactTriangularApply B X Y
  let t := a / 16
  let R := fromBlocks (1 : Matrix n n ℝ) 0 0 (t • (1 : Matrix m m ℝ))
  obtain ⟨hU, _, _⟩ := pcdOuterSqrt_spec hF₀
  obtain ⟨hV, _, _⟩ := pcdOuterSqrt_spec hP₀
  obtain ⟨hIU, hUt, _, _⟩ := pcdOuterInverseSqrt_spec hF₀
  obtain ⟨hIV, hVt, _, _⟩ := pcdOuterInverseSqrt_spec hP₀
  have hUd := (isUnit_iff_isUnit_det _).mp hU
  have hVd := (isUnit_iff_isUnit_det _).mp hV
  have hDt : Dᵀ = U⁻¹ * Bᵀ * V⁻¹ := by
    change (V⁻¹ * B * U⁻¹)ᵀ = _
    rw [transpose_mul, transpose_mul, hUt, hVt, Matrix.mul_assoc]
  have hiW : W₀⁻¹ = fromBlocks U 0 0 V := by
    change (fromBlocks U⁻¹ 0 0 V⁻¹)⁻¹ = _
    rw [inv_fromBlocks_diag_of_isUnit hIU hIV, nonsing_inv_nonsing_inv U hUd,
      nonsing_inv_nonsing_inv V hVd]
  have hK : W₀ * K * W₀ = fromBlocks J Dᵀ D 0 := by
    dsimp only [K, navierStokesSystemMatrix]
    rw [neg_zero]
    change fromBlocks U⁻¹ 0 0 V⁻¹ * fromBlocks F Bᵀ B 0 * fromBlocks U⁻¹ 0 0 V⁻¹ = _
    rw [hDt, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rfl
  have hZ : W₀⁻¹ * Z * W₀⁻¹ = fromBlocks Gx (Gx * Dᵀ * Ry) 0 (-Ry) := by
    dsimp only [Z]
    rw [hiW, pcdInexactTriangularApply, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero]
    congr 1
    rw [hDt]
    change U * (X * Bᵀ * Y) * V =
      U * X * U * (U⁻¹ * Bᵀ * V⁻¹) * (V * Y * V)
    have hU' (A : Matrix n m ℝ) : U * (U⁻¹ * A) = A :=
      mul_nonsing_inv_cancel_left U A hUd
    have hV' (A : Matrix m m ℝ) : V⁻¹ * (V * A) = A :=
      nonsing_inv_mul_cancel_left V A hVd
    simp only [Matrix.mul_assoc, hU', hV']
  have h0 : W₀ * (K * Z) * W₀⁻¹ =
      fromBlocks (J * Gx) ((J * Gx - 1) * Dᵀ * Ry) (D * Gx) (D * Gx * Dᵀ * Ry) := by
    calc
      _ = (W₀ * K * W₀) * (W₀⁻¹ * Z * W₀⁻¹) := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left W₀ _
          ((isUnit_iff_isUnit_det _).mp (pcdOuterResidualScaling_isUnit hF₀ hP₀))]
      _ = _ := by
        rw [hK, hZ, fromBlocks_multiply]
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
        simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg, neg_zero,
          sub_eq_add_neg, Matrix.mul_assoc]
  change (R * W₀) * (K * Z) * (R * W₀)⁻¹ = _
  calc
    _ = R * (W₀ * (K * Z) * W₀⁻¹) * R⁻¹ := by
      rw [Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h0]
      exact scaleFromBlocks _ _ _ _ (show 0 < t by dsimp [t]; positivity)

set_option maxHeartbeats 3400000 in
-- Bound the four genuine block differences in the spectral operator norm.
/-- Independent normalized velocity and pressure errors control the full
reweighted saddle product. The upper velocity defect is multiplied by
the inverse of the extra pressure weight. -/
theorem pcdInexactTriangularBlock_defect_le
    (J G Gx : Matrix n n ℝ) (D : Matrix m n ℝ) (R Ry : Matrix m m ℝ)
    {a ev ep : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hJG : J * G = 1)
    (hJ : ‖J‖ ≤ 2) (hD : ‖D‖ ≤ 2) (hG : ‖G‖ ≤ 2) (hR : ‖R‖ ≤ 2)
    (hv : ‖Gx - G‖ ≤ ev) (hp : ‖Ry - R‖ ≤ ep) (hp₁ : ep ≤ 1) :
    let t := a / 16
    ‖fromBlocks (J * Gx) (t⁻¹ • ((J * Gx - 1) * Dᵀ * Ry))
          (t • (D * Gx)) (D * Gx * Dᵀ * Ry) -
        fromBlocks 1 0 (t • (D * G)) (D * G * Dᵀ * R)‖ ≤
      (16 + 192 / a) * ev + 8 * ep := by
  intro t
  have hev : 0 ≤ ev := (norm_nonneg _).trans hv
  have hep : 0 ≤ ep := (norm_nonneg _).trans hp
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht₁ : t ≤ 1 := by dsimp only [t]; linarith
  have hD' : ‖Dᵀ‖ ≤ 2 := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hRy : ‖Ry‖ ≤ 3 := by
    have h := (norm_add_le (Ry - R) R).trans (add_le_add hp hR)
    rw [sub_add_cancel] at h
    linarith
  have heq₁ : J * Gx - 1 = J * (Gx - G) := by rw [Matrix.mul_sub, hJG]
  have heq₂ : t • (D * Gx) - t • (D * G) = t • (D * (Gx - G)) := by
    rw [Matrix.mul_sub, smul_sub]
  have heq₃ : D * Gx * Dᵀ * Ry - D * G * Dᵀ * R =
      D * (Gx - G) * Dᵀ * Ry + D * G * Dᵀ * (Ry - R) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  have h₁ : ‖J * (Gx - G)‖ ≤ 2 * ev :=
    (l2_opNorm_mul _ _).trans (mul_le_mul hJ hv (norm_nonneg _) (by norm_num))
  have h₂ : ‖t⁻¹ • (J * (Gx - G) * Dᵀ * Ry)‖ ≤ t⁻¹ * (12 * ev) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
    calc
      _ ≤ ‖J * (Gx - G) * Dᵀ‖ * ‖Ry‖ := l2_opNorm_mul _ _
      _ ≤ (‖J * (Gx - G)‖ * ‖Dᵀ‖) * ‖Ry‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (2 * ev * 2) * 3 := by gcongr
      _ = _ := by ring
  have h₃ : ‖t • (D * (Gx - G))‖ ≤ 2 * ev := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left ((l2_opNorm_mul _ _).trans
      (mul_le_mul hD hv (norm_nonneg _) (by norm_num))) ht.le).trans ?_
    exact mul_le_of_le_one_left (by positivity) ht₁
  have h₄a : ‖D * (Gx - G) * Dᵀ * Ry‖ ≤ 12 * ev := by
    calc
      _ ≤ ‖D * (Gx - G) * Dᵀ‖ * ‖Ry‖ := l2_opNorm_mul _ _
      _ ≤ (‖D * (Gx - G)‖ * ‖Dᵀ‖) * ‖Ry‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (‖D‖ * ‖Gx - G‖ * ‖Dᵀ‖) * ‖Ry‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (2 * ev * 2) * 3 := by gcongr
      _ = _ := by ring
  have h₄b : ‖D * G * Dᵀ * (Ry - R)‖ ≤ 8 * ep := by
    calc
      _ ≤ ‖D * G * Dᵀ‖ * ‖Ry - R‖ := l2_opNorm_mul _ _
      _ ≤ (‖D * G‖ * ‖Dᵀ‖) * ‖Ry - R‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (‖D‖ * ‖G‖ * ‖Dᵀ‖) * ‖Ry - R‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (2 * 2 * 2) * ep := by gcongr
      _ = _ := by ring
  have hsub : ∀ (A A' : Matrix n n ℝ) (E E' : Matrix n m ℝ) (C C' : Matrix m n ℝ)
      (H H' : Matrix m m ℝ), fromBlocks A E C H - fromBlocks A' E' C' H' =
        fromBlocks (A - A') (E - E') (C - C') (H - H') := by
    intro A A' E E' C C' H H'
    simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  rw [hsub, sub_zero, heq₁, heq₂, heq₃]
  have hu := pcdOuter_blockNorm_le (J * (Gx - G)) (t⁻¹ • (J * (Gx - G) * Dᵀ * Ry))
    (t • (D * (Gx - G))) (D * (Gx - G) * Dᵀ * Ry + D * G * Dᵀ * (Ry - R))
  refine hu.trans ((add_le_add (add_le_add (add_le_add h₁ h₂) h₃)
    ((norm_add_le _ _).trans (add_le_add h₄a h₄b))).trans_eq ?_)
  have hit : t⁻¹ = 16 / a := by dsimp only [t]; field_simp
  rw [hit]
  ring

set_option maxHeartbeats 3200000 in
-- Keep both inexact pressure inverse errors in the pressure mass coordinates.
/-- The fixed pressure approximation can replace either or both of the
diffusion and mass solves in $A_p^{-1}F_pQ^{-1}$. Its weighted error
is bounded by the sum and product of the two relative solve defects. -/
theorem pcdInexactPressureApply_normalized_bound
    (A Fp Q Ahat Qhat S : Matrix m m ℝ) (hA : IsUnit A) (hQ : IsUnit Q) (hS : IsUnit S)
    {ea em : ℝ}
    (ha : ‖S * Ahat * A * S⁻¹ - 1‖ ≤ ea)
    (hm : ‖S⁻¹ * Q * Qhat * S - 1‖ ≤ em)
    (hR : ‖S * (A⁻¹ * Fp * Q⁻¹) * S‖ ≤ 2) :
    ‖S * (Ahat * Fp * Qhat - A⁻¹ * Fp * Q⁻¹) * S‖ ≤ 2 * (ea + em + ea * em) := by
  let E := S * Ahat * A * S⁻¹ - 1
  let J := S⁻¹ * Q * Qhat * S - 1
  let R := S * (A⁻¹ * Fp * Q⁻¹) * S
  have hA' := (isUnit_iff_isUnit_det _).mp hA
  have hQ' := (isUnit_iff_isUnit_det _).mp hQ
  have hS' := (isUnit_iff_isUnit_det _).mp hS
  have hfactor : S * (Ahat * Fp * Qhat) * S = (E + 1) * R * (J + 1) := by
    dsimp only [E, J, R]
    simp only [sub_add_cancel, Matrix.mul_assoc, nonsing_inv_mul_cancel_left S _ hS',
      mul_nonsing_inv_cancel_left A _ hA', nonsing_inv_mul_cancel_left Q _ hQ',
      mul_nonsing_inv_cancel_left S _ hS']
  have heq : S * (Ahat * Fp * Qhat - A⁻¹ * Fp * Q⁻¹) * S =
      E * R + R * J + E * R * J := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hfactor]
    change (E + 1) * R * (J + 1) - R = _
    noncomm_ring
  have hER : ‖E * R‖ ≤ ea * 2 :=
    (l2_opNorm_mul _ _).trans (mul_le_mul ha hR (norm_nonneg _) ((norm_nonneg _).trans ha))
  have hea : 0 ≤ ea := (norm_nonneg _).trans ha
  have hRJ : ‖R * J‖ ≤ 2 * em :=
    (l2_opNorm_mul _ _).trans (mul_le_mul hR hm (norm_nonneg _) (by norm_num))
  have hERJ : ‖E * R * J‖ ≤ ea * 2 * em :=
    (l2_opNorm_mul _ _).trans
      (mul_le_mul hER hm (norm_nonneg _) (mul_nonneg hea (by norm_num)))
  rw [heq]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hER hRJ)) hERJ).trans_eq (by ring))

end
end ElmanSilvesterWathen.Chapter09
