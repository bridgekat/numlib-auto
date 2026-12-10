/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section05.ProjectionCriteria

/-!
# Section 12.5.1. Large identity shifts of the metric
-/

open Filter Set
open scoped InnerProductSpace Matrix MatrixOrder

namespace FacchineiPang.Chapter12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
-- The proof uses the inverse-square-root norm bound directly.
/-- **Proposition 12.5.4** of [facchinei2003finite]. A sufficiently large
identity shift yields a positive definite symmetric part and gives a norm
below two for the transformed affine linear part. The strict lower bound
holds precisely when the remaining matrix is nonzero. -/
theorem proposition_12_5_4 (M G : Matrix ι ι ℝ) :
    ∀ᶠ ρ : ℝ in atTop,
      let D := ρ • (1 : Matrix ι ι ℝ) - G
      let J := M + (G - Matrix.hermitianPart G)
      let μ := ρ - ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) G‖
      ∃ hD : (Matrix.hermitianPart D).PosDef,
        let A := asymmetricAffineForwardLinearPart D (M - D) hD
        ‖A‖ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) J‖ / μ ∧
        ‖A‖ < 2 ∧ (0 < ‖A‖ ↔ J ≠ 0) := by
  let GM := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) G
  let J := M + (G - Matrix.hermitianPart G)
  let JM := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) J
  filter_upwards [eventually_gt_atTop (‖GM‖ + ‖JM‖ + 1)] with ρ hρ
  let D := ρ • (1 : Matrix ι ι ℝ) - G
  let μ := ρ - ‖GM‖
  have hμ : ‖JM‖ < μ := by dsimp only [μ]; linarith only [hρ]
  have hμ₀ : 0 < μ := (norm_nonneg JM).trans_lt hμ
  let DM := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D
  have hquad (z : EuclideanSpace ℝ ι) : μ * ‖z‖ ^ 2 ≤ inner ℝ (DM z) z := by
    have hGM := (real_inner_le_norm (GM z) z).trans
      (mul_le_mul_of_nonneg_right (GM.le_opNorm z) (norm_nonneg _))
    have he : inner ℝ (DM z) z = ρ * ‖z‖ ^ 2 - inner ℝ (GM z) z := by
      simp only [DM, D, GM, map_sub, map_smul, map_one, sub_apply,
        smul_apply, one_apply_eq_self, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [he]
    dsimp only [μ]
    nlinarith only [hGM]
  have hD : (Matrix.hermitianPart D).PosDef := by
    apply (Matrix.posDef_iff_isSymmetricCoercive _).mpr
    refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.hermitianPart_isHermitian D),
      (LinearMap.isCoercive_iff_forall_pos _).mpr fun z hz ↦ ?_⟩
    rw [Matrix.re_inner_hermitianPart]
    exact (mul_pos hμ₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).trans_le (hquad z)
  let T := Matrix.asymmetricProjectionFactor D hD
  let U : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := T.symm
  let SR := CFC.sqrt (Matrix.hermitianPart D)
  have hSR₀ : (0 : Matrix ι ι ℝ) ≤ Matrix.hermitianPart D := hD.posSemidef.nonneg
  have hSRsq : SR * SR = Matrix.hermitianPart D := CFC.sqrt_mul_sqrt_self _ hSR₀
  have hSRu : IsUnit SR := isUnit_of_mul_isUnit_left (hSRsq ▸ hD.isUnit)
  have hUadj (z : EuclideanSpace ℝ ι) : U.adjoint z = Matrix.toEuclideanLin SR⁻¹ z :=
    Matrix.linearChangeVIField_asymmetricProjectionFactor D hD (fun _ ↦ z) 0
  have hUapply (z : EuclideanSpace ℝ ι) : U z = Matrix.toEuclideanLin SR⁻¹ z :=
    Matrix.asymmetricProjectionFactor_symm_apply D hD z
  have hUself : U.adjoint = U :=
    ContinuousLinearMap.ext fun z ↦ (hUadj z).trans (hUapply z).symm
  have hsymD : Matrix.hermitianPart D = ρ • (1 : Matrix ι ι ℝ) - Matrix.hermitianPart G := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.hermitianPart]
      ring
    · simp [D, Matrix.hermitianPart, hij]
      ring
  have hJ : Matrix.hermitianPart D + (M - D) = J := by
    rw [hsymD]
    dsimp only [D, J]
    abel
  let A := asymmetricAffineForwardLinearPart D (M - D) hD
  have hA : A = U.adjoint.comp (JM.comp U) := by
    apply ContinuousLinearMap.ext
    intro z
    change z + U.adjoint (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - D) (U z)) =
      U.adjoint (JM (U z))
    have hcancel :
        U.adjoint (Matrix.toEuclideanLin (Matrix.hermitianPart D) (U z)) = z := by
      rw [hUadj, hUapply, ← hSRsq, Matrix.toEuclideanLin_mul_apply,
        Matrix.toEuclideanLin_mul_nonsing_inv_apply hSRu,
        Matrix.toEuclideanLin_nonsing_inv_mul_apply hSRu]
    have hsum : Matrix.toEuclideanLin (Matrix.hermitianPart D) (U z) +
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - D) (U z) = JM (U z) := by
      change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.hermitianPart D) (U z) +
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - D) (U z) = _
      rw [← add_apply, ← map_add, hJ]
    calc
      _ = U.adjoint (Matrix.toEuclideanLin (Matrix.hermitianPart D) (U z)) +
          U.adjoint (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - D) (U z)) := by rw [hcancel]
      _ = _ := by rw [← map_add, hsum]
  have hUbound : ‖U‖ ≤ (Real.sqrt μ)⁻¹ := by
    have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ₀
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le)
    intro z
    have he := hquad (U z)
    rw [Matrix.asymmetricProjectionFactor_quadratic D hD] at he
    change μ * ‖U z‖ ^ 2 ≤ ‖T (T.symm z)‖ ^ 2 at he
    rw [T.apply_symm_apply] at he
    rw [inv_mul_eq_div, le_div_iff₀ hs, mul_comm]
    apply (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg _)).mp
    rwa [mul_pow, Real.sq_sqrt hμ₀.le]
  have hn : ‖A‖ ≤ ‖JM‖ / μ := calc
    ‖A‖ ≤ ‖U‖ * (‖JM‖ * ‖U‖) := by
      rw [hA]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [hUself]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (Real.sqrt μ)⁻¹ * (‖JM‖ * (Real.sqrt μ)⁻¹) := by gcongr
    _ = ‖JM‖ / (Real.sqrt μ) ^ 2 := by ring
    _ = ‖JM‖ / μ := by rw [Real.sq_sqrt hμ₀.le]
  have hzero : A = 0 ↔ J = 0 := by
    constructor
    · intro hz
      apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective
      rw [map_zero]
      apply ContinuousLinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := T.symm.surjective z
      have hEq := congrArg (fun P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ P y) hz
      rw [hA] at hEq
      change U.adjoint (JM (U y)) = 0 at hEq
      rw [hUadj, ← hUapply] at hEq
      exact T.symm.injective (hEq.trans T.symm.map_zero.symm)
    · intro hz
      rw [hA, show JM = 0 by simp [JM, hz], ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_zero]
  refine ⟨hD, hn, hn.trans_lt ?_, ?_⟩
  · exact ((div_lt_one hμ₀).mpr hμ).trans (by norm_num)
  · rw [norm_pos_iff]
    exact not_congr hzero

/-- The strict lower bound in the printed Proposition 12.5.4 fails for
zero original and shift matrices, even in dimension one. -/
theorem counterexample_12_5_4_zero_linear_part :
    ∀ᶠ ρ : ℝ in atTop,
      let D := ρ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ∃ hD : (Matrix.hermitianPart D).PosDef,
        ‖asymmetricAffineForwardLinearPart D (-D) hD‖ = 0 := by
  filter_upwards [proposition_12_5_4 (0 : Matrix (Fin 1) (Fin 1) ℝ) 0] with ρ h
  simp only [sub_zero, zero_sub] at h
  obtain ⟨hD, hb, -, -⟩ := h
  refine ⟨hD, le_antisymm ?_ (norm_nonneg _)⟩
  simpa [Matrix.hermitianPart] using hb

end FacchineiPang.Chapter12
