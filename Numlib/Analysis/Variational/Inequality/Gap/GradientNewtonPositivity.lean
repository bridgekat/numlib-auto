/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton

/-!
# Positive definiteness of the first-order gap gradient models
-/

open ContinuousLinearMap

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {a b c μ : ℝ} {D A B : E →L[ℝ] E}

local notation "I" => ContinuousLinearMap.id ℝ E

/-- The corrected regularized gradient model is a symmetric Jacobian term
plus a scaled congruence of the projector model. -/
theorem regularizedGradientNewtonModel_eq_congruence (hc : 0 < c)
    (D A : E →L[ℝ] E) :
    regularizedGradientNewtonModel c D A =
      D + D.adjoint - c • I +
        c⁻¹ • (D - c • I).adjoint.comp (A.comp (D - c • I)) := by
  apply ContinuousLinearMap.ext
  intro v
  have he : v - c⁻¹ • D v = -(c⁻¹ • (D v - c • v)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, neg_sub]
  have hadj : (D - c • I).adjoint = D.adjoint - c • I := by
    rw [map_sub, map_smulₛₗ, adjoint_id]
    rfl
  simp only [regularizedGradientNewtonModel, add_apply, sub_apply, comp_apply, smul_apply,
    id_apply, hadj, he]
  simp only [map_sub, map_neg, map_smul, smul_sub, smul_neg, smul_smul]
  module

omit [CompleteSpace E] in
private theorem scalarIdentity_isSymmetric (t : ℝ) :
    ((t • I : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  change inner ℝ (t • u) v = inner ℝ u (t • v)
  rw [real_inner_smul_left, real_inner_smul_right]

private theorem jacobianSum_isSymmetric (D : E →L[ℝ] E) :
    ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  change inner ℝ (D u + D.adjoint u) v = inner ℝ u (D v + D.adjoint v)
  rw [inner_add_left, inner_add_right, D.adjoint_inner_left, D.adjoint_inner_right]
  exact add_comm _ _

/-- Positive semidefinite projection models give symmetric regularized
gradient models. -/
theorem regularizedGradientNewtonModel_isSymmetric (hc : 0 < c) (hA : A.IsPositive) :
    (regularizedGradientNewtonModel c D A : E →ₗ[ℝ] E).IsSymmetric := by
  rw [regularizedGradientNewtonModel_eq_congruence hc]
  exact ((jacobianSum_isSymmetric D).sub (scalarIdentity_isSymmetric c)).add
    ((hA.adjoint_conj (D - c • I)).smul_of_nonneg (inv_nonneg.mpr hc.le)).isSymmetric

private theorem real_inner_regularizedGradientNewtonModel (hc : 0 < c) (D A : E →L[ℝ] E) (v : E) :
    inner ℝ (regularizedGradientNewtonModel c D A v) v =
      inner ℝ ((D + D.adjoint) v) v - c * ‖v‖ ^ 2 +
        c⁻¹ * inner ℝ (A ((D - c • I) v)) ((D - c • I) v) := by
  rw [regularizedGradientNewtonModel_eq_congruence hc]
  simp only [add_apply, sub_apply, smul_apply, comp_apply, inner_add_left,
    inner_sub_left, real_inner_smul_left, id_apply, real_inner_self_eq_norm_sq]
  rw [(D - c • I).adjoint_inner_left]
  rfl

/-- The spectral lower bound in (10.4.9) gives a positive coercivity
constant for the regularized gradient model. -/
theorem regularizedGradientNewtonModel_isSymmetricCoercive (hc : 0 < c) (hA : A.IsPositive)
    (hμ : c < μ) (hD : ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    (regularizedGradientNewtonModel c D A : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  refine ⟨regularizedGradientNewtonModel_isSymmetric hc hA, μ - c, sub_pos.mpr hμ, ?_⟩
  intro v
  change (μ - c) * ‖v‖ ^ 2 ≤ inner ℝ (regularizedGradientNewtonModel c D A v) v
  rw [real_inner_regularizedGradientNewtonModel hc]
  have hDv : μ * ‖v‖ ^ 2 ≤ inner ℝ ((D + D.adjoint) v) v := hD v
  have hAv : 0 ≤ inner ℝ (A ((D - c • I) v)) ((D - c • I) v) :=
    hA.re_inner_nonneg_left _
  linarith only [hDv, mul_nonneg (inv_nonneg.mpr hc.le) hAv]

/-- The quantitative coercivity bound for the difference of two regularized gradient models. -/
theorem sub_regularizedGradientNewtonModel_isCoerciveWith (ha : 0 < a) (hab : a < b)
    (hA : A.IsPositive) (hBn : ‖B‖ ≤ 1)
    (hD : ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    ((regularizedGradientNewtonModel a D A - regularizedGradientNewtonModel b D B : E →L[ℝ] E) :
      E →ₗ[ℝ] E).IsCoerciveWith (μ - (a + b⁻¹ * ‖D‖ ^ 2)) := by
  have hb := ha.trans hab
  intro v
  change (μ - (a + b⁻¹ * ‖D‖ ^ 2)) * ‖v‖ ^ 2 ≤
    inner ℝ (regularizedGradientNewtonModel a D A v - regularizedGradientNewtonModel b D B v) v
  let w := (D - b • I) v
  have hAv : 0 ≤ a⁻¹ * inner ℝ (A ((D - a • I) v)) ((D - a • I) v) :=
    mul_nonneg (inv_nonneg.mpr ha.le) (hA.re_inner_nonneg_left _)
  have hBv : inner ℝ (B w) w ≤ ‖w‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (B.le_of_opNorm_le hBn w |>.trans_eq (one_mul _))
        (norm_nonneg _))
  have hDv : μ * ‖v‖ ^ 2 ≤ inner ℝ ((D + D.adjoint) v) v := hD v
  have hnorm : ‖D v‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) _
  have hquad : ‖w‖ ^ 2 =
      ‖D v‖ ^ 2 - b * inner ℝ ((D + D.adjoint) v) v + b ^ 2 * ‖v‖ ^ 2 := by
    change ‖D v - b • v‖ ^ 2 = _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_pow,
      real_inner_smul_right, add_apply, inner_add_left, D.adjoint_inner_left, real_inner_comm v]
    ring
  have hscaled := mul_le_mul_of_nonneg_left hBv (inv_nonneg.mpr hb.le)
  have hbound := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hb.le)
  rw [hquad] at hscaled
  have he :
      b⁻¹ * (‖D v‖ ^ 2 - b * inner ℝ ((D + D.adjoint) v) v + b ^ 2 * ‖v‖ ^ 2) =
        b⁻¹ * ‖D v‖ ^ 2 - inner ℝ ((D + D.adjoint) v) v + b * ‖v‖ ^ 2 := by
    field_simp
  rw [he] at hscaled
  rw [inner_sub_left, real_inner_regularizedGradientNewtonModel ha,
    real_inner_regularizedGradientNewtonModel hb]
  change _ ≤ inner ℝ ((D + D.adjoint) v) v - a * ‖v‖ ^ 2 +
      a⁻¹ * inner ℝ (A ((D - a • I) v)) ((D - a • I) v) -
    (inner ℝ ((D + D.adjoint) v) v - b * ‖v‖ ^ 2 + b⁻¹ * inner ℝ (B w) w)
  linarith only [hAv, hscaled, hbound, hDv]

/-- The spectral lower bound in (10.4.10) gives a positive coercivity
constant for the difference of the two regularized gradient models. -/
theorem sub_regularizedGradientNewtonModel_isSymmetricCoercive (ha : 0 < a) (hab : a < b)
    (hA : A.IsPositive) (hB : B.IsPositive) (hBn : ‖B‖ ≤ 1)
    (hμ : a + b⁻¹ * ‖D‖ ^ 2 < μ)
    (hD : ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    ((regularizedGradientNewtonModel a D A - regularizedGradientNewtonModel b D B :
      E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  refine ⟨(regularizedGradientNewtonModel_isSymmetric ha hA).sub
    (regularizedGradientNewtonModel_isSymmetric (ha.trans hab) hB),
    μ - (a + b⁻¹ * ‖D‖ ^ 2), sub_pos.mpr hμ,
    sub_regularizedGradientNewtonModel_isCoerciveWith ha hab hA hBn hD⟩

end DGap
