/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.Potential

/-!
# Bounds for centered Newton directions
-/

open scoped InnerProductSpace

namespace InteriorPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The length of the centering term is at most the residual length when
the centering parameter belongs to the unit interval. -/
theorem norm_potentialCenteringTerm_le (a u : E) {σ : ℝ} (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ‖potentialCenteringTerm a u σ‖ ≤ ‖u‖ := by
  by_cases ha : a = 0
  · subst a
    simp [potentialCenteringTerm]
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hasq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos han
  have hinner : |⟪a, u⟫_ℝ| / ‖a‖ ^ 2 * ‖a‖ ≤ ‖u‖ := by
    have hb : |⟪a, u⟫_ℝ| / ‖a‖ ^ 2 ≤ ‖u‖ / ‖a‖ := by
      apply (div_le_div_iff₀ hasq han).mpr
      have h := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a u) han.le
      nlinarith only [h]
    exact (mul_le_mul_of_nonneg_right hb han.le).trans_eq (div_mul_cancel₀ _ han.ne')
  rw [potentialCenteringTerm, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hσ,
    abs_div, abs_of_pos hasq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hinner hσ).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ₁ (norm_nonneg u))

/-- Close linear maps inherit a quantitative lower bound from a linear
equivalence, sufficient to bound solutions of their Newton equations. -/
theorem norm_le_two_mul_norm_apply_of_near_equiv (A : E ≃L[ℝ] E)
    {D : E →L[ℝ] E} (d : E)
    (hclose : ‖D - (A : E →L[ℝ] E)‖ ≤ (2 * (‖(A.symm : E →L[ℝ] E)‖ + 1))⁻¹) :
    ‖d‖ ≤ 2 * (‖(A.symm : E →L[ℝ] E)‖ + 1) * ‖D d‖ := by
  let M := ‖(A.symm : E →L[ℝ] E)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : ‖d‖ ≤ M * ‖A d‖ := by
    have hp := (A.symm : E →L[ℝ] E).le_opNorm (A d)
    rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have he : ‖(D - (A : E →L[ℝ] E)) d‖ ≤ (2 * M)⁻¹ * ‖d‖ :=
    ((D - (A : E →L[ℝ] E)).le_opNorm d).trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg d))
  have hb : ‖A d‖ ≤ ‖D d‖ + (2 * M)⁻¹ * ‖d‖ := by
    have h₁ := norm_sub_le (D d) ((D - (A : E →L[ℝ] E)) d)
    rw [sub_apply, sub_sub_cancel] at h₁
    exact h₁.trans (add_le_add le_rfl he)
  have hC : M * (2 * M)⁻¹ = 1 / 2 := by field_simp [hM.ne']
  have hh := mul_le_mul_of_nonneg_left hb hM.le
  rw [mul_add, ← mul_assoc, hC] at hh
  change ‖d‖ ≤ 2 * M * ‖D d‖
  linarith only [hA, hh]

end InteriorPoint
