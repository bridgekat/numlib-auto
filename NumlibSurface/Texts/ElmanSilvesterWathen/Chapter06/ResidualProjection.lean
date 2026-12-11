/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section04

/-!
# Elman, Silvester and Wathen, Chapter 6: Volume residual projection onto constants

The cell mean and the centered remainder give an orthogonal decomposition of the square-integrable
residual. Both projections are contractions. This material accompanies Chapter 6 of
[elman2014finite].
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

variable {n : ℕ} {T : Opens (FlowSpace n)}

local notation "μ" => volume.restrict (T : Set (FlowSpace n))
local notation "L²" => Lp ℝ 2 μ

variable [hfin : IsFiniteMeasure (volume.restrict (T : Set (FlowSpace n)))]

include hfin

/-- The mean is linear on the square-integrable cell residuals. -/
def elementResidualMeanL : L² →ₗ[ℝ] ℝ where
  toFun := elementResidualMean
  map_add' g h := by
    unfold elementResidualMean
    rw [average_congr (Lp.coeFn_add g h)]
    exact average_add ((Lp.memLp g).integrable (by norm_num))
      ((Lp.memLp h).integrable (by norm_num))
  map_smul' a g := by
    unfold elementResidualMean
    rw [average_congr (Lp.coeFn_smul a g)]
    exact average_const_smul μ a (g : FlowSpace n → ℝ)

/-- The constant part of the residual, as an $L^2$ function. -/
def elementResidualMeanProjection : L² →ₗ[ℝ] L² :=
  (Lp.constₗ 2 μ ℝ).comp elementResidualMeanL

/-- The part of the volume residual with zero cell mean. -/
def elementResidualCentering : L² →ₗ[ℝ] L² :=
  LinearMap.id - elementResidualMeanProjection

/-- Centering subtracts the constant function equal to the residual mean. -/
theorem elementResidualCentering_apply (r : L²) :
    elementResidualCentering r = r - Lp.const 2 μ (elementResidualMean r) := rfl

/-- The centered residual is orthogonal to constant tests. -/
theorem elementResidualCentering_inner_const (r : L²) (c : ℝ) :
    ⟪elementResidualCentering r, Lp.const 2 μ c⟫_ℝ = 0 := by
  have hr : (elementResidualCentering r : FlowSpace n → ℝ) =ᵐ[μ]
      fun x => r x - elementResidualMean r := by
    rw [elementResidualCentering_apply]
    exact (Lp.coeFn_sub _ _).trans
      (Filter.EventuallyEq.rfl.sub (Lp.coeFn_const _ _ _))
  rw [L2.inner_eq_integral_mul]
  calc
    _ = ∫ x, (r x - elementResidualMean r) * c ∂μ :=
      integral_congr_ae (hr.mul (Lp.coeFn_const _ _ _))
    _ = 0 := by rw [integral_mul_const, integral_elementResidual_sub_mean r, zero_mul]

/-- The squared norms of the mean and centered parts add up to the
squared norm of the original residual. -/
theorem elementResidual_projection_norm_sq (r : L²) :
    ‖r‖ ^ 2 = ‖elementResidualCentering r‖ ^ 2 + ‖elementResidualMeanProjection r‖ ^ 2 := by
  let c := elementResidualMeanProjection r
  let d := elementResidualCentering r
  have hz : ⟪d, c⟫_ℝ = 0 := elementResidualCentering_inner_const r (elementResidualMean r)
  have h := norm_add_sq_real d c
  rw [hz, mul_zero, add_zero] at h
  have he : d + c = r := by
    change (r - c) + c = r
    exact sub_add_cancel _ _
  rw [he] at h
  exact h

/-- Centering does not increase the residual norm. -/
theorem elementResidualCentering_norm_le (r : L²) :
    ‖elementResidualCentering r‖ ≤ ‖r‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [elementResidual_projection_norm_sq r, sq_nonneg ‖elementResidualMeanProjection r‖]

/-- The constant mean part has norm no greater than the original residual. -/
theorem elementResidualMeanProjection_norm_le (r : L²) :
    ‖elementResidualMeanProjection r‖ ≤ ‖r‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [elementResidual_projection_norm_sq r, sq_nonneg ‖elementResidualCentering r‖]

end
end ElmanSilvesterWathen.Chapter06
