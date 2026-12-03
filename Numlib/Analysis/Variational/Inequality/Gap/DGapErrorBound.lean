/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.DirectionalHessian
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual
import Numlib.Analysis.Variational.Inequality.Sensitivity.PointwiseStability

/-!
# D-gap error bounds near semistable solutions
-/

open Filter Metric Set
open scoped Topology NNReal

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → E} {a b : ℝ}

/-- The square root of the D-gap bounds the larger-weight scaled natural residual. -/
theorem sqrt_sub_mul_residualNorm_le_sqrt_two_value
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    Real.sqrt (b - a) * residualNorm K F b x ≤ Real.sqrt (2 * value K LinearMap.id F a b x) := by
  have hq := (value_residualNorm_bounds hne hcl hcv ha hab F x).1.1
  have hb : (b - a) * residualNorm K F b x ^ 2 ≤ 2 * value K LinearMap.id F a b x := by
    linarith only [hq]
  have hs := Real.sqrt_le_sqrt hb
  have hr : 0 ≤ residualNorm K F b x := norm_nonneg _
  rw [Real.sqrt_mul (sub_nonneg.mpr hab.le), Real.sqrt_sq hr] at hs
  exact hs

/-- Semistability and local Lipschitz continuity of the field give a square-root
D-gap error bound near the solution. -/
theorem eventually_norm_sub_le_mul_sqrt_value_of_semistable
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : Continuous F) (ha : 0 < a) (hab : a < b)
    {x₀ : E} (hx : IsVISemistableSolution K F x₀)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball x₀ δ)) :
    ∃ η > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ ≤ η * Real.sqrt (value K LinearMap.id F a b x) := by
  have hb := ha.trans hab
  have hne : K.Nonempty := ⟨x₀, (isVariationalInequalitySolution_zero_zero_iff.mp hx.1).1⟩
  obtain ⟨c, hc, hError⟩ :=
    (isVISemistableSolution_iff_eventually_norm_sub_le_mul_norm_naturalMap hcl hcv hF
      hx.1 hδ hL).mp hx
  let C := max 1 b
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let μ := Real.sqrt (b - a)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  refine ⟨c * C / μ * Real.sqrt 2, by positivity, ?_⟩
  filter_upwards [hError] with x hxerr
  have hcomp : residualNorm K F 1 x ≤ C * residualNorm K F b x := by
    rcases lt_trichotomy b 1 with h | rfl | h
    · have hle := (residualNorm_comparison hne hcl hcv hb h F x).1
      simpa only [C, max_eq_left h.le, one_mul] using hle
    · simp [C]
    · have hle := (residualNorm_comparison hne hcl hcv zero_lt_one h F x).2
      simpa only [C, max_eq_right h.le, one_mul] using hle
  have hOne : residualNorm K F 1 x = ‖variationalInequalityNaturalMap K F x‖ := by
    simp [residualNorm]
  have hs := sqrt_sub_mul_residualNorm_le_sqrt_two_value hne hcl hcv ha hab F x
  have hsb : residualNorm K F b x ≤ Real.sqrt (2 * value K LinearMap.id F a b x) / μ := by
    apply (le_div_iff₀ hμ).mpr
    rw [mul_comm]
    exact hs
  calc
    _ ≤ c * residualNorm K F 1 x := by rwa [hOne]
    _ ≤ c * (C * residualNorm K F b x) := mul_le_mul_of_nonneg_left hcomp hc.le
    _ ≤ c * (C * (Real.sqrt (2 * value K LinearMap.id F a b x) / μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsb hC.le) hc.le
    _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]; ring

/-- With the SC¹ hypothesis, the semistable solution also has positive
directional generalized Hessians in their approach directions. -/
theorem positive_directionalGeneralizedHessian_of_semistable
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : Continuous F) (ha : 0 < a) (hab : a < b)
    {x₀ : E} (hx : IsVISemistableSolution K F x₀)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball x₀ δ))
    (hS : IsSemismoothDifferentiableAt (value K LinearMap.id F a b) x₀)
    {d : E} (_hd : d ≠ 0) {H : E →L[ℝ] (E →L[ℝ] ℝ)}
    (hH : H ∈ directionalGeneralizedHessianWithin (value K LinearMap.id F a b) univ x₀
      (‖d‖⁻¹ • d)) : 0 < H d d := by
  let θ := value K LinearMap.id F a b
  have hne : K.Nonempty := ⟨x₀, (isVariationalInequalitySolution_zero_zero_iff.mp hx.1).1⟩
  have hzero : θ x₀ = 0 := (value_eq_zero_iff hne hcl hcv isSymmetricCoercive_id.isCoercive
    isSymmetricCoercive_id.isSymmetric ha hab F x₀).mpr hx.1
  have hnonneg := value_nonneg hne hcl hcv isSymmetricCoercive_id.isCoercive
    isSymmetricCoercive_id.isSymmetric ha hab F
  have hmin : IsLocalMin θ x₀ := (Eventually.of_forall fun x => by
    change θ x₀ ≤ θ x
    rw [hzero]
    exact hnonneg x)
  obtain ⟨η, hη, hError⟩ :=
    eventually_norm_sub_le_mul_sqrt_value_of_semistable hcl hcv hF ha hab hx hδ hL
  have hη₂ := sq_pos_of_pos hη
  have hgrowth : ∀ᶠ x in 𝓝 x₀, θ x₀ + (1 / η ^ 2) * ‖x - x₀‖ ^ 2 ≤ θ x := by
    filter_upwards [hError] with x hxerr
    have hs := pow_le_pow_left₀ (norm_nonneg _) hxerr 2
    rw [mul_pow, Real.sq_sqrt (hnonneg x)] at hs
    rw [hzero, zero_add]
    rw [one_div_mul_eq_div, div_le_iff₀ hη₂, mul_comm]
    exact hs
  have hg := quadratic_growth_le_directionalGeneralizedHessian hS hmin.fderiv_eq_zero
    (one_div_pos.mpr hη₂) hgrowth hH
  by_contra! hnot
  have hh : H (‖d‖⁻¹ • d) (‖d‖⁻¹ • d) ≤ 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hnot)
  exact (not_le_of_gt (one_div_pos.mpr hη₂)) (hg.trans hh)

end DGap
