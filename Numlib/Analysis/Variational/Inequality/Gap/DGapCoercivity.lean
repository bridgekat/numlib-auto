/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual

/-!
# Coercivity of the D-gap and scaled natural residuals
-/

open Bornology Filter Metric Set

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → E} {a b : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem tendsto_cobounded_atTop_of_isBounded_sublevel {f : E → ℝ}
    (h : ∀ R : ℝ, IsBounded {x | f x ≤ R}) : Tendsto f (cobounded E) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro R
  filter_upwards [isBounded_def.mp (h R)] with x hx
  exact (lt_of_not_ge hx).le

variable (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)

include hne hcl hcv in
/-- A bounded feasible set gives coercivity of the scaled natural residual. -/
theorem tendsto_residualNorm_atTop_of_isBounded (ha : 0 < a) (hK : IsBounded K) :
    Tendsto (residualNorm K F a) (cobounded E) atTop := by
  apply tendsto_cobounded_atTop_of_isBounded_sublevel
  intro R
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + M, fun x hx => ?_⟩
  let y := point hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
  have hy : y ∈ K := (point_spec hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x).1
  have hx' : residualNorm K F a x ≤ R := hx
  rw [residualNorm_eq_norm_sub_point hne hcl hcv ha] at hx'
  calc
    ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ R + M := add_le_add hx' (hM y hy)

include hne hcl hcv in
/-- A field with a positive power-monotonicity bound of exponent greater than one
has coercive scaled natural residuals. -/
theorem tendsto_residualNorm_atTop_of_powerMonotone (ha : 0 < a) (hF : Continuous F)
    {ξ μ : ℝ} (hξ : 1 < ξ) (hμ : 0 < μ)
    (hmono : ∀ x z : E, μ * ‖x - z‖ ^ ξ ≤ inner ℝ (F x - F z) (x - z)) :
    Tendsto (residualNorm K F a) (cobounded E) atTop := by
  let _ := FiniteDimensional.proper ℝ E
  apply tendsto_cobounded_atTop_of_isBounded_sublevel
  intro R
  obtain ⟨x₀, hx₀⟩ := hne
  let R₀ := max R 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R₀).exists_bound_of_continuousOn hF.continuousOn
  let C := max M 0 + a * R₀
  have hC : 0 ≤ C := by dsimp [C, R₀]; positivity
  let S := (C / μ) ^ (ξ - 1)⁻¹
  refine isBounded_iff_forall_norm_le.mpr ⟨‖x₀‖ + R₀ + S, fun x hx => ?_⟩
  let y := point ⟨x₀, hx₀⟩ hcl hcv isSymmetricCoercive_id.isCoercive ha F x
  let r := x - y
  let z := x₀ + r
  let d := x - z
  have hr : ‖r‖ ≤ R₀ := by
    change residualNorm K F a x ≤ R at hx
    rw [residualNorm_eq_norm_sub_point ⟨x₀, hx₀⟩ hcl hcv ha] at hx
    exact hx.trans (le_max_left _ _)
  have hz : z ∈ closedBall x₀ R₀ := by
    rw [mem_closedBall, dist_eq_norm]
    simpa only [z, add_sub_cancel_left] using hr
  have htest := (point_spec ⟨x₀, hx₀⟩ hcl hcv isSymmetricCoercive_id.isCoercive ha F x).2 x₀ hx₀
  have he : x₀ - y = -d := by dsimp [d, z, r]; abel
  change 0 ≤ inner ℝ (F x + a • (y - x)) (x₀ - y) at htest
  rw [he, show y - x = -r from (neg_sub _ _).symm, smul_neg, ← sub_eq_add_neg,
    inner_neg_right, neg_nonneg] at htest
  have hgrowth : μ * ‖d‖ ^ ξ ≤ inner ℝ (a • r - F z) d := by
    have h := hmono x z
    change μ * ‖d‖ ^ ξ ≤ inner ℝ (F x - F z) d at h
    rw [inner_sub_left] at h htest ⊢
    linarith only [h, htest]
  have hnorm : ‖a • r - F z‖ ≤ C := by
    rw [norm_sub_rev]
    calc
      _ ≤ ‖F z‖ + ‖a • r‖ := norm_sub_le _ _
      _ = ‖F z‖ + a * ‖r‖ := by rw [norm_smul, Real.norm_of_nonneg ha.le]
      _ ≤ C := add_le_add ((hM z hz).trans (le_max_left _ _))
        (mul_le_mul_of_nonneg_left hr ha.le)
  have hd : ‖d‖ ≤ S := by
    by_cases hd₀ : d = 0
    · rw [hd₀, norm_zero]
      exact Real.rpow_nonneg (div_nonneg hC hμ.le) _
    · have hpos := norm_pos_iff.mpr hd₀
      have hu : μ * ‖d‖ ^ ξ ≤ C * ‖d‖ :=
        hgrowth.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm hpos.le))
      rw [← sub_add_cancel ξ 1, Real.rpow_add_one hpos.ne', ← mul_assoc] at hu
      have hu' := le_of_mul_le_mul_right hu hpos
      apply (Real.le_rpow_inv_iff_of_pos hpos.le (div_nonneg hC hμ.le) (sub_pos.mpr hξ)).mpr
      exact (le_div_iff₀ hμ).mpr (by rwa [mul_comm])
  calc
    ‖x‖ = ‖z + d‖ := by
      congr 1
      dsimp only [d]
      abel
    _ ≤ ‖z‖ + ‖d‖ := norm_add_le _ _
    _ ≤ ‖x₀‖ + R₀ + S := add_le_add ((norm_add_le _ _).trans (add_le_add_right hr _)) hd

include hne hcl hcv in
/-- Coercivity of the larger-weight residual gives coercivity of the D-gap. -/
theorem tendsto_value_atTop_of_residualNorm (ha : 0 < a) (hab : a < b)
    (h : Tendsto (residualNorm K F b) (cobounded E) atTop) :
    Tendsto (value K LinearMap.id F a b) (cobounded E) atTop := by
  have hbnd (x : E) : (b - a) / 2 * residualNorm K F b x ^ 2 ≤ value K LinearMap.id F a b x :=
    (value_residualNorm_bounds hne hcl hcv ha hab F x).1.1
  exact tendsto_atTop_mono hbnd <|
    (tendsto_const_mul_atTop_of_pos (by linarith : 0 < (b - a) / 2)).mpr
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp h)

end DGap
