/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.LiminfLimsup
import Numlib.Analysis.Variational.Inequality.Gap.Regularized

/-!
# Coercivity of the regularized gap
-/

open Bornology Filter Set
open scoped Topology

namespace RegularizedGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {G : E →ₗ[ℝ] E} {F : E → E} {c : ℝ} {x₀ : E}

/-- If the field grows faster than half the weight in the regularization, the gap diverges
along feasible points escaping every bounded set. The extended liminf also covers bounded
feasible sets. -/
theorem tendsto_value_atTop_of_growth_liminf (hcl : IsClosed K) (hcv : Convex ℝ K) (hx₀ : x₀ ∈ K)
    (hG : G.IsSymmetricCoercive) (hc : 0 < c)
    (hη : (((c / 2) * ‖G.toContinuousLinearMap‖ : ℝ) : EReal) <
      liminf (fun x => ((inner ℝ (F x - F x₀) (x - x₀) / ‖x - x₀‖ ^ 2 : ℝ) : EReal))
        (cobounded E ⊓ 𝓟 K)) :
    Tendsto (value K (c • G) F) (cobounded E ⊓ 𝓟 K) atTop := by
  obtain ⟨a, ha, hlim⟩ := EReal.lt_iff_exists_real_btwn.mp hη
  let L := cobounded E ⊓ 𝓟 K
  let growth := a - (c / 2) * ‖G.toContinuousLinearMap‖
  have hgrowthPos : 0 < growth := sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha)
  have heta := eventually_lt_of_lt_liminf hlim
  have hnorm : Tendsto (fun x => ‖x - x₀‖) L atTop := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_dist_right_cobounded_atTop x₀).mono_left inf_le_left
  apply tendsto_atTop.mpr
  intro r
  have hlarge := hnorm.eventually_ge_atTop (max 1 ((‖F x₀‖ + max r 0) / growth))
  have hfeas : ∀ᶠ x in L, x ∈ K :=
    (show ∀ᶠ x in 𝓟 K, x ∈ K from by simp).filter_mono inf_le_right
  filter_upwards [hlarge, hfeas, heta] with x hxlarge hxK hxη
  have hn1 : 1 ≤ ‖x - x₀‖ := (le_max_left _ _).trans hxlarge
  have hn : 0 < ‖x - x₀‖ := zero_lt_one.trans_le hn1
  have hgrowth := (lt_div_iff₀ (sq_pos_of_pos hn)).mp (EReal.coe_lt_coe_iff.mp hxη)
  have hquad : inner ℝ (G (x - x₀)) (x - x₀) ≤ ‖G.toContinuousLinearMap‖ * ‖x - x₀‖ ^ 2 := by
    calc
      _ ≤ ‖G (x - x₀)‖ * ‖x - x₀‖ := real_inner_le_norm _ _
      _ ≤ (‖G.toContinuousLinearMap‖ * ‖x - x₀‖) * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right (G.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hlin := neg_le_of_abs_le (abs_real_inner_le_norm (F x₀) (x - x₀))
  have hobj := objective_le_value ⟨x₀, hx₀⟩ hcl hcv
    (isCoercive_smul hG.isCoercive hc) (isSymmetric_smul hG.isSymmetric c) F x hx₀
  have hb : ‖F x₀‖ + max r 0 ≤ growth * ‖x - x₀‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ hgrowthPos).mp ((le_max_right _ _).trans hxlarge)
  have hr : r ≤ max r 0 * ‖x - x₀‖ := by
    have h := mul_le_mul_of_nonneg_left hn1 (le_max_right r (0 : ℝ))
    exact (le_max_left _ _).trans (by simpa only [mul_one] using h)
  have hbound : r ≤ growth * ‖x - x₀‖ ^ 2 - ‖F x₀‖ * ‖x - x₀‖ := by
    have h := mul_le_mul_of_nonneg_right hb hn.le
    nlinarith only [hr, h]
  apply hbound.trans
  change inner ℝ (F x) (x - x₀) - (1 / 2 : ℝ) * inner ℝ (c • G (x - x₀)) (x - x₀) ≤
    value K (c • G) F x at hobj
  rw [real_inner_smul_left] at hobj
  rw [inner_sub_left] at hgrowth
  have hquad' := mul_le_mul_of_nonneg_left hquad (show 0 ≤ c / 2 by positivity)
  dsimp only [growth]
  nlinarith only [hgrowth, hlin, hquad', hobj]

end RegularizedGap
