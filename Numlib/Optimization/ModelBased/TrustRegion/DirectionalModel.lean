/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Semicontinuity.Basic
import Numlib.Optimization.ModelBased.HighOrder.MeasureTest
import Numlib.Optimization.Optimality.ConstrainedMeasure

/-!
# Trust-region bounds for a directional model

A lower semicontinuous model satisfying (a(td) \le t a(d)) for (t \in [0,1])
has an attained largest decrease on every compact truncated feasible region.
Shortening a maximizer of the directional decrease gives a Cauchy bound for
the quadratic model even when the quadratic part is indefinite.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial conditions on the first-order part of a directional trust-region model. -/
structure IsRadialDirectionalModel (a : E → ℝ) : Prop where
  map_zero : a 0 = 0
  lowerSemicontinuous : LowerSemicontinuous a
  smul_le (d : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a (t • d) ≤ t * a d

/-- Predicted decrease for a trust-region model with first-order part `a` and quadratic part
`H`. -/
noncomputable def directionalPredictedDecrease (a : E → ℝ) (H : E →L[ℝ] E) (d : E) : ℝ :=
  -a d - ⟪H d, d⟫ / 2

/-- The largest directional decrease among feasible steps of length at most `Δ`. -/
noncomputable def directionalCriticality (a : E → ℝ) (X : Set E) (x : E) (Δ : ℝ) : ℝ :=
  decrementMeasure (fun d => -a d) Δ (feasibleSteps X x)

/-- Cauchy step factor for a nonnegative slope `s` and curvature bound `B`.
The full step is admissible when the curvature bound is zero. -/
noncomputable def directionalCauchyFactor (s B : ℝ) : ℝ :=
  if B = 0 then 1 else min 1 (s / B)

variable {a : E → ℝ} {X : Set E} {x d : E} {Δ Δ' ρ : ℝ} {H : E →L[ℝ] E}

/-- The quadratic term preserves upper semicontinuity of the predicted decrease. -/
theorem IsRadialDirectionalModel.upperSemicontinuous_predictedDecrease
    (ha : IsRadialDirectionalModel a) (H : E →L[ℝ] E) :
    UpperSemicontinuous (directionalPredictedDecrease a H) := by
  have hquad : Continuous (fun d : E => -(⟪H d, d⟫ / 2)) :=
    ((H.continuous.inner continuous_id).div_const 2).neg
  change UpperSemicontinuous (fun d => -a d - ⟪H d, d⟫ / 2)
  simpa only [sub_eq_add_neg] using
    (show UpperSemicontinuous (fun d => -a d) from ha.lowerSemicontinuous.neg).add
      hquad.upperSemicontinuous

private theorem isCompact_truncatedFeasibleSteps [FiniteDimensional ℝ E] (hX : IsClosed X)
    (x : E) (Δ : ℝ) : IsCompact (closedBall (0 : E) Δ ∩ feasibleSteps X x) := by
  let := FiniteDimensional.proper_real E
  exact (isCompact_closedBall 0 Δ).inter_right (isClosed_feasibleSteps hX x)

omit [InnerProductSpace ℝ E] in
private theorem truncatedFeasibleSteps_nonempty (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    (closedBall (0 : E) Δ ∩ feasibleSteps X x).Nonempty :=
  ⟨0, mem_closedBall_self hΔ, zero_mem_feasibleSteps.mpr hx⟩

variable [FiniteDimensional ℝ E]

/-- An upper semicontinuous model attains the decrement measure on a truncated feasible
region. -/
theorem exists_decrementMeasure_eq_of_upperSemicontinuous {m : E → ℝ}
    (hm : UpperSemicontinuous m) (hX : IsClosed X) (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    ∃ d ∈ closedBall (0 : E) Δ ∩ feasibleSteps X x,
      m d = decrementMeasure m Δ (feasibleSteps X x) := by
  obtain ⟨d, hd, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (truncatedFeasibleSteps_nonempty hx hΔ) (isCompact_truncatedFeasibleSteps hX x Δ)
    (hm.upperSemicontinuousOn _)
  exact ⟨d, hd, (IsGreatest.csSup_eq ⟨mem_image_of_mem m hd, forall_mem_image.mpr hmax⟩).symm⟩

/-- The linearized stationarity measure is attained by a feasible direction. -/
theorem exists_directionalCriticality_eq (ha : IsRadialDirectionalModel a)
    (hX : IsClosed X) (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    ∃ d ∈ closedBall (0 : E) Δ ∩ feasibleSteps X x, -a d = directionalCriticality a X x Δ :=
  exists_decrementMeasure_eq_of_upperSemicontinuous ha.lowerSemicontinuous.neg hX hx hΔ

private theorem bddAbove_directionalCriticality (ha : IsRadialDirectionalModel a)
    (hX : IsClosed X) (x : E) (Δ : ℝ) :
    BddAbove ((fun d => -a d) '' (closedBall (0 : E) Δ ∩ feasibleSteps X x)) :=
  UpperSemicontinuousOn.bddAbove_of_isCompact (isCompact_truncatedFeasibleSteps hX x Δ)
    (ha.lowerSemicontinuous.neg.upperSemicontinuousOn _)

/-- The criticality measure bounds every feasible directional decrease. -/
theorem le_directionalCriticality (ha : IsRadialDirectionalModel a) (hX : IsClosed X)
    (hd : d ∈ closedBall (0 : E) Δ ∩ feasibleSteps X x) :
    -a d ≤ directionalCriticality a X x Δ :=
  le_decrementMeasure (bddAbove_directionalCriticality ha hX x Δ) hd

/-- The zero displacement gives a nonnegative criticality measure. -/
theorem directionalCriticality_nonneg (ha : IsRadialDirectionalModel a)
    (hX : IsClosed X) (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    0 ≤ directionalCriticality a X x Δ :=
  decrementMeasure_nonneg (bddAbove_directionalCriticality ha hX x Δ)
    (zero_mem_feasibleSteps.mpr hx) hΔ (by simp [ha.map_zero])

/-- Increasing the trust-region radius increases the criticality measure. -/
theorem directionalCriticality_mono (ha : IsRadialDirectionalModel a)
    (hX : IsClosed X) (hx : x ∈ X) (hΔ : 0 ≤ Δ) (hΔΔ' : Δ ≤ Δ') :
    directionalCriticality a X x Δ ≤ directionalCriticality a X x Δ' :=
  decrementMeasure_mono_radius (truncatedFeasibleSteps_nonempty hx hΔ)
    (bddAbove_directionalCriticality ha hX x Δ') hΔΔ'

/-- Scaling a unit-radius maximizing direction gives a lower bound at any radius. -/
theorem min_mul_directionalCriticality_le (ha : IsRadialDirectionalModel a)
    (hX : IsClosed X) (hconv : Convex ℝ X) (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    min Δ 1 * directionalCriticality a X x 1 ≤ directionalCriticality a X x Δ := by
  by_cases hle : Δ ≤ 1
  · obtain ⟨d, hd, hmax⟩ := exists_directionalCriticality_eq ha hX hx zero_le_one
    have hstep : Δ • d ∈ closedBall (0 : E) Δ ∩ feasibleSteps X x := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, smul_mem_feasibleSteps hconv hx hd.2 hΔ hle⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔ]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hd.1) hΔ).trans_eq (mul_one _)
    rw [min_eq_left hle, ← hmax, mul_neg]
    exact (neg_le_neg (ha.smul_le d ⟨hΔ, hle⟩)).trans (le_directionalCriticality ha hX hstep)
  · rw [min_eq_right (le_of_not_ge hle), one_mul]
    exact directionalCriticality_mono ha hX hx zero_le_one (le_of_not_ge hle)

omit [FiniteDimensional ℝ E] in
private theorem abs_inner_model_le (H : E →L[ℝ] E) (hd : ‖d‖ ≤ Δ) :
    |⟪H d, d⟫| ≤ ‖H‖ * Δ ^ 2 := by
  calc
    |⟪H d, d⟫| ≤ ‖H d‖ * ‖d‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖H‖ * ‖d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right (H.le_opNorm d) (norm_nonneg d)
    _ = ‖H‖ * ‖d‖ ^ 2 := by ring
    _ ≤ ‖H‖ * Δ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (norm_nonneg _)

/-- The predicted decrease is bounded by the directional decrease plus the quadratic bound
over the trust region. -/
theorem directionalPredictedDecrease_le (ha : IsRadialDirectionalModel a) (hX : IsClosed X)
    (hd : d ∈ closedBall (0 : E) Δ ∩ feasibleSteps X x) :
    directionalPredictedDecrease a H d ≤ directionalCriticality a X x Δ + Δ ^ 2 / 2 * ‖H‖ := by
  have hq := (neg_le_abs ⟪H d, d⟫).trans (abs_inner_model_le H (mem_closedBall_zero_iff.mp hd.1))
  have ha' := le_directionalCriticality ha hX hd
  unfold directionalPredictedDecrease
  linarith only [hq, ha']

/-- A direction attaining a fraction `ρ` of the optimal quadratic-model decrease attains
the corresponding fraction of the Cauchy decrease. -/
theorem cauchy_le_directionalPredictedDecrease (ha : IsRadialDirectionalModel a)
    (hX : IsClosed X) (hconv : Convex ℝ X) (hx : x ∈ X) (hΔ : 0 ≤ Δ) (hρ : 0 ≤ ρ)
    (hd : IsApproxMeasureStep (directionalPredictedDecrease a H) Δ (feasibleSteps X x) ρ d) :
    ρ / 2 * directionalCriticality a X x Δ *
        directionalCauchyFactor (directionalCriticality a X x Δ) (‖H‖ * Δ ^ 2) ≤
      directionalPredictedDecrease a H d := by
  let s := directionalCriticality a X x Δ
  let B := ‖H‖ * Δ ^ 2
  let t := directionalCauchyFactor s B
  have hs : 0 ≤ s := directionalCriticality_nonneg ha hX hx hΔ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    unfold t directionalCauchyFactor
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_min zero_le_one (div_nonneg hs hB), min_le_left _ _⟩
  have htB : t * B ≤ s := by
    unfold t directionalCauchyFactor
    split_ifs with h
    · simpa [h] using hs
    · exact (le_div_iff₀ (lt_of_le_of_ne hB (Ne.symm h))).mp (min_le_right _ _)
  obtain ⟨e, he, hmax⟩ := exists_directionalCriticality_eq ha hX hx hΔ
  have he' : ‖e‖ ≤ Δ := mem_closedBall_zero_iff.mp he.1
  have hstep : t • e ∈ closedBall (0 : E) Δ ∩ feasibleSteps X x := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, smul_mem_feasibleSteps hconv hx he.2 ht.1 ht.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left he' ht.1).trans
      ((mul_le_mul_of_nonneg_right ht.2 hΔ).trans_eq (one_mul Δ))
  have hm := le_decrementMeasure (Δ := directionalPredictedDecrease a H)
    (UpperSemicontinuousOn.bddAbove_of_isCompact (isCompact_truncatedFeasibleSteps hX x Δ)
      ((ha.upperSemicontinuous_predictedDecrease H).upperSemicontinuousOn _)) hstep
  have hmodel : t * s / 2 ≤ directionalPredictedDecrease a H (t • e) := by
    have ha' : t * s ≤ -a (t • e) := by
      change -a e = s at hmax
      rw [← hmax, mul_neg]
      exact neg_le_neg (ha.smul_le e ht)
    have hquad : t * ⟪H e, e⟫ ≤ s :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_inner_model_le H he')) ht.1).trans htB
    have hquad' := mul_le_mul_of_nonneg_left hquad ht.1
    unfold directionalPredictedDecrease
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    linarith only [hquad', ha']
  calc
    ρ / 2 * s * t = ρ * (t * s / 2) := by ring
    _ ≤ ρ * decrementMeasure (directionalPredictedDecrease a H) Δ (feasibleSteps X x) :=
      mul_le_mul_of_nonneg_left (hmodel.trans hm) hρ
    _ ≤ directionalPredictedDecrease a H d := hd.2

end Optimization
