/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ContinuousPressureTest

/-!
# Elman, Silvester and Wathen, Chapter 3: The physical gradient quotient in Lemma 3.15

This module accompanies Chapter 3 of [elman2014finite]. Under velocity coercivity, the supremum with
the physical gradient denominator bounds the dual norm with the full Sobolev denominator.
-/

open ContinuousLinearMap MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

private theorem dualNorm_le_iSup_div_gradient {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Y →L[ℝ] ℝ) (g : Y → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hupper : ∀ v, g v ≤ ‖v‖) (hneg : ∀ v, g (-v) = g v)
    {D : ℝ} (hcoer : ∀ v, ‖v‖ ≤ D * g v) :
    ‖F‖ ≤ ⨆ v : Y, F v / g v := by
  let S := ⨆ v : Y, F v / g v
  have hB : BddAbove (Set.range fun v : Y => F v / g v) := by
    refine ⟨max 0 (‖F‖ * D), ?_⟩
    rintro _ ⟨v, rfl⟩
    change F v / g v ≤ max 0 (‖F‖ * D)
    by_cases hv : g v = 0
    · rw [hv, div_zero]
      exact le_max_left _ _
    have ht : 0 < g v := lt_of_le_of_ne (hg v) (Ne.symm hv)
    refine (div_le_iff₀ ht).mpr ?_
    calc
      _ ≤ ‖F v‖ := le_abs_self _
      _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (D * g v) := mul_le_mul_of_nonneg_left (hcoer v) (norm_nonneg _)
      _ = (‖F‖ * D) * g v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
  have hS : 0 ≤ S := by
    have hz := le_ciSup hB (0 : Y)
    simpa only [map_zero, zero_div, S] using hz
  apply opNorm_le_bound _ hS
  intro v
  by_cases hv : g v = 0
  · have hv₀ : v = 0 := by
      apply norm_le_zero_iff.mp
      simpa only [hv, mul_zero] using hcoer v
    simp [hv₀]
  have hvPos : 0 < g v := lt_of_le_of_ne (hg v) (Ne.symm hv)
  have hd (w : Y) : F w / g w ≤ S := le_ciSup hB w
  have h1 : F v ≤ S * g v := (div_le_iff₀ hvPos).mp (hd v)
  have h2 : -F v ≤ S * g v := by
    have h := hd (-v)
    rw [map_neg, hneg] at h
    exact (div_le_iff₀ hvPos).mp h
  rw [Real.norm_eq_abs]
  exact (abs_le.mpr ⟨by linarith only [h2], h1⟩).trans (mul_le_mul_of_nonneg_left (hupper v) hS)

local notation "V" => FlowSpace 2

set_option maxHeartbeats 2800000 in
-- The gradient norm is compared on the two physical velocity carriers.
/-- Under velocity coercivity, the supremum with the physical gradient
denominator bounds the dual norm with the full Sobolev denominator. -/
theorem dualNorm_le_stokesGradientSupremum
    {Ω : Opens V} (Xh : Submodule ℝ (StokesVelocity Ω))
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : Xh, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (F : Xh →L[ℝ] ℝ) :
    ‖F‖ ≤ ⨆ v : Xh, F v /
      Real.sqrt (stokesVelocityForm Ω (v : StokesVelocity Ω) (v : StokesVelocity Ω)) := by
  let g (v : Xh) := Real.sqrt (stokesVelocityForm Ω (v : StokesVelocity Ω) (v : StokesVelocity Ω))
  have hg (v : Xh) : 0 ≤ g v := Real.sqrt_nonneg _
  refine dualNorm_le_iSup_div_gradient F g hg (D := (Real.sqrt α)⁻¹) ?_ ?_ ?_
  · intro v
    change g v ≤ ‖(v : StokesVelocity Ω)‖
    dsimp only [g]
    rw [stokesVelocityForm_apply, PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact Finset.sum_le_sum fun a _ => (sq_le_sq₀ (gradNorm_nonneg _) (norm_nonneg _)).mpr
      (gradNorm_le_norm ((v : StokesVelocity Ω) a))
  · intro v
    dsimp only [g]
    simp only [Submodule.coe_neg, map_neg, neg_apply, neg_neg]
  · intro v
    have hv := hcoer v
    have hs := Real.sqrt_le_sqrt hv
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _)] at hs
    have ht := (le_div_iff₀' (Real.sqrt_pos.mpr hα)).mpr hs
    rw [div_eq_inv_mul] at ht
    exact ht

set_option maxHeartbeats 4500000 in
-- The trace-preserving interpolation and the gradient quotient use two different norms.
/-- **Lemma 3.15** for full homogeneous exterior data. The supremum
uses the physical velocity gradient seminorm and is uniform for
fitted rectangular grids with a common aspect cap. -/
theorem lemma_3_15_enclosed
    {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {I : Type*} [Fintype I] [Nonempty I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (Xh : Submodule ℝ (StokesVelocity Ω)) (hX : Xh ≤ stokesZeroBoundaryVelocity Ω)
    {B : BoundaryData Ω} (tr : B.TraceFamily)
    (hmem : ∀ v : StokesVelocity Ω,
      (∀ a, v a ∈ M.q1TestSpace tr (poissonRectangleDirichletSides M R)) → v ∈ Xh)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ) (hh : M.meshSize ≤ 1)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hdiv : ∀ p : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ p : SobolevEuclidean 2 1 2 Ω,
      weakDeriv p 0 ∈ stokesMeanZeroPressure Ω →
      c₁ * ‖weakDeriv p 0‖ - c₂ * M.meshSize * gradNorm p ≤
        ⨆ v : Xh, stokesPressureForm Ω (weakDeriv p 0) v /
          Real.sqrt (stokesVelocityForm Ω (v : StokesVelocity Ω) (v : StokesVelocity Ω)) := by
  obtain ⟨c₁, h₁, c₂, h₂, hweak⟩ := exists_lemma_3_15_dual_norm_uniform ρ L hρ hL
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr hΩ
  refine ⟨c₁, h₁, c₂, h₂, fun p hp => (hweak M R Xh hX tr hmem ha hh hdiv p hp).trans ?_⟩
  exact dualNorm_le_stokesGradientSupremum Xh hα
    (fun v => hcoer (v : StokesVelocity Ω) (hX v.property)) _

end
end ElmanSilvesterWathen.Chapter03
