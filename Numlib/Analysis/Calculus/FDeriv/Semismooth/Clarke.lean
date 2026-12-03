/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Numlib.Analysis.Calculus.FDeriv.Bouligand.LowerBound
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Directional
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Basic

/-!
# Semismooth estimates for Clarke generalized Jacobians
-/

open Asymptotics Filter Metric Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : E} {U : Set E}

/-- A radial derivative estimate at classical differentiability points extends
to all Clarke generalized Jacobians, with the same order and constant. -/
theorem eventually_norm_sub_clarke_apply_le {k : ℕ} {C : ℝ}
    (hB : BouligandDifferentiableAt f a)
    (hb : ∀ᶠ y in 𝓝 a, ‖radialDerivativeError f a y‖ ≤ C * ‖y - a‖ ^ (k + 1)) :
    ∀ᶠ y in 𝓝 a, ∀ A ∈ clarkeJacobianWithin f U y,
      ‖A (y - a) - bouligandDerivative f a (y - a)‖ ≤ C * ‖y - a‖ ^ (k + 1) := by
  obtain ⟨K, V, hV, hLip⟩ := hB.hasBouligandDerivativeAt.1
  let D := bouligandDerivative f a
  have hDc : Continuous D := (hB.hasBouligandDerivativeAt.lipschitzWith hV hLip).continuous
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  filter_upwards [ball_mem_nhds a hr] with y hy
  let Evl : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (y - a)
  let S := Evl ⁻¹' closedBall (D (y - a)) (C * ‖y - a‖ ^ (k + 1))
  have hS : Convex ℝ S := (convex_closedBall _ _).linear_preimage Evl.toLinearMap
  suffices hJ : limitingJacobianWithin f U y ⊆ S by
    intro A hA
    have hm : Evl A ∈ closedBall (D (y - a)) (C * ‖y - a‖ ^ (k + 1)) :=
      convexHull_min hJ hS hA
    simpa only [Evl, D, ContinuousLinearMap.apply_apply, mem_closedBall, dist_eq_norm] using hm
  rintro A ⟨z, hz, hzy, hA⟩
  have hnear := hzy.eventually (isOpen_ball.mem_nhds hy)
  have hdir : Tendsto (fun n ↦ z n - a) atTop (𝓝 (y - a)) :=
    hzy.sub_const a
  have happ : Tendsto (fun n ↦ fderiv ℝ f (z n) (z n - a)) atTop (𝓝 (A (y - a))) :=
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (by simpa only [← nhds_prod_eq] using hA.prodMk hdir)
  have hlin : Tendsto (fun n ↦ D (z n - a)) atTop (𝓝 (D (y - a))) :=
    hDc.continuousAt.tendsto.comp hdir
  have hright : Tendsto (fun n ↦ C * ‖z n - a‖ ^ (k + 1)) atTop
      (𝓝 (C * ‖y - a‖ ^ (k + 1))) := (hdir.norm.pow _).const_mul C
  have hleft := (happ.sub hlin).norm
  have hle : ‖A (y - a) - D (y - a)‖ ≤ C * ‖y - a‖ ^ (k + 1) := by
    refine le_of_tendsto_of_tendsto hleft hright ?_
    filter_upwards [hnear] with n hn
    have hef : bouligandDerivative f (z n) (z n - a) = fderiv ℝ f (z n) (z n - a) :=
      (((hz n).2.hasFDerivAt).hasRightLineDerivAt _).bouligandDerivative_eq
    simpa only [radialDerivativeError, hef] using hball (z n) hn
  exact mem_closedBall.mpr
    (by simpa only [Evl, ContinuousLinearMap.apply_apply, dist_eq_norm] using hle)

variable [FiniteDimensional ℝ E]

/-- If all Clarke directional errors are little-o near a point of nearby
Bouligand differentiability, the map is semismooth there. -/
theorem isSemismoothAt_of_clarke_directional [FiniteDimensional ℝ F]
    (hU : IsOpen U) (ha : a ∈ U)
    (hB : ∀ᶠ y in 𝓝 a, BouligandDifferentiableAt f y)
    (hb : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 a, ∀ A ∈ clarkeJacobianWithin f U y,
      ‖A (y - a) - bouligandDerivative f a (y - a)‖ ≤ ε * ‖y - a‖) :
    IsSemismoothAt f a := by
  refine ⟨hB, IsLittleO.of_bound fun ε hε ↦ ?_⟩
  filter_upwards [hB, hb ε hε, show U ∈ 𝓝 a from hU.mem_nhds ha] with y hy hyA hyU
  let d := y - a
  let W := closedBall (bouligandDerivative f a d) (ε * ‖d‖)
  have hsub : (fun A : E →L[ℝ] F ↦ A d) '' limitingJacobianWithin f U y ⊆ W := by
    rintro _ ⟨A, hA, rfl⟩
    have hbound := hyA A (limitingJacobianWithin_subset_clarkeJacobianWithin hA)
    exact mem_closedBall.mpr (by simpa only [dist_eq_norm] using hbound)
  have hclosed := closure_minimal (convexHull_min hsub (convex_closedBall _ _))
    (isClosed_closedBall : IsClosed W)
  have hm := hclosed (bouligandDerivative_mem_closure_convexHull_limitingJacobian_apply hU hyU hy d)
  simpa only [W, mem_closedBall, dist_eq_norm, radialDerivativeError, d] using hm

/-- Uniform first-order Clarke estimates for the directional and residual
errors are equivalent at a Bouligand differentiability point. -/
theorem clarke_directional_iff_clarke_residual (hB : BouligandDifferentiableAt f a) :
    (∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 a, ∀ A ∈ clarkeJacobianWithin f U y,
      ‖A (y - a) - bouligandDerivative f a (y - a)‖ ≤ ε * ‖y - a‖) ↔
    (∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 a, ∀ A ∈ clarkeJacobianWithin f U y,
      ‖f y - f a - A (y - a)‖ ≤ ε * ‖y - a‖) := by
  have hsmall := hB.hasBouligandDerivativeAt.isLittleO_error
  constructor <;> intro h ε hε
  · filter_upwards [h (ε / 2) (half_pos hε), hsmall.bound (half_pos hε)] with y hy hf A hA
    have he : f y - f a - A (y - a) =
        (f y - f a - bouligandDerivative f a (y - a)) -
          (A (y - a) - bouligandDerivative f a (y - a)) := by abel
    rw [he]
    calc
      _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ (ε / 2) * ‖y - a‖ + (ε / 2) * ‖y - a‖ := add_le_add hf (hy A hA)
      _ = _ := by ring
  · filter_upwards [h (ε / 2) (half_pos hε), hsmall.bound (half_pos hε)] with y hy hf A hA
    have he : A (y - a) - bouligandDerivative f a (y - a) =
        (f y - f a - bouligandDerivative f a (y - a)) - (f y - f a - A (y - a)) := by abel
    rw [he]
    calc
      _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ (ε / 2) * ‖y - a‖ + (ε / 2) * ‖y - a‖ := add_le_add hf (hy A hA)
      _ = _ := by ring
