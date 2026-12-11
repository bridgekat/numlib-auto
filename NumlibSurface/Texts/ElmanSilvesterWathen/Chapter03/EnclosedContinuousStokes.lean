/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MixedStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Continuous Stokes stability on the enclosing domain

This module accompanies Chapter 3 of [elman2014finite]. The componentwise homogeneous Sobolev
velocity subspace is closed.
-/

open ContinuousLinearMap EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

variable {d : ℕ} (Ω : Opens (FlowSpace d))

/-- The componentwise homogeneous Sobolev velocity subspace is closed. -/
theorem isClosed_stokesZeroBoundaryVelocity :
    IsClosed (stokesZeroBoundaryVelocity Ω : Set (StokesVelocity Ω)) := by
  have he : (stokesZeroBoundaryVelocity Ω : Set (StokesVelocity Ω)) =
      ⋂ a : Fin d, (fun v : StokesVelocity Ω => v a) ⁻¹'
        (SobolevEuclideanZero d 1 2 Ω : Set (SobolevEuclidean d 1 2 Ω)) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [he]
  apply isClosed_iInter
  intro a
  have hclosed : IsClosed (SobolevEuclideanZero d 1 2 Ω : Set (SobolevEuclidean d 1 2 Ω)) :=
    SobolevMultiIndexZero.isClosed
  exact hclosed.preimage (PiLp.proj (𝕜 :=
    ℝ) 2 (fun _ : Fin d => SobolevEuclidean d 1 2 Ω) a).continuous

/-- The physical trace of each homogeneous component vanishes on every
boundary portion. -/
theorem stokesZeroBoundaryVelocity_le_ker_trace {B : BoundaryData Ω} (tr : B.TraceFamily)
    (Γ : Set (FlowSpace d)) : stokesZeroBoundaryVelocity Ω ≤ (stokesBoundaryTrace Ω tr Γ).ker := by
  intro u hu
  change stokesBoundaryTrace Ω tr Γ u = 0
  apply PiLp.ext
  intro a
  rw [stokesBoundaryTrace_apply]
  change Lp.monoMeasureL Measure.restrict_le_self (tr.traceL 2 ENNReal.ofNat_ne_top (u a)) = 0
  rw [tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (hu a), map_zero]

variable {D : Opens (FlowSpace 2)}
  [IsFiniteMeasure (volume.restrict (D : Set (FlowSpace 2)))]

set_option maxHeartbeats 3500000 in
-- The continuous mixed space has both a Sobolev subtype and an (L^2) subtype.
/-- In an enclosed bounded domain the continuous divergence test and
Sobolev coercivity supply a continuous inverse of the gauged Stokes form. -/
theorem stokesZeroBoundaryMixedForm_isInvertible
    {r : ℝ} (hr : 0 ≤ r) (hD : (D : Set (FlowSpace 2)) ⊆ Metric.ball 0 r)
    {L : ℝ} (hL : 0 ≤ L)
    (hdiv : ∀ q : stokesMeanZeroPressure D, ∃ v : stokesZeroBoundaryVelocity D,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm D (q : StokesPressure D) v) :
    (stokesDiscreteMixedForm D (stokesZeroBoundaryVelocity D)
      (stokesMeanZeroPressure D)).IsInvertible := by
  let X := stokesZeroBoundaryVelocity D
  let Q := stokesMeanZeroPressure D
  let β := (L + 1)⁻¹
  have hL1 : 0 < L + 1 := by positivity
  have hβ : 0 < β := inv_pos.mpr hL1
  have hclosedQ : IsClosed (Q : Set (StokesPressure D)) :=
    (innerSL ℝ (stokesConstantPressure D)).isClosed_ker
  let : CompleteSpace X := (isClosed_stokesZeroBoundaryVelocity D).completeSpace_coe
  let : CompleteSpace Q := hclosedQ.completeSpace_coe
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr hD
  refine stokesMixedForm_isInvertible_of_BStability D X Q
    (stokesBStabilityConstant_pos hα hβ (norm_nonneg (stokesVelocityForm D))) ?_
  refine lemma_3_2 D X Q hα hβ (norm_nonneg _) (fun u v => (stokesVelocityForm D).le_opNorm₂ u v)
    (fun v => hcoer v v.property) ?_
  intro q
  obtain ⟨v, hv, hq⟩ := hdiv q
  let F := (stokesPressureForm D (q : StokesPressure D)).comp X.subtypeL
  change β * ‖q‖ ≤ ‖F‖
  by_cases hq0 : q = 0
  · simpa only [hq0, norm_zero, mul_zero] using norm_nonneg F
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have ht : ‖q‖ ^ 2 ≤ (‖F‖ * (L + 1)) * ‖q‖ := calc
    _ ≤ F v := hq
    _ ≤ ‖F v‖ := le_abs_self _
    _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
    _ ≤ ‖F‖ * (L * ‖q‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ ≤ _ := by nlinarith only [mul_nonneg (norm_nonneg F) (norm_nonneg q)]
  have hb : ‖q‖ ≤ ‖F‖ * (L + 1) := by
    apply le_of_mul_le_mul_right _ hqpos
    rwa [← pow_two]
  rw [show β * ‖q‖ = ‖q‖ / (L + 1) by simp only [β, div_eq_inv_mul]]
  exact (div_le_iff₀ hL1).mpr hb

end
end ElmanSilvesterWathen.Chapter03
