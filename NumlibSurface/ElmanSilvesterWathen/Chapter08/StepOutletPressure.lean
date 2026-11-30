/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-!
# Elman, Silvester and Wathen, Chapter 8: Zero mean pressure on the physical backward-facing-step outlet

This module accompanies Chapter 8 of [elman2014finite]. A steady solution with a $C^1$ velocity
extension near the closed outlet has zero mean pressure on the physical arclength of that outlet.
-/

open Filter MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Chapter10

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stepReferenceDomain
local notation "σ" => stepBoundaryData.σ
local notation "P" => backwardFacingStepOutletPoint

set_option maxHeartbeats 2000000 in
-- Identify the continuously extended derivative with the derivative in the outlet neighborhood.
/-- **Example 8.1.2** of [elman2014finite]. A steady solution with a $C^1$
velocity extension near the closed outlet has zero mean pressure on the
physical arclength of that outlet. -/
theorem backwardFacingStep_outlet_trace {ν : ℝ} {u : V → V} {p : V → ℝ}
    {U : Set V} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 2, P t ∈ U)
    (hs : IsSteadyNavierStokes (StokesSurface.ofBoundaryData stepBoundaryData)
      stepOutlet ν backwardFacingStepData.1.wallVelocity u p backwardFacingStepData.2) :
    (∫ x in stepOutlet, p x ∂σ) = 0 := by
  have hzero : ∀ᵐ x ∂Measure.restrict σ stepOutletᶜ, u x 1 = 0 := by
    filter_upwards [hs.essential] with x hx
    rw [hx]
    change (if x 0 = -1 ∧ x 1 ∈ Icc (0 : ℝ) 1 then
      planeVector (4 * 1 * x 1 * (1 - x 1)) 0 else 0) 1 = 0
    split_ifs <;> simp
  have hwall := stepOutlet_verticalVelocity_endpoints hs.velocity_continuous hzero
  let e₀ : V := EuclideanSpace.single 0 1
  let e₁ : V := EuclideanSpace.single 1 1
  obtain ⟨D, hD, hDi, hN⟩ := hs.natural
  have hP (t : ℝ) : HasDerivAt P e₁ t := by
    change HasDerivAt (fun t => (5 : ℝ) • e₀ + (t - 1) • e₁) e₁ t
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id t).sub_const (1 : ℝ)).smul_const e₁).const_add ((5 : ℝ) • e₀)
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hΓ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) : P t ∈ stepOutlet := by
    change planeVector 5 (t - 1) 0 = 5 ∧ planeVector 5 (t - 1) 1 ∈ Ioo (-1 : ℝ) 1
    simp only [planeVector_zero_coord, planeVector_one_coord, true_and, mem_Ioo]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcl (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) : P t ∈ closure (Ω : Set V) :=
    (hs.natural_subset (hΓ t ht)).1
  have hF : ContinuousOn (fderiv ℝ u) U := by
    intro x hx
    exact ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 0) (by decide)
      ).continuousAt.continuousWithinAt
  have hident (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) : D (P t) = fderiv ℝ u (P t) := by
    let W := (Ω : Set V) ∩ U
    have hWU : P t ∈ closure W := hU.closure_inter ⟨hcl t ht, hseg t ⟨ht.1.le, ht.2.le⟩⟩
    have hEq := (hDi.mono (show W ⊆ (Ω : Set V) from inter_subset_left)).of_subset_closure
      (t := closure W ∩ U) (hD.mono (inter_subset_left.trans (closure_mono inter_subset_left)))
      (hF.mono inter_subset_right) (fun _ hx => ⟨subset_closure hx, hx.2⟩) inter_subset_left
    exact hEq ⟨hWU, hseg t ⟨ht.1.le, ht.2.le⟩⟩
  have hdivD : EqOn (fun x => D x e₀ 0 + D x e₁ 1) 0 (closure (Ω : Set V)) := by
    have hc (i : Fin 2) : ContinuousOn (fun x => D x (EuclideanSpace.single i 1) i)
        (closure (Ω : Set V)) :=
      ((EuclideanSpace.proj i).continuous.comp
        (ContinuousLinearMap.apply ℝ V (EuclideanSpace.single i 1)).continuous).comp_continuousOn hD
    apply EqOn.of_subset_closure (s := (Ω : Set V)) _ ((hc 0).add (hc 1))
      continuousOn_const subset_closure Subset.rfl
    intro x hx
    change D x e₀ 0 + D x e₁ 1 = 0
    rw [hDi hx]
    have h := (hs.equations x hx).2
    rwa [EuclideanSpace.div, Fin.sum_univ_two] at h
  have htrAE :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), ν • D (P t) e₀ - p (P t) • e₀ = 0 := by
    have hm : MeasurableSet stepOutlet := hs.natural_measurable
    have he : ∀ᵐ x ∂Measure.restrict σ stepOutlet, ν • D x e₀ - p x • e₀ = 0 := by
      filter_upwards [hN, ae_restrict_mem hm] with x hx hx'
      have hn : (StokesSurface.ofBoundaryData stepBoundaryData).ν x = e₀ :=
        stepNormal_outlet hx'
      rwa [hn] at hx
    rw [stepOutlet_arclength_param] at he
    exact ae_of_ae_map hPc.measurable.aemeasurable he
  have htraction (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) :
      ν • fderiv ℝ u (P t) e₀ - p (P t) • e₀ = 0 := by
    have hcD := hD.comp hPc.continuousOn (fun y hy => hcl y hy)
    have hcp := hs.pressure_continuous.comp hPc.continuousOn (fun y hy => hcl y hy)
    have hce : ContinuousOn (fun s => D (P s) e₀) (Ioo (0 : ℝ) 2) :=
      (ContinuousLinearMap.apply ℝ V e₀).continuous.comp_continuousOn hcD
    have hcν : ContinuousOn (fun s => ν • D (P s) e₀) (Ioo (0 : ℝ) 2) :=
      (show ContinuousOn (fun _ : ℝ => ν) _ from continuousOn_const).smul hce
    have hcₚ : ContinuousOn (fun s => p (P s) • e₀) (Ioo (0 : ℝ) 2) :=
      (continuous_id.smul continuous_const).comp_continuousOn hcp
    have hc := hcν.sub hcₚ
    rw [← hident t ht]
    exact Measure.eqOn_open_of_ae_eq htrAE isOpen_Ioo hc continuousOn_const ht
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      HasDerivAt (fun s => u (P s) 1) (stepOutletYY (fderiv ℝ u) t) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      ((hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hseg t ht))
        |>.hasFDerivAt.comp_hasDerivAt t (hP t))
  have hdy : IntervalIntegrable (stepOutletYY (fderiv ℝ u)) volume 0 2 := by
    have hc : ContinuousOn (stepOutletYY (fderiv ℝ u)) (Icc (0 : ℝ) 2) :=
      ((EuclideanSpace.proj 1).continuous.comp
        (ContinuousLinearMap.apply ℝ V e₁).continuous).comp_continuousOn
          (hF.comp hPc.continuousOn hseg)
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hmean := backwardFacingStep_mean_outflow_pressure (fderiv ℝ u) ν hderiv hdy
    hwall.1 hwall.2 (fun t ht => by
      rw [stepOutletXX, stepOutletYY, ← hident t ht]
      exact hdivD (hcl t ht)) htraction
  rw [stepOutlet_integral_arclength]
  change (∫ t in (0 : ℝ)..2, (fun y => p (planeVector 5 y)) (t - 1)) = 0
  have hshift := intervalIntegral.integral_comp_sub_right
    (a := (0 : ℝ)) (b := 2) (fun y => p (planeVector 5 y)) 1
  norm_num at hshift
  exact hshift.trans hmean

end
end ElmanSilvesterWathen.Chapter08
