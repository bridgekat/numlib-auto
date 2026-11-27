/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.VerticalCavityRampedSlice
import NumlibSurface.ElmanSilvesterWathen.Chapter11.VerticalRampIntervalClassical

/-! # A physical weak trajectory from the vertically ramped wall temperatures -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter10 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity L H
local notation "Y" => BoussinesqTemperature G
local notation "P" => StokesPressure G
local notation "μH" => Measure.restrict (α := ℝ) volume (Ioo 0 H)

/-- A motionless physical weak trajectory for the vertical wall ramp.
Pressure balances the temperature load and the scalar heat rate is a
strong time derivative in the full physical volume space. -/
structure IsVerticalCavityRampEvolution (ν ε : ℝ)
    (p : ℝ → P) (θ : ℝ → Y) (b : ℝ → P) : Prop where
  initialTemperature : θ 0 = 0
  continuousTemperature : ContinuousOn (fun t => temperatureToL2 G (θ t)) (Ici 0)
  temperatureRate (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => temperatureToL2 G (θ s)) (b t) t
  weak (t : ℝ) (ht : 0 < t) :
    IsWeakCavityRamped hL hH .vertical ν ε t 0 (p t) (θ t) 0 (b t)

set_option maxSynthPendingDepth 8 in
set_option maxHeartbeats 4800000 in
-- Identify the same scalar temperature and time derivative in the full weak equations.
/-- **Equations (11.8), (11.10)–(11.13)** of [elman2014finite]. With
the vertical wall ramp and zero initial temperature, the stratified
thermal trajectory and its hydrostatic pressure give a solution on the
actual rectangle. The stated diffusivity threshold is sufficient for
the explicit shifted Dirichlet lift used in the construction. -/
theorem rectangularCavity_vertical_ramped_exists (ν : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfrequency : √(10 / ε) * (H / 2) < Real.pi) :
    ∃ p : ℝ → P, ∃ θ : ℝ → Y, ∃ b : ℝ → P,
      IsVerticalCavityRampEvolution hL hH ν ε p θ b := by
  obtain ⟨u, hu₀, hucont, hpositive⟩ :=
    verticalCavityRampInterval_classicalSlices H hH hε (by norm_num : (0 : ℝ) < 10) hfrequency
  choose f hf using hpositive
  choose b hb using fun t ht => (hf t ht).2.2.2.2
  let F (t : ℝ) : ℝ → ℝ := if ht : 0 < t then f t ht else 0
  have hF (t : ℝ) : ContDiff ℝ 2 (F t) := by
    dsimp only [F]
    split_ifs with ht
    · exact (hf t ht).1
    · exact contDiff_const
  let θ (t : ℝ) : Y := cavityVerticalTemperature hL hH (hF t)
  let p (t : ℝ) : P :=
    temperatureToL2 G (cavityVerticalHydrostaticH1 hL hH (hF t).continuous)
  let E := cavityVerticalExtrusionL2 hL H
  let B (t : ℝ) : P := if ht : 0 < t then E (b t ht) else 0
  have hFRep (t : ℝ) (ht : 0 ≤ t) : (u t : ℝ → ℝ) =ᵐ[μH] F t := by
    rcases ht.eq_or_lt with ht | ht
    · subst t
      simpa only [F, dite_eq_right (lt_irrefl (0 : ℝ)), hu₀] using
        (Lp.coeFn_zero ℝ 2 μH)
    · simpa only [F, dite_eq_left ht] using (hf t ht).2.2.2.1
  have hθ (t : ℝ) (ht : 0 ≤ t) : temperatureToL2 G (θ t) = E (u t) :=
    (cavityVerticalExtrusionL2_eq_temperature hL hH (hF t) (u t) (hFRep t ht)).symm
  refine ⟨p, θ, B, ?_⟩
  constructor
  · apply SobolevMultiIndex.fnL_injective
    change temperatureToL2 G (θ 0) = temperatureToL2 G 0
    rw [hθ 0 le_rfl, hu₀, map_zero, map_zero]
  · exact (E.continuous.comp_continuousOn hucont).congr fun t ht => hθ t ht
  · intro t ht
    have hder := E.hasFDerivAt.comp_hasDerivAt t (hb t ht).1
    change HasDerivAt (fun s => E (u s)) (E (b t ht)) t at hder
    have hdiff : B t = E (b t ht) := dite_eq_left ht
    rw [← hdiff] at hder
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hθ s (le_of_lt hs)
  · intro t ht
    have hfhot : F t 0 = temperatureWallAmplitude t := by
      simpa only [F, dite_eq_left ht, temperatureWallAmplitude, boundaryRamp] using (hf t ht).2.1
    have hfcold : F t H = -temperatureWallAmplitude t := by
      simpa only [F, dite_eq_left ht, temperatureWallAmplitude, boundaryRamp] using (hf t ht).2.2.1
    have hFpos : F t = f t ht := dite_eq_left ht
    have hrate : (b t ht : ℝ → ℝ) =ᵐ[μH] fun y => ε * deriv (deriv (F t)) y := by
      rw [hFpos]
      exact (hb t ht).2
    have hweak := cavityVerticalSlice_isWeak_of_L2HeatRate hL hH (hF t) ν ε t
      hfhot hfcold (b t ht) hrate
    simpa only [θ, p, B, dite_eq_left ht, E] using hweak

/-- The physical vertically heated cavity has a motionless weak ramped
solution for sufficiently small positive Rayleigh number at each
positive Prandtl number. The parameters are the physical coefficients
of (11.13). -/
theorem rectangularCavity_vertical_ramped_exists_smallRayleigh {Pr : ℝ} (hPr : 0 < Pr) :
    ∃ δ > 0, ∀ Ra : ℝ, 0 < Ra → Ra < δ →
      let νε := equation_11_13 Ra Pr
      ∃ p : ℝ → P, ∃ θ : ℝ → Y, ∃ b : ℝ → P,
        IsVerticalCavityRampEvolution hL hH νε.1 νε.2 p θ b := by
  obtain ⟨δ, hδ, hsmall⟩ := verticalRampFrequency_smallRayleigh H hPr
  refine ⟨δ, hδ, fun Ra hRa hRaδ => ?_⟩
  exact rectangularCavity_vertical_ramped_exists hL hH _ (equation_11_13_pos hRa hPr).2
    (hsmall Ra hRa hRaδ)

end

end ElmanSilvesterWathen.Chapter11
