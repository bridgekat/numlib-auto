/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionGreen
import NumlibSurface.ElmanSilvesterWathen.Chapter08.ContinuousSmallData
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes

/-! # Enclosed small-data existence from a bounded divergence lift -/

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 6500000 in
-- The homogeneous trace, divergence, and mean-zero pressure are represented by subtypes.
/-- On a bounded enclosed domain with a bounded divergence lift the
strict small-data condition gives a unique gauged weak solution. The
full trace identity yields the pressure gauge and the Sobolev Green
identity yields skewness of convection. -/
theorem enclosedNavierStokes_existsUnique_of_smallData_of_divergenceLift
    {d : ℕ} {Ω : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace (d + 1))))]
    {B : BoundaryData Ω} (tr : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (FlowSpace (d + 1))))
    (hzero : (stokesBoundaryTrace Ω tr Set.univ).ker ≤ stokesZeroBoundaryVelocity Ω)
    {L : ℝ} (hL : 0 < L)
    (hlift : ∀ q : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      stokesDivergence Ω v = q ∧ ‖v‖ ≤ L * ‖q‖)
    {ν F Γ : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ) (hsmall : Γ * F < ν ^ 2)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (hload : ∀ v : solenoidalVelocitySpace Ω (stokesBoundaryTrace Ω tr Set.univ),
      |ℓ v| ≤ F * navierStokesGradientNorm Ω v)
    (hconv : ∀ z w v : (stokesBoundaryTrace Ω tr Set.univ).ker,
      |navierStokesConvection Ω E z w v| ≤ Γ * navierStokesGradientNorm Ω z *
        navierStokesGradientNorm Ω w * navierStokesGradientNorm Ω v) :
    let T := stokesBoundaryTrace Ω tr Set.univ
    ∃ u : T.ker, ∃ p : stokesMeanZeroPressure Ω,
      IsWeakNavierStokesForLoad Ω E T 0 ν ℓ u p ∧ navierStokesGradientNorm Ω u ≤ F / ν ∧
      (∫ x in (Ω : Set (FlowSpace (d + 1))), (p : StokesPressure Ω) x) = 0 ∧
      ∀ (w : T.ker) (q : stokesMeanZeroPressure Ω),
        IsWeakNavierStokesForLoad Ω E T 0 ν ℓ w q → w = u ∧ q = p := by
  let T := stokesBoundaryTrace Ω tr Set.univ
  have hsub : stokesZeroBoundaryVelocity Ω ≤ T.ker :=
    stokesZeroBoundaryVelocity_le_ker_trace Ω tr Set.univ
  have hinf : continuousStokesInfSup Ω T (stokesMeanZeroPressure Ω) (1 / L) :=
    continuousStokesInfSup_of_divergenceLift Ω T _ hL (fun q => by
      obtain ⟨v, hv, hnorm⟩ := hlift q
      exact ⟨Submodule.inclusion hsub v, hv, hnorm⟩)
  exact exists_weakNavierStokes_meanZero_of_smallData T E hΩ
    (fun v => hzero v.property)
    (fun v => stokesDivergence_integral_eq_zero_of_fullTrace Ω tr v.property)
    hinf hν hF hΓ hsmall ℓ
    (fun z v => navierStokesConvection_self_eq_zero_of_zeroTrace E z
      (Submodule.inclusion hzero v) z.property.2)
    hload hconv

end
end ElmanSilvesterWathen.Chapter08
