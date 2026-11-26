/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedSmallDataNewton

/-! # Quantitative Newton stability on bounded planar and spatial Lipschitz enclosures -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

section Planar

local notation "V" => FlowSpace 2
variable {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
  (hb : Bornology.IsBounded (Ω : Set V))

local notation "U" => StokesVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "T" => IsLipschitzDomain.traceFamily hΩ hb
local notation "T₀" => stokesBoundaryTrace Ω T univ

set_option synthInstance.maxHeartbeats 250000 in
-- Infer all physical Sobolev and pressure types over the restricted volume.
set_option maxHeartbeats 5000000 in
-- Instantiate the full-trace inverse bound with the connected-domain divergence estimate.
/-- Strict small-data solutions on a bounded connected planar Lipschitz
enclosure have a quantitative Newton inverse on the physical mean-zero pressure
space. The coercivity and pressure inf-sup factors are fixed by the domain. -/
theorem enclosedNavierStokesWeakJacobian_inverse_le_lipschitzPlanar
    (hc : IsConnected (Ω : Set V)) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ α > 0, ∃ β > 0, ∀ (E : NavierStokesL4Embedding Ω) (ℓ : U →L[ℝ] ℝ) (ν : ℝ),
      0 < ν →
      optimalConvectionConstant Ω T₀ E * solenoidalForceNorm Ω T₀ ℓ < ν ^ 2 →
      ∀ (u : U) (p : Q), IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p →
      let J := navierStokesWeakJacobian Ω E T₀ Q ν u
      0 < navierStokesSmallDataCoercivityMargin Ω T₀ E ν ℓ ∧ J.IsInvertible ∧
        ‖J.inverse‖ ≤ navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨α, hα, hA⟩ := stokesLipschitzFullTrace_coercive hΩ hb
  obtain ⟨β, hβ, hinf⟩ := continuousStokesInfSup_lipschitzDomain hΩ hb hc
  exact ⟨α, hα, β, hβ, fun E ℓ _ hν hsmall _ _ hu =>
    enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData Ω E T
      (le_of_eq (stokesLipschitzFullTrace_ker_eq_zeroBoundary hΩ hb)) ℓ hν hα hA hinf hsmall hu⟩
end Planar

section Spatial

local notation "V" => FlowSpace 3
variable {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
  (hb : Bornology.IsBounded (Ω : Set V))

local notation "U" => StokesVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "T" => IsLipschitzDomain.traceFamily hΩ hb
local notation "T₀" => stokesBoundaryTrace Ω T univ

set_option synthInstance.maxHeartbeats 250000 in
-- Infer all physical Sobolev and pressure types over the restricted volume.
set_option maxHeartbeats 5000000 in
-- Instantiate the full-trace inverse bound with the connected-domain divergence estimate.
/-- Strict small-data solutions on a bounded connected three-dimensional Lipschitz
enclosure have a quantitative Newton inverse on the physical mean-zero pressure
space. The coercivity and pressure inf-sup factors are fixed by the domain. -/
theorem enclosedNavierStokesWeakJacobian_inverse_le_lipschitzThree
    (hc : IsConnected (Ω : Set V)) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ α > 0, ∃ β > 0, ∀ (E : NavierStokesL4Embedding Ω) (ℓ : U →L[ℝ] ℝ) (ν : ℝ),
      0 < ν →
      optimalConvectionConstant Ω T₀ E * solenoidalForceNorm Ω T₀ ℓ < ν ^ 2 →
      ∀ (u : U) (p : Q), IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p →
      let J := navierStokesWeakJacobian Ω E T₀ Q ν u
      0 < navierStokesSmallDataCoercivityMargin Ω T₀ E ν ℓ ∧ J.IsInvertible ∧
        ‖J.inverse‖ ≤ navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨α, hα, hA⟩ := stokesLipschitzFullTrace_coercive (d := 2) hΩ hb
  obtain ⟨β, hβ, hinf⟩ := continuousStokesInfSup_lipschitzDomain (d := 1) hΩ hb hc
  exact ⟨α, hα, β, hβ, fun E ℓ _ hν hsmall _ _ hu =>
    enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData Ω E T
      (le_of_eq (stokesLipschitzFullTrace_ker_eq_zeroBoundary (d := 2) hΩ hb))
      ℓ hν hα hA hinf hsmall hu⟩
end Spatial

end
end ElmanSilvesterWathen.Chapter08
