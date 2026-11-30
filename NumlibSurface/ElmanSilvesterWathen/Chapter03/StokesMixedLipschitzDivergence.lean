/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.BoundarySupport
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesNaturalBoundaryFlux

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical divergence on bounded Lipschitz domains with a natural boundary

This module accompanies Chapter 3 of [elman2014finite]. A single homogeneous test with nonzero flux
extends the enclosed divergence lift to all physical $L^2$ pressures.
-/

namespace ElmanSilvesterWathen.Chapter03

open ContinuousLinearMap MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace (d + 2))} {B : BoundaryData Ω}
variable (T : B.TraceFamily) (Γ : Set (FlowSpace (d + 2)))

local notation "V" => FlowSpace (d + 2)
local notation "P" => StokesPressure Ω
local notation "X" => StokesVelocity Ω
local notation "D" => stokesDivergence Ω
local notation "U" => LinearMap.ker (ContinuousLinearMap.toLinearMap (stokesBoundaryTrace Ω T Γ))
local notation "μ" => Measure.restrict volume (Ω : Set V)

set_option maxHeartbeats 1600000 in
-- Subtract the one scalar flux before applying the enclosed lift.
/-- A single homogeneous test with nonzero flux extends the enclosed
divergence lift to all physical $L^2$ pressures. -/
theorem exists_mixed_stokesDivergenceRightInverse_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (w : U) (hw : (∫ x in (Ω : Set V), D w x) ≠ 0) :
    ∃ G : P →L[ℝ] U, ∀ p : P, D (G p) = p := by
  let : IsFiniteMeasure μ := B.isFiniteMeasure_volume_restrict
  let Q := stokesMeanZeroPressure Ω
  let mean : P →L[ℝ] ℝ := innerSL ℝ (stokesConstantPressure Ω)
  have hflux : mean (D w) ≠ 0 := by
    change ⟪stokesConstantPressure Ω, D w⟫_ℝ ≠ 0
    rwa [stokesConstantPressure_inner]
  let w₁ : U := (mean (D w))⁻¹ • w
  have hw₁ : mean (D w₁) = 1 := by
    change mean (D ((mean (D w))⁻¹ • (w : X))) = 1
    rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hflux]
  let projected : P →L[ℝ] P := ContinuousLinearMap.id ℝ P - mean.smulRight (D w₁)
  have hprojected (p : P) : projected p ∈ Q := by
    change mean (p - mean p • D w₁) = 0
    rw [map_sub, map_smul, hw₁, smul_eq_mul, mul_one, sub_self]
  obtain ⟨_, _, R, _, hR⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain hΩ B.isBounded hc
  let G₀ : P →L[ℝ] X := (stokesZeroBoundaryVelocity Ω).subtypeL.comp
    (R.comp (projected.codRestrict Q hprojected))
  let G : P →L[ℝ] X := G₀ + mean.smulRight (w₁ : X)
  have htrace (p : P) : G p ∈ U := by
    change stokesBoundaryTrace Ω T Γ (G₀ p + mean p • (w₁ : X)) = 0
    rw [map_add, map_smul]
    have hz : stokesBoundaryTrace Ω T Γ (G₀ p) = 0 :=
      stokesZeroBoundaryVelocity_le_ker_trace Ω T Γ (R _).property
    have hz₁ : stokesBoundaryTrace Ω T Γ w₁ = 0 := w₁.property
    rw [hz, hz₁, smul_zero, add_zero]
  refine ⟨G.codRestrict U htrace, fun p ↦ ?_⟩
  change D (G₀ p + mean p • (w₁ : X)) = p
  have hG₀ : D (G₀ p) = projected p :=
    congrArg Subtype.val (hR ((projected.codRestrict Q hprojected) p))
  rw [map_add, map_smul, hG₀]
  change (p - mean p • D w₁) + mean p • D w₁ = p
  exact sub_add_cancel _ _

/-- **Equation (3.28), natural-boundary case.** The physical inf–sup bound
holds on the entire pressure space in the presence of a nonzero flux test. -/
theorem continuousStokesInfSup_mixed_lipschitzDomain_of_flux
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (w : U) (hw : (∫ x in (Ω : Set V), D w x) ≠ 0) :
    ∃ γ > 0, continuousStokesInfSup Ω (stokesBoundaryTrace Ω T Γ) ⊤ γ := by
  obtain ⟨G, hG⟩ := exists_mixed_stokesDivergenceRightInverse_lipschitzDomain T Γ hΩ hc w hw
  let C := ‖G‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 / C, one_div_pos.mpr hC, continuousStokesInfSup_of_divergenceLift Ω _ _ hC ?_⟩
  intro p
  exact ⟨G p, hG p, (G.le_opNorm p).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))⟩

/-- **Equation (3.27), natural-boundary case.** The only pressure annihilating
the homogeneous mixed velocity tests is zero when a test has nonzero flux. -/
theorem stokesMixed_pressureAnnihilator_iff_lipschitzDomain_of_flux
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (w : U) (hw : (∫ x in (Ω : Set V), D w x) ≠ 0) (p : P) :
    (∀ v : U, stokesPressureForm Ω p v = 0) ↔ p = 0 := by
  constructor
  · intro h
    obtain ⟨G, hG⟩ :=
      exists_mixed_stokesDivergenceRightInverse_lipschitzDomain T Γ hΩ hc w hw
    have hz := h (G p)
    change ⟪p, D (G p)⟫_ℝ = 0 at hz
    rw [hG] at hz
    exact inner_self_eq_zero.mp hz
  · rintro rfl v
    rw [map_zero, zero_apply]

/-- The full physical pressure inf–sup condition holds on a bounded connected
Lipschitz domain with a relatively open natural boundary patch. -/
theorem continuousStokesInfSup_mixed_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) {ΓD O : Set V}
    (hΓ : MeasurableSet ΓD) (hO : IsOpen O)
    (hdisj : Disjoint ΓD O) (hne : (O ∩ frontier (Ω : Set V)).Nonempty) :
    ∃ γ > 0, continuousStokesInfSup Ω (stokesBoundaryTrace Ω (hΩ.traceFamily hb) ΓD) ⊤ γ := by
  have hσ := hΩ.boundaryData_σ_pos_of_isOpen hb hO hne
  obtain ⟨w, hw⟩ := exists_stokesMixed_nonzero_flux_of_open (hΩ.traceFamily hb)
    hΓ hO hdisj hσ.ne'
  exact continuousStokesInfSup_mixed_lipschitzDomain_of_flux _ ΓD hΩ hc w hw

/-- A pressure in a bounded connected Lipschitz domain with a relatively open
natural boundary patch vanishes when it annihilates every mixed velocity test. -/
theorem stokesMixed_pressureAnnihilator_iff_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) {ΓD O : Set V}
    (hΓ : MeasurableSet ΓD) (hO : IsOpen O) (hdisj : Disjoint ΓD O)
    (hne : (O ∩ frontier (Ω : Set V)).Nonempty) (p : P) :
    (∀ v : (stokesBoundaryTrace Ω (hΩ.traceFamily hb) ΓD).ker,
      stokesPressureForm Ω p v = 0) ↔ p = 0 := by
  have hσ := hΩ.boundaryData_σ_pos_of_isOpen hb hO hne
  obtain ⟨w, hw⟩ := exists_stokesMixed_nonzero_flux_of_open (hΩ.traceFamily hb)
    hΓ hO hdisj hσ.ne'
  exact stokesMixed_pressureAnnihilator_iff_lipschitzDomain_of_flux _ ΓD hΩ hc w hw p

end
end ElmanSilvesterWathen.Chapter03
