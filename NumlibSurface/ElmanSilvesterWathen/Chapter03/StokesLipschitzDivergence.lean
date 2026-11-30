/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Extension.LipschitzStarShapedCover
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.Atlas
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesDivergenceCover

/-!
# Elman, Silvester and Wathen, Chapter 3: The enclosed Stokes inf–sup condition on bounded Lipschitz domains

The same physical divergence lift gives equation (3.28) in dimension two, dimension three, and every
higher finite Euclidean dimension. This material accompanies Chapter 3 of [elman2014finite].
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

variable {d : ℕ} {Ω : Opens (FlowSpace (d + 2))}

local notation "V" => FlowSpace (d + 2)
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)

/-- The weak divergence on a connected bounded Lipschitz domain
has a uniformly bounded lift into the homogeneous velocity space. -/
theorem stokesHasBoundedDivergenceRightInverse_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) : StokesHasBoundedDivergenceRightInverse Ω := by
  let : IsFiniteMeasure μ[Ω] := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨ι, hι, D, hsub, hcover, hstar⟩ := hΩ.exists_finite_starShapedCover hb
  let : Finite ι := hι
  exact StokesHasBoundedDivergenceRightInverse.of_finite_starShaped_cover hb hc D hsub hcover hstar

/-- The physical divergence from the homogeneous Sobolev space has a
bounded linear right inverse on a connected bounded Lipschitz domain. -/
theorem exists_stokesDivergenceRightInverse_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) :
    letI : IsFiniteMeasure μ[Ω] := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    ∃ C > 0, ∃ G : stokesMeanZeroPressure Ω →L[ℝ] stokesZeroBoundaryVelocity Ω,
      ‖G‖ ≤ C ∧ Function.RightInverse G (stokesZeroBoundaryDivergence Ω) := by
  let : IsFiniteMeasure μ[Ω] := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (stokesHasBoundedDivergenceRightInverse_lipschitzDomain hΩ hb hc).exists_rightInverse

/-- **Equation (3.28)** for enclosed flow on a connected bounded
Lipschitz domain, with its physical Sobolev trace. -/
theorem continuousStokesInfSup_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ γ > 0, continuousStokesInfSup Ω
      (stokesBoundaryTrace Ω (hΩ.traceFamily hb) univ) (stokesMeanZeroPressure Ω) γ := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨L, hL, G, hnorm, hG⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain hΩ hb hc
  refine ⟨1 / L, one_div_pos.mpr hL,
    continuousStokesInfSup_of_divergenceLift Ω _ _ hL (fun q ↦ ?_)⟩
  let v := G q
  exact ⟨⟨v, stokesZeroBoundaryVelocity_le_ker_trace Ω (hΩ.traceFamily hb) univ v.property⟩,
    congrArg Subtype.val (hG q),
    (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))⟩

/-- For a physical full Dirichlet boundary, the pressure fields annihilating
all homogeneous velocity tests are exactly the constants. -/
theorem stokesFullDirichlet_pressureAnnihilator_iff_of_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) (p : StokesPressure Ω) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    (∀ v : (stokesBoundaryTrace Ω (hΩ.traceFamily hb) univ).ker,
      stokesPressureForm Ω p v = 0) ↔
      ∃ t : ℝ, p = t • stokesConstantPressure Ω := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨γ, _, hγ⟩ := continuousStokesInfSup_lipschitzDomain hΩ hb hc
  exact stokesFullDirichlet_pressureAnnihilator_iff Ω (hΩ.traceFamily hb) hγ p

/-- Equation (3.28) for physical enclosed flow, evaluated on representatives
of the pressure modulo constants. The denominator attains the quotient norm
by `stokesPressureMeanZeroProjection_isLeast`. -/
theorem continuousStokesInfSup_quotient_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ γ > 0, ∀ p : StokesPressure Ω, (¬ ∃ t : ℝ, p = t • stokesConstantPressure Ω) →
      γ ≤ ⨆ v : (stokesBoundaryTrace Ω (hΩ.traceFamily hb) univ).ker,
        |stokesPressureForm Ω p v| / (‖v‖ * ‖stokesPressureMeanZeroProjection Ω p‖) := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨γ, hγpos, hγ⟩ := continuousStokesInfSup_lipschitzDomain hΩ hb hc
  refine ⟨γ, hγpos, fun p hp ↦ ?_⟩
  let q : stokesMeanZeroPressure Ω :=
    ⟨stokesPressureMeanZeroProjection Ω p, stokesPressureMeanZeroProjection_mem Ω p⟩
  have hq : q ≠ 0 := by
    intro hz
    apply hp
    have hzero : stokesPressureMeanZeroProjection Ω p = 0 := congrArg Subtype.val hz
    exact ⟨_, sub_eq_zero.mp hzero⟩
  have hform (v : (stokesBoundaryTrace Ω (hΩ.traceFamily hb) univ).ker) :
      stokesPressureForm Ω q v = stokesPressureForm Ω p v :=
    stokesPressureForm_meanZeroProjection_eq Ω p
      (stokesDivergence_integral_eq_zero_of_fullTrace Ω (hΩ.traceFamily hb) v.property)
  have hnorm : ‖q‖ = ‖stokesPressureMeanZeroProjection Ω p‖ := rfl
  simpa only [hform, hnorm] using hγ.2 q hq

end ElmanSilvesterWathen.Chapter03
