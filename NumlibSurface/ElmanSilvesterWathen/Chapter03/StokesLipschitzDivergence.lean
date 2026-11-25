/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.LipschitzStarShapedCover
import Numlib.Analysis.Sobolev.Boundary.LipschitzAtlas
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesDivergenceCover

/-! # The enclosed Stokes inf–sup condition on bounded planar Lipschitz domains -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

local notation "V" => FlowSpace 2
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)

variable {Ω : Opens V}

/-- The weak divergence on a connected bounded planar Lipschitz domain
has a uniformly bounded lift into the homogeneous velocity space. -/
theorem stokesHasBoundedDivergenceRightInverse_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) : StokesHasBoundedDivergenceRightInverse Ω := by
  let : IsFiniteMeasure μ[Ω] := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨ι, hι, D, hsub, hcover, hstar⟩ := hΩ.exists_finite_starShapedCover hb
  let : Finite ι := hι
  exact StokesHasBoundedDivergenceRightInverse.of_finite_starShaped_cover hb hc D hsub hcover hstar

/-- The physical divergence from the homogeneous Sobolev space has a
bounded linear right inverse on a connected bounded planar Lipschitz domain. -/
theorem exists_stokesDivergenceRightInverse_lipschitzDomain
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) :
    letI : IsFiniteMeasure μ[Ω] := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    ∃ C > 0, ∃ G : stokesMeanZeroPressure Ω →L[ℝ] stokesZeroBoundaryVelocity Ω,
      ‖G‖ ≤ C ∧ Function.RightInverse G (stokesZeroBoundaryDivergence Ω) := by
  let : IsFiniteMeasure μ[Ω] := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (stokesHasBoundedDivergenceRightInverse_lipschitzDomain hΩ hb hc).exists_rightInverse

/-- **Equation (3.28)** for enclosed flow on a connected bounded planar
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

end ElmanSilvesterWathen.Chapter03
