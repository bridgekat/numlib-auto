/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.SegmentDomainKernel
import Numlib.Analysis.Sobolev.Boundary.TraceZeroExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes

/-! # Continuous Stokes stability on the full trace of a fitted triangulation -/

namespace ElmanSilvesterWathen.Chapter03

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V}

/-- For the glued physical trace of a fitted triangulation, the full trace
kernel on a bounded segment domain is the componentwise $H^1_0$ space. -/
theorem stokesTriangulatedFullTrace_ker_eq_zeroBoundary
    (M : Triangulation D) (hI : M.InteriorEdgesSubset)
    (hseg : HasSegmentProperty (D : Set V)) (hb : Bornology.IsBounded (D : Set V)) :
    (stokesBoundaryTrace D (M.traceFamily hI) univ).ker = stokesZeroBoundaryVelocity D := by
  apply le_antisymm _ (stokesZeroBoundaryVelocity_le_ker_trace D (M.traceFamily hI) univ)
  intro v hv i
  have hi := (stokesFullTrace_eq_zero_iff D (M.traceFamily hI) v).mp hv i
  exact hseg.mem_zero_of_indicator_memSobolev hb ENNReal.ofNat_ne_top
    ((M.traceFamily hI).indicator_memSobolevMultiIndex_of_traceL_eq_zero 2 ENNReal.ofNat_ne_top hi)

set_option synthInstance.maxHeartbeats 250000 in
-- Use the finite physical volume measure for the pressure gauge.
set_option maxHeartbeats 4100000 in
-- Transfer the domain right inverse to the actual homogeneous trace kernel.
/-- The continuous viscosity and mixed stability constants can be chosen
before the fitted triangulation on a bounded connected planar Lipschitz
domain. These bounds use the glued physical triangular trace. -/
theorem exists_stokesTriangulatedFullTrace_coercive_BStable
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) :
    ∃ α > 0, ∃ β > 0, ∀ (M : Triangulation D) (hI : M.InteriorEdgesSubset),
      let X := (stokesBoundaryTrace D (M.traceFamily hI) univ).ker
      X = stokesZeroBoundaryVelocity D ∧
      (∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v) ∧
      stokesBStability D X (stokesMeanZeroPressure D) β := by
  obtain ⟨r, hr⟩ := hb.subset_ball (0 : V)
  let R := max r 1
  have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  obtain ⟨α, hα, hA⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR
    (hr.trans (Metric.ball_subset_ball (le_max_left _ _)))
  obtain ⟨L, hL, G, hG, hright⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain hD hb hc
  let b := 1 / L
  have hb₀ : 0 < b := one_div_pos.mpr hL
  let β := stokesBStabilityConstant α b ‖stokesVelocityForm D‖
  have hβ : 0 < β := stokesBStabilityConstant_pos hα hb₀ (norm_nonneg _)
  refine ⟨α, hα, β, hβ, ?_⟩
  intro M hI X
  have hX := stokesTriangulatedFullTrace_ker_eq_zeroBoundary M hI hD.hasSegmentProperty hb
  have hcoer (v : X) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v :=
    hA v (hX ▸ v.property)
  refine ⟨hX, hcoer, lemma_3_2 D X (stokesMeanZeroPressure D) hα hb₀ (norm_nonneg _)
    (fun u v => (stokesVelocityForm D).le_opNorm₂ u v) hcoer ?_⟩
  intro q
  let F := (stokesPressureForm D (q : StokesPressure D)).comp X.subtypeL
  change b * ‖q‖ ≤ ‖F‖
  by_cases hq : q = 0
  · simpa only [hq, norm_zero, mul_zero] using norm_nonneg F
  let v : X := ⟨G q, (stokesZeroBoundaryVelocity_le_ker_trace D (M.traceFamily hI) univ)
    (G q).property⟩
  have hv : ‖v‖ ≤ L * ‖q‖ := (G.le_opNorm q).trans
    (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  have hdiv : stokesDivergence D (v : StokesVelocity D) = (q : StokesPressure D) :=
    congrArg Subtype.val (hright q)
  have hpair : F v = ‖q‖ ^ 2 := by
    change ⟪(q : StokesPressure D), stokesDivergence D (v : StokesVelocity D)⟫_ℝ = ‖q‖ ^ 2
    rw [hdiv]
    exact real_inner_self_eq_norm_sq (q : StokesPressure D)
  have h := calc
    ‖q‖ ^ 2 = F v := hpair.symm
    _ ≤ ‖F v‖ := le_abs_self _
    _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
    _ ≤ ‖F‖ * (L * ‖q‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = (‖F‖ * L) * ‖q‖ := by ring
  have hqL : ‖q‖ ≤ ‖F‖ * L :=
    (le_of_mul_le_mul_right (by simpa only [pow_two] using h) (norm_pos_iff.mpr hq))
  change (1 / L) * ‖q‖ ≤ ‖F‖
  rw [one_div, inv_mul_eq_div]
  exact (div_le_iff₀ hL).2 hqL

end
end ElmanSilvesterWathen.Chapter03
