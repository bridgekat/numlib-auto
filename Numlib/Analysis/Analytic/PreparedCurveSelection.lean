/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Division.PreparedPlaneGerm
import Numlib.Analysis.Analytic.PreparedPolynomialArcs
import Numlib.Analysis.Analytic.SemianalyticLevelGerm

/-!
# Curve selection from prepared plane equations
-/

open Filter Set Topology

namespace RealAnalyticGeometry

/-- At every missing closure point of a planar semianalytic set with empty
interior there is a real analytic arc in the set. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_emptyInterior
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hInt : interior S = ∅)
    {x : ℝ × ℝ} (hx : x ∈ closure S) (hxS : x ∉ S) : HasAnalyticArcWithinAt S x := by
  obtain ⟨A, f, hAS, hA, hxA, hf, hfx, hfn, hz⟩ :=
    hS.exists_closed_patch_in_nonzero_level_germ_finiteDimensional hInt hx
  obtain ⟨e, d, a, _hd, ha, ha₀, hprep⟩ := hf.exists_prepared_plane_zero_germ hfx hfn
  let φ := e.toHomeomorph.trans (Homeomorph.addRight x)
  let T := φ ⁻¹' A
  have hφ (z : ℝ × ℝ) : φ z = x + e z := add_comm _ _
  have hφ₀ : φ (0, 0) = x := by
    change φ 0 = x
    simp [hφ]
  have hφa : AnalyticOnNhd ℝ φ univ := by
    intro z _
    simp only [show (φ : ℝ × ℝ → ℝ × ℝ) = fun z => x + e z from funext hφ]
    exact analyticAt_const.add (e.toContinuousLinearMap.analyticAt z)
  have hT := hA.preimage hφa
  have hxT : (0, 0) ∈ closure T := by
    change (0, 0) ∈ closure (φ ⁻¹' A)
    rw [← φ.preimage_closure, mem_preimage, hφ₀]
    exact hxA
  have hzeroT : (0, 0) ∉ T := by
    intro hm
    exact hxS (hAS (hφ₀ ▸ hm))
  have hpoly : ∀ᶠ z in 𝓝[T] ((0, 0) : ℝ × ℝ),
      z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j = 0 := by
    filter_upwards [hprep.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[T] ((0, 0) : ℝ × ℝ), z ∈ T)] with z he hzT
    exact he.mp (hφ z ▸ hz (φ z) hzT)
  have hArc := hT.hasAnalyticArcWithinAt_of_prepared_polynomial hxT hzeroT d a ha ha₀ hpoly
  have himage := hArc.mapsTo hφa (fun _ hzT => hAS hzT : MapsTo φ T S)
  rwa [hφ₀] at himage

end RealAnalyticGeometry
