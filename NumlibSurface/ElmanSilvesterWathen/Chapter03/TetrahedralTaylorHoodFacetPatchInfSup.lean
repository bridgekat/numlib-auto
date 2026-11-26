/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodInfSup
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodPatchPressureControl

/-!
# Uniform tetrahedral Taylor–Hood inf–sup with facet-patch free edges

The patch pressure estimate uses the same physical unenriched quadratic
test space. The continuous divergence lift and the homogeneous affine
averaging map transfer that estimate to a uniform inf–sup constant.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 TopologicalSpace

local notation "V" => FlowSpace 3

/-- On a fixed bounded connected Lipschitz domain, the unenriched tetrahedral
Taylor–Hood pair has one positive inf–sup constant for the shape-regular
fitted meshes satisfying the free-edge facet-patch condition. -/
theorem stokesTetrahedronTaylorHood_uniformInfSup_of_facetPatch
    {Ω : Opens V} (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] (M : PoissonTetrahedralMesh Ω I),
      (∀ i, stokesTetrahedronChartScale M i * ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      StokesTetrahedronFacetPatchEdgeConnected M →
      ∀ q : StokesPressure Ω, IsTetrahedronTaylorHoodPressure M q →
        β * ‖q‖ ≤ ‖(stokesPressureForm Ω q).comp (stokesTetrahedronP2Velocity M).subtypeL‖ := by
  obtain ⟨C, hC, hw⟩ :=
    exists_stokesTetrahedronTaylorHood_weightedPressureGradient_le_of_facetPatch hb hσ
  obtain ⟨β, hβ, hi⟩ :=
    stokesTetrahedronTaylorHood_uniformInfSup_of_weightedPressureGradient hΩ hb hc hσ hC.le
  exact ⟨β, hβ, fun M hs hpatch => hi M hs (hw M hs hpatch)⟩

end ElmanSilvesterWathen.Chapter03
