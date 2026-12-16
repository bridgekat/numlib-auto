/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FiberComponentBoundary
import Numlib.Analysis.Analytic.FiberCriticalIdentity
import Numlib.Analysis.Analytic.RegularAnalyticFiberCharts

/-!
# Fiber critical sets have empty relative interior in positive fiber dimension
-/

open Bornology Filter Module Set Topology

namespace RealAnalyticGeometry

variable {E F H U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- A boundary barrier cannot have all points of a relative neighborhood
critical along the fibers if fixed coordinates give the fibers positive dimension. -/
theorem RegularAnalyticEquationsOn.interior_relative_analyticFiberCriticalSet_eq_empty
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (hb : IsBounded S) (L : E →L[ℝ] H) (P : H →L[ℝ] U)
    {m : ℕ} (hm : 0 < m) (Q : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hD : ∀ x ∈ S, Function.Bijective (((fderiv ℝ G x).prod (P.comp L)).prod Q))
    (hr : ∀ x ∈ S,
      finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range = finrank ℝ U)
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g (closure S))
    (hpos : ∀ x ∈ S, 0 < g x) (hzero : ∀ x ∈ closure S \ S, g x = 0) :
    interior ((Subtype.val : S → E) ⁻¹' analyticFiberCriticalSet S G L g) = ∅ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  let y := L (x : E)
  let B := S ∩ L ⁻¹' {y}
  let xB : B := ⟨(x : E), x.property, rfl⟩
  let C := connectedComponentIn B (x : E)
  have hBsub : B ⊆ S := inter_subset_left
  have hCB : C ⊆ B := connectedComponentIn_subset _ _
  have hxC : (x : E) ∈ C := mem_connectedComponentIn xB.property
  have hQ := hG.isLocalHomeomorph_domRestrict_fiber L P Q hD hr y
  let : LocallyConnectedSpace B := hQ.locallyConnectedSpace
  have hCpre : (Subtype.val : B → E) ⁻¹' C = connectedComponent xB := by
    have he : C = (Subtype.val : B → E) '' connectedComponent xB :=
      connectedComponentIn_eq_image xB.property
    rw [he, preimage_image_eq _ Subtype.val_injective]
  obtain ⟨W, hW, hWC⟩ := isOpen_induced_iff.mp
    (show IsOpen ((Subtype.val : B → E) ⁻¹' C) by rw [hCpre]; exact isOpen_connectedComponent)
  have he : C = B ∩ W := by
    ext z
    refine ⟨fun hz => ⟨hCB hz, ?_⟩, fun hz => ?_⟩
    · exact (congrArg (fun V : Set B => (⟨z, hCB hz⟩ : B) ∈ V) hWC).mpr hz
    · exact (congrArg (fun V : Set B => (⟨z, hz.1⟩ : B) ∈ V) hWC).mp hz.2
  have hBembed : IsEmbeddedAnalytic B := by
    intro z hz
    have hzL : L z = y := hz.2
    change HasEmbeddedAnalyticChartAt (S ∩ L ⁻¹' {y}) z
    rw [← hzL]
    exact ⟨m, hG.hasEmbeddedAnalyticChartAtWithDimension_fiber hz.1 L P Q
      (hD z hz.1) (Eventually.of_forall hr)⟩
  have hCembed : IsEmbeddedAnalytic C := he.symm ▸ hBembed.inter_isOpen hW
  have hScrit : ∀ᶠ z in 𝓝[S] (x : E), z ∈ analyticFiberCriticalSet S G L g := by
    rw [← map_nhds_subtypeVal x]
    exact mem_interior_iff_mem_nhds.mp hx
  have hCcrit : ∀ᶠ z in 𝓝[C] (x : E), z ∈ analyticFiberCriticalSet S G L g :=
    nhdsWithin_mono (x : E) (hCB.trans hBsub) hScrit
  have hGC : AnalyticOnNhd ℝ G C :=
    hG.analyticOnNhd_closure.mono (hCB.trans (hBsub.trans subset_closure))
  have hgC : AnalyticOnNhd ℝ g C := hg.mono (hCB.trans (hBsub.trans subset_closure))
  have heq := hCembed.eqOn_const_of_eventually_analyticFiberCritical
    (isPreconnected_connectedComponentIn) hGC L hgC hxC
    (fun _ hz => (hG.zero _ (hCB hz).1).trans (hG.zero _ x.property).symm)
    (fun _ hz => (hCB hz).2) hCcrit
  obtain ⟨z, hz, hne⟩ :=
    exists_ne_on_fiber_component_of_boundary_barrier hb L y hm Q hQ hg.continuousOn hpos hzero xB
  exact hne (heq hz)

end RealAnalyticGeometry
