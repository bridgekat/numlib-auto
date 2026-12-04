/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticChartProjections
import Numlib.Analysis.Analytic.CriticalFrameImageThin
import Numlib.Analysis.Analytic.SemianalyticFrontierCarrier

/-!
# Compact subanalytic sets in the plane
-/

open Bornology Filter Set Topology

namespace RealAnalyticGeometry

private theorem isSemianalytic_compact_planar_image
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] ℝ × ℝ) {S : Set E} (hSc : IsCompact S) (hS : IsSemianalytic S) :
    IsSemianalytic (L '' S) := by
  classical
  obtain ⟨F, hF, hcover⟩ := hS.hasFiniteEmbeddedAnalyticCover_of_isCompact_closure
    hSc.closure
  let C := ⋃ U : F, L '' planarCriticalPoints L U.val
  have hsub (U : F) : U.val ⊆ S := by
    rw [hcover]
    exact subset_iUnion₂_of_subset U.val U.property subset_rfl
  have hC : IsSubanalytic C := by
    apply IsSubanalytic.iUnion_finite
    intro U
    obtain ⟨hA, hc, he⟩ := hF U.val U.property
    have hAb := hSc.isBounded.subset (hsub U)
    have hT := isSemianalytic_scaledChordTangentGraph_of_closure hA.scaledChordSet.closure
    exact isSubanalytic_image_planarCriticalPoints L hAb hA hc he hT
      (fun _ hx _ _ _ hg hπ hg' _ =>
        mem_closure_scaledChordSet_iff_mem_range_chart_fderiv hx hg hπ hg')
  have hm : IsMeagre C := isMeagre_iUnion fun U => by
    obtain ⟨hA, hc, he⟩ := hF U.val U.property
    exact isMeagre_image_planarCriticalPoints L (hSc.isBounded.subset (hsub U)) hA hc he
  have hi : interior C = ∅ :=
    not_nonempty_iff_eq_empty.mp fun h => not_isMeagre_of_isOpen isOpen_interior h
      (hm.mono interior_subset)
  have hCS : C ⊆ L '' S := by
    intro y hy
    obtain ⟨U, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact mem_image_of_mem L (hsub U hx.1)
  have hfront : frontier (L '' S) ⊆ C := by
    intro y hy
    have hClosed : IsClosed (L '' S) := (hSc.image L.continuous).isClosed
    have hyS : y ∈ L '' S := hClosed.closure_eq ▸ frontier_subset_closure hy
    obtain ⟨x, hx, rfl⟩ := hyS
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (hcover ▸ hx)
    obtain ⟨n, π, g, hg, hπ, hchart⟩ := (hF U hU).2.2 x hxU
    have hF' : HasStrictFDerivAt (L ∘ g) (L.comp (fderiv ℝ g (π x))) (π x) :=
      L.hasStrictFDerivAt.comp (π x) hg.hasStrictFDerivAt
    have hn : (L.comp (fderiv ℝ g (π x))).range ≠ ⊤ := by
      intro heq
      have h := mem_interior_image_of_surjective_chart_derivative hxU
        hg.continuousAt hπ hchart hF' heq
      exact hy.2 (interior_mono (image_mono (hsub ⟨U, hU⟩)) h)
    have hr := Submodule.finrank_lt hn
    have hr' : Module.finrank ℝ (L.comp (fderiv ℝ g (π x))).range < 2 := by
      simpa [Module.finrank_prod] using hr
    exact mem_iUnion.mpr ⟨⟨U, hU⟩, x,
      ⟨hxU, n, π, g, hg, hπ, hchart, Nat.lt_succ_iff.mp hr'⟩, rfl⟩
  exact isSemianalytic_of_thin_subanalytic_frontier_carrier hC hi hfront hCS

/-- Every compact subanalytic subset of the plane is semianalytic. -/
theorem IsSubanalytic.isSemianalytic_of_isCompact_plane
    {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S) (hSc : IsCompact S) :
    IsSemianalytic S := by
  obtain ⟨m, _, A, hb, hA, he⟩ :=
    hS.hasBoundedSemianalyticProjection_of_isCompact_closure (by rwa [hSc.isClosed.closure_eq])
  let F := EuclideanSpace ℝ (Fin m)
  let X := (ℝ × ℝ) × F
  let n := Module.finrank ℝ X
  let H := EuclideanSpace ℝ (Fin n)
  let e : H ≃L[ℝ] X :=
    (LinearEquiv.ofFinrankEq H X (by simp [H, n])).toContinuousLinearEquiv
  let W := e ⁻¹' _root_.closure A
  let L : H →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) F).comp e.toContinuousLinearMap
  have hW : IsSemianalytic W := hA.closure.preimage (e.toContinuousLinearMap.analyticOnNhd univ)
  have heW : W = e.symm '' _root_.closure A := by
    ext z
    constructor
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ _root_.closure A
      rwa [e.apply_symm_apply]
  have hWc : IsCompact W := heW ▸ (hb.isCompact_closure.image e.symm.continuous)
  have hclosed : Prod.fst '' _root_.closure A = S := by
    have hAc := hb.isCompact_closure
    have hq : _root_.closure (Prod.fst '' A) = Prod.fst '' _root_.closure A :=
      (closure_minimal (image_mono subset_closure) (hAc.image continuous_fst).isClosed).antisymm
        continuous_fst.continuousOn.image_closure
    rw [← hq, ← he, hSc.isClosed.closure_eq]
  have hImage : L '' W = S := by
    rw [heW, image_image, ← hclosed]
    congr 1
    funext x
    change (e (e.symm x)).1 = x.1
    rw [e.apply_symm_apply]
  exact hImage ▸ isSemianalytic_compact_planar_image
    L hWc hW

end RealAnalyticGeometry
