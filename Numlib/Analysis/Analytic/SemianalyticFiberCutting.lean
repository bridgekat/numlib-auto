/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.SuccPred.Archimedean
import Numlib.Analysis.Analytic.MaximalRankProjectionPatches
import Numlib.Analysis.Analytic.ProjectionPatchFiberCutting
import Numlib.Analysis.Analytic.RegularSemianalyticDecomposition

/-!
# Fiber cutting for relatively compact semianalytic sets
-/

open Bornology Filter Module Set Topology

namespace RealAnalyticGeometry

universe u

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private theorem exists_maximal_restrictedProjectionRank
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hne : S.Nonempty) (G : E → F) (L : E →L[ℝ] H) :
    ∃ r, (∀ x ∈ S, restrictedProjectionRank G L x ≤ r) ∧
      ∃ x ∈ S, restrictedProjectionRank G L x = r := by
  let R (x : E) := restrictedProjectionRank G L x
  have hR : BddAbove (R '' S) := ⟨finrank ℝ E, by
    rintro _ ⟨x, _, rfl⟩
    exact (LinearMap.finrank_range_le _).trans (Submodule.finrank_le _)⟩
  obtain ⟨r, hr⟩ := hR.exists_isGreatest_of_nonempty (hne.image R)
  exact ⟨r, fun x hx => hr.2 (mem_image_of_mem R hx), hr.1⟩

private theorem cover_regular_piece_of_smaller_cover
    {S : Set E} (hS : IsRegularSemianalyticPiece S) (hb : IsBounded S)
    {k : ℕ} (hchart : ∀ x ∈ S, HasEmbeddedAnalyticChartAtWithDimension S x k)
    (hfront : (closure S \ S).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1))
    (L : E →L[ℝ] H)
    (hsmall : ∀ {T : Set E}, IsSemianalytic T → T ⊆ S →
      interior ((Subtype.val : S → E) ⁻¹' T) = ∅ → HasFiniteImmersedSemianalyticImageCover L T) :
    HasFiniteImmersedSemianalyticImageCover L S := by
  classical
  have hne : S.Nonempty ∨ S = ∅ := S.eq_empty_or_nonempty.symm
  rcases hne with hne | rfl
  · obtain ⟨c, G, hG⟩ := hS.hasRegularAnalyticEquations
    let F := EuclideanSpace ℝ (Fin c)
    obtain ⟨r, hmax, hat⟩ := exists_maximal_restrictedProjectionRank hne G L
    obtain ⟨ψ, hψ, hψnonneg, hψrank⟩ := hG.exists_analyticOnNhd_restricted_rank_test L r
    obtain ⟨q, hq, hcover, hstack⟩ :=
      hG.exists_positive_coordinate_patches_at_max_rank L hmax hat
    let N := S ∩ {x | ψ x = 0}
    have hN : HasFiniteImmersedSemianalyticImageCover L N := by
      obtain ⟨x, hx, hr⟩ := hat
      have hpos : 0 < ψ x := (hψrank x hx).mpr (le_of_eq hr.symm)
      apply hsmall (hS.isSemianalytic.inter_setOf_eq_const_of_analyticOnNhd_closure hψ 0)
        inter_subset_left
      have he : (Subtype.val : S → E) ⁻¹' N = {y : S | ψ y = 0} := by
        ext y
        exact ⟨fun h => h.2, fun h => ⟨y.property, h⟩⟩
      rw [he]
      exact hS.isEmbeddedAnalytic.interior_relative_level_eq_empty hS.isPreconnected
        (hψ.mono subset_closure) ⟨x, hx, ne_of_gt hpos⟩
    let I := ProjectionCoordinateChoices E F H r
    let C (i : I) := S ∩ {x | 0 < q i x}
    have hC (i : I) : HasFiniteImmersedSemianalyticImageCover L (C i) := by
      by_cases hne : (C i).Nonempty
      · have hSub : C i ⊆ S := inter_subset_left
        have he (x : E) (hx : x ∈ C i) : C i =ᶠ[𝓝 x] S := by
          have hc : AnalyticAt ℝ (q i) x := hq i x (subset_closure hx.1)
          filter_upwards [hc.continuousAt.preimage_mem_nhds
            (Ioi_mem_nhds (show (0 : ℝ) < q i x from hx.2))] with y hy
          exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
        have hG' := hG.of_eventually_eq_of_subset hSub he
        have hCs := hS.isSemianalytic.inter_setOf_pos_of_analyticOnNhd_closure (hq i)
        have hCharts (x : E) (hx : x ∈ C i) :
            HasEmbeddedAnalyticChartAtWithDimension (C i) x k := by
          obtain ⟨π, a, ha, hπ, hchart'⟩ := hchart x hx.1
          refine ⟨π, a, ha, hπ, ?_⟩
          filter_upwards [he x hx, hchart'] with y h₁ h₂
          exact h₁.trans h₂
        have hF := hS.isSemianalytic.hasFiniteEmbeddedAnalyticCoverOfDimensionLE_closureDiff_pos
          hb hS.isPreconnected hchart (hq i) hne hfront
        have hrank (x : E) (hx : x ∈ C i) :
            restrictedProjectionRank G L x = r := by
          have h : x ∈ ⋃ (j : I), C j := mem_iUnion.mpr ⟨i, hx⟩
          exact (hcover.symm ▸ h).2
        exact hG'.immersedImageCover_of_coordinate_patch hCs hSub (hb.subset hSub) hCharts hF
          (hS.hasAnalyticBoundaryBarrier.inter_setOf_pos (hq i)) L
          (coordinateSelection H i.1) (coordinateSelection_surjective H i.1)
          (coordinateSelection E i.2) (fun x hx => hstack i x hx.1 hx.2) hrank hsmall
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact HasFiniteImmersedSemianalyticImageCover.empty
    have hTop : HasFiniteImmersedSemianalyticImageCover L (⋃ i : I, C i) := by
      let _ := Fintype.ofFinite I
      simpa using HasFiniteImmersedSemianalyticImageCover.biUnion_finset
        (I := (Finset.univ : Finset I)) (B := C) (fun i _ => hC i)
    have he : S = N ∪ ⋃ i : I, C i := by
      ext x
      constructor
      · intro hx
        by_cases hz : ψ x = 0
        · exact Or.inl ⟨hx, hz⟩
        · have hr : r ≤ restrictedProjectionRank G L x := (hψrank x hx).mp
            (lt_of_le_of_ne (hψnonneg x) (Ne.symm hz))
          exact Or.inr (hcover ▸ (show x ∈ {z ∈ S | restrictedProjectionRank G L z = r}
            from ⟨hx, (hmax x hx).antisymm hr⟩))
      · rintro (hx | hx)
        · exact hx.1
        · obtain ⟨i, hx⟩ := mem_iUnion.mp hx
          exact hx.1
    exact he.symm ▸ hN.union hTop
  · exact HasFiniteImmersedSemianalyticImageCover.empty

private theorem finiteImmersedSemianalyticImageCover_regular_piece
    {S : Set E} (hS : IsRegularSemianalyticPiece S) (hb : IsBounded S)
    (L : E →L[ℝ] H) : HasFiniteImmersedSemianalyticImageCover L S := by
  have hInd : ∀ k : ℕ, ∀ (B : Set E), IsRegularSemianalyticPiece B → IsBounded B →
      (∀ x ∈ B, HasEmbeddedAnalyticChartAtWithDimension B x k) →
      (closure B \ B).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1) →
      HasFiniteImmersedSemianalyticImageCover L B := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro B hB hBb hBchart hBfront
      apply cover_regular_piece_of_smaller_cover hB hBb hBchart hBfront L
      intro T hT hTB hTthin
      have hbT := hBb.subset hTB
      obtain ⟨D, hD, he⟩ :=
        hT.hasFiniteRegularAnalyticCover_of_isCompact_closure hbT.isCompact_closure
      rw [he]
      apply HasFiniteImmersedSemianalyticImageCover.biUnion_finset
      intro U hU
      have hUT : U ⊆ T := by
        rw [he]
        exact subset_iUnion₂_of_subset U hU subset_rfl
      rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact HasFiniteImmersedSemianalyticImageCover.empty
      · obtain ⟨d, hUchart, hUfront⟩ := (hD U hU).dimension_smallBoundary
        have hUthin : interior ((Subtype.val : B → E) ⁻¹' U) = ∅ := by
          apply subset_antisymm _ (empty_subset _)
          simpa only [hTthin] using interior_mono (preimage_mono (f := (Subtype.val : B → E)) hUT)
        have hdx := (hUchart x hx).dimension_lt_of_interior_eq_empty
          (hBchart x (hTB (hUT hx))) hx (hUT.trans hTB) hUthin
        have hUb := hbT.subset hUT
        exact ih d hdx U (hD U hU) hUb hUchart (hUfront hUb)
  obtain ⟨k, hchart, hfront⟩ := hS.dimension_smallBoundary
  exact hInd k S hS hb hchart (hfront hb)

/-- Fiber cutting gives a finite cover of a bounded semianalytic image
by semianalytic pieces whose projections are immersions. -/
theorem hasFiniteImmersedSemianalyticImageCovers :
    HasFiniteImmersedSemianalyticImageCovers.{u} := by
  intro E H _ _ _ _ _ _ L S hb hS
  obtain ⟨D, hD, he⟩ := hS.hasFiniteRegularAnalyticCover_of_isCompact_closure hb.isCompact_closure
  rw [he]
  apply HasFiniteImmersedSemianalyticImageCover.biUnion_finset
  intro U hU
  have hUb : IsBounded U := hb.subset (by
    rw [he]
    exact subset_iUnion₂_of_subset _ hU subset_rfl)
  exact finiteImmersedSemianalyticImageCover_regular_piece (hD U hU) hUb L

end RealAnalyticGeometry
