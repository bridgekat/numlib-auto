/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimensionCovers
import Numlib.Analysis.Analytic.OrderedRootBoundaryBarriers
import Numlib.Analysis.Analytic.RegularMonicRootCells

/-!
# Finite covers by regular semianalytic pieces
-/

open Bornology Filter Set Topology
open scoped Pointwise

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A preconnected embedded analytic piece with regular equations and an
analytic function vanishing on its boundary. -/
structure IsRegularSemianalyticPiece (S : Set E) : Prop where
  isSemianalytic : IsSemianalytic S
  isPreconnected : IsPreconnected S
  isEmbeddedAnalytic : IsEmbeddedAnalytic S
  hasRegularAnalyticEquations : HasRegularAnalyticEquations S
  hasAnalyticBoundaryBarrier : HasAnalyticBoundaryBarrier S
  dimension_smallBoundary : ∃ k, (∀ x ∈ S, HasEmbeddedAnalyticChartAtWithDimension S x k) ∧
    (IsBounded S → (closure S \ S).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1))

/-- An invertible affine change preserves the properties of a regular piece. -/
theorem IsRegularSemianalyticPiece.image_affine {S : Set E} (hS : IsRegularSemianalyticPiece S)
    (e : E ≃L[ℝ] F) (c : F) : IsRegularSemianalyticPiece ((fun x => e x + c) '' S) := by
  let g (y : F) := e.symm y + e.symm (-c)
  have hg (x : E) : g (e x + c) = x := by simp [g, map_add]
  have hf (y : F) : e (g y) + c = y := by simp [g]
  have he : (fun x => e x + c) '' S = g ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change g (e x + c) ∈ S
      rwa [hg]
    · intro hy
      exact ⟨g y, hy, hf y⟩
  refine ⟨?_, hS.isPreconnected.image _ (e.continuous.add continuous_const).continuousOn,
    ?_, ?_, hS.hasAnalyticBoundaryBarrier.image_affine e c, ?_⟩
  · rw [he]
    exact hS.isSemianalytic.preimage
      ((e.symm.analyticOnNhd univ).add analyticOnNhd_const)
  · rw [he]
    exact hS.isEmbeddedAnalytic.preimage_affine e.symm _
  · obtain ⟨n, G, hG⟩ := hS.hasRegularAnalyticEquations
    rw [he]
    exact ⟨n, _, hG.preimage_affine e.symm _⟩
  · obtain ⟨k, hcharts, hboundary⟩ := hS.dimension_smallBoundary
    refine ⟨k, ?_, ?_⟩
    · rw [he]
      intro y hy
      exact (hcharts (g y) hy).preimage_affine e.symm _
    · intro hb
      let φ : E ≃ₜ F := e.toHomeomorph.trans (Homeomorph.addRight c)
      have hφ (x : E) : φ x = e x + c := rfl
      change IsBounded (φ '' S) at hb
      have hb' : IsBounded (φ '' S - {c}) := isBounded_sub hb isBounded_singleton
      have hbS : IsBounded S := (e.antilipschitzWith.isBounded_preimage hb').subset (by
        intro x hx
        exact ⟨φ x, mem_image_of_mem φ hx, c, mem_singleton c, by simp [hφ]⟩)
      change (closure (φ '' S) \ (φ '' S)).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1)
      rw [← φ.image_closure, ← image_sdiff φ.injective]
      exact (hboundary hbS).image_affine e c

end RealAnalyticGeometry

namespace Set

open RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite cover by regular semianalytic pieces. -/
def HasFiniteRegularAnalyticCover (S : Set E) : Prop :=
  ∃ D : Finset (Set E), (∀ U ∈ D, IsRegularSemianalyticPiece U) ∧ S = ⋃ U ∈ D, U

/-- A single regular piece is a finite regular analytic cover. -/
theorem HasFiniteRegularAnalyticCover.of_piece {S : Set E} (hS : IsRegularSemianalyticPiece S) :
    S.HasFiniteRegularAnalyticCover := by
  classical
  refine ⟨{S}, ?_, by simp⟩
  intro U hU
  rwa [Finset.mem_singleton.mp hU]

/-- A finite cover by regular pieces gives a finite embedded analytic cover. -/
theorem HasFiniteRegularAnalyticCover.hasFiniteEmbeddedAnalyticCover {S : Set E}
    (hS : S.HasFiniteRegularAnalyticCover) : S.HasFiniteEmbeddedAnalyticCover := by
  obtain ⟨D, hD, he⟩ := hS
  refine ⟨D, ?_, he⟩
  intro U hU
  exact ⟨(hD U hU).isSemianalytic, (hD U hU).isPreconnected, (hD U hU).isEmbeddedAnalytic⟩

/-- A finite union of sets covered by regular pieces again admits a finite
cover by regular pieces. -/
theorem HasFiniteRegularAnalyticCover.biUnion_finset {ι : Type*} {I : Finset ι} {S : ι → Set E}
    (h : ∀ i ∈ I, (S i).HasFiniteRegularAnalyticCover) :
    (⋃ i ∈ I, S i).HasFiniteRegularAnalyticCover := by
  classical
  have h' (i : I) := h i.val i.property
  choose D hD he using h'
  refine ⟨I.attach.biUnion D, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hC
    exact hD i C hi
  · ext x
    simp only [mem_iUnion₂, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (he ⟨i, hi⟩ ▸ hx)
      exact ⟨C, ⟨⟨i, hi⟩, Finset.mem_attach _ _, hC⟩, hxC⟩
    · rintro ⟨C, ⟨i, _, hi⟩, hxC⟩
      exact ⟨i.val, i.property, (he i).symm ▸ mem_iUnion₂.mpr ⟨C, hi, hxC⟩⟩

/-- Affine coordinate changes transport a finite cover of regular pieces. -/
theorem HasFiniteRegularAnalyticCover.image_affine {S : Set E}
    (hS : S.HasFiniteRegularAnalyticCover) (e : E ≃L[ℝ] F) (c : F) :
    ((fun x => e x + c) '' S).HasFiniteRegularAnalyticCover := by
  classical
  obtain ⟨D, hD, hEq⟩ := hS
  refine ⟨D.image (fun U => (fun x => e x + c) '' U), ?_, ?_⟩
  · intro U hU
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hU
    exact (hD C hC).image_affine e c
  · rw [Finset.set_biUnion_finset_image, hEq, image_iUnion₂]

/-- Local regular covers on a compact closure combine to a finite global cover. -/
theorem HasFiniteRegularAnalyticCover.of_isCompact_closure {S : Set E}
    (hS : IsCompact (closure S))
    (h : ∀ x ∈ closure S, ∃ U ∈ 𝓝 x, (S ∩ U).HasFiniteRegularAnalyticCover) :
    S.HasFiniteRegularAnalyticCover := by
  classical
  have h' (x : closure S) := h x.val x.property
  choose U hU hC using h'
  obtain ⟨I, hI⟩ := hS.elim_nhds_subcover'
    (fun x hx => U ⟨x, hx⟩) (fun x hx => hU ⟨x, hx⟩)
  have he : S = ⋃ x ∈ I, S ∩ U x := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hI (subset_closure hx))
      exact mem_iUnion₂.mpr ⟨z, hz, hx, hzx⟩
    · rintro hx
      obtain ⟨_, _, hx, _⟩ := mem_iUnion₂.mp hx
      exact hx
  exact he.symm ▸ HasFiniteRegularAnalyticCover.biUnion_finset (fun x _ => hC x)

end Set
