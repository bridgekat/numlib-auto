/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticCellDecomposition
import Numlib.Analysis.Analytic.ThinPlanarFibers

/-!
# Semianalyticity from a carrier of the frontier
-/

open Filter Set Topology

namespace RealAnalyticGeometry

/-- A set is semianalytic if its frontier lies in a semianalytic set and
its trace on that carrier is semianalytic. Off the carrier, membership is
constant on each local preconnected semianalytic piece. -/
theorem isSemianalytic_of_semianalytic_frontier_carrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S C : Set E} (hC : IsSemianalytic C) (htrace : IsSemianalytic (S ∩ C))
    (hfront : frontier S ⊆ C) : IsSemianalytic S := by
  classical
  apply IsSemianalytic.of_locally_eq
  intro x
  obtain ⟨U, hU, hx, _, hcover⟩ := exists_finite_embedded_analytic_covers_near
    {Cᶜ} (by simpa using hC.compl) x univ_mem
  obtain ⟨F, hF, he⟩ := hcover Cᶜ (Finset.mem_singleton_self _)
  have hsub (D : Set E) (hD : D ∈ F) : D ⊆ Cᶜ ∩ U := by
    rw [he]
    exact subset_iUnion₂_of_subset _ hD subset_rfl
  have hconstant (D : Set E) (hD : D ∈ F) : D ⊆ S ∨ D ⊆ Sᶜ := by
    have hDs : D ⊆ interior S ∪ interior Sᶜ := by
      rw [← compl_frontier_eq_union_interior]
      exact (hsub D hD).trans (inter_subset_left.trans (compl_subset_compl.mpr hfront))
    have hdisj : Disjoint (interior S) (interior Sᶜ) :=
      disjoint_compl_right.mono interior_subset interior_subset
    exact ((hF D hD).2.1.subset_or_subset isOpen_interior isOpen_interior hdisj hDs).imp
      (fun h => h.trans interior_subset) (fun h => h.trans interior_subset)
  let G := F.filter fun D => D ⊆ S
  let T := (S ∩ C) ∪ ⋃ D ∈ G, D
  have hT : IsSemianalytic T := htrace.union (IsSemianalytic.biUnion_finset
    fun D hD => (hF D (Finset.mem_filter.mp hD).1).1)
  refine ⟨U, hU, hx, T, hT, ?_⟩
  ext y
  constructor
  · rintro ⟨hyS, hyU⟩
    by_cases hyC : y ∈ C
    · exact ⟨Or.inl ⟨hyS, hyC⟩, hyU⟩
    · have hyCU : y ∈ Cᶜ ∩ U := ⟨hyC, hyU⟩
      obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.mp (he ▸ hyCU)
      have hDS : D ⊆ S := (hconstant D hD).resolve_right fun h => (h hyD) hyS
      exact ⟨Or.inr (mem_iUnion₂.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hDS⟩, hyD⟩), hyU⟩
  · rintro ⟨(⟨hyS, _⟩ | hyG), hyU⟩
    · exact ⟨hyS, hyU⟩
    · obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.mp hyG
      exact ⟨(Finset.mem_filter.mp hD).2 hyD, hyU⟩

/-- A planar set is semianalytic if it contains a thin subanalytic
carrier of its frontier. -/
theorem isSemianalytic_of_thin_subanalytic_frontier_carrier {S C : Set (ℝ × ℝ)}
    (hC : IsSubanalytic C) (hi : interior C = ∅)
    (hfront : frontier S ⊆ C) (hCS : C ⊆ S) : IsSemianalytic S := by
  have hCs := hC.isSemianalytic_of_emptyInterior_plane hi
  exact isSemianalytic_of_semianalytic_frontier_carrier hCs
    (by simpa only [inter_eq_right.mpr hCS] using hCs) hfront

end RealAnalyticGeometry
