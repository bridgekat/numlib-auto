/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticComponents
import Numlib.Analysis.Analytic.SubanalyticClosure

/-!
# Finite connected component covers of subanalytic sets
-/

open Bornology Set

universe u

namespace RealAnalyticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bounded semianalytic sets have finite preconnected covers. -/
theorem IsSemianalytic.hasFinitePreconnectedCover_of_isBounded
    {S : Set E} (hS : IsSemianalytic S) (hb : IsBounded S) : S.HasFinitePreconnectedCover :=
  HasFinitePreconnectedCover.of_isCompact_closure hb.isCompact_closure
    (fun x _ => hS.hasFinitePreconnectedCoverAt x)

/-- A bounded semianalytic projection witness gives a finite preconnected
cover of its image. -/
theorem HasBoundedSemianalyticProjection.hasFinitePreconnectedCover
    {S : Set E} (hS : HasBoundedSemianalyticProjection S) : S.HasFinitePreconnectedCover := by
  obtain ⟨m, _, A, hb, hA, he⟩ := hS
  rw [he]
  exact (hA.hasFinitePreconnectedCover_of_isBounded hb).image continuous_fst.continuousOn

/-- Within every open neighborhood of a subanalytic point, the set has a
finite preconnected cover on a smaller open semianalytic neighborhood.
The projection witness is restricted to the smaller base first. -/
theorem IsSubanalyticAt.exists_open_finitePreconnectedCover
    {S W : Set E} {x : E} (hS : IsSubanalyticAt S x) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ (S ∩ V).HasFinitePreconnectedCover := by
  obtain ⟨U, hU, hxU, hwit⟩ := hS.exists_local_boundedProjection
  obtain ⟨V, hV, hxV, hVUW, hVb, hVs⟩ :=
    exists_bounded_semianalytic_nhds_subset (hU.inter hW) (show x ∈ U ∩ W from ⟨hxU, hxW⟩)
  have hVwit := hwit.preimage_inter analyticOnNhd_id hVb hVs
  have he : (fun y : E => y) ⁻¹' (S ∩ U) ∩ V = S ∩ V := by
    ext y
    exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, (hVUW hy.2).1⟩, hy.2⟩⟩
  rw [he] at hVwit
  exact ⟨V, hV, hxV, hVUW.trans inter_subset_right, hVwit.hasFinitePreconnectedCover⟩

/-- A subanalytic set has a finite preconnected cover on an open neighborhood
of each point where it is subanalytic. -/
theorem IsSubanalyticAt.hasFinitePreconnectedCoverAt
    {S : Set E} {x : E} (hS : IsSubanalyticAt S x) : S.HasFinitePreconnectedCoverAt x := by
  obtain ⟨V, hV, hxV, _, hcover⟩ :=
    hS.exists_open_finitePreconnectedCover isOpen_univ (mem_univ x)
  exact ⟨V, hV, hxV, hcover⟩

/-- Bounded subanalytic sets have finite preconnected covers. -/
theorem IsSubanalytic.hasFinitePreconnectedCover_of_isBounded
    {S : Set E} (hS : IsSubanalytic S) (hb : IsBounded S) : S.HasFinitePreconnectedCover :=
  HasBoundedSemianalyticProjection.hasFinitePreconnectedCover
    (hS.hasBoundedSemianalyticProjection_of_isCompact_closure hb.isCompact_closure)

/-- Bounded subanalytic sets have finitely many connected components in the
subtype topology. -/
theorem IsSubanalytic.finite_connectedComponents_of_isBounded
    {S : Set E} (hS : IsSubanalytic S) (hb : IsBounded S) : Finite (ConnectedComponents S) :=
  (hS.hasFinitePreconnectedCover_of_isBounded hb).finite_connectedComponents

/-- Every neighborhood of a subanalytic point contains an open neighborhood
on which the subanalytic set has finitely many connected components. -/
theorem IsSubanalyticAt.exists_open_finite_connectedComponents
    {S W : Set E} {x : E} (hS : IsSubanalyticAt S x) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ Finite (ConnectedComponents ↥(S ∩ V)) := by
  obtain ⟨V, hV, hxV, hVW, hcover⟩ := hS.exists_open_finitePreconnectedCover hW hxW
  exact ⟨V, hV, hxV, hVW, hcover.finite_connectedComponents⟩

end RealAnalyticGeometry
