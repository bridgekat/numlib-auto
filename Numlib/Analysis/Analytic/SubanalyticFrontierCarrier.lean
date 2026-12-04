/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.Clopen
import Numlib.Analysis.Analytic.SubanalyticComponents
import Numlib.Analysis.Analytic.SemianalyticCellDecomposition

/-!
# Subanalyticity from a carrier of the frontier
-/

open Bornology Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A relatively clopen subset of a subanalytic set is subanalytic. -/
theorem IsSubanalytic.of_isClopen_preimage_subtype_val
    {S T : Set E} (hT : IsSubanalytic T) (hST : S ⊆ T)
    (hC : IsClopen ((Subtype.val : T → E) ⁻¹' S)) : IsSubanalytic S := by
  classical
  intro x
  obtain ⟨W, hW, hxW, m, hm, A, hb, hA, hEq⟩ := hT x
  let F := EuclideanSpace ℝ (Fin m)
  obtain ⟨D, hD, hDA⟩ := hA.hasFiniteEmbeddedAnalyticCover_of_isCompact_closure hb.isCompact_closure
  have hsub (B : Set (E × F)) (hB : B ∈ D) : B ⊆ A := by
    rw [hDA]
    exact subset_iUnion₂_of_subset B hB subset_rfl
  have hconst (B : Set (E × F)) (hB : B ∈ D) :
      B ⊆ Prod.fst ⁻¹' S ∨ B ⊆ (Prod.fst ⁻¹' S)ᶜ := by
    let f (p : B) : T := ⟨p.val.1, (hEq.symm ▸ mem_image_of_mem Prod.fst (hsub B hB p.property)).1⟩
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hpre : IsClopen (f ⁻¹' ((Subtype.val : T → E) ⁻¹' S)) :=
      ⟨hC.1.preimage hf, hC.2.preimage hf⟩
    let : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (hD B hB).2.1
    by_cases hnonempty : (f ⁻¹' ((Subtype.val : T → E) ⁻¹' S)).Nonempty
    · left
      intro z hz
      change (⟨z, hz⟩ : B) ∈ f ⁻¹' ((Subtype.val : T → E) ⁻¹' S)
      rw [hpre.eq_univ hnonempty]
      exact mem_univ _
    · right
      intro z hz hzS
      have h : (⟨z, hz⟩ : B) ∈ f ⁻¹' ((Subtype.val : T → E) ⁻¹' S) := hzS
      exact hnonempty ⟨_, h⟩
  let A'' := ⋃ B ∈ D.filter (· ⊆ Prod.fst ⁻¹' S), B
  have hA'' : IsSemianalytic A'' :=
    IsSemianalytic.biUnion_finset fun B hB => (hD B (Finset.mem_filter.mp hB).1).1
  have hA''A : A'' ⊆ A := by
    intro z hz
    obtain ⟨B, hB, hzB⟩ := mem_iUnion₂.mp hz
    exact hsub B (Finset.mem_filter.mp hB).1 hzB
  refine ⟨W, hW, hxW, m, hm, A'', hb.subset hA''A, hA'', ?_⟩
  have hImg : Prod.fst '' A'' = S ∩ W := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨B, hB, hpB⟩ := mem_iUnion₂.mp hp
      exact ⟨(Finset.mem_filter.mp hB).2 hpB, (hEq.symm ▸ mem_image_of_mem Prod.fst (hA''A hp)).2⟩
    · rintro ⟨hzS, hzW⟩
      have hzTW : z ∈ T ∩ W := ⟨hST hzS, hzW⟩
      obtain ⟨p, hp, rfl⟩ := hEq ▸ hzTW
      obtain ⟨B, hB, hpB⟩ := mem_iUnion₂.mp (hDA ▸ hp)
      have hBS := (hconst B hB).resolve_right (fun h => h hpB hzS)
      exact ⟨p, mem_iUnion₂.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hBS⟩, hpB⟩, rfl⟩
  exact hImg.symm

/-- If the frontier of a set lies in a carrier with a subanalytic complement,
the part of the set outside the carrier is subanalytic. -/
theorem isSubanalytic_sdiff_of_frontier_subset
    {S C : Set E} (hC : IsSubanalytic Cᶜ) (hfront : frontier S ⊆ C) :
    IsSubanalytic (S \ C) := by
  refine hC.of_isClopen_preimage_subtype_val (fun _ hx => hx.2) ?_
  have h (x : ↥(Cᶜ)) : (x : E) ∈ interior S ∪ interior Sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact compl_subset_compl.mpr hfront x.property
  have he : (Subtype.val : ↥(Cᶜ) → E) ⁻¹' (S \ C) = Subtype.val ⁻¹' interior S := by
    ext x
    exact ⟨fun hx => (h x).resolve_right (fun hn => interior_subset hn hx.1),
      fun hx => ⟨interior_subset hx, x.property⟩⟩
  have he' : ((Subtype.val : ↥(Cᶜ) → E) ⁻¹' (S \ C))ᶜ = Subtype.val ⁻¹' interior Sᶜ := by
    ext x
    exact ⟨fun hx => (h x).resolve_left (fun hp => hx ⟨interior_subset hp, x.property⟩),
      fun hx hp => interior_subset hx hp.1⟩
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, he']
    exact isOpen_interior.preimage continuous_subtype_val
  · rw [he]
    exact isOpen_interior.preimage continuous_subtype_val

/-- A set is subanalytic if its trace on a carrier of its frontier
and the complement of that carrier are subanalytic. -/
theorem isSubanalytic_of_subanalytic_frontier_carrier
    {S C : Set E} (hC : IsSubanalytic Cᶜ) (htrace : IsSubanalytic (S ∩ C))
    (hfront : frontier S ⊆ C) : IsSubanalytic S := by
  rw [← inter_union_sdiff S C]
  exact htrace.union (isSubanalytic_sdiff_of_frontier_subset hC hfront)

end RealAnalyticGeometry
