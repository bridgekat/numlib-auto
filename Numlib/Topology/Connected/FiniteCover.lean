/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact

/-!
# Finite covers by preconnected sets
-/

namespace Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The set is a union of finitely many preconnected sets. -/
def HasFinitePreconnectedCover (S : Set X) : Prop :=
  ∃ C : Finset (Set X), (∀ c ∈ C, IsPreconnected c) ∧ S = ⋃ c ∈ C, c

/-- The restriction of the set to some open neighborhood of the point has a
finite preconnected cover. -/
def HasFinitePreconnectedCoverAt (S : Set X) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (S ∩ U).HasFinitePreconnectedCover

/-- A preconnected set is covered by itself. -/
theorem HasFinitePreconnectedCover.of_isPreconnected {S : Set X}
    (hS : IsPreconnected S) : S.HasFinitePreconnectedCover := by
  classical
  exact ⟨{S}, by simpa, by simp⟩

/-- A union of two sets with finite preconnected covers has such a cover. -/
theorem HasFinitePreconnectedCover.union {S T : Set X}
    (hS : S.HasFinitePreconnectedCover) (hT : T.HasFinitePreconnectedCover) :
    (S ∪ T).HasFinitePreconnectedCover := by
  classical
  obtain ⟨C, hC, heC⟩ := hS
  obtain ⟨D, hD, heD⟩ := hT
  refine ⟨C ∪ D, ?_, ?_⟩
  · intro c hc
    exact (Finset.mem_union.mp hc).elim (hC c) (hD c)
  · rw [heC, heD]
    ext x
    simp only [mem_union, mem_iUnion₂, Finset.mem_union]
    constructor
    · rintro (⟨c, hc, hx⟩ | ⟨c, hc, hx⟩)
      · exact ⟨c, Or.inl hc, hx⟩
      · exact ⟨c, Or.inr hc, hx⟩
    · rintro ⟨c, (hc | hc), hx⟩
      · exact Or.inl ⟨c, hc, hx⟩
      · exact Or.inr ⟨c, hc, hx⟩

/-- A finite indexed union of sets with finite preconnected covers has such
a cover. -/
theorem HasFinitePreconnectedCover.biUnion_finset {ι : Type*} {I : Finset ι}
    {S : ι → Set X} (h : ∀ i ∈ I, (S i).HasFinitePreconnectedCover) :
    (⋃ i ∈ I, S i).HasFinitePreconnectedCover := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have he : (∅ : Set X).HasFinitePreconnectedCover :=
      HasFinitePreconnectedCover.of_isPreconnected isPreconnected_empty
    simpa using he
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Local finite covers at the points of a compact closure give a global
finite cover by preconnected sets. -/
theorem HasFinitePreconnectedCover.of_isCompact_closure {S : Set X}
    (hS : IsCompact (closure S)) (h : ∀ x ∈ closure S, S.HasFinitePreconnectedCoverAt x) :
    S.HasFinitePreconnectedCover := by
  classical
  have hcharts (x : closure S) : S.HasFinitePreconnectedCoverAt x.val := h x x.property
  choose U hU hxU hC using hcharts
  have hcover : closure S ⊆ ⋃ x : closure S, U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover U hU hcover
  have he : S = ⋃ x ∈ F, S ∩ U x := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hF (subset_closure hx))
      exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy⟩
    · intro hx
      obtain ⟨y, _, hxy⟩ := mem_iUnion₂.mp hx
      exact hxy.1
  rw [he]
  exact HasFinitePreconnectedCover.biUnion_finset (fun x _ => hC x)

/-- Continuous images of a set with a finite preconnected cover have a
finite preconnected cover. -/
theorem HasFinitePreconnectedCover.image {S : Set X} {f : X → Y}
    (hS : S.HasFinitePreconnectedCover) (hf : ContinuousOn f S) :
    (f '' S).HasFinitePreconnectedCover := by
  classical
  obtain ⟨C, hC, he⟩ := hS
  have hsub (c : Set X) (hc : c ∈ C) : c ⊆ S := by
    rw [he]
    exact subset_iUnion₂_of_subset c hc subset_rfl
  refine ⟨C.image (fun c => f '' c), ?_, ?_⟩
  · rintro B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (hC c hc).image f (hf.mono (hsub c hc))
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (he ▸ hx)
    exact mem_iUnion₂.mpr ⟨f '' c, Finset.mem_image_of_mem _ hc, mem_image_of_mem _ hxc⟩
  · intro hy
    obtain ⟨B, hB, hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact image_mono (hsub c hc) hy

/-- A set with a finite preconnected cover has finitely many connected
components in its subtype topology. -/
theorem HasFinitePreconnectedCover.finite_connectedComponents {S : Set X}
    (hS : S.HasFinitePreconnectedCover) : Finite (ConnectedComponents S) := by
  classical
  obtain ⟨C, hC, he⟩ := hS
  have hsub (c : Set X) (hc : c ∈ C) : c ⊆ S := by
    rw [he]
    exact subset_iUnion₂_of_subset c hc subset_rfl
  let F := C.filter Set.Nonempty
  have hmem (c : F) : c.val ∈ C := (Finset.mem_filter.mp c.property).1
  have hne (c : F) : c.val.Nonempty := (Finset.mem_filter.mp c.property).2
  let rep (c : F) : S := ⟨(hne c).choose, hsub c.val (hmem c) (hne c).choose_spec⟩
  let f (c : F) : ConnectedComponents S := ConnectedComponents.mk (rep c)
  apply Finite.of_surjective f
  intro q
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  have hx : x.val ∈ ⋃ c ∈ C, c := he ▸ x.property
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
  let j : F := ⟨c, Finset.mem_filter.mpr ⟨hc, x.val, hxc⟩⟩
  refine ⟨j, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
  have hm : (rep j).val ∈ connectedComponentIn S x.val :=
    (hC c hc).subset_connectedComponentIn hxc (hsub c hc) (hne j).choose_spec
  rw [connectedComponentIn_eq_image x.property] at hm
  obtain ⟨w, hw, heq⟩ := hm
  exact (Subtype.ext heq : w = rep j) ▸ hw

end Set
