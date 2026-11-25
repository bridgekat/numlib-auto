/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Connected.Basic

/-! # Gluing a property along a finite open cover -/

open Set TopologicalSpace

namespace SimpleGraph

variable {ι : Type*} {G : SimpleGraph ι}

private theorem Walk.exists_crossing {a b : ι} (p : G.Walk a b) {s : Set ι}
    (ha : a ∈ s) (hb : b ∉ s) : ∃ i ∈ s, ∃ j ∉ s, G.Adj i j := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w huv _ ih =>
    by_cases hv : v ∈ s
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, huv⟩

/-- A connected graph crosses every cut separating two vertices. -/
theorem Connected.exists_adj_crossing_of_mem_notMem (h : G.Connected)
    {s : Set ι} {a b : ι} (ha : a ∈ s) (hb : b ∉ s) :
    ∃ i ∈ s, ∃ j ∉ s, G.Adj i j := by
  obtain ⟨p⟩ := h a b
  exact p.exists_crossing ha hb

/-- A property of finite vertex sets propagates from singletons by adjoining
a vertex along an edge of a spanning tree. -/
theorem Connected.finset_induction_of_adj [Fintype ι] [DecidableEq ι] (hG : G.Connected)
    {P : Finset ι → Prop} (hone : ∀ i, P {i})
    (hinsert : ∀ (s : Finset ι) (i j : ι), i ∈ s → j ∉ s → G.Adj i j → P s →
      P (insert j s)) : P Finset.univ := by
  classical
  obtain ⟨T, hT, htree⟩ := hG.exists_isTree_le
  obtain ⟨a⟩ := htree.connected.nonempty
  let good : Finset (Finset ι) := Finset.univ.filter fun s ↦ s.Nonempty ∧ P s
  have hgood : good.Nonempty := ⟨{a}, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, hone a⟩⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image good Finset.card hgood
  obtain ⟨_, hsne, hPs⟩ := Finset.mem_filter.1 hs
  have hsu : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro b
    by_contra hb
    obtain ⟨a', ha'⟩ := hsne
    obtain ⟨i, hi, j, hj, hij⟩ :=
      htree.connected.exists_adj_crossing_of_mem_notMem (s := (s : Set ι)) ha' hb
    have h' : P (insert j s) := hinsert s i j hi hj (hT hij) hPs
    have hg : insert j s ∈ good :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, h'⟩
    have hn := hmax _ hg
    rw [Finset.card_insert_of_notMem hj] at hn
    omega
  exact hsu ▸ hPs

end SimpleGraph

namespace TopologicalSpace.Opens

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- The graph whose edges are the nonempty overlaps between different members
of an open cover. -/
def overlapGraph (U : ι → Opens X) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ((U i : Set X) ∩ (U j : Set X)).Nonempty
  symm := ⟨fun {i j} h ↦ ⟨h.1.symm, by
    obtain ⟨x, hx, hy⟩ := h.2
    exact ⟨x, hy, hx⟩⟩⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩


/-- An open cover by nonempty sets of a connected open set has connected
overlap graph. Two different graph components would give an open separation. -/
theorem overlapGraph_connected_of_isConnected {Ω : Opens X} (U : ι → Opens X)
    (hsub : ∀ i, U i ≤ Ω) (hcover : (⋃ i, (U i : Set X)) = (Ω : Set X))
    (hpieces : ∀ i, (U i : Set X).Nonempty) (hΩ : IsConnected (Ω : Set X)) :
    (overlapGraph U).Connected := by
  let G := overlapGraph U
  obtain ⟨x, hx⟩ := hΩ.nonempty
  obtain ⟨i, _⟩ := mem_iUnion.1 (hcover.symm ▸ hx)
  let : Nonempty ι := ⟨i⟩
  refine { preconnected := ?_ }
  intro a b
  by_contra hb
  let A := ⋃ i : ι, ⋃ _ : G.Reachable a i, (U i : Set X)
  let B := ⋃ i : ι, ⋃ _ : ¬ G.Reachable a i, (U i : Set X)
  have hA : IsOpen A := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (U i).isOpen
  have hB : IsOpen B := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (U i).isOpen
  have hdisj : Disjoint A B := by
    apply disjoint_left.2
    intro y hyA hyB
    obtain ⟨u, hu⟩ := mem_iUnion.1 hyA
    obtain ⟨hau, hyu⟩ := mem_iUnion.1 hu
    obtain ⟨v, hv⟩ := mem_iUnion.1 hyB
    obtain ⟨hav, hyv⟩ := mem_iUnion.1 hv
    have huv : u ≠ v := fun h ↦ hav (h ▸ hau)
    have e : G.Adj u v := ⟨huv, ⟨y, hyu, hyv⟩⟩
    exact hav (hau.trans e.reachable)
  have hAB : (Ω : Set X) ⊆ A ∪ B := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ hy)
    by_cases h : G.Reachable a j
    · exact Or.inl (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨h, hj⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨h, hj⟩⟩)
  obtain ⟨y, hy⟩ := hpieces a
  obtain ⟨z, hz⟩ := hpieces b
  have hyA : y ∈ A := mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨SimpleGraph.Reachable.refl a, hy⟩⟩
  have hzB : z ∈ B := mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨hb, hz⟩⟩
  rcases hΩ.isPreconnected.subset_or_subset hA hB hdisj hAB with h | h
  · exact disjoint_left.1 hdisj (h (hsub b hz)) hzB
  · exact disjoint_left.1 hdisj hyA (h (hsub a hy))

private def finiteUnion (U : ι → Opens X) (s : Finset ι) : Opens X :=
  ⟨⋃ i ∈ s, (U i : Set X), isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (U i).isOpen⟩

private theorem finiteUnion_singleton (U : ι → Opens X) (i : ι) :
    finiteUnion U {i} = U i := by
  ext x
  change x ∈ (⋃ j ∈ ({i} : Finset ι), (U j : Set X)) ↔ x ∈ (U i : Set X)
  simp only [mem_iUnion, Finset.mem_singleton]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ hj ▸ hx, fun hx ↦ ⟨i, rfl, hx⟩⟩

private theorem finiteUnion_insert [DecidableEq ι] (U : ι → Opens X) (j : ι) (s : Finset ι) :
    finiteUnion U (insert j s) = finiteUnion U s ⊔ U j := by
  ext x
  change x ∈ (⋃ i ∈ insert j s, (U i : Set X)) ↔
    x ∈ (⋃ i ∈ s, (U i : Set X)) ∨ x ∈ (U j : Set X)
  simp only [mem_iUnion, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl | hi, hx⟩
    · exact Or.inr hx
    · exact Or.inl ⟨i, hi, hx⟩
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Or.inr hi, hx⟩
    · exact ⟨j, Or.inl rfl, hx⟩

/-- A property that can be glued across a nonempty open overlap holds on the
union of a finite cover with connected overlap graph. -/
theorem property_of_finite_connected_cover [Finite ι] {Ω : Opens X} (U : ι → Opens X)
    (hsub : ∀ i, U i ≤ Ω) (hcover : (⋃ i, (U i : Set X)) = (Ω : Set X))
    (hconn : (overlapGraph U).Connected) {P : Opens X → Prop}
    (hpieces : ∀ i, P (U i))
    (hglue : ∀ A B : Opens X, A ≤ Ω → B ≤ Ω →
      ((A : Set X) ∩ (B : Set X)).Nonempty → P A → P B → P (A ⊔ B)) : P Ω := by
  classical
  let := Fintype.ofFinite ι
  have hle (s : Finset ι) : finiteUnion U s ≤ Ω := by
    intro x hx
    change x ∈ (⋃ i ∈ s, (U i : Set X)) at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨_, hxU⟩ := Set.mem_iUnion.1 hi
    exact hsub i hxU
  have hAll : finiteUnion U Finset.univ = Ω := by
    ext x
    change x ∈ (⋃ i ∈ Finset.univ, (U i : Set X)) ↔ x ∈ (Ω : Set X)
    simpa only [Finset.mem_univ, iUnion_true] using Set.ext_iff.1 hcover x
  rw [← hAll]
  apply hconn.finset_induction_of_adj (P := fun s ↦ P (finiteUnion U s))
  · intro i
    rw [finiteUnion_singleton]
    exact hpieces i
  · intro s i j hi _ hij hs
    rw [finiteUnion_insert]
    refine hglue _ _ (hle s) (hsub j) ?_ hs (hpieces j)
    obtain ⟨x, hx, hx'⟩ := hij.2
    exact ⟨x, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, hx⟩⟩, hx'⟩

end TopologicalSpace.Opens
