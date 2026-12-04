/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Numlib.Topology.Connected.FiniteCover

/-!
# Uniform bounds on the size of preconnected covers
-/

open Filter Topology

namespace Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The set is a union of at most the specified number of preconnected sets. -/
def HasPreconnectedCoverOfCardLE (S : Set X) (n : ℕ) : Prop :=
  ∃ C : Finset (Set X), C.card ≤ n ∧ (∀ c ∈ C, IsPreconnected c) ∧ S = ⋃ c ∈ C, c

/-- A bound on the size of a preconnected cover can be increased. -/
theorem HasPreconnectedCoverOfCardLE.mono {S : Set X} {m n : ℕ}
    (hS : S.HasPreconnectedCoverOfCardLE m) (h : m ≤ n) : S.HasPreconnectedCoverOfCardLE n := by
  obtain ⟨C, hC, hpc, he⟩ := hS
  exact ⟨C, hC.trans h, hpc, he⟩

/-- A preconnected set is covered by itself. -/
theorem HasPreconnectedCoverOfCardLE.of_isPreconnected {S : Set X}
    (hS : IsPreconnected S) : S.HasPreconnectedCoverOfCardLE 1 := by
  classical
  exact ⟨{S}, by simp, by simpa, by simp⟩

/-- A continuous image needs at most as many preconnected pieces. -/
theorem HasPreconnectedCoverOfCardLE.image {S : Set X} {f : X → Y} {n : ℕ}
    (hS : S.HasPreconnectedCoverOfCardLE n) (hf : ContinuousOn f S) :
    (f '' S).HasPreconnectedCoverOfCardLE n := by
  classical
  obtain ⟨C, hn, hC, he⟩ := hS
  have hsub (c : Set X) (hc : c ∈ C) : c ⊆ S := by
    rw [he]
    exact subset_iUnion₂_of_subset c hc subset_rfl
  refine ⟨C.image (fun c => f '' c), Finset.card_image_le.trans hn, ?_, ?_⟩
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    exact (hC c hc).image f (hf.mono (hsub c hc))
  rw [he, image_iUnion₂]
  ext y
  simp only [mem_iUnion₂, Finset.mem_image]
  exact ⟨fun ⟨c, hc, hy⟩ => ⟨f '' c, ⟨c, hc, rfl⟩, hy⟩,
    fun ⟨_, ⟨c, hc, rfl⟩, hy⟩ => ⟨c, hc, hy⟩⟩

/-- Finite unions admit a preconnected cover bounded by the sum of the
sizes of the individual covers. -/
theorem HasPreconnectedCoverOfCardLE.biUnion_finset {ι : Type*} {I : Finset ι}
    {S : ι → Set X} {n : ι → ℕ} (h : ∀ i ∈ I, (S i).HasPreconnectedCoverOfCardLE (n i)) :
    (⋃ i ∈ I, S i).HasPreconnectedCoverOfCardLE (∑ i ∈ I, n i) := by
  classical
  have h' (i : I) := h i.val i.property
  choose C hn hC he using h'
  refine ⟨I.attach.biUnion C, ?_, ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    rw [← Finset.sum_attach I n]
    exact Finset.sum_le_sum fun i _ => hn i
  · intro c hc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
    exact hC i c hi
  · ext x
    simp only [mem_iUnion₂, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (he ⟨i, hi⟩ ▸ hx)
      exact ⟨c, ⟨⟨i, hi⟩, Finset.mem_attach _ _, hc⟩, hxc⟩
    · rintro ⟨c, ⟨i, _, hc⟩, hxc⟩
      exact ⟨i.val, i.property, (he i).symm ▸ mem_iUnion₂.mpr ⟨c, hc, hxc⟩⟩

/-- Uniform bounds for the fibers near each point of a compact closure
give a single bound for the fibers over all parameters. -/
theorem exists_uniform_preconnected_fiber_covers_of_isCompact_closure {S : Set (X × Y)}
    (hS : IsCompact (closure S))
    (hlocal : ∀ z ∈ closure S, ∃ U ∈ 𝓝 z, ∃ n : ℕ, ∀ y : Y,
      ((fun x : X => (x, y)) ⁻¹' (S ∩ U)).HasPreconnectedCoverOfCardLE n) :
    ∃ n : ℕ, ∀ y : Y, ((fun x : X => (x, y)) ⁻¹' S).HasPreconnectedCoverOfCardLE n := by
  classical
  have hc (z : closure S) := hlocal z.val z.property
  choose U hU n hn using hc
  obtain ⟨I, hI⟩ := hS.elim_nhds_subcover' (fun z _ => U ⟨z, ‹z ∈ closure S›⟩)
    (fun z hz => hU ⟨z, hz⟩)
  refine ⟨∑ z ∈ I, n z, fun y => ?_⟩
  have he : (fun x : X => (x, y)) ⁻¹' S =
      ⋃ z ∈ I, (fun x : X => (x, y)) ⁻¹' (S ∩ U z) := by
    ext x
    constructor
    · intro hx
      have hxy : (x, y) ∈ S := hx
      obtain ⟨z, hz, hxyU⟩ := mem_iUnion₂.mp (hI (subset_closure hxy))
      exact mem_iUnion₂.mpr ⟨z, hz, hxy, hxyU⟩
    · intro hx
      obtain ⟨z, hz, hxy⟩ := mem_iUnion₂.mp hx
      exact hxy.1
  exact he ▸ HasPreconnectedCoverOfCardLE.biUnion_finset (fun z _ => hn z y)

end Set
