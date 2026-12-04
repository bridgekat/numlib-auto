/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Interiors of fibers of sigma compact sets in Baire products
-/

open Set Topology TopologicalSpace

namespace IsSigmaCompact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace Y]

private theorem exists_closed_fiber_nonempty_interior {K : ℕ → Set (X × Y)}
    (hK : ∀ n, IsClosed (K n)) {S : Set (X × Y)} (hEq : ⋃ n, K n = S) {x : X}
    (hx : (interior ((fun y : Y => (x, y)) ⁻¹' S)).Nonempty) :
    ∃ n, (interior ((fun y : Y => (x, y)) ⁻¹' K n)).Nonempty := by
  let f (y : Y) := (x, y)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  by_contra! h
  have hnd (n : ℕ) : IsNowhereDense (f ⁻¹' K n) :=
    ((hK n).preimage hf).isNowhereDense_iff.mpr (h n)
  have he := interior_iUnion_of_isClosed (fun n => (hK n).preimage hf) hnd
  rw [← preimage_iUnion, hEq] at he
  exact (nonempty_iff_ne_empty.mp hx) he

variable [T2Space X] [T2Space Y] [BaireSpace X] [SecondCountableTopology Y]

/-- If a sigma compact set has empty interior in a product of Baire spaces, the set of
base points with nonempty fiber interior has empty interior. The fiber space is second countable. -/
theorem interior_setOf_fiber_interior_nonempty_eq_empty {S : Set (X × Y)}
    (hS : IsSigmaCompact S) (hEmpty : interior S = ∅) :
    interior {x : X | (interior ((fun y : Y => (x, y)) ⁻¹' S)).Nonempty} = ∅ := by
  obtain ⟨K, hK, hEq⟩ := hS
  let C (i : ℕ × countableBasis Y) : Set X :=
    {x | ∀ y ∈ (i.2 : Set Y), (x, y) ∈ K i.1}
  have hCclosed (i : ℕ × countableBasis Y) : IsClosed (C i) := by
    have he : C i = ⋂ y ∈ (i.2 : Set Y), (fun x : X => (x, y)) ⁻¹' K i.1 := by
      ext x
      simp only [C, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [he]
    exact isClosed_biInter fun y _ =>
      (hK i.1).isClosed.preimage (continuous_id.prodMk continuous_const)
  have hCdense (i : ℕ × countableBasis Y) : IsNowhereDense (C i) := by
    apply (hCclosed i).isNowhereDense_iff.mpr
    by_contra! hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy⟩ := nonempty_of_mem_countableBasis i.2.property
    have hsub : (interior (C i)) ×ˢ (i.2 : Set Y) ⊆ S := by
      intro p hp
      apply hEq ▸ subset_iUnion K i.1
      exact (interior_subset hp.1) p.2 hp.2
    have hmem : (x, y) ∈ interior S :=
      interior_maximal hsub (isOpen_interior.prod (isOpen_of_mem_countableBasis i.2.property))
        ⟨hx, hy⟩
    simp [hEmpty] at hmem
  have hsub :
      {x : X | (interior ((fun y : Y => (x, y)) ⁻¹' S)).Nonempty} ⊆ ⋃ i, C i := by
    intro x hx
    obtain ⟨n, y, hy⟩ := exists_closed_fiber_nonempty_interior
      (fun n => (hK n).isClosed) hEq hx
    obtain ⟨U, hU, _, hsub⟩ :=
      (isBasis_countableBasis Y).exists_subset_of_mem_open hy isOpen_interior
    refine mem_iUnion.mpr ⟨(n, ⟨U, hU⟩), fun z hz => ?_⟩
    exact mem_preimage.mp (interior_subset (hsub hz))
  have hU := interior_iUnion_of_isClosed hCclosed hCdense
  exact eq_empty_of_subset_empty (hU ▸ interior_mono hsub)

end IsSigmaCompact
