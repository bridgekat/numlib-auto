/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ImmersedSemianalyticImageCover

/-!
# Finite unions and projection-preserving restrictions of immersed covers
-/

open Set

namespace RealAnalyticGeometry

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {L : E →L[ℝ] H}

/-- An empty source has the empty finite immersed cover. -/
theorem HasFiniteImmersedSemianalyticImageCover.empty :
    HasFiniteImmersedSemianalyticImageCover L (∅ : Set E) :=
  ⟨∅, by simp, by simp⟩

/-- An immersed semianalytic piece is a one-piece image cover. -/
theorem HasFiniteImmersedSemianalyticImageCover.of_piece
    {B : Set E} {k : ℕ} (hB : IsImmersedSemianalyticImagePiece L B k) :
    HasFiniteImmersedSemianalyticImageCover L B := by
  classical
  refine ⟨{B}, ?_, by simp⟩
  intro W hW
  rw [Finset.mem_singleton.mp hW]
  exact ⟨subset_rfl, k, hB⟩

/-- A restriction which preserves the image can provide the cover of the
original image. -/
theorem HasFiniteImmersedSemianalyticImageCover.of_image_eq_of_subset
    {S T : Set E} (hT : HasFiniteImmersedSemianalyticImageCover L T)
    (hTS : T ⊆ S) (he : L '' T = L '' S) :
    HasFiniteImmersedSemianalyticImageCover L S := by
  obtain ⟨D, hD, hEq⟩ := hT
  exact ⟨D, fun B hB => ⟨(hD B hB).1.trans hTS, (hD B hB).2⟩, he.symm.trans hEq⟩

/-- Finite unions of sources retain finite immersed image covers. -/
theorem HasFiniteImmersedSemianalyticImageCover.biUnion_finset
    {ι : Type*} {I : Finset ι} {B : ι → Set E}
    (h : ∀ i ∈ I, HasFiniteImmersedSemianalyticImageCover L (B i)) :
    HasFiniteImmersedSemianalyticImageCover L (⋃ i ∈ I, B i) := by
  classical
  have h' (i : I) := h i.val i.property
  choose C hC he using h'
  refine ⟨I.attach.biUnion C, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hU
    exact ⟨(hC i U hi).1.trans (subset_iUnion₂_of_subset i.val i.property subset_rfl),
      (hC i U hi).2⟩
  · rw [image_iUnion₂]
    ext x
    simp only [mem_iUnion₂, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (he ⟨i, hi⟩ ▸ hx)
      exact ⟨U, ⟨⟨i, hi⟩, Finset.mem_attach _ _, hU⟩, hxU⟩
    · rintro ⟨U, ⟨i, _, hi⟩, hxU⟩
      exact ⟨i.val, i.property, (he i).symm ▸ mem_iUnion₂.mpr ⟨U, hi, hxU⟩⟩

/-- The union of two sources retains a finite immersed image cover. -/
theorem HasFiniteImmersedSemianalyticImageCover.union
    {S T : Set E} (hS : HasFiniteImmersedSemianalyticImageCover L S)
    (hT : HasFiniteImmersedSemianalyticImageCover L T) :
    HasFiniteImmersedSemianalyticImageCover L (S ∪ T) := by
  classical
  let U (b : Bool) : Set E := if b then T else S
  have hU : ∀ b : Bool, HasFiniteImmersedSemianalyticImageCover L (U b) := by
    intro b
    cases b
    · exact hS
    · exact hT
  have hc := HasFiniteImmersedSemianalyticImageCover.biUnion_finset (I := Finset.univ)
    (B := U) (fun b _ => hU b)
  have he : (⋃ b ∈ (Finset.univ : Finset Bool), U b) = S ∪ T := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, _, hb⟩ := mem_iUnion₂.mp hx
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · rintro (hx | hx)
      · exact mem_iUnion₂.mpr ⟨false, Finset.mem_univ _, hx⟩
      · exact mem_iUnion₂.mpr ⟨true, Finset.mem_univ _, hx⟩
  exact he ▸ hc

end RealAnalyticGeometry
