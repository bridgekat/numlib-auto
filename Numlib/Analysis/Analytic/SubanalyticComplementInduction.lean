/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticImageDimension
import Numlib.Analysis.Analytic.ImmersedImageComplement
import Numlib.Analysis.Analytic.ImmersedSemianalyticImageCover

/-!
# Dimension induction for subanalytic complementation
-/

open Bornology MeasureTheory Module Set Topology

namespace RealAnalyticGeometry

universe u

variable {E H : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

private def LowerDimensionalSubanalyticComplements (H : Type u)
    [NormedAddCommGroup H] [NormedSpace ℝ H] : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y],
    finrank ℝ Y < finrank ℝ H → HasBoundedSubanalyticComplement Y

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
private theorem isOpen_image_of_isLocalHomeomorph_domRestrict
    {B : Set E} {L : E →L[ℝ] H} (hL : IsLocalHomeomorph (B.domRestrict L)) :
    IsOpen (L '' B) := by
  simpa only [image_univ, range_domRestrict] using hL.isOpenMap univ isOpen_univ

omit [FiniteDimensional ℝ E] in
private theorem isSubanalytic_compl_empty_image {L : E →L[ℝ] H} {B : Set E} (hB : B = ∅) :
    IsSubanalytic ((L '' B)ᶜ) := by
  rw [hB, image_empty, compl_empty]
  have h : IsSemianalytic (univ : Set H) := by
    simpa using isSemianalytic_setOf_eq
      (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set H)))
      (analyticOnNhd_const (v := (0 : ℝ)))
  exact h.isSubanalytic

omit [FiniteDimensional ℝ H] in
private theorem interior_image_piece_boundary_eq_empty
    {B : Set E} {L : E →L[ℝ] H} {k : ℕ} (hB : IsImmersedSemianalyticImagePiece L B k)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (P : E →L[ℝ] W) (hW : k ≤ finrank ℝ W) :
    interior (P '' (_root_.closure B \ B)) = ∅ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨D, hD, hdim⟩ := hB.frontierCover
  by_cases hk : k = 0
  · have hEmpty : _root_.closure B \ B = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨V, hV, _⟩ := mem_iUnion₂.mp (hD hx)
      obtain ⟨d, hd, _⟩ := hdim V hV
      omega
    rw [hEmpty, image_empty, interior_empty]
  let J := ⋃ V : (D : Set (Set E)), P '' V.val
  have hsub : P '' (_root_.closure B \ B) ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (hD hx)
    exact mem_iUnion.mpr ⟨⟨V, hV⟩, mem_image_of_mem P hxV⟩
  have hJ : dimH J ≤ ((k - 1 : ℕ) : ENNReal) := by
    rw [dimH_iUnion]
    refine iSup_le fun V => ?_
    obtain ⟨d, hd, hV⟩ := hdim V.val V.property
    exact (P.lipschitzWith.dimH_image_le V.val).trans
      ((dimH_le_of_analytic_charts_dimension hV).trans (Nat.cast_le.mpr (by omega)))
  apply interior_eq_empty_iff_dense_compl.mpr
  exact dense_compl_of_dimH_lt_finrank
    ((dimH_mono hsub).trans_lt (hJ.trans_lt (Nat.cast_lt.mpr (by omega))))

private theorem isSubanalytic_compl_image_of_lower_dimensional_piece
    {B : Set E} {L : E →L[ℝ] H} {k : ℕ} (hB : IsImmersedSemianalyticImagePiece L B k)
    (hb : IsBounded B) (hk : k < finrank ℝ H)
    (hsmall : LowerDimensionalSubanalyticComplements H) : IsSubanalytic ((L '' B)ᶜ) := by
  let W := EuclideanSpace ℝ (Fin k)
  obtain ⟨P, hp, hloc⟩ := hB.projection
  obtain ⟨R, hR⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hRinv : Function.RightInverse R P :=
    fun y => congrArg (fun M : W →L[ℝ] W => M y) hR
  let e := ContinuousLinearEquiv.equivOfRightInverse P R hRinv
  have hRank : finrank ℝ R.range = k := by
    rw [LinearMap.finrank_range_of_inj hRinv.injective, finrank_euclideanSpace_fin]
  have hRankLt : finrank ℝ R.range < finrank ℝ H := by rwa [hRank]
  have hcompW : HasBoundedSubanalyticComplement W :=
    (hsmall R.range hRankLt).of_finrank_eq (by simpa [W] using hRank)
  have hthin : interior ((P.comp L) '' (_root_.closure B \ B)) = ∅ :=
    interior_image_piece_boundary_eq_empty hB (P.comp L) (by simp)
  exact hB.isSemianalytic.isSubanalytic_compl_image_of_isLocalHomeomorph
    hb hB.isLocallyClosed L e hloc hthin hcompW

private theorem isSubanalytic_compl_biUnion_finset
    {ι : Type*} (C : Finset ι) (S : ι → Set H) (hS : ∀ i ∈ C, IsSubanalytic (S i)ᶜ) :
    IsSubanalytic (⋃ i ∈ C, S i)ᶜ := by
  classical
  have h : (⋃ i ∈ C, S i)ᶜ = ⋂ i : (C : Set ι), (S i.val)ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, not_exists, mem_iInter, Subtype.forall, Finset.mem_coe]
  rw [h]
  exact IsSubanalytic.iInter_finite fun i => hS i.val i.property

private theorem isSubanalytic_compl_of_empty_interior
    (hcover : HasFiniteImmersedSemianalyticImageCovers.{u})
    (hsmall : LowerDimensionalSubanalyticComplements H)
    {S : Set H} (hS : IsSubanalytic S) (hb : IsBounded S) (hthin : interior S = ∅) :
    IsSubanalytic Sᶜ := by
  obtain ⟨m, _, B, hbB, hB, he⟩ :=
    hS.hasBoundedSemianalyticProjection_of_isCompact_closure hb.isCompact_closure
  let L := ContinuousLinearMap.fst ℝ H (EuclideanSpace ℝ (Fin m))
  obtain ⟨C, hC, hEq⟩ := hcover _ H L B hbB hB
  change S = L '' B at he
  rw [he, hEq]
  refine isSubanalytic_compl_biUnion_finset C (fun U => L '' U) ?_
  intro U hU
  obtain ⟨hUB, k, hPiece⟩ := hC U hU
  rcases U.eq_empty_or_nonempty with hUempty | ⟨x, hx⟩
  · exact isSubanalytic_compl_empty_image hUempty
  obtain ⟨P, hP, _⟩ := hPiece.projection
  have hk : k ≤ finrank ℝ H := by
    simpa using LinearMap.finrank_le_finrank_of_surjective (f := P.toLinearMap) hP
  have hlt : k < finrank ℝ H := lt_of_le_of_ne hk fun heq => by
    have ho := isOpen_image_of_isLocalHomeomorph_domRestrict (hPiece.fullDimension heq)
    have hmem : L x ∈ interior S := interior_mono (he.symm ▸ image_mono hUB)
      (ho.interior_eq.symm ▸ mem_image_of_mem L hx)
    rwa [hthin] at hmem
  exact isSubanalytic_compl_image_of_lower_dimensional_piece hPiece (hbB.subset hUB) hlt hsmall

private theorem hasBoundedSubanalyticComplement_step
    (hcover : HasFiniteImmersedSemianalyticImageCovers.{u})
    (hsmall : LowerDimensionalSubanalyticComplements H) : HasBoundedSubanalyticComplement H := by
  intro S hb hS
  obtain ⟨m, _, B, hbB, hB, he⟩ :=
    hS.hasBoundedSemianalyticProjection_of_isCompact_closure hb.isCompact_closure
  let L := ContinuousLinearMap.fst ℝ H (EuclideanSpace ℝ (Fin m))
  obtain ⟨C, hC, hEq⟩ := hcover _ H L B hbB hB
  change S = L '' B at he
  rw [he, hEq]
  refine isSubanalytic_compl_biUnion_finset C (fun U => L '' U) ?_
  intro U hU
  obtain ⟨hUB, k, hPiece⟩ := hC U hU
  have hbU : IsBounded U := hbB.subset hUB
  obtain ⟨P, hP, _⟩ := hPiece.projection
  have hk : k ≤ finrank ℝ H := by
    simpa using LinearMap.finrank_le_finrank_of_surjective (f := P.toLinearMap) hP
  rcases hk.lt_or_eq with hlt | heq
  · exact isSubanalytic_compl_image_of_lower_dimensional_piece hPiece hbU hlt hsmall
  · let D := L '' (_root_.closure U \ U)
    have ho := isOpen_image_of_isLocalHomeomorph_domRestrict (hPiece.fullDimension heq)
    have hd : IsBounded D := L.lipschitzWith.isBounded_image (hbU.closure.subset sdiff_subset)
    have hDs : IsSubanalytic D :=
      (hPiece.isSemianalytic.closure.sdiff hPiece.isSemianalytic)
        |>.isSubanalytic_image_continuousLinearMap_of_isBounded
          (hbU.closure.subset sdiff_subset) L
    have hDthin : interior D = ∅ := interior_image_piece_boundary_eq_empty hPiece L hk
    have hs : IsSubanalytic (L '' U) :=
      hPiece.isSemianalytic.isSubanalytic_image_continuousLinearMap_of_isBounded hbU L
    have hTraceThin : interior ((L '' U) ∩ D) = ∅ :=
      eq_empty_of_subset_empty (hDthin ▸ interior_mono inter_subset_right)
    exact hPiece.isSemianalytic.isSubanalytic_compl_open_image_of_boundary_complements hbU L ho
      (isSubanalytic_compl_of_empty_interior hcover hsmall hDs hd hDthin)
      (isSubanalytic_compl_of_empty_interior hcover hsmall
        (hs.inter hDs) (hd.subset inter_subset_right) hTraceThin)

/-- The Gabrielov complementation induction from the finite immersed-cover
form of the fiber-cutting lemma. -/
theorem hasBoundedSubanalyticComplement_of_finiteImmersedSemianalyticImageCovers
    (hcover : HasFiniteImmersedSemianalyticImageCovers.{u}) :
    HasBoundedSubanalyticComplement H := by
  have go (n : ℕ) : ∀ (Y : Type u)
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y],
      finrank ℝ Y = n → HasBoundedSubanalyticComplement Y := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y _ _ _ hy
      by_cases hn : n = 0
      · exact hasBoundedSubanalyticComplement_of_finrank_zero (hy.trans hn)
      · apply hasBoundedSubanalyticComplement_step hcover
        intro Z _ _ _ hZ
        exact ih (finrank ℝ Z) (hZ.trans_eq hy) Z rfl
  exact go (finrank ℝ H) H rfl

/-- Finite immersed covers for bounded semianalytic images imply unrestricted
subanalytic complementation. -/
theorem IsSubanalytic.compl_of_finiteImmersedSemianalyticImageCovers
    {S : Set H} (hS : IsSubanalytic S) (hcover : HasFiniteImmersedSemianalyticImageCovers.{u}) :
    IsSubanalytic Sᶜ :=
  hS.compl_of_hasBoundedSubanalyticComplement
    (hasBoundedSubanalyticComplement_of_finiteImmersedSemianalyticImageCovers hcover)

end RealAnalyticGeometry
