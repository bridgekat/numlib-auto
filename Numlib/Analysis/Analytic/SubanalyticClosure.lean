/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.BoundedProjection

/-!
# Boolean closure and compact projections of subanalytic sets
-/

open Bornology Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local subanalyticity is a bounded semianalytic projection on an open neighborhood. -/
theorem IsSubanalyticAt.exists_local_boundedProjection {S : Set E} {x : E}
    (hS : IsSubanalyticAt S x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ HasBoundedSemianalyticProjection (S ∩ U) := hS

private theorem isSubanalyticAt_of_boundedProjection {S U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hS : HasBoundedSemianalyticProjection (S ∩ U)) :
    IsSubanalyticAt S x := ⟨U, hU, hx, hS⟩

/-- Local subanalyticity is unchanged by agreement on an open neighborhood. -/
theorem IsSubanalyticAt.congr_on_open [FiniteDimensional ℝ E] {S T U : Set E} {x : E}
    (hT : IsSubanalyticAt T x) (hU : IsOpen U) (hx : x ∈ U) (he : S ∩ U = T ∩ U) :
    IsSubanalyticAt S x := by
  obtain ⟨V, hV, hxV, hTV⟩ := hT.exists_local_boundedProjection
  obtain ⟨W, hW, hxW, hWUV, hWb, hWs⟩ :=
    exists_bounded_semianalytic_nhds_subset (hU.inter hV) (show x ∈ U ∩ V from ⟨hx, hxV⟩)
  refine isSubanalyticAt_of_boundedProjection hW hxW ?_
  convert hTV.preimage_inter analyticOnNhd_id hWb hWs using 1
  ext y
  constructor
  · rintro ⟨hy, hyW⟩
    have hy' : y ∈ T ∩ U := he ▸ ⟨hy, (hWUV hyW).1⟩
    exact ⟨⟨hy'.1, (hWUV hyW).2⟩, hyW⟩
  · rintro ⟨⟨hy, _⟩, hyW⟩
    have hy' : y ∈ S ∩ U := he.symm ▸ ⟨hy, (hWUV hyW).1⟩
    exact ⟨hy'.1, hyW⟩

/-- A global bounded semianalytic projection witness implies subanalyticity. -/
theorem HasBoundedSemianalyticProjection.isSubanalytic {S : Set E}
    (hS : HasBoundedSemianalyticProjection S) : IsSubanalytic S := by
  intro x
  exact isSubanalyticAt_of_boundedProjection isOpen_univ (mem_univ x)
    (by simpa only [inter_univ] using hS)

/-- Semianalytic sets in finite-dimensional real normed spaces are subanalytic. -/
theorem IsSemianalytic.isSubanalytic [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSemianalytic S) : IsSubanalytic S := by
  intro x
  obtain ⟨V, hV, hxV, -, hVb, hVs⟩ := exists_bounded_semianalytic_nhds_subset
    (E := E) isOpen_univ (mem_univ x)
  exact isSubanalyticAt_of_boundedProjection hV hxV
    (HasBoundedSemianalyticProjection.of_isSemianalytic (hVb.subset inter_subset_right)
      (hS.inter hVs))

/-- An intersection of two subanalytic sets is subanalytic. -/
theorem IsSubanalytic.inter {S T : Set E} (hS : IsSubanalytic S) (hT : IsSubanalytic T) :
    IsSubanalytic (S ∩ T) := by
  intro x
  obtain ⟨U, hU, hxU, hSU⟩ := (hS x).exists_local_boundedProjection
  obtain ⟨V, hV, hxV, hTV⟩ := (hT x).exists_local_boundedProjection
  refine isSubanalyticAt_of_boundedProjection (hU.inter hV) ⟨hxU, hxV⟩ ?_
  convert hSU.inter hTV using 1
  ext y
  simp only [mem_inter_iff]
  tauto

/-- The preimage of a subanalytic set under an everywhere analytic map
from a finite-dimensional real normed space is subanalytic. -/
theorem IsSubanalytic.preimage [FiniteDimensional ℝ E] {S : Set F}
    (hS : IsSubanalytic S) {f : E → F} (hf : AnalyticOnNhd ℝ f univ) :
    IsSubanalytic (f ⁻¹' S) := by
  intro x
  obtain ⟨U, hU, hxU, hSU⟩ := (hS (f x)).exists_local_boundedProjection
  have hc := continuousOn_univ.mp hf.continuousOn
  obtain ⟨V, hV, hxV, hVU, hVb, hVs⟩ :=
    exists_bounded_semianalytic_nhds_subset (hU.preimage hc) (show x ∈ f ⁻¹' U from hxU)
  refine isSubanalyticAt_of_boundedProjection hV hxV ?_
  convert hSU.preimage_inter hf hVb hVs using 1
  ext y
  exact ⟨fun h ↦ ⟨⟨h.1, hVU h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

/-- Cartesian products of finite-dimensional subanalytic sets are subanalytic. -/
theorem IsSubanalytic.prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {S : Set E} {T : Set F} (hS : IsSubanalytic S) (hT : IsSubanalytic T) :
    IsSubanalytic (S ×ˢ T) :=
  (hS.preimage analyticOnNhd_fst).inter (hT.preimage analyticOnNhd_snd)

/-- A union of two subanalytic sets in a finite-dimensional real normed space is subanalytic. -/
theorem IsSubanalytic.union [FiniteDimensional ℝ E] {S T : Set E}
    (hS : IsSubanalytic S) (hT : IsSubanalytic T) : IsSubanalytic (S ∪ T) := by
  intro x
  obtain ⟨U, hU, hxU, hSU⟩ := (hS x).exists_local_boundedProjection
  obtain ⟨V, hV, hxV, hTV⟩ := (hT x).exists_local_boundedProjection
  obtain ⟨W, hW, hxW, hWUV, hWb, hWs⟩ :=
    exists_bounded_semianalytic_nhds_subset (hU.inter hV) (show x ∈ U ∩ V from ⟨hxU, hxV⟩)
  have hSW : HasBoundedSemianalyticProjection (S ∩ W) := by
    convert hSU.preimage_inter analyticOnNhd_id hWb hWs using 1
    ext y
    exact ⟨fun h ↦ ⟨⟨h.1, (hWUV h.2).1⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hTW : HasBoundedSemianalyticProjection (T ∩ W) := by
    convert hTV.preimage_inter analyticOnNhd_id hWb hWs using 1
    ext y
    exact ⟨fun h ↦ ⟨⟨h.1, (hWUV h.2).2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  exact isSubanalyticAt_of_boundedProjection hW hxW
    (by simpa only [union_inter_distrib_right] using hSW.union hTW)

private theorem boundedProjection_biUnion_finset {ι : Type*} (s : Finset ι) (S : ι → Set E)
    (h : ∀ i ∈ s, HasBoundedSemianalyticProjection (S i)) :
    HasBoundedSemianalyticProjection (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using HasBoundedSemianalyticProjection.of_isSemianalytic
      (isBounded_empty (α := E)) isSemianalytic_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- A subanalytic set with compact closure has one global bounded semianalytic witness. -/
theorem IsSubanalytic.hasBoundedSemianalyticProjection_of_isCompact_closure {S : Set E}
    (hS : IsSubanalytic S) (hcl : IsCompact (closure S)) :
    HasBoundedSemianalyticProjection S := by
  classical
  choose U hU hxU hSU using fun x ↦ (hS x).exists_local_boundedProjection
  obtain ⟨I, hI⟩ := hcl.elim_finite_subcover U hU
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  have he : S = ⋃ i ∈ I, S ∩ U i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxUi⟩ := mem_iUnion₂.mp (hI (subset_closure hx))
      exact mem_iUnion₂.mpr ⟨i, hi, hx, hxUi⟩
    · intro hx
      obtain ⟨_, _, hxS, _⟩ := mem_iUnion₂.mp hx
      exact hxS
  rw [he]
  exact boundedProjection_biUnion_finset I (fun i ↦ S ∩ U i) (fun i _ ↦ hSU i)

/-- The first projection of a subanalytic set with compact closure is subanalytic. -/
theorem IsSubanalytic.image_fst_of_isCompact_closure [FiniteDimensional ℝ F]
    {S : Set (E × F)} (hS : IsSubanalytic S) (hcl : IsCompact (closure S)) :
    IsSubanalytic (Prod.fst '' S) :=
  (hS.hasBoundedSemianalyticProjection_of_isCompact_closure hcl).image_fst.isSubanalytic

/-- The second projection of a subanalytic set with compact closure is subanalytic. -/
theorem IsSubanalytic.image_snd_of_isCompact_closure [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {S : Set (E × F)} (hS : IsSubanalytic S) (hcl : IsCompact (closure S)) :
    IsSubanalytic (Prod.snd '' S) := by
  let U := Prod.swap ⁻¹' S
  have hswap : AnalyticOnNhd ℝ (Prod.swap : F × E → E × F) univ :=
    (analyticOnNhd_snd.prod analyticOnNhd_fst)
  have hu : IsSubanalytic U := hS.preimage hswap
  have hb : IsBounded U := by
    have he : U = Prod.swap '' S := by
      ext p
      exact ⟨fun hp ↦ ⟨p.swap, hp, Prod.swap_swap p⟩,
        by rintro ⟨q, hq, rfl⟩; simpa only [U, mem_preimage, Prod.swap_swap] using hq⟩
    rw [he]
    exact (ContinuousLinearEquiv.prodComm ℝ E F).toContinuousLinearMap.lipschitzWith.isBounded_image
      (hcl.isBounded.subset subset_closure)
  have he : Prod.snd '' S = Prod.fst '' U := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.swap, by simpa only [U, mem_preimage, Prod.swap_swap] using hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.swap, hp, rfl⟩
  rw [he]
  exact hu.image_fst_of_isCompact_closure hb.isCompact_closure

end RealAnalyticGeometry
