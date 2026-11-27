/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralCellGreen

/-! # Whole-side incidences of fitted bilinear quadrilateral meshes -/

namespace ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMesh

open Chapter01 Filter MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

/-- An incidence records a cell and one of its four cyclic sides. -/
abbrev Incidence (I : Type*) := I × Fin 4

local notation "A" => Incidence I
local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)

/-- The full physical segment of an incidence. -/
def closedSide (a : A) : Set V := segment ℝ (M.vertex a.1 a.2) (M.vertex a.1 (a.2 + 1))

/-- The physical relative-open side of an incidence. -/
def openSide (a : A) : Set V := openSegment ℝ (M.vertex a.1 a.2) (M.vertex a.1 (a.2 + 1))

/-- Physical arclength on the side, independent of the endpoint ordering. -/
def sideMeasure (a : A) : Measure V := BilinearQuadrilateral.sideMeasure (M.vertex a.1) a.2

/-- The physical outward unit normal of the incident cell on the side. -/
def normal (a : A) : V := BilinearQuadrilateral.sideNormal (M.vertex a.1) a.2

/-- A match is a whole shared side of two distinct cells. -/
def Matches (a b : A) : Prop := M.IsSharedSide a.1 b.1 a.2 b.2

/-- An interior incidence has a whole-side match. -/
def IsInterior (a : A) : Prop := ∃ b, Matches M a b

/-- Matching physical sides is symmetric. -/
theorem matches_symm {a b : A} (h : Matches M a b) : Matches M b a := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁.symm, h₂.symm⟩
  · exact Or.inr ⟨h₂.symm, h₁.symm⟩

/-- Matched incidences are parametrizations of the same full segment. -/
theorem closedSide_eq_of_matches {a b : A} (h : Matches M a b) :
    closedSide M a = closedSide M b :=
  PoissonConvexQuadrilateralMesh.IsSharedSide.segment_eq M h

/-- Matching preserves the relative-open segment. -/
theorem openSide_eq_of_matches {a b : A} (h : Matches M a b) : openSide M a = openSide M b := by
  unfold openSide
  rcases h.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, openSegment_symm]

/-- Matched incidences carry the same physical arclength measure. -/
theorem sideMeasure_eq_of_matches {a b : A} (h : Matches M a b) :
    sideMeasure M a = sideMeasure M b :=
  BilinearQuadrilateral.sideMeasure_eq_of_shared M h

/-- Matched incidences have opposite outward unit normals. -/
theorem normal_eq_neg_of_matches {a b : A} (h : Matches M a b) :
    normal M b = -normal M a :=
  BilinearQuadrilateral.sideNormal_eq_neg_of_shared M h

/-- The outward side normal has unit length. -/
theorem norm_normal (a : A) : ‖normal M a‖ = 1 :=
  BilinearQuadrilateral.norm_sideNormal (M.strictConvex a.1) a.2

/-- The physical open side is nonempty. -/
theorem openSide_nonempty (a : A) : (openSide M a).Nonempty :=
  ⟨_, midpoint_mem_openSegment (𝕜 := ℝ) _ _⟩

/-- The closure of the relative-open side is its full physical segment. -/
theorem closure_openSide (a : A) : closure (openSide M a) = closedSide M a :=
  closure_openSegment (𝕜 := ℝ) _ _

/-- The complete side lies in the closed physical cell. -/
theorem closedSide_subset_closedCell (a : A) :
    closedSide M a ⊆ quadrilateralCell (M.vertex a.1) :=
  quadrilateralEdge_subset_cell _ _

/-- The open side lies in the full physical segment. -/
theorem openSide_subset_closedSide (a : A) : openSide M a ⊆ closedSide M a :=
  openSegment_subset_segment ℝ _ _

private theorem vertex_notMem_openSide (i : I) (a b : Fin 4) :
    M.vertex i b ∉ openSide M (i, a) := by
  intro hx
  by_cases hab : a = b
  · subst b
    have hn : a ≠ a + 3 := by fin_cases a <;> decide
    have he : a + 3 + 1 = a := by fin_cases a <;> decide
    have hm : M.vertex i a ∈ closedSide M (i, a + 3) := by
      change M.vertex i a ∈ segment ℝ (M.vertex i (a + 3)) (M.vertex i (a + 3 + 1))
      rw [he]
      exact right_mem_segment ℝ _ _
    exact Set.disjoint_left.1
      (BilinearQuadrilateral.openSegment_disjoint_otherSegment (M.strictConvex i) hn) hx hm
  · exact Set.disjoint_left.1
      (BilinearQuadrilateral.openSegment_disjoint_otherSegment (M.strictConvex i) hab) hx
      (left_mem_segment ℝ _ _)

/-- A distinct closed cell containing a relative-open point of an incidence
meets the incidence along its whole physical side. -/
theorem exists_match_of_mem_closedCell {a : A} {j : I} {x : V} (hj : a.1 ≠ j)
    (hx : x ∈ openSide M a) (hy : x ∈ quadrilateralCell (M.vertex j)) :
    ∃ b : Fin 4, Matches M a (j, b) := by
  have ha := closedSide_subset_closedCell M a (openSide_subset_closedSide M a hx)
  rcases M.shared_faces hj x ⟨ha, hy⟩ with ⟨b, _, he, _⟩ | ⟨b, c, hs, he⟩
  · exact (vertex_notMem_openSide M a.1 a.2 b (he ▸ hx)).elim
  · have hb : a.2 = b := by
      by_contra hn
      exact Set.disjoint_left.1
        (BilinearQuadrilateral.openSegment_disjoint_otherSegment (M.strictConvex a.1) hn) hx hs
    subst b
    exact ⟨c, hj, he⟩

/-- Common relative-open side points characterize whole-side matching
between distinct cells of the fitted mesh. -/
theorem matches_of_openSide_inter {a b : A} (h : a.1 ≠ b.1)
    (hx : (openSide M a ∩ openSide M b).Nonempty) : Matches M a b := by
  obtain ⟨x, hxa, hxb⟩ := hx
  have hcl := closedSide_subset_closedCell M b (openSide_subset_closedSide M b hxb)
  obtain ⟨c, hm⟩ := exists_match_of_mem_closedCell M h hxa hcl
  have hx' : x ∈ openSide M (b.1, c) := openSide_eq_of_matches M hm ▸ hxa
  have hc : c = b.2 := by
    by_contra hn
    exact Set.disjoint_left.1
      (BilinearQuadrilateral.openSegment_disjoint_otherSegment (M.strictConvex b.1) hn) hx'
      (openSide_subset_closedSide M b hxb)
  have he : (b.1, c) = b := Prod.ext rfl hc
  exact he ▸ hm

/-- A whole shared side has exactly one matching incidence. -/
theorem match_unique {a b c : A} (hab : Matches M a b) (hac : Matches M a c) : b = c := by
  obtain ⟨x, hx⟩ := openSide_nonempty M a
  have hb := openSide_eq_of_matches M hab ▸ hx
  have hc := openSide_eq_of_matches M hac ▸ hx
  have hcell : b.1 = c.1 := by
    by_contra hn
    have hbc := matches_of_openSide_inter M hn ⟨x, hb, hc⟩
    have hi := normal_eq_neg_of_matches M hab
    have hj := normal_eq_neg_of_matches M hac
    have hk := normal_eq_neg_of_matches M hbc
    have he : normal M b = -normal M b := hi.trans (hj.symm.trans hk)
    have hz := congrArg (fun n : V => n + normal M b) he
    change normal M b + normal M b = -normal M b + normal M b at hz
    rw [neg_add_cancel, ← two_smul ℝ] at hz
    have h0 := (smul_eq_zero.1 hz).resolve_left (by norm_num)
    have hnorm := norm_normal M b
    simp [h0] at hnorm
  rcases b with ⟨i, s⟩
  rcases c with ⟨j, t⟩
  change i = j at hcell
  subst j
  have hst : s = t := by
    by_contra hn
    exact Set.disjoint_left.1
      (BilinearQuadrilateral.openSegment_disjoint_otherSegment (M.strictConvex i) hn) hb
      (openSide_subset_closedSide M (i, t) hc)
  exact Prod.ext rfl hst

private theorem exists_other_closedCell [Finite I] {a : A} {x : V}
    (hx : x ∈ openSide M a) (hΩ : x ∈ (Ω : Set V)) :
    ∃ j ≠ a.1, x ∈ quadrilateralCell (M.vertex j) := by
  classical
  by_contra! hn
  let rival := ⋃ j : {j : I // j ≠ a.1}, quadrilateralCell (M.vertex j.val)
  let U := (Ω : Set V) \ rival
  have hopen : IsOpen U :=
    Ω.isOpen.sdiff (isClosed_iUnion_of_finite fun _ => (compact_quadrilateralCell _).isClosed)
  have hxU : x ∈ U := ⟨hΩ, fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hn j.val j.property hj⟩
  have hU : U ⊆ quadrilateralCell (M.vertex a.1) := by
    intro y hy
    have hcl : y ∈ closure (Ω : Set V) := subset_closure hy.1
    rw [M.closure_eq] at hcl
    obtain ⟨j, hj⟩ := mem_iUnion.1 hcl
    by_cases he : j = a.1
    · exact he ▸ hj
    · exact (hy.2 (mem_iUnion.2 ⟨⟨j, he⟩, hj⟩)).elim
  have hK : x ∈ (K[a.1] : Set V) := interior_maximal hU hopen hxU
  have hf := BilinearQuadrilateral.segment_subset_cellFrontier (M.strictConvex a.1) a.2
    (openSide_subset_closedSide M a hx)
  exact ((K[a.1]).isOpen.frontier_eq ▸ hf).2 hK

/-- A side meeting the domain has a matching incidence in the finite fitted mesh. -/
theorem isInterior_of_intersects_domain [Finite I] {a : A}
    (h : (openSide M a ∩ (Ω : Set V)).Nonempty) : IsInterior M a := by
  obtain ⟨x, hx, hΩ⟩ := h
  obtain ⟨j, hj, hy⟩ := exists_other_closedCell M hx hΩ
  obtain ⟨b, hb⟩ := exists_match_of_mem_closedCell M hj.symm hx hy
  exact ⟨(j, b), hb⟩

/-- In a regular-open domain, every matched side has its relative interior in the domain. -/
theorem openSide_subset_domain_of_isInterior
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {a : A} (ha : IsInterior M a) : openSide M a ⊆ Ω := by
  obtain ⟨b, hb⟩ := ha
  exact (M.sharedOpenSidesInDomain_of_interior_closure hreg) hb

/-- Exterior slots of a finite regular-open mesh are exactly the whole sides on its frontier. -/
theorem not_isInterior_iff_closedSide_subset_frontier [Finite I]
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (a : A) :
    ¬IsInterior M a ↔ closedSide M a ⊆ frontier (Ω : Set V) := by
  constructor
  · intro h
    rw [← closure_openSide]
    apply closure_minimal _ isClosed_frontier
    intro x hx
    rw [Ω.isOpen.frontier_eq]
    refine ⟨?_, fun hΩ => h (isInterior_of_intersects_domain M ⟨x, hx, hΩ⟩)⟩
    apply closure_mono (M.cell_le a.1)
    rw [closure_quadrilateralOpenCell (M.strictConvex a.1)]
    exact closedSide_subset_closedCell M a (openSide_subset_closedSide M a hx)
  · intro h ha
    obtain ⟨x, hx⟩ := openSide_nonempty M a
    have hf := h (openSide_subset_closedSide M a hx)
    exact (Ω.isOpen.frontier_eq ▸ hf).2 (openSide_subset_domain_of_isInterior M hreg ha hx)

/-- The partner crosses a whole shared side and fixes every unmatched incidence. -/
def partner (a : A) : A := by
  classical
  exact if h : IsInterior M a then h.choose else a

/-- An unmatched slot is fixed. -/
theorem partner_of_not_isInterior {a : A} (ha : ¬IsInterior M a) : partner M a = a := by
  rw [partner, dite_eq_right ha]

/-- A matched slot pairs with its whole-side neighbor. -/
theorem partner_matches {a : A} (ha : IsInterior M a) : Matches M a (partner M a) := by
  rw [partner, dite_eq_left ha]
  exact ha.choose_spec

/-- The side partner is an involution. -/
theorem partner_involutive : Function.Involutive (partner M) := by
  intro a
  by_cases ha : IsInterior M a
  · have hb : IsInterior M (partner M a) := ⟨a, matches_symm M (partner_matches M ha)⟩
    exact match_unique M (partner_matches M hb) (matches_symm M (partner_matches M ha))
  · rw [partner_of_not_isInterior M ha, partner_of_not_isInterior M ha]

/-- Partnering preserves physical arclength. -/
theorem sideMeasure_partner (a : A) : sideMeasure M (partner M a) = sideMeasure M a := by
  by_cases h : IsInterior M a
  · exact (sideMeasure_eq_of_matches M (partner_matches M h)).symm
  · rw [partner_of_not_isInterior M h]

/-- The inward and outward pair uses opposite cell normals. -/
theorem normal_partner {a : A} (ha : IsInterior M a) :
    normal M (partner M a) = -normal M a :=
  normal_eq_neg_of_matches M (partner_matches M ha)

/-- The fixed partner incidences are exactly the exterior sides of a finite regular-open mesh. -/
theorem partner_eq_self_iff_closedSide_subset_frontier [Finite I]
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (a : A) :
    partner M a = a ↔ closedSide M a ⊆ frontier (Ω : Set V) := by
  rw [← not_isInterior_iff_closedSide_subset_frontier M hreg]
  refine ⟨fun he ha => ?_, partner_of_not_isInterior M⟩
  exact (partner_matches M ha).1 (congrArg Prod.fst he).symm

end

end ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMesh
