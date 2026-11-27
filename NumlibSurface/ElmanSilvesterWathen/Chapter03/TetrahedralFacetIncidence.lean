/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralCellBoundary

/-! # Physical facet incidences of a finite affine tetrahedral mesh -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Filter MeasureTheory Set TopologicalSpace

/-- A tetrahedral facet incidence is a cell and the index of the opposite vertex. -/
abbrev StokesTetrahedronFacetIncidence (I : Type*) := I × Fin 4

namespace StokesTetrahedronFacetIncidence

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

local notation "A" => StokesTetrahedronFacetIncidence I
local notation "K[" a "]" => closure (M.partition.cell a.1 : Set V)

/-- The relative interior of the incidence's physical facet. -/
def openFace (a : A) : Set V := stokesTetrahedronOpenFace M a.1 a.2

/-- The entire closed physical facet of the incidence. -/
def closedFace (a : A) : Set V :=
  poissonTetrahedronFace (M.linear a.1) (M.origin a.1) (Finset.univ.erase a.2)

/-- A facet incidence is interior if its relative interior meets the open domain. -/
def IsInterior (a : A) : Prop := (openFace M a ∩ (Ω : Set V)).Nonempty

/-- Distinct cells match at two facet slots when their relative interiors intersect. -/
def Matches (a b : A) : Prop := a.1 ≠ b.1 ∧ (openFace M a ∩ openFace M b).Nonempty

/-- The matching relation is symmetric. -/
theorem matches_symm {a b : A} (h : Matches M a b) : Matches M b a :=
  ⟨h.1.symm, (inter_comm _ _) ▸ h.2⟩

/-- Matched slots give the entire intersection of the two closed cells,
the same relative interior and area measure, and opposite outward normals. -/
theorem matches_geometry {a b : A} (h : Matches M a b) :
    K[a] ∩ K[b] = closedFace M a ∧ K[a] ∩ K[b] = closedFace M b ∧
      openFace M a = openFace M b ∧
      stokesTetrahedronFaceMeasure M b.1 b.2 = stokesTetrahedronFaceMeasure M a.1 a.2 ∧
      stokesTetrahedronFaceOutwardNormal M b.1 b.2 =
        -stokesTetrahedronFaceOutwardNormal M a.1 a.2 := by
  obtain ⟨x, hx, hy⟩ := h.2
  exact stokesTetrahedronFacets_match_of_intersects M h.1 hx hy

/-- A facet slot is exterior precisely when its relative interior lies in the domain frontier. -/
theorem not_isInterior_iff_subset_frontier (a : A) :
    ¬IsInterior M a ↔ openFace M a ⊆ frontier (Ω : Set V) := by
  constructor
  · intro ha x hx
    rw [Ω.isOpen.frontier_eq]
    exact ⟨closure_mono (M.cell_le a.1)
      (stokesTetrahedronOpenFace_subset_closure M a.1 a.2 hx),
      fun hΩ => ha ⟨x, hx, hΩ⟩⟩
  · rintro ha ⟨x, hx, hΩ⟩
    exact (Ω.isOpen.frontier_eq ▸ ha hx).2 hΩ

/-- If a relative-open facet meets the domain, its entire relative interior lies in the domain. -/
theorem openFace_subset_domain [Finite I] {a : A} (ha : IsInterior M a) :
    openFace M a ⊆ (Ω : Set V) := by
  obtain ⟨F, hleft, hslot⟩ :=
    StokesTetrahedronInteriorFace.exists_of_openFace_intersects M a.1 a.2 ha
  change stokesTetrahedronOpenFace M a.1 a.2 ⊆ (Ω : Set V)
  rw [← hleft, ← hslot]
  exact F.interior

/-- Every interior incidence has exactly one matching slot across the physical facet. -/
theorem existsUnique_match [Finite I] (a : A) (ha : IsInterior M a) :
    ∃! b, Matches M a b := by
  obtain ⟨F, hleft, hslot⟩ :=
    StokesTetrahedronInteriorFace.exists_of_openFace_intersects M a.1 a.2 ha
  have hl : (F.left, F.leftOpposite) = a := Prod.ext hleft hslot
  rw [← hl] at ha ⊢
  obtain ⟨x, hx, _⟩ := ha
  have hrx : x ∈ stokesTetrahedronOpenFace M F.right F.rightOpposite := by
    rw [← F.openFace_eq]
    exact hx
  refine ⟨(F.right, F.rightOpposite), ⟨F.distinct, ⟨x, hx, hrx⟩⟩, ?_⟩
  rintro ⟨j, s⟩ ⟨hj, y, hy, hz⟩
  have hjr : j = F.right := by
    by_contra hn
    exact Set.disjoint_left.1 (F.only_incident j hj.symm hn) hy
      (stokesTetrahedronOpenFace_subset_closure M j s hz)
  subst j
  have hsr : s = F.rightOpposite := by
    by_contra hn
    have hry : y ∈ stokesTetrahedronOpenFace M F.right F.rightOpposite := by
      rw [← F.openFace_eq]
      exact hy
    exact Set.disjoint_left.1 (stokesTetrahedronOpenFace_disjoint M F.right hn) hz hry
  exact Prod.ext rfl hsr

/-- The facet partner crosses an interior facet and fixes each exterior incidence. -/
def partner [Finite I] (a : A) : A := by
  classical
  exact if ha : IsInterior M a then (existsUnique_match M a ha).exists.choose else a

/-- On an exterior incidence the partner is the same slot. -/
theorem partner_of_not_isInterior [Finite I] {a : A} (ha : ¬IsInterior M a) :
    partner M a = a := by
  rw [partner, dite_eq_right ha]

/-- On an interior incidence the partner is the unique physical match. -/
theorem partner_matches [Finite I] {a : A} (ha : IsInterior M a) :
    Matches M a (partner M a) := by
  rw [partner, dite_eq_left ha]
  exact (existsUnique_match M a ha).exists.choose_spec

/-- Any matching slot of an interior incidence is its partner. -/
theorem eq_partner_of_matches [Finite I] {a b : A} (ha : IsInterior M a) (h : Matches M a b) :
    b = partner M a :=
  (existsUnique_match M a ha).unique h (partner_matches M ha)

/-- An interior partner is interior as it has the same physical relative-open face. -/
theorem partner_isInterior [Finite I] {a : A} (ha : IsInterior M a) :
    IsInterior M (partner M a) := by
  unfold IsInterior at ha ⊢
  rw [← (matches_geometry M (partner_matches M ha)).2.2.1]
  exact ha

/-- The partner map is an involution on all facet incidences of the finite mesh. -/
theorem partner_involutive [Finite I] : Function.Involutive (partner M) := by
  intro a
  by_cases ha : IsInterior M a
  · exact (eq_partner_of_matches M (partner_isInterior M ha)
      (matches_symm M (partner_matches M ha))).symm
  · rw [partner_of_not_isInterior M ha, partner_of_not_isInterior M ha]

/-- The fixed points are exactly the exterior incidences. -/
theorem partner_eq_self_iff [Finite I] (a : A) : partner M a = a ↔ ¬IsInterior M a := by
  refine ⟨fun he ha => ?_, partner_of_not_isInterior M⟩
  exact (partner_matches M ha).1 (congrArg Prod.fst he).symm

/-- A fixed partner is exactly a slot whose relative interior is in the physical frontier. -/
theorem partner_eq_self_iff_subset_frontier [Finite I] (a : A) :
    partner M a = a ↔ openFace M a ⊆ frontier (Ω : Set V) :=
  (partner_eq_self_iff M a).trans (not_isInterior_iff_subset_frontier M a)

/-- The whole physical facet of an interior slot is the intersection of the paired closed cells. -/
theorem closedFace_eq_inter_partner [Finite I] {a : A} (ha : IsInterior M a) :
    closedFace M a = K[a] ∩ K[partner M a] :=
  (matches_geometry M (partner_matches M ha)).1.symm

/-- The partner preserves the whole closed physical facet. -/
theorem closedFace_partner [Finite I] (a : A) :
    closedFace M (partner M a) = closedFace M a := by
  by_cases ha : IsInterior M a
  · obtain ⟨h₁, h₂, _, _, _⟩ := matches_geometry M (partner_matches M ha)
    exact h₂.symm.trans h₁
  · rw [partner_of_not_isInterior M ha]

/-- The two partners carry the same physical area measure. -/
theorem faceMeasure_partner [Finite I] (a : A) :
    stokesTetrahedronFaceMeasure M (partner M a).1 (partner M a).2 =
      stokesTetrahedronFaceMeasure M a.1 a.2 := by
  by_cases ha : IsInterior M a
  · exact (matches_geometry M (partner_matches M ha)).2.2.2.1
  · rw [partner_of_not_isInterior M ha]

/-- The paired physical facet normals have opposite orientations. -/
theorem faceNormal_partner [Finite I] {a : A} (ha : IsInterior M a) :
    stokesTetrahedronFaceOutwardNormal M (partner M a).1 (partner M a).2 =
      -stokesTetrahedronFaceOutwardNormal M a.1 a.2 :=
  (matches_geometry M (partner_matches M ha)).2.2.2.2

/-- The two actual cell boundary normals oppose almost everywhere on the common facet. -/
theorem ae_cellBoundaryNormal_partner [Finite I] {a : A} (ha : IsInterior M a) :
    ∀ᵐ x ∂stokesTetrahedronFaceMeasure M a.1 a.2,
      (stokesTetrahedronCellBoundaryData M (partner M a).1).ν x =
        -(stokesTetrahedronCellBoundaryData M a.1).ν x := by
  have hP := stokesTetrahedronCellBoundaryData_normal_ae_eq M (partner M a).1 (partner M a).2
  rw [faceMeasure_partner M a] at hP
  filter_upwards [hP, stokesTetrahedronCellBoundaryData_normal_ae_eq M a.1 a.2] with x hp hx
  change _ = stokesTetrahedronFaceOutwardNormal M (partner M a).1 (partner M a).2 at hp
  change _ = stokesTetrahedronFaceOutwardNormal M a.1 a.2 at hx
  rw [hp, hx, faceNormal_partner M ha]

end

end StokesTetrahedronFacetIncidence
end ElmanSilvesterWathen.Chapter03
