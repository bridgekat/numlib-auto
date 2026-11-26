/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodFacetPatches

/-!
# Free-midpoint paths in physical facet patches

Every vertex of the central tetrahedron must be connected to its other
vertices by free edges furnished by cells in the patch. The physical
vertex carrier has at most twenty elements. Two distinct whole facets
with locally connected neighboring cells are sufficient at a central cell.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I) [Fintype I]
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "P(" i ")" => stokesTetrahedronFacetPatch M i

/-- The finite physical vertex set of all cells in the target patch. -/
def stokesTetrahedronFacetPatchVertices (i : I) : Finset V := by
  classical
  exact (P(i)).biUnion fun j =>
    Finset.univ.image (poissonTetrahedronVertex (M.linear j) (M.origin j))

/-- The vertices of a cell in the patch belong to this physical carrier. -/
theorem stokesTetrahedronFacetPatchVertices_mem {i j : I} (hj : j ∈ P(i)) (a : Fin 4) :
    v(j, a) ∈ stokesTetrahedronFacetPatchVertices M i := by
  classical
  unfold stokesTetrahedronFacetPatchVertices
  exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩

/-- Every patch has at most four vertices per cell, and at most twenty overall. -/
theorem stokesTetrahedronFacetPatchVertices_card_le (i : I) :
    (stokesTetrahedronFacetPatchVertices M i).card ≤ 20 := by
  classical
  unfold stokesTetrahedronFacetPatchVertices
  calc
    _ ≤ ∑ j ∈ P(i), (Finset.univ.image
        (poissonTetrahedronVertex (M.linear j) (M.origin j))).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ P(i), 4 := by
      apply Finset.sum_le_sum
      intro j _
      simpa using (Finset.card_image_le (s := Finset.univ)
        (f := poissonTetrahedronVertex (M.linear j) (M.origin j)))
    _ = (P(i)).card * 4 := by simp
    _ ≤ _ := Nat.mul_le_mul_right 4 (stokesTetrahedronFacetPatch_card_le M i)

/-- Physical vertices in the one-ring facet patch indexed by the central cell. -/
abbrev StokesTetrahedronFacetPatchVertex (i : I) :=
  {x // x ∈ stokesTetrahedronFacetPatchVertices M i}

local notation "PV(" i ")" => StokesTetrahedronFacetPatchVertex M i

/-- The physical vertex of a specified member of the patch. -/
def stokesTetrahedronFacetPatchVertexOf {i j : I} (hj : j ∈ P(i)) (a : Fin 4) : PV(i) :=
  ⟨v(j, a), stokesTetrahedronFacetPatchVertices_mem M hj a⟩

/-- Each central cell has its four distinguished physical vertices in the patch. -/
def stokesTetrahedronFacetPatchCenterVertex (i : I) (a : Fin 4) : PV(i) :=
  stokesTetrahedronFacetPatchVertexOf M ((mem_stokesTetrahedronFacetPatch M).2 (Or.inl rfl)) a

private theorem edgeOf_comm (a b : Fin 4) (h : a ≠ b) :
    stokesTetrahedronEdgeOf a b h = stokesTetrahedronEdgeOf b a h.symm :=
  Subtype.ext (Finset.pair_comm _ _)

/-- Edges of the physical patch graph come from the free midpoint slots
of its member cells. Vertices common to two cells have one physical identity. -/
def stokesTetrahedronFacetPatchFreeEdgeGraph (i : I) : SimpleGraph (PV(i)) where
  Adj x y := x ≠ y ∧ ∃ j ∈ P(i), ∃ (a b : Fin 4) (ha : a ≠ b),
    stokesTetrahedronEdgeOf a b ha ∈ stokesTetrahedronFreeEdges M j ∧
    v(j, a) = x.val ∧ v(j, b) = y.val
  symm := ⟨fun _ _ ⟨hne, j, hj, a, b, hab, hm, hx, hy⟩ =>
    ⟨hne.symm, j, hj, b, a, hab.symm, edgeOf_comm a b hab ▸ hm, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

local notation "PG(" i ")" => stokesTetrahedronFacetPatchFreeEdgeGraph M i
local notation "cv(" i ", " a ")" => stokesTetrahedronFacetPatchCenterVertex M i a

omit [Fintype I] in
private theorem vertex_ne {j : I} {a b : Fin 4} (h : a ≠ b) : v(j, a) ≠ v(j, b) := by
  intro he
  have hh := stokesTetrahedronBarycentricDerivative_vertex_sub M j a a b
  rw [he, sub_self, map_zero] at hh
  simp [h] at hh

/-- Every member cell's local free-edge graph maps to the one-ring physical
patch graph by mapping local indices to physical vertices. -/
def stokesTetrahedronFacetPatchLocalGraphHom {i j : I} (hj : j ∈ P(i)) :
    stokesTetrahedronFreeEdgeGraph M j →g PG(i) where
  toFun := stokesTetrahedronFacetPatchVertexOf M hj
  map_rel' := by
    intro a b h
    obtain ⟨hne, he⟩ := h
    exact ⟨fun hh => vertex_ne M hne (congrArg Subtype.val hh), j, hj, a, b, hne, he, rfl, rfl⟩

/-- The four vertices of a cell are joined by free midpoint edges in its
closed facet patch. Other vertices may be used on the connecting paths. -/
def StokesTetrahedronFacetPatchEdgeConnected : Prop :=
  ∀ i (a b : Fin 4), (PG(i)).Reachable (cv(i, a)) (cv(i, b))

/-- The previous per-cell free-edge connectedness condition implies the
one-ring facet patch condition. -/
theorem stokesTetrahedronFacetPatchEdgeConnected_of_cell
    (h : StokesTetrahedronFreeEdgeConnected M) :
    StokesTetrahedronFacetPatchEdgeConnected M := by
  intro i a b
  exact (h i a b).map (stokesTetrahedronFacetPatchLocalGraphHom M
    ((mem_stokesTetrahedronFacetPatch M).2 (Or.inl rfl)))

private theorem patch_reachable_of_neighbor (F : StokesTetrahedronInteriorFace M)
    (hR : (stokesTetrahedronFreeEdgeGraph M F.right).Preconnected)
    {a b : Fin 4} (ha : a ≠ F.leftOpposite) (hb : b ≠ F.leftOpposite) :
    (PG(F.left)).Reachable (cv(F.left, a)) (cv(F.left, b)) := by
  have hj : F.right ∈ P(F.left) := (mem_stokesTetrahedronFacetPatch M).2
    (Or.inr ⟨F, Or.inl ⟨rfl, rfl⟩⟩)
  let α : (Finset.erase (Finset.univ : Finset (Fin 4)) F.leftOpposite : Type) :=
    ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩⟩
  let β : (Finset.erase (Finset.univ : Finset (Fin 4)) F.leftOpposite : Type) :=
    ⟨b, Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩⟩
  let H := stokesTetrahedronFacetPatchLocalGraphHom M hj
  have hα : H (F.vertexEquiv α).val = cv(F.left, a) := Subtype.ext (F.vertex_eq α).symm
  have hβ : H (F.vertexEquiv β).val = cv(F.left, b) := Subtype.ext (F.vertex_eq β).symm
  exact hα ▸ hβ ▸ (hR _ _).map H

/-- Two different whole facets with connected neighbor graphs suffice at
a central cell, since their vertex triples cover it and intersect. -/
theorem stokesTetrahedronFacetPatchEdgeConnected_of_two_facets
    (h : ∀ i, (stokesTetrahedronFreeEdgeGraph M i).Preconnected ∨
      ∃ F G : StokesTetrahedronInteriorFace M, F.left = i ∧ G.left = i ∧
        F.leftOpposite ≠ G.leftOpposite ∧
        (stokesTetrahedronFreeEdgeGraph M F.right).Preconnected ∧
        (stokesTetrahedronFreeEdgeGraph M G.right).Preconnected) :
    StokesTetrahedronFacetPatchEdgeConnected M := by
  intro i a b
  rcases h i with he | ⟨F, G, hF, hG, hne, hRF, hRG⟩
  · exact (he a b).map (stokesTetrahedronFacetPatchLocalGraphHom M
      ((mem_stokesTetrahedronFacetPatch M).2 (Or.inl rfl)))
  have hex : ∀ r s : Fin 4, ∃ t : Fin 4, t ≠ r ∧ t ≠ s := by decide
  obtain ⟨t, htF, htG⟩ := hex F.leftOpposite G.leftOpposite
  have hh (r : Fin 4) : (PG(i)).Reachable (cv(i, r)) (cv(i, t)) := by
    by_cases hr : r = F.leftOpposite
    · exact hG ▸ patch_reachable_of_neighbor M G hRG (hr ▸ hne) htG
    · exact hF ▸ patch_reachable_of_neighbor M F hRF hr htF
  exact (hh a).trans (hh b).symm

/-- A purely geometric sufficient condition allows each cell to have an
interior vertex or to meet two neighbors with interior vertices across
different whole interior facets. -/
theorem stokesTetrahedronFacetPatchEdgeConnected_of_interior_vertices
    (h : ∀ i, (∃ a : Fin 4, v(i, a) ∈ (Ω : Set V)) ∨
      ∃ F G : StokesTetrahedronInteriorFace M, F.left = i ∧ G.left = i ∧
        F.leftOpposite ≠ G.leftOpposite ∧
        (∃ a : Fin 4, v(F.right, a) ∈ (Ω : Set V)) ∧
        (∃ a : Fin 4, v(G.right, a) ∈ (Ω : Set V))) :
    StokesTetrahedronFacetPatchEdgeConnected M := by
  apply stokesTetrahedronFacetPatchEdgeConnected_of_two_facets M
  intro i
  rcases h i with hI | ⟨F, G, hF, hG, hne, hRF, hRG⟩
  · exact Or.inl (stokesTetrahedronFreeEdgeGraph_preconnected_of_interior_vertex M i hI)
  · exact Or.inr ⟨F, G, hF, hG, hne,
      stokesTetrahedronFreeEdgeGraph_preconnected_of_interior_vertex M F.right hRF,
      stokesTetrahedronFreeEdgeGraph_preconnected_of_interior_vertex M G.right hRG⟩

end
end ElmanSilvesterWathen.Chapter03
