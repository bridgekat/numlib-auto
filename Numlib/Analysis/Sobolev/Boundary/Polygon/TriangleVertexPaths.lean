/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Numlib.Analysis.Sobolev.Boundary.Polygon.RegularOpenTriangulation
import Numlib.Analysis.Sobolev.Extension.LipschitzStarShapedCover

/-!
# Shared-edge paths through a vertex of a planar triangulation

Nearby triangles that meet off the vertex intersect on a whole shared edge
through it. A preconnected subset of a sufficiently small punctured ball
connects the incident triangles if it contains all domain points in a smaller
punctured ball. Planar Lipschitz domains admit such subsets at every mesh vertex.
The frontier of a regular-open fitted domain gives a boundary edge at each
frontier vertex.
-/

open EuclideanSpace Metric Set TopologicalSpace

namespace Triangulation

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {D : Opens V} (M : Triangulation D)

/-- The triangles having the physical point as a vertex. -/
abbrev VertexStar (x : V) := {K : M.elems // x ∈ range K.val}

/-- Two triangles in a vertex star are adjacent when they share a whole edge
through the common vertex. -/
def vertexStarGraph (x : V) : SimpleGraph (M.VertexStar x) where
  Adj K L := ∃ a b : Fin 3, M.IsPartner K.val a L.val b ∧
    (x = K.val.val a ∨ x = K.val.val (a + 1))
  symm := ⟨by
    intro K L
    rintro ⟨a, b, h, hx⟩
    refine ⟨b, a, h.symm, ?_⟩
    rcases h.2 with h | h
    · exact hx.imp (·.trans h.1) (·.trans h.2)
    · exact (hx.imp (·.trans h.1) (·.trans h.2)).symm⟩
  loopless := ⟨by
    intro K
    rintro ⟨a, b, h, _⟩
    exact h.1 rfl⟩

/-- Graph adjacency is witnessed by partner incidences and a common endpoint. -/
theorem vertexStarGraph_adj_iff {x : V} {K L : M.VertexStar x} :
    (M.vertexStarGraph x).Adj K L ↔ ∃ a b : Fin 3, M.IsPartner K.val a L.val b ∧
      (x = K.val.val a ∨ x = K.val.val (a + 1)) :=
  Iff.rfl

/-- Every pair of triangles incident to a vertex can be joined by whole shared
edges through that vertex. -/
def ConnectedVertexStars : Prop :=
  ∀ (x : V) (K L : M.VertexStar x), (M.vertexStarGraph x).Reachable K L

private theorem eq_succ_or_eq_succ_of_ne {a b : Fin 3} (h : a ≠ b) :
    b = a + 1 ∨ a = b + 1 := by
  revert h
  exact (by decide : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1) a b

private theorem vertex_eq_endpoint_of_mem_segment (K : M.elems) (a i : Fin 3)
    (hx : K.val i ∈ segment ℝ (K.val a) (K.val (a + 1))) :
    K.val i = K.val a ∨ K.val i = K.val (a + 1) := by
  obtain ⟨t, ht₀, ht₁, h⟩ := mem_segment_iff'.mp hx
  rcases ht₀.eq_or_lt with h₀ | h₀
  · subst t
    left
    simpa using h
  rcases ht₁.eq_or_lt with h₁ | h₁
  · subst t
    right
    simpa using h
  have ho := mem_openSegment_iff'.mpr ⟨t, h₀, h₁, h⟩
  have hn := ne_vertex_of_mem_openSegment (M.li_rot K a) ho (i - a)
  rw [← M.vertex_eq_vecCons_rot K a i] at hn
  exact (hn rfl).elim

/-- A mesh vertex in a closed triangle must be one of its vertices. -/
theorem mem_range_of_mem_vertices_of_mem_closedK {x : V} (hx : x ∈ M.vertices)
    {K : M.elems} (hK : x ∈ M.closedK K) : x ∈ range K.val := by
  obtain ⟨L, i, hi⟩ := M.exists_vertex_of_mem_vertices hx
  by_cases hLK : L = K
  · exact ⟨i, hLK ▸ hi⟩
  have hL : x ∈ M.closedK L := hi ▸ M.vertex_mem_closedK L i
  rcases M.conforming' hLK hL hK with ⟨a, b, ha, hab⟩ | ⟨a, b, c, d, hab, hac, hbd, hs⟩
  · exact ⟨b, (ha.trans hab).symm⟩
  rcases eq_succ_or_eq_succ_of_ne hab with h | h
  · subst b
    rcases M.vertex_eq_endpoint_of_mem_segment L a i (hi.symm ▸ hs) with hl | hr
    · exact ⟨c, hac.symm.trans (hl.symm.trans hi)⟩
    · exact ⟨d, hbd.symm.trans (hr.symm.trans hi)⟩
  · subst a
    rw [segment_symm] at hs
    rcases M.vertex_eq_endpoint_of_mem_segment L b i (hi.symm ▸ hs) with hl | hr
    · exact ⟨d, hbd.symm.trans (hl.symm.trans hi)⟩
    · exact ⟨c, hac.symm.trans (hr.symm.trans hi)⟩

/-- Each frontier vertex of a regular-open fitted domain is an endpoint of a
boundary edge. -/
theorem exists_boundaryEdge_at_vertex
    (hreg : interior (closure (D : Set V)) = (D : Set V)) {x : V}
    (hx : x ∈ M.vertices) (hxF : x ∈ frontier (D : Set V)) :
    ∃ (K : M.VertexStar x) (a : Fin 3), M.IsBoundaryEdge K.val a ∧
      (x = K.val.val a ∨ x = K.val.val (a + 1)) := by
  rw [M.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg] at hxF
  obtain ⟨⟨K, a⟩, ha, hseg⟩ := mem_iUnion₂.mp hxF
  have hr := M.mem_range_of_mem_vertices_of_mem_closedK hx (M.segment_subset_closedK K a _ hseg)
  obtain ⟨i, hi⟩ := (show x ∈ range K.val from hr)
  exact ⟨⟨K, hr⟩, a, M.mem_boundaryEdges.mp ha,
    hi ▸ M.vertex_eq_endpoint_of_mem_segment K a i (hi.symm ▸ hseg)⟩

private theorem exists_ball_for_vertexStar {x : V} (hx : x ∈ M.vertices) :
    ∃ ε > 0, ∀ ⦃y : V⦄, y ∈ ball x ε →
      (∀ K : M.elems, y ∈ M.closedK K → x ∈ range K.val) ∧
      (∀ (K : M.elems) (a : Fin 3), y ∈ segment ℝ (K.val a) (K.val (a + 1)) →
        x ∈ segment ℝ (K.val a) (K.val (a + 1))) ∧
      (y ∈ M.vertices → y = x) := by
  let edge (e : M.elems × Fin 3) := segment ℝ (e.1.val e.2) (e.1.val (e.2 + 1))
  let C := {K : M.elems // x ∉ M.closedK K}
  let E := {e : M.elems × Fin 3 // x ∉ edge e}
  let W := {y : M.vertices // y.val ≠ x}
  let bad := (⋃ K : C, M.closedK K.val) ∪ (⋃ e : E, edge e.val) ∪ (⋃ y : W, {y.val.val})
  have hclosed : IsClosed bad :=
    ((isClosed_iUnion_of_finite fun K : C => M.isClosed_closedK K.val).union
      (isClosed_iUnion_of_finite fun _ : E => (isCompact_segment _ _).isClosed)).union
      (isClosed_iUnion_of_finite fun _ : W => isClosed_singleton)
  have hxb : x ∉ bad := by
    rintro ((h | h) | h)
    · obtain ⟨K, hK⟩ := mem_iUnion.mp h
      exact K.property hK
    · obtain ⟨e, he⟩ := mem_iUnion.mp h
      exact e.property he
    · obtain ⟨y, hy⟩ := mem_iUnion.mp h
      exact y.property (mem_singleton_iff.mp hy).symm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hxb
  refine ⟨ε, hε, fun y hy => ⟨fun K hK => ?_, fun K a he => ?_, fun hw => ?_⟩⟩
  · apply M.mem_range_of_mem_vertices_of_mem_closedK hx
    by_contra hn
    exact hball hy (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨K, hn⟩, hK⟩)))
  · by_contra hn
    exact hball hy (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨(K, a), hn⟩, he⟩)))
  · by_contra hn
    exact hball hy (Or.inr (mem_iUnion.mpr ⟨⟨⟨y, hw⟩, hn⟩, rfl⟩))

private theorem vertexStarGraph_adj_of_mem_segment {x : V} {K L : M.VertexStar x}
    {a c d : Fin 3} (hKL : K.val ≠ L.val) (h₁ : K.val.val a = L.val.val c)
    (h₂ : K.val.val (a + 1) = L.val.val d)
    (hx : x ∈ segment ℝ (K.val.val a) (K.val.val (a + 1))) :
    (M.vertexStarGraph x).Adj K L := by
  have hcd : c ≠ d := fun e => M.vertex_ne_vertex_add_one K.val a (h₁.trans (e ▸ h₂.symm))
  obtain ⟨i, hi⟩ := K.property
  have hends := hi ▸ M.vertex_eq_endpoint_of_mem_segment K.val a i (hi.symm ▸ hx)
  rcases eq_succ_or_eq_succ_of_ne hcd with h | h
  · exact ⟨a, c, ⟨hKL.symm, Or.inl ⟨h₁, h.symm ▸ h₂⟩⟩, hends⟩
  · exact ⟨a, d, ⟨hKL.symm, Or.inr ⟨h.symm ▸ h₁, h₂⟩⟩, hends⟩

private theorem vertexStarGraph_adj_of_near_inter {x y : V} {K L : M.VertexStar x}
    (hKL : K ≠ L) (hy : y ∈ M.closedK K.val) (hy' : y ∈ M.closedK L.val)
    (hvertex : y ∉ M.vertices)
    (hedge : ∀ a : Fin 3, y ∈ segment ℝ (K.val.val a) (K.val.val (a + 1)) →
      x ∈ segment ℝ (K.val.val a) (K.val.val (a + 1))) :
    (M.vertexStarGraph x).Adj K L := by
  have hne : K.val ≠ L.val := fun e => hKL (Subtype.ext e)
  rcases M.conforming' hne hy hy' with ⟨a, _, ha, _⟩ | ⟨a, b, c, d, hab, hc, hd, hs⟩
  · exact (hvertex (ha.symm ▸ M.vertex_mem_vertices K.val a)).elim
  · rcases eq_succ_or_eq_succ_of_ne hab with h | h
    · subst b
      exact M.vertexStarGraph_adj_of_mem_segment hne hc hd (hedge a hs)
    · subst a
      rw [segment_symm] at hs
      exact M.vertexStarGraph_adj_of_mem_segment hne hd hc (hedge b hs)

private theorem exists_openCell_point_near_vertex {x : V} {r : ℝ} (hr : 0 < r)
    (K : M.VertexStar x) :
    ∃ y ∈ M.K K.val, y ∈ ball x r ∧ y ≠ x := by
  obtain ⟨i, hi⟩ := K.property
  have hx : x ∈ closure (M.K K.val) := by
    rw [M.closure_K]
    exact Set.mem_of_eq_of_mem hi.symm (M.vertex_mem_closedK K.val i)
  have hsub : M.K K.val ⊆ closure (M.K K.val ∩ {x}ᶜ) :=
    (dense_compl_singleton x).open_subset_closure_inter (M.isOpen_K K.val)
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (closure_minimal hsub isClosed_closure hx) r hr
  exact ⟨y, hy.1, mem_ball'.mpr hd, hy.2⟩

/-- Vertex stars are connected by shared edges if, at each vertex, every punctured ball admits
a preconnected subset of its intersection with the domain that contains the intersection of the
domain with a smaller punctured ball. -/
theorem connectedVertexStars_of_local_preconnected_subset
    (hconn : ∀ x ∈ M.vertices, ∀ ε > 0, ∃ δ > 0, ∃ T : Set V,
      IsPreconnected T ∧ ((D : Set V) ∩ ball x δ) \ {x} ⊆ T ∧
        T ⊆ ((D : Set V) ∩ ball x ε) \ {x}) :
    M.ConnectedVertexStars := by
  intro x K L
  classical
  obtain ⟨i, hi⟩ := K.property
  have hx : x ∈ M.vertices := hi ▸ M.vertex_mem_vertices K.val i
  obtain ⟨ε, hε, hnear⟩ := M.exists_ball_for_vertexStar hx
  obtain ⟨δ, hδ, T, hpre, hsmall, hlarge⟩ := hconn x hx ε hε
  by_contra hnL
  let A (J : M.VertexStar x) := (M.vertexStarGraph x).Reachable K J
  let U := ⋃ J : {J : M.VertexStar x // A J}, M.closedK J.val.val
  let W := ⋃ J : {J : M.VertexStar x // ¬ A J}, M.closedK J.val.val
  have hcover : T ⊆ U ∪ W := by
    intro y hy
    have hy' := hlarge hy
    obtain ⟨J, hJ⟩ := mem_iUnion.mp (M.subset_iUnion_closedK hy'.1.1)
    let J' : M.VertexStar x := ⟨J, (hnear hy'.1.2).1 J hJ⟩
    by_cases h : A J'
    · exact Or.inl (mem_iUnion.mpr ⟨⟨J', h⟩, hJ⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨J', h⟩, hJ⟩)
  have hsep : T ∩ (U ∩ W) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨J, hJ⟩ := mem_iUnion.mp hy.2.1
    obtain ⟨Q, hQ⟩ := mem_iUnion.mp hy.2.2
    have hne : J.val ≠ Q.val := fun e => Q.property (e ▸ J.property)
    have hy' := hlarge hy.1
    have hlocal := hnear hy'.1.2
    have hvertex : y ∉ M.vertices := fun hv => hy'.2 (mem_singleton_iff.mpr (hlocal.2.2 hv))
    have he := M.vertexStarGraph_adj_of_near_inter hne hJ hQ hvertex (hlocal.2.1 J.val.val)
    exact Q.property (J.property.trans he.reachable)
  have hU : IsClosed U := isClosed_iUnion_of_finite fun J => M.isClosed_closedK J.val.val
  have hW : IsClosed W := isClosed_iUnion_of_finite fun J => M.isClosed_closedK J.val.val
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre U W hU hW hcover hsep with h | h
  · obtain ⟨y, hy, hball, hyx⟩ := M.exists_openCell_point_near_vertex hδ L
    have hyT : y ∈ T := hsmall ⟨⟨M.K_subset L.val hy, hball⟩, mem_compl_singleton_iff.mpr hyx⟩
    have hyW : y ∈ W := mem_iUnion.mpr ⟨⟨L, hnL⟩, M.K_subset_closedK L.val hy⟩
    exact (eq_empty_iff_forall_notMem.mp hsep y) ⟨hyT, h hyT, hyW⟩
  · obtain ⟨y, hy, hball, hyx⟩ := M.exists_openCell_point_near_vertex hδ K
    have hyT : y ∈ T := hsmall ⟨⟨M.K_subset K.val hy, hball⟩, mem_compl_singleton_iff.mpr hyx⟩
    have hyU : y ∈ U :=
      mem_iUnion.mpr ⟨⟨K, SimpleGraph.Reachable.refl K⟩, M.K_subset_closedK K.val hy⟩
    exact (eq_empty_iff_forall_notMem.mp hsep y) ⟨hyT, hyU, h hyT⟩

/-- A domain that has arbitrarily small preconnected punctured ball intersections at its mesh
vertices has connected shared-edge vertex stars. -/
theorem connectedVertexStars_of_local_preconnected
    (hconn : ∀ x ∈ M.vertices, ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧
      IsPreconnected (((D : Set V) ∩ ball x r) ∩ {x}ᶜ)) :
    M.ConnectedVertexStars := by
  apply M.connectedVertexStars_of_local_preconnected_subset
  intro x hx ε hε
  obtain ⟨r, hr, hrε, hpre⟩ := hconn x hx ε hε
  exact ⟨r, hr, ((D : Set V) ∩ ball x r) \ {x}, hpre, Subset.rfl,
    fun _ hy => ⟨⟨hy.1.1, ball_subset_ball hrε hy.1.2⟩, hy.2⟩⟩

/-- Every vertex star of a finite conforming triangulation of a planar Lipschitz domain is
connected by shared edges through the vertex. -/
theorem connectedVertexStars_of_isLipschitzDomain
    (hD : IsLipschitzDomain (d := 1) (D : Set V)) : M.ConnectedVertexStars := by
  apply M.connectedVertexStars_of_local_preconnected_subset
  intro x hx ε hε
  by_cases hxD : x ∈ (D : Set V)
  · obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp D.isOpen x hxD
    let δ := min r ε
    have hδ := lt_min hr hε
    have hδD : ball x δ ⊆ (D : Set V) := (ball_subset_ball (min_le_left r ε)).trans hrD
    have hrank : 1 < Module.rank ℝ V := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    refine ⟨δ, hδ, ball x δ \ {x},
      Metric.isPreconnected_ball_sdiff_countable hrank (countable_singleton x) x hδ, ?_, ?_⟩
    · exact fun _ hy => ⟨hy.1.2, hy.2⟩
    · exact fun _ hy => ⟨⟨hδD hy.1, ball_subset_ball (min_le_right r ε) hy.1⟩, hy.2⟩
  · have hxF : x ∈ frontier (D : Set V) := by
      rw [D.isOpen.frontier_eq]
      exact ⟨M.vertices_subset_closure hx, hxD⟩
    obtain ⟨r, hr, hgraph⟩ := hD.isBoundaryOfClass x hxF
    obtain ⟨U, hU, hxU, hUε, c, ρ, hρ, hball, hstar⟩ :=
      hgraph.exists_starShaped_neighborhood_subset_ball D.isOpen hxF hr hε
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x hxU
    have hc : c ∈ ball c ρ := mem_ball_self hρ
    have hpre := ((hstar c hc).isPathConnected (hball hc)).isConnected.isPreconnected
    refine ⟨δ, hδ, (D : Set V) ∩ U, hpre, ?_, ?_⟩
    · exact fun _ hy => ⟨hy.1.1, hδU hy.1.2⟩
    · exact fun _ hy => ⟨⟨hy.1, hUε hy.2⟩, fun h => hxD (mem_singleton_iff.mp h ▸ hy.1)⟩

end Triangulation
