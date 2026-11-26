/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarUniformAveraging

/-!
# Physical quadratic edge tests for tetrahedral Taylor–Hood

A free midpoint specifies the same unordered physical edge in every
incident cell. A midpoint coefficient formed from the pressure difference
and the edge chord is therefore independent of cell ordering. This
coefficient produces a homogeneous conforming, unenriched quadratic test.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 3
local notation "H₀" => SobolevEuclideanZero 3 1 2
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "K(" i ")" => (M.partition.cell i : Set V)
local notation "F(" i ", " s ")" => poissonTetrahedronFace (M.linear i) (M.origin i) s
local notation "N₂" => M.freeNodes (p2Node (d := 3))
local notation "β(" i ", " a ")" => stokesTetrahedronPhysicalBarycentric M i a

/-- The physical quadratic nodal point indexed by a local vertex or edge. -/
def stokesTetrahedronP2Node (i : I) (a : P2Index 3) : V :=
  M.linear i (WithLp.toLp 2 (p2Node a)) + M.origin i

local notation "node(" i ", " a ")" => stokesTetrahedronP2Node M i a

private theorem node_injective (i : I) : Function.Injective (stokesTetrahedronP2Node M i) := by
  intro a b h
  have hn : p2Node a = p2Node b :=
    WithLp.toLp_injective 2 ((M.linear i).injective (add_right_cancel h))
  by_contra hne
  have he := (p2_isNodal 3).eval_of_ne a b hne
  rw [← hn, (p2_isNodal 3).eval_self] at he
  exact one_ne_zero he

private theorem node_mem_closure (i : I) (a : P2Index 3) : node(i, a) ∈ closure K(i) := by
  apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
  rw [stokesTetrahedronP2Node, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (p2Node_mem a)

private theorem node_mem_face_iff (i : I) (s : Finset (Fin 4)) (a : P2Index 3) :
    node(i, a) ∈ F(i, s) ↔ nodeSupport a ⊆ s := by
  change (fun k => (M.linear i).symm (node(i, a) - M.origin i) k) ∈ referenceFace s ↔ _
  rw [stokesTetrahedronP2Node, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact p2Node_mem_face_iff s a

private theorem vertex_injective (i : I) : Function.Injective
    (poissonTetrahedronVertex (M.linear i) (M.origin i)) := by
  intro r s h
  exact Sum.inl.inj (node_injective M i (show node(i, Sum.inl r) = node(i, Sum.inl s) from h))

/-- The reference edge determined by two distinct local vertex indices. -/
def stokesTetrahedronEdgeOf (a b : Fin 4) (h : a ≠ b) : Edge 3 :=
  ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair h⟩⟩

/-- A local quadratic edge node is exactly the midpoint of its physical endpoints. -/
theorem stokesTetrahedronP2Node_edge_eq (i : I) (e : Edge 3) {a b : Fin 4}
    (hab : a ≠ b) (he : e.val = {a, b}) :
    node(i, Sum.inr e) = (1 / 2 : ℝ) • (v(i, a) + v(i, b)) := by
  unfold stokesTetrahedronP2Node
  rw [p2Node_edge_eq_midpoint e hab he]
  simp only [poissonTetrahedronVertex, WithLp.toLp_smul, WithLp.toLp_add, map_smul, map_add]
  module

/-- The unordered pair of physical vertices of a quadratic midpoint. -/
def stokesTetrahedronEdgeVertices (i : I) (e : Edge 3) : Finset V :=
  e.val.image (poissonTetrahedronVertex (M.linear i) (M.origin i))

/-- Two cells that use the same quadratic midpoint assign it the same
physical endpoint pair. In particular the node cannot be a vertex on one cell. -/
theorem stokesTetrahedronP2Node_edge_match {i j : I} {e : Edge 3} {b : P2Index 3}
    (h : node(i, Sum.inr e) = node(j, b)) :
    ∃ f : Edge 3, b = Sum.inr f ∧
      stokesTetrahedronEdgeVertices M i e = stokesTetrahedronEdgeVertices M j f := by
  classical
  obtain ⟨s, t, hst, hvertices⟩ := M.shared_faces i j
  have hface : node(i, Sum.inr e) ∈ F(i, s) := hst ▸
    (show node(i, Sum.inr e) ∈ closure K(i) ∩ closure K(j) from
      ⟨node_mem_closure M i _, h.symm ▸ node_mem_closure M j b⟩)
  have hsub : e.val ⊆ s := (node_mem_face_iff M i s _).1 hface
  obtain ⟨a₀, a₁, ha, he⟩ := Finset.card_eq_two.mp e.card
  have hm (a : Fin 4) (ha' : a ∈ e.val) : ∃ b ∈ t, v(j, b) = v(i, a) := by
    have hh : v(i, a) ∈ (fun a => v(i, a)) '' (s : Set (Fin 4)) := ⟨a, hsub ha', rfl⟩
    rw [hvertices] at hh
    exact hh
  obtain ⟨b₀, _, h₀⟩ := hm a₀ (by simp [he])
  obtain ⟨b₁, _, h₁⟩ := hm a₁ (by simp [he])
  have hb : b₀ ≠ b₁ := fun heq => ha (vertex_injective M i (by rw [← h₀, ← h₁, heq]))
  let f := stokesTetrahedronEdgeOf b₀ b₁ hb
  have hmid : node(i, Sum.inr e) = node(j, Sum.inr f) := by
    rw [stokesTetrahedronP2Node_edge_eq M i e ha he,
      stokesTetrahedronP2Node_edge_eq M j f hb rfl, h₀, h₁]
  refine ⟨f, node_injective M j (h.symm.trans hmid), ?_⟩
  simp [stokesTetrahedronEdgeVertices, he, f, stokesTetrahedronEdgeOf, h₀, h₁]

/-- An edge whose endpoint is inside the domain has a free physical midpoint. -/
theorem stokesTetrahedron_midpoint_free_of_interior_vertex (i : I) (a b : Fin 4)
    (hab : a ≠ b) (hₐ : v(i, a) ∈ (Ω : Set V)) :
    node(i, Sum.inr (stokesTetrahedronEdgeOf a b hab)) ∈ N₂ := by
  classical
  let e := stokesTetrahedronEdgeOf a b hab
  refine ⟨⟨(i, Sum.inr e), rfl⟩, ?_⟩
  intro hfront
  obtain ⟨j, s, hs, hsub⟩ := M.boundary_faces _ hfront
  obtain ⟨t, r, htr, hvert⟩ := M.shared_faces i j
  have hxj : node(i, Sum.inr e) ∈ closure K(j) := by
    apply (mem_poissonAffineTetrahedron_closure (M.linear j) (M.origin j) _).2
    exact poissonTetrahedronReferencePoint_mem_closure hs.1
  have hxt : node(i, Sum.inr e) ∈ F(i, t) := htr ▸
    (show node(i, Sum.inr e) ∈ closure K(i) ∩ closure K(j) from
      ⟨node_mem_closure M i _, hxj⟩)
  have hst : e.val ⊆ t := (node_mem_face_iff M i t _).1 hxt
  have hm (k : Fin 4) (hk : k ∈ e.val) : ∃ l ∈ r, v(j, l) = v(i, k) := by
    have ht : v(i, k) ∈ (fun l => v(i, l)) '' (t : Set (Fin 4)) := ⟨k, hst hk, rfl⟩
    rw [hvert] at ht
    exact ht
  obtain ⟨c, _, hc⟩ := hm a (by simp [e, stokesTetrahedronEdgeOf])
  obtain ⟨d, _, hd⟩ := hm b (by simp [e, stokesTetrahedronEdgeOf])
  have hcd : c ≠ d := fun heq => hab (vertex_injective M i (by rw [← hc, ← hd, heq]))
  let f := stokesTetrahedronEdgeOf c d hcd
  have hmid : node(i, Sum.inr e) = node(j, Sum.inr f) := by
    rw [stokesTetrahedronP2Node_edge_eq M i e hab rfl,
      stokesTetrahedronP2Node_edge_eq M j f hcd rfl, hc, hd]
  have hf : f.val ⊆ s := (node_mem_face_iff M j s (Sum.inr f)).1 (hmid ▸ hs)
  have hc' : v(j, c) ∈ F(j, s) := (node_mem_face_iff M j s (Sum.inl c)).2
    (Finset.singleton_subset_iff.2 (hf (by simp [f, stokesTetrahedronEdgeOf])))
  exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen)
    (hsub hc') (hc.symm ▸ hₐ)

/-- The chord test coefficient uses the product of the nodal pressure
difference and the chord. Its symmetric formula uses the physical midpoint. -/
def stokesTetrahedronEdgeCoefficient (p : V → ℝ) (i : I) (e : Edge 3) : V :=
  ∑ x ∈ stokesTetrahedronEdgeVertices M i e,
    (2 * p x) • (x - node(i, Sum.inr e))

/-- The unordered coefficient is the oriented chord times the pressure
difference in either ordering. -/
theorem stokesTetrahedronEdgeCoefficient_eq (p : V → ℝ) (i : I) (e : Edge 3)
    {a b : Fin 4} (hab : a ≠ b) (he : e.val = {a, b}) :
    stokesTetrahedronEdgeCoefficient M p i e =
      (p (v(i, b)) - p (v(i, a))) • (v(i, b) - v(i, a)) := by
  classical
  have hne := (vertex_injective M i).ne hab
  unfold stokesTetrahedronEdgeCoefficient stokesTetrahedronEdgeVertices
  rw [he, Finset.image_insert, Finset.image_singleton, Finset.sum_pair hne,
    stokesTetrahedronP2Node_edge_eq M i e hab he]
  module

private abbrev MidpointRepresentations (x : V) :=
  {a : I × Edge 3 // node(a.1, Sum.inr a.2) = x}

/-- Global vector data of the chord test at a quadratic node. Vertex
coefficients are zero. The homogeneous expansion discards boundary nodes. -/
def stokesTetrahedronChordData (p : V → ℝ) (x : V) : V := by
  classical
  exact if h : Nonempty (MidpointRepresentations M x) then
    stokesTetrahedronEdgeCoefficient M p h.some.val.1 h.some.val.2
  else 0

/-- The global coefficient agrees with the local physical edge coefficient. -/
theorem stokesTetrahedronChordData_midpoint (p : V → ℝ) (i : I) (e : Edge 3) :
    stokesTetrahedronChordData M p (node(i, Sum.inr e)) =
      stokesTetrahedronEdgeCoefficient M p i e := by
  classical
  have h : Nonempty (MidpointRepresentations M (node(i, Sum.inr e))) := ⟨⟨⟨i, e⟩, rfl⟩⟩
  rw [stokesTetrahedronChordData, dite_eq_left h]
  obtain ⟨f, hf, he⟩ := stokesTetrahedronP2Node_edge_match M h.some.property
  have hf' : e = f := Sum.inr.inj hf
  subst f
  unfold stokesTetrahedronEdgeCoefficient
  rw [he, h.some.property]

/-- A physical vertex has zero coefficient in the chord test. -/
theorem stokesTetrahedronChordData_vertex (p : V → ℝ) (i : I) (a : Fin 4) :
    stokesTetrahedronChordData M p (node(i, Sum.inl a)) = 0 := by
  classical
  unfold stokesTetrahedronChordData
  apply dite_eq_right
  rintro ⟨⟨⟨j, e⟩, h⟩⟩
  obtain ⟨_, hf, _⟩ := stokesTetrahedronP2Node_edge_match M h
  cases hf

end
end ElmanSilvesterWathen.Chapter03
