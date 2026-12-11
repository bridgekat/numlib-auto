/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearH2Continuity

/-!
# Elman, Silvester and Wathen, Chapter 1: A local criterion for connected bilinear vertex stars

Near a mesh vertex, only its incident cells can occur. Away from the vertex itself, an intersection
between two such cells in a sufficiently small neighborhood is on a shared side with that vertex as
an endpoint. Preconnectedness of a punctured neighborhood then connects the incident cells by shared
sides. This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01.PoissonConvexQuadrilateralMesh

open EuclideanSpace Metric Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "K[" v "]" => quadrilateralOpenCell v

private theorem vertex_eq_endpoint {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
    {a b : Fin 4} (hx : v a ∈ segment ℝ (v b) (v (b + 1))) :
    v a = v b ∨ v a = v (b + 1) := by
  by_cases hb : a = b
  · exact Or.inl (congrArg v hb)
  by_cases hb' : a = b + 1
  · exact Or.inr (congrArg v hb')
  have hn : (triangleJacobian (v b) (v (b + 1)) (v a)).det ≠ 0 := by
    rcases hv with h | h
    · exact (h b a hb hb').ne'
    · exact (h b a hb hb').ne
  obtain ⟨t, _, he⟩ := (segment_eq_image_lineMap ℝ (v b) (v (b + 1))) ▸ hx
  exfalso
  apply hn
  rw [← he, triangleJacobian_det, AffineMap.lineMap_apply_module']
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

private theorem vertex_mem_closedCell (i : I) (a : Fin 4) :
    M.vertex i a ∈ quadrilateralCell (M.vertex i) :=
  quadrilateralEdge_subset_cell _ a (left_mem_segment ℝ _ _)

private theorem vertex_of_mem_incidentCell {x : V} (hx : ∃ (i : I) (a : Fin 4), x = M.vertex i a)
    (j : I) (hj : x ∈ quadrilateralCell (M.vertex j)) : ∃ b, x = M.vertex j b := by
  obtain ⟨i, a, rfl⟩ := hx
  by_cases hij : i = j
  · subst j
    exact ⟨a, rfl⟩
  rcases M.shared_faces hij _ ⟨M.vertex_mem_closedCell i a, hj⟩ with
      ⟨_, b, _, hb⟩ | ⟨c, b, hs, ends⟩
  · exact ⟨b, hb⟩
  · rcases vertex_eq_endpoint (M.strictConvex i) hs with h | h
    · rcases ends with ⟨e, _⟩ | ⟨e, _⟩
      · exact ⟨b, h.trans e⟩
      · exact ⟨b + 1, h.trans e⟩
    · rcases ends with ⟨_, e⟩ | ⟨_, e⟩
      · exact ⟨b + 1, h.trans e⟩
      · exact ⟨b, h.trans e⟩

private theorem exists_ball_for_vertexStar [Finite I] {x : V}
    (hx : ∃ (i : I) (a : Fin 4), x = M.vertex i a) :
    ∃ ε > 0, ∀ ⦃y : V⦄, y ∈ ball x ε → y ≠ x → ∀ ⦃i j : I⦄, i ≠ j →
      y ∈ quadrilateralCell (M.vertex i) → y ∈ quadrilateralCell (M.vertex j) →
      M.VertexSideAdjacent x i j := by
  let C := {i : I // x ∉ quadrilateralCell (M.vertex i)}
  let edge (e : I × Fin 4) := segment ℝ (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1))
  let E := {e : I × Fin 4 // x ∉ edge e}
  let W := {e : I × Fin 4 // x ≠ M.vertex e.1 e.2}
  let bad := (⋃ i : C, quadrilateralCell (M.vertex i.val)) ∪
    (⋃ e : E, edge e.val) ∪ (⋃ e : W, {M.vertex e.val.1 e.val.2})
  have hc : IsClosed (⋃ i : C, quadrilateralCell (M.vertex i.val)) :=
    isClosed_iUnion_of_finite fun i => (compact_quadrilateralCell (M.vertex i.val)).isClosed
  have he : IsClosed (⋃ e : E, edge e.val) :=
    isClosed_iUnion_of_finite fun e =>
      (isCompact_segment (M.vertex e.val.1 e.val.2) (M.vertex e.val.1 (e.val.2 + 1))).isClosed
  have hw : IsClosed (⋃ e : W, {M.vertex e.val.1 e.val.2}) :=
    isClosed_iUnion_of_finite fun _ => isClosed_singleton
  have hbad : IsClosed bad := (hc.union he).union hw
  have hxb : x ∈ badᶜ := by
    intro h
    rcases h with (h | h) | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact i.property hi
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact e.property he
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact e.property he
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hbad.isOpen_compl x hxb
  refine ⟨ε, hε, fun y hy hyx i j hij hi hj => ?_⟩
  have hgood := hball hy
  have hxi : x ∈ quadrilateralCell (M.vertex i) := by
    by_contra hn
    exact hgood (Or.inl (Or.inl (mem_iUnion.2 ⟨⟨i, hn⟩, hi⟩)))
  rcases M.shared_faces hij y ⟨hi, hj⟩ with ⟨a, _, ha, _⟩ | ⟨a, b, hyE, ends⟩
  · have hxa : x ≠ M.vertex i a := fun h => hyx (ha.trans h.symm)
    exact (hgood (Or.inr (mem_iUnion.2 ⟨⟨(i, a), hxa⟩, ha⟩))).elim
  · have hxE : x ∈ edge (i, a) := by
      by_contra hn
      exact hgood (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨(i, a), hn⟩, hyE⟩)))
    obtain ⟨c, hc⟩ := M.vertex_of_mem_incidentCell hx i hxi
    refine ⟨a, b, ⟨hij, ends⟩, ?_⟩
    rw [hc] at hxE ⊢
    exact vertex_eq_endpoint (M.strictConvex i) hxE

private theorem exists_mem_openCell_inter_puncturedBall {x : V} {r : ℝ} (hr : 0 < r)
    (i : I) (hx : x ∈ quadrilateralCell (M.vertex i)) :
    ∃ y ∈ K[M.vertex i], y ∈ ball x r ∧ y ≠ x := by
  let D := K[M.vertex i]
  have hx' : x ∈ closure (D : Set V) :=
    (closure_quadrilateralOpenCell (M.strictConvex i)).symm ▸ hx
  have hsub : (D : Set V) ⊆ closure ((D : Set V) ∩ {x}ᶜ) :=
    (dense_compl_singleton x).open_subset_closure_inter D.isOpen
  have hv := closure_minimal hsub isClosed_closure hx'
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hv r hr
  exact ⟨y, hy.1, mem_ball'.mpr hdist, hy.2⟩

/-- Suppose the physical domain has arbitrarily small preconnected punctured
ball intersections at each mesh vertex. Then the incident cells at every
vertex are connected by whole shared sides. -/
theorem connectedVertexStars_of_local_preconnected [Finite I]
    (hconn : ∀ x : V, (∃ (i : I) (a : Fin 4), x = M.vertex i a) →
      ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧ IsPreconnected (((Ω : Set V) ∩ ball x r) ∩ {x}ᶜ)) :
    M.ConnectedVertexStars := by
  intro x i j hi hj
  classical
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  let A (k : I) := Relation.ReflTransGen (M.VertexSideAdjacent x) i k
  change A j
  by_contra hnj
  obtain ⟨ε, hε, hnear⟩ := M.exists_ball_for_vertexStar ⟨i, a, ha⟩
  obtain ⟨r, hr, hrε, hpre⟩ := hconn x ⟨i, a, ha⟩ ε hε
  let T := ((Ω : Set V) ∩ ball x r) ∩ {x}ᶜ
  let U := ⋃ k : {k // A k}, quadrilateralCell (M.vertex k.val)
  let W := ⋃ k : {k // ¬ A k}, quadrilateralCell (M.vertex k.val)
  have hcover : T ⊆ U ∪ W := by
    intro y hy
    have hy' := subset_closure hy.1.1
    rw [M.closure_eq] at hy'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
    by_cases h : A k
    · exact Or.inl (mem_iUnion.2 ⟨⟨k, h⟩, hk⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨k, h⟩, hk⟩)
  have forbids (y : V) (hy : y ∈ T) (k l : I) (hA : A k) (hn : ¬ A l)
      (hk : y ∈ quadrilateralCell (M.vertex k)) (hl : y ∈ quadrilateralCell (M.vertex l)) :
      False := by
    have hne : k ≠ l := fun e => hn (e ▸ hA)
    exact hn (hA.tail (hnear (ball_subset_ball hrε hy.1.2) hy.2 hne hk hl))
  have hsep : T ∩ (U ∩ W) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy.2.1
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy.2.2
    exact forbids y hy.1 k.val l.val k.property l.property hk hl
  have hu : IsClosed U :=
    isClosed_iUnion_of_finite fun k => (compact_quadrilateralCell (M.vertex k.val)).isClosed
  have hw : IsClosed W :=
    isClosed_iUnion_of_finite fun k => (compact_quadrilateralCell (M.vertex k.val)).isClosed
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre U W hu hw hcover hsep with hU | hW
  · obtain ⟨y, hy, hyr, hyx⟩ := M.exists_mem_openCell_inter_puncturedBall hr j
      (hb.symm ▸ M.vertex_mem_closedCell j b)
    have hyT : y ∈ T := ⟨⟨M.cell_le j hy, hyr⟩, hyx⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hU hyT)
    exact forbids y hyT k.val j k.property hnj hk (interior_subset hy)
  · obtain ⟨y, hy, hyr, hyx⟩ := M.exists_mem_openCell_inter_puncturedBall hr i
      (ha.symm ▸ M.vertex_mem_closedCell i a)
    have hyT : y ∈ T := ⟨⟨M.cell_le i hy, hyr⟩, hyx⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hW hyT)
    exact forbids y hyT i k.val Relation.ReflTransGen.refl k.property (interior_subset hy) hk

end
end ElmanSilvesterWathen.Chapter01.PoissonConvexQuadrilateralMesh
