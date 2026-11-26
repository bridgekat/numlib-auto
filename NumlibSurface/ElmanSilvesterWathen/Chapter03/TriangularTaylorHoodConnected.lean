/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodOverlapGeometry

/-!
# Uniform triangular Taylor–Hood stability on connected planar domains

In a conforming triangulation of a connected open planar domain, every
two cells are joined by whole-edge adjacencies. Otherwise the two
collections of closed cells could meet only at mesh vertices inside the
domain, which cannot separate a planar open ball. Thus the overlapping
three-cell argument applies to triangulations with at least three cells
and a common positive lower angle bound.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} (T : Triangulation D)

private theorem dualAdj_of_sharedVertices {i j : T.elems} (hij : i ≠ j)
    {a b a' b' : Fin 3} (hab : a ≠ b)
    (ha : i.val a = j.val a') (hb : i.val b = j.val b') :
    (stokesTriangleDualGraph T).Adj i j := by
  have hab' : a' ≠ b' := fun h =>
    hab (T.vertex_injective i (ha.trans ((congrArg j.val h).trans hb.symm)))
  obtain ⟨c, hc⟩ := exists_fin3_of_ne hab
  obtain ⟨d, hd⟩ := exists_fin3_of_ne hab'
  refine ⟨c, d, hij.symm, ?_⟩
  rcases hc with ⟨hca, hcb⟩ | ⟨hca, hcb⟩ <;>
    rcases hd with ⟨hda, hdb⟩ | ⟨hda, hdb⟩ <;>
    rw [hca, hda] at ha <;> rw [hcb, hdb] at hb
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact Or.inr ⟨hb, ha⟩
  · exact Or.inl ⟨hb, ha⟩

private theorem puncturedBall_meets_cell {i : T.elems} {x : V} {r : ℝ}
    (hx : x ∈ T.closedK i) (hr : 0 < r) :
    ((Metric.ball x r \ (T.vertices : Set V)) ∩ T.closedK i).Nonempty := by
  rw [← T.closure_K] at hx
  have hn : (Metric.ball x r ∩ T.K i).Nonempty :=
    mem_closure_iff.mp hx _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hd := T.vertices.finite_toSet.countable.dense_compl ℝ
  obtain ⟨y, hy, hyv⟩ := hd.inter_open_nonempty (Metric.ball x r ∩ T.K i)
    (Metric.isOpen_ball.inter (T.isOpen_K i)) hn
  exact ⟨y, ⟨hy.1, hyv⟩, T.K_subset_closedK i hy.2⟩

private theorem cell_nonempty (i : T.elems) : (T.K i).Nonempty := by
  have h : (T.closedK i).Nonempty := ⟨_, T.vertex_mem_closedK i 0⟩
  rw [← T.closure_K] at h
  exact closure_nonempty_iff.mp h

set_option maxHeartbeats 1000000 in
-- The two finite unions are indexed by complementary subtypes of the element type.
/-- The whole-edge dual graph of a finite conforming triangulation of
a connected planar open domain is connected. -/
theorem stokesTriangleDualGraph_connected (hD : IsConnected (D : Set V)) :
    (stokesTriangleDualGraph T).Connected := by
  let G := stokesTriangleDualGraph T
  obtain ⟨x, hx⟩ := hD.nonempty
  obtain ⟨i, _⟩ := mem_iUnion.mp (T.subset_iUnion_closedK hx)
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
  refine ⟨i, fun j => ?_⟩
  by_contra hj
  let A : Set V := ⋃ s : {s : T.elems // G.Reachable i s}, T.closedK s.val
  let B : Set V := ⋃ s : {s : T.elems // ¬ G.Reachable i s}, T.closedK s.val
  have hA : IsClosed A := isClosed_iUnion_of_finite fun s => T.isClosed_closedK s.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun s => T.isClosed_closedK s.val
  have hcover : (D : Set V) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨s, hs⟩ := mem_iUnion.mp (T.subset_iUnion_closedK hz)
    by_cases h : G.Reachable i s
    · exact Or.inl (mem_iUnion.mpr ⟨⟨s, h⟩, hs⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨s, h⟩, hs⟩)
  have hvertices : A ∩ B ⊆ (T.vertices : Set V) := by
    intro z hz
    obtain ⟨s, hs⟩ := mem_iUnion.mp hz.1
    obtain ⟨t, ht⟩ := mem_iUnion.mp hz.2
    have hne : s.val ≠ t.val := fun h => t.property (h ▸ s.property)
    rcases T.conforming' hne hs ht with ⟨a, _, h, _⟩ | ⟨a, b, a', b', hab, ha, hb, _⟩
    · rw [h]
      exact T.vertex_mem_vertices s.val a
    · have he := (dualAdj_of_sharedVertices T hne hab ha hb).reachable
      exact (t.property (s.property.trans he)).elim
  have hAn : ((D : Set V) ∩ A).Nonempty := by
    obtain ⟨z, hz⟩ := cell_nonempty T i
    exact ⟨z, T.K_subset i hz, mem_iUnion.mpr ⟨⟨i, SimpleGraph.Reachable.rfl⟩,
      T.K_subset_closedK i hz⟩⟩
  have hBn : ((D : Set V) ∩ B).Nonempty := by
    obtain ⟨z, hz⟩ := cell_nonempty T j
    exact ⟨z, T.K_subset j hz, mem_iUnion.mpr ⟨⟨j, hj⟩, T.K_subset_closedK j hz⟩⟩
  obtain ⟨z, hz, hzA, hzB⟩ :=
    isPreconnected_closed_iff.mp hD.isPreconnected A B hA hB hcover hAn hBn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds hz)
  let U := Metric.ball z r \ (T.vertices : Set V)
  have hrank : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hU : IsPreconnected U :=
    Metric.isPreconnected_ball_sdiff_countable hrank T.vertices.finite_toSet.countable z hr
  have hUA : (U ∩ A).Nonempty := by
    obtain ⟨s, hs⟩ := mem_iUnion.mp hzA
    obtain ⟨y, hy, hyA⟩ := puncturedBall_meets_cell T hs hr
    exact ⟨y, hy, mem_iUnion.mpr ⟨s, hyA⟩⟩
  have hUB : (U ∩ B).Nonempty := by
    obtain ⟨s, hs⟩ := mem_iUnion.mp hzB
    obtain ⟨y, hy, hyB⟩ := puncturedBall_meets_cell T hs hr
    exact ⟨y, hy, mem_iUnion.mpr ⟨s, hyB⟩⟩
  obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.mp hU A B hA hB
    (sdiff_subset.trans (hball.trans hcover)) hUA hUB
  exact hy.2 (hvertices ⟨hyA, hyB⟩)

/-- **Sections 3.3.3 and 3.4.1** of [elman2014finite].
On any bounded connected planar Lipschitz domain, all conforming
triangulations with at least three cells and a common positive lower
angle bound have a uniform enclosed Taylor–Hood pressure inf–sup bound.
The proof uses overlapping triples and the Fortin test for cell constants. -/
theorem stokesTriangleP2P1_uniformInfSup_overlappingTriples
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ β > 0, ∀ (M : Triangulation D) (hfront : M.FrontierSubsetEdges),
      3 ≤ Fintype.card M.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i)) →
      ∀ p : stokesTriangleP1MeanZero M, β * ‖p‖ ≤
        ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity M hfront).subtypeL‖ := by
  obtain ⟨β, hβ, h⟩ := stokesTriangleP2P1_uniformInfSup_of_edgeConnected hD hb hc hθ hθ'
  exact ⟨β, hβ, fun M hfront => h M hfront (stokesTriangleDualGraph_connected M hc)⟩

end

end ElmanSilvesterWathen.Chapter03
