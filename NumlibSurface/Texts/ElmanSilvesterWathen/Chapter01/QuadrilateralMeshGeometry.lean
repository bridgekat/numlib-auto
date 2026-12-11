/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.QuadrilateralMappedShapes
import Numlib.FiniteElement.Conforming.AffineCellPartition

/-!
# Elman, Silvester and Wathen, Chapter 1: Fitted bilinear quadrilateral mesh geometry

Each cell is the interior of a strictly convex bilinear square image. Its frontier consists of
straight physical sides, which supply the affine faces needed for first-order Sobolev gluing. This
material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation ContinuousLinearMap EuclideanSpace Filter Matrix MeasureTheory Metric Set
open SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Gradient Topology

noncomputable section

local notation "V" => FlowSpace 2

private theorem quadrilateralReferenceCell_interior_of_strict {x : V}
    (h : ∀ j, x j ∈ Ioo (-1 : ℝ) 1) : x ∈ interior quadrilateralReferenceCell := by
  let U : Set V := ⋂ j : Fin 2, (EuclideanSpace.proj j : V →L[ℝ] ℝ) ⁻¹' Ioo (-1 : ℝ) 1
  have ho : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_Ioo.preimage (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous
  have hs : U ⊆ quadrilateralReferenceCell := by
    intro a ha j
    exact ⟨(mem_iInter.mp ha j).1.le, (mem_iInter.mp ha j).2.le⟩
  exact interior_maximal hs ho (mem_iInter.mpr h)

/-- The four cyclic side parametrizations in reference coordinates. -/
theorem quadrilateralReferenceEdgePoint_coords (i : Fin 4) (t : ℝ) (j : Fin 2) :
    (affineEdgePoint (quadrilateralReferenceVertex i)
      (quadrilateralReferenceVertex (i + 1)) t : V) j =
        (![![t, -1], ![1, t], ![-t, 1], ![-1, -t]] i : Fin 2 → ℝ) j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [affineEdgePoint, quadrilateralReferenceVertex, quadrilateralVertexIndex, q1Axis,
      AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] <;> ring

private theorem quadrilateralReferenceCell_edge_of_not_interior {x : V}
    (hx : x ∈ quadrilateralReferenceCell) (hN : x ∉ interior quadrilateralReferenceCell) :
    ∃ i : Fin 4, ∃ t ∈ Icc (-1 : ℝ) 1,
      x = affineEdgePoint (quadrilateralReferenceVertex i)
        (quadrilateralReferenceVertex (i + 1)) t := by
  have h0 := hx 0
  have h1 := hx 1
  have hEnd : x 1 = -1 ∨ x 0 = 1 ∨ x 1 = 1 ∨ x 0 = -1 := by
    by_contra hn
    push Not at hn
    exact hN (quadrilateralReferenceCell_interior_of_strict (fun j => by
      fin_cases j
      · exact ⟨lt_of_le_of_ne h0.1 (Ne.symm hn.2.2.2), lt_of_le_of_ne h0.2 hn.2.1⟩
      · exact ⟨lt_of_le_of_ne h1.1 (Ne.symm hn.1), lt_of_le_of_ne h1.2 hn.2.2.1⟩))
  rcases hEnd with hb | hr | ht | hl
  · refine ⟨0, x 0, h0, ?_⟩
    ext j
    rw [quadrilateralReferenceEdgePoint_coords]
    fin_cases j <;> simp [hb]
  · refine ⟨1, x 1, h1, ?_⟩
    ext j
    rw [quadrilateralReferenceEdgePoint_coords]
    fin_cases j <;> simp [hr]
  · refine ⟨2, -x 0, ⟨by linarith [h0.2], by linarith [h0.1]⟩, ?_⟩
    ext j
    rw [quadrilateralReferenceEdgePoint_coords]
    fin_cases j <;> simp [ht]
  · refine ⟨3, -x 1, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
    ext j
    rw [quadrilateralReferenceEdgePoint_coords]
    fin_cases j <;> simp [hl]

/-- The cell frontier is covered by its four straight sides. -/
theorem quadrilateralOpenCell_frontier_subset_edges {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) :
    frontier (quadrilateralOpenCell v : Set V) ⊆ ⋃ i : Fin 4, segment ℝ (v i) (v (i + 1)) := by
  intro y hy
  rw [frontier, closure_quadrilateralOpenCell hv,
    (quadrilateralOpenCell v).isOpen.interior_eq] at hy
  obtain ⟨x, hx, rfl⟩ := hy.1
  obtain ⟨i, t, ht, rfl⟩ := quadrilateralReferenceCell_edge_of_not_interior hx
    (fun h => hy.2 (quadrilateralElementMap_mem_interior hv h))
  rw [quadrilateralElementMap_affineEdgePoint]
  exact mem_iUnion.2 ⟨i, affineEdgePoint_image (v i) (v (i + 1)) ▸ ⟨t, ht, rfl⟩⟩

/-- Fitted face-to-face mesh of strictly convex bilinear quadrilaterals.
Each shared edge may occur with the same or opposite cyclic orientation. -/
structure PoissonConvexQuadrilateralMesh (Ω : Opens V) (I : Type*) where
  vertex : I → Fin 4 → V
  strictConvex : ∀ i, IsCyclicStrictConvexQuadrilateral (vertex i)
  cell_le : ∀ i, quadrilateralOpenCell (vertex i) ≤ Ω
  closure_eq : closure (Ω : Set V) = ⋃ i, quadrilateralCell (vertex i)
  cell_disjoint : Pairwise fun i j =>
    Disjoint (quadrilateralOpenCell (vertex i) : Set V)
      (quadrilateralOpenCell (vertex j) : Set V)
  shared_faces : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ quadrilateralCell (vertex i) ∩ quadrilateralCell (vertex j),
    (∃ a b : Fin 4, x = vertex i a ∧ x = vertex j b) ∨
    (∃ a b : Fin 4, x ∈ segment ℝ (vertex i a) (vertex i (a + 1)) ∧
      ((vertex i a = vertex j b ∧ vertex i (a + 1) = vertex j (b + 1)) ∨
       (vertex i a = vertex j (b + 1) ∧ vertex i (a + 1) = vertex j b)))
  boundary_faces : ∀ x ∈ frontier (Ω : Set V), ∃ (i : I) (a : Fin 4),
    x ∈ segment ℝ (vertex i a) (vertex i (a + 1)) ∧
      segment ℝ (vertex i a) (vertex i (a + 1)) ⊆ frontier (Ω : Set V)

namespace PoissonConvexQuadrilateralMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

private def edgeLine (e : I × Fin 4) : AffineSubspace ℝ V :=
  affineSpan ℝ (Set.range (![M.vertex e.1 e.2, M.vertex e.1 (e.2 + 1)] : Fin 2 → V))

/-- The quadrilateral mesh is an affine-sided partition of the physical domain. -/
def partition [Finite I] : AffineCellPartition Ω I (I × Fin 4) where
  cell i := quadrilateralOpenCell (M.vertex i)
  face := M.edgeLine
  cell_le := M.cell_le
  closure_eq := by
    simpa only [closure_quadrilateralOpenCell (M.strictConvex _)] using M.closure_eq
  cell_disjoint := M.cell_disjoint
  bounded := by
    apply Bornology.IsBounded.subset ?_ (@subset_closure _ _ (Ω : Set V))
    rw [M.closure_eq]
    exact (isCompact_iUnion fun i => compact_quadrilateralCell (M.vertex i)).isBounded
  face_proper e :=
    affineSpan_range_ne_top_of_card_le_finrank ℝ (by simp [finrank_euclideanSpace]) _
  cell_frontier_subset i x hx := by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (quadrilateralOpenCell_frontier_subset_edges
      (M.strictConvex i) hx)
    refine mem_iUnion.2 ⟨(i, a), ?_⟩
    let pts : Fin 2 → V := ![M.vertex i a, M.vertex i (a + 1)]
    change x ∈ (affineSpan ℝ (range pts) : Set V)
    exact (AffineSubspace.convex _).segment_subset
      (subset_affineSpan ℝ (range pts) ⟨0, rfl⟩)
      (subset_affineSpan ℝ (range pts) ⟨1, rfl⟩) ha

end PoissonConvexQuadrilateralMesh

end
end ElmanSilvesterWathen.Chapter01
