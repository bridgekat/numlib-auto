/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics

/-! # The two-square mesh for the midpoint correction counterexample -/

open Approximation EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter01.PoissonMidpointCounterexample

noncomputable section

local notation "V" => FlowSpace 2

/-- The unit squares centred at $(-1/2,0)$ and $(1/2,0)$. -/
def squares (right : Bool) : PoissonRectangle where
  center := WithLp.toLp 2 ![if right then 1 / 2 else -(1 / 2), 0]
  width := 1
  height := 1
  width_pos := by norm_num
  height_pos := by norm_num

private def hull : PoissonRectangle where
  center := 0
  width := 2
  height := 1
  width_pos := by norm_num
  height_pos := by norm_num

/-- The open rectangle covered by the two squares and their interior interface. -/
def domain : Opens V := hull.cell

theorem mem_domain (x : V) :
    x ∈ (domain : Set V) ↔ -1 < x 0 ∧ x 0 < 1 ∧ -(1 / 2) < x 1 ∧ x 1 < 1 / 2 := by
  change x ∈ (hull.cell : Set V) ↔ _
  rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
  norm_num [hull]

theorem domain_convex : Convex ℝ (domain : Set V) := hull.convex_cell

private theorem domain_regular : interior (closure (domain : Set V)) = domain :=
  hull.regularOpen_cell

private theorem mem_hull_closure (x : V) :
    x ∈ closure (domain : Set V) ↔
      -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -(1 / 2) ≤ x 1 ∧ x 1 ≤ 1 / 2 := by
  change x ∈ closure (hull.cell : Set V) ↔ _
  rw [hull.mem_closure_cell_iff_coords, Fin.forall_fin_two]
  norm_num [hull, PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Icc]
  tauto

private theorem mem_left_closure (x : V) :
    x ∈ closure ((squares false).cell : Set V) ↔
      -1 ≤ x 0 ∧ x 0 ≤ 0 ∧ -(1 / 2) ≤ x 1 ∧ x 1 ≤ 1 / 2 := by
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two]
  norm_num [squares, PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Icc]
  tauto

private theorem mem_right_closure (x : V) :
    x ∈ closure ((squares true).cell : Set V) ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ -(1 / 2) ≤ x 1 ∧ x 1 ≤ 1 / 2 := by
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two]
  norm_num [squares, PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Icc]
  tauto

private theorem fitted :
    interior (⋃ i, closure ((squares i).cell : Set V)) = (domain : Set V) := by
  have hu : (⋃ i, closure ((squares i).cell : Set V)) = closure (domain : Set V) := by
    ext x
    simp only [mem_iUnion, Bool.exists_bool, mem_left_closure, mem_right_closure, mem_hull_closure]
    constructor
    · rintro (⟨hx₀, hx₁, hy₀, hy₁⟩ | ⟨hx₀, hx₁, hy₀, hy₁⟩)
      · exact ⟨hx₀, hx₁.trans (by norm_num), hy₀, hy₁⟩
      · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx₀, hx₁, hy₀, hy₁⟩
    · rintro ⟨hx₀, hx₁, hy₀, hy₁⟩
      rcases le_total (x 0) 0 with hx | hx
      · exact Or.inl ⟨hx₀, hx, hy₀, hy₁⟩
      · exact Or.inr ⟨hx, hx₁, hy₀, hy₁⟩
  rw [hu, domain_regular]

private theorem squares_disjoint :
    Pairwise (fun i j => Disjoint ((squares i).cell : Set V) ((squares j).cell : Set V)) := by
  have h : Disjoint ((squares false).cell : Set V) ((squares true).cell : Set V) := by
    rw [Set.disjoint_left]
    intro x hleft hright
    have hl := ((squares false).mem_cell_iff_coords x).mp hleft 0
    have hr := ((squares true).mem_cell_iff_coords x).mp hright 0
    norm_num [squares, PoissonRectangle.coordLower, PoissonRectangle.coordUpper] at hl hr
    exact (not_lt_of_ge hr.1.le) hl.2
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact h
  · exact h.symm
  · exact (hij rfl).elim

/-- The almost-everywhere partition induced by the two fitted squares. -/
def partition : PoissonRectanglePartition domain Bool :=
  PoissonRectanglePartition.ofFitted squares squares_disjoint fitted

def lower : V := WithLp.toLp 2 ![0, -(1 / 2)]
def upper : V := WithLp.toLp 2 ![0, 1 / 2]

private theorem vertex_coord (i : Bool) (a : Fin 4) (k : Fin 2) :
    (squares i).vertex a k =
      (![![if i then 0 else -1, -(1 / 2)], ![if i then 1 else 0, -(1 / 2)],
        ![if i then 1 else 0, 1 / 2], ![if i then 0 else -1, 1 / 2]] :
        Fin 4 → Fin 2 → ℝ) a k := by
  cases i <;> fin_cases a <;> fin_cases k <;>
    norm_num [squares, PoissonRectangle.vertex, PoissonRectangle.refVertex,
      PoissonRectangle.linearPart_apply, PiLp.add_apply, poissonReferenceTensorNode,
      TensorLagrange.node, quadrilateralVertexIndex, q1Axis]

theorem interface_lineMap (t : ℝ) :
    AffineMap.lineMap lower upper t = (WithLp.toLp 2 ![0, t - 1 / 2] : V) := by
  ext k
  rw [AffineMap.lineMap_apply_module]
  fin_cases k <;> norm_num [lower, upper, PiLp.add_apply, PiLp.smul_apply]
  ring

private theorem left_start : (squares false).vertex (PoissonRectangle.edgeStart 1) = lower := by
  ext k
  rw [vertex_coord]
  fin_cases k <;> norm_num [lower, PoissonRectangle.edgeStart]

private theorem left_end : (squares false).vertex (PoissonRectangle.edgeEnd 1) = upper := by
  ext k
  rw [vertex_coord]
  fin_cases k <;> norm_num [upper, PoissonRectangle.edgeEnd]

private theorem right_start : (squares true).vertex (PoissonRectangle.edgeStart 3) = lower := by
  ext k
  rw [vertex_coord]
  fin_cases k <;> norm_num [lower, PoissonRectangle.edgeStart]

private theorem right_end : (squares true).vertex (PoissonRectangle.edgeEnd 3) = upper := by
  ext k
  rw [vertex_coord]
  fin_cases k <;> norm_num [upper, PoissonRectangle.edgeEnd]

private theorem on_interface {x : V} (hl : x ∈ closure ((squares false).cell : Set V))
    (hr : x ∈ closure ((squares true).cell : Set V)) : x ∈ segment ℝ lower upper := by
  have l := (mem_left_closure x).mp hl
  have r := (mem_right_closure x).mp hr
  have hx : x 0 = 0 := le_antisymm l.2.1 r.1
  rw [segment_eq_image_lineMap]
  refine ⟨x 1 + 1 / 2, ⟨by linarith [l.2.2.1], by linarith [l.2.2.2]⟩, ?_⟩
  rw [interface_lineMap]
  ext k
  fin_cases k
  · exact hx.symm
  · change x 1 + 1 / 2 - 1 / 2 = x 1
    ring

private theorem faceToFace : partition.FaceToFace := by
  intro i j hij x hi hj
  change x ∈ closure ((squares i).cell : Set V) at hi
  change x ∈ closure ((squares j).cell : Set V) at hj
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact Or.inr ⟨1, 3, left_start.trans right_start.symm, left_end.trans right_end.symm, by
      change x ∈ (squares false).edge 1
      rw [PoissonRectangle.edge, left_start, left_end]
      exact on_interface hi hj⟩
  · exact Or.inr ⟨3, 1, right_start.trans left_start.symm, right_end.trans left_end.symm, by
      change x ∈ (squares true).edge 3
      rw [PoissonRectangle.edge, right_start, right_end]
      exact on_interface hj hi⟩
  · exact (hij rfl).elim

/-- The fitted rectangular mesh with a conforming diagonal refinement. -/
def mesh : PoissonRectangleQ1Mesh domain Bool := partition.diagonalMesh faceToFace

/-- The ownership and triangle incidence of each physical whole side. -/
def refinement : PoissonRectangleSideRefinement mesh :=
  partition.diagonalSideRefinement faceToFace

def leftSide : Bool × Fin 4 := (false, 1)
def rightSide : Bool × Fin 4 := (true, 3)

theorem left_endpoints : poissonRectangleSideEndpoints mesh leftSide = (lower, upper) :=
  Prod.ext left_start left_end

theorem right_endpoints : poissonRectangleSideEndpoints mesh rightSide = (lower, upper) :=
  Prod.ext right_start right_end

theorem interiorEdges : mesh.triangulation.InteriorEdgesSubset :=
  mesh.triangulation.interiorEdgesSubset_of_regularOpen domain_regular

/-- The right incidence is the partner of the left incidence of the interface. -/
theorem left_partner :
    ∃ h : ¬ poissonRectangleIsBoundarySide mesh refinement leftSide,
      poissonRectanglePartner mesh refinement leftSide h = rightSide := by
  rcases poissonRectangleSide_eq_or_partner_of_endpoints mesh refinement leftSide rightSide
    (left_endpoints.trans right_endpoints.symm) with he | ⟨h, he⟩
  · exact (by decide : rightSide ≠ leftSide) he |>.elim
  · exact ⟨h, he.symm⟩

/-- The left incidence is the partner of the right incidence of the interface. -/
theorem right_partner :
    ∃ h : ¬ poissonRectangleIsBoundarySide mesh refinement rightSide,
      poissonRectanglePartner mesh refinement rightSide h = leftSide := by
  rcases poissonRectangleSide_eq_or_partner_of_endpoints mesh refinement rightSide leftSide
    (right_endpoints.trans left_endpoints.symm) with he | ⟨h, he⟩
  · exact (by decide : leftSide ≠ rightSide) he |>.elim
  · exact ⟨h, he.symm⟩

private theorem midpoint_mem_domain_of_interior (e : Bool × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide mesh refinement e) :
    midpoint ℝ (poissonRectangleSideEndpoints mesh e).1
      (poissonRectangleSideEndpoints mesh e).2 ∈ (domain : Set V) := by
  let s := (refinement.side e).val
  have h := interiorEdges s.1 s.2 he
  have hv := midpoint_mem_openSegment (𝕜 := ℝ) (s.1.val s.2) (s.1.val (s.2 + 1))
  rcases refinement.endpoints e with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · change s.1.val s.2 = (poissonRectangleSideEndpoints mesh e).1 at h₀
    change s.1.val (s.2 + 1) = (poissonRectangleSideEndpoints mesh e).2 at h₁
    simpa only [h₀, h₁] using h hv
  · change s.1.val s.2 = (poissonRectangleSideEndpoints mesh e).2 at h₀
    change s.1.val (s.2 + 1) = (poissonRectangleSideEndpoints mesh e).1 at h₁
    simpa only [h₀, h₁, midpoint_comm] using h hv

theorem isBoundarySide_of_ne (e : Bool × Fin 4) (hl : e ≠ leftSide) (hr : e ≠ rightSide) :
    poissonRectangleIsBoundarySide mesh refinement e := by
  by_contra hn
  have h := midpoint_mem_domain_of_interior e hn
  obtain ⟨i, a⟩ := e
  change midpoint ℝ ((squares i).vertex (PoissonRectangle.edgeStart a))
    ((squares i).vertex (PoissonRectangle.edgeEnd a)) ∈ (domain : Set V) at h
  rw [mem_domain] at h
  cases i <;> fin_cases a <;>
    first
    | exact hl rfl
    | exact hr rfl
    | norm_num [midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply,
        vertex_coord, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd] at h

/-- The essential incidence set consists of all exterior sides. -/
def essential : Finset (Bool × Fin 4) := by
  classical
  exact Finset.univ.filter (poissonRectangleIsBoundarySide mesh refinement)

theorem mem_essential (e : Bool × Fin 4) :
    e ∈ essential ↔ poissonRectangleIsBoundarySide mesh refinement e := by
  simp [essential]

/-- The selected whole sides cover the entire Dirichlet boundary. -/
theorem essential_eq_frontier : mesh.essentialSides essential = frontier (domain : Set V) := by
  rw [partition.diagonalMesh_frontier_eq_iUnion_boundarySides faceToFace fitted]
  ext x
  simp only [PoissonRectangleQ1Mesh.essentialSides, mem_iUnion, mem_essential]
  rfl

theorem areBoundarySides : mesh.AreBoundarySides essential :=
  (partition.diagonalMesh_areBoundarySides_iff faceToFace essential).mpr
    (fun e he => (mem_essential e).mp he)

theorem bottom_mem_essential (i : Bool) : (i, 0) ∈ essential :=
  (mem_essential _).mpr (isBoundarySide_of_ne _ (by cases i <;> decide) (by cases i <;> decide))

theorem top_mem_essential (i : Bool) : (i, 2) ∈ essential :=
  (mem_essential _).mpr (isBoundarySide_of_ne _ (by cases i <;> decide) (by cases i <;> decide))

theorem square_vertex_coord (i : Bool) (a : Fin 4) (k : Fin 2) :
    (mesh.cells i).vertex a k =
      (![![if i then 0 else -1, -(1 / 2)], ![if i then 1 else 0, -(1 / 2)],
        ![if i then 1 else 0, 1 / 2], ![if i then 0 else -1, 1 / 2]] :
        Fin 4 → Fin 2 → ℝ) a k :=
  vertex_coord i a k

/-- The sign of the horizontal coordinate on each closed square. -/
theorem square_closure_x (i : Bool) {x : V}
    (hx : x ∈ closure ((mesh.cells i).cell : Set V)) :
    if i then 0 ≤ x 0 else x 0 ≤ 0 := by
  cases i
  · exact ((mem_left_closure x).mp hx).2.1
  · exact ((mem_right_closure x).mp hx).1

/-- Both rectangles have unit aspect ratio and longest side length one. -/
theorem square_shape (i : Bool) : (mesh.cells i).aspect = 1 ∧ (mesh.cells i).size = 1 := by
  change (squares i).aspect = 1 ∧ (squares i).size = 1
  norm_num [squares, PoissonRectangle.aspect, PoissonRectangle.size]

end
end ElmanSilvesterWathen.Chapter01.PoissonMidpointCounterexample
