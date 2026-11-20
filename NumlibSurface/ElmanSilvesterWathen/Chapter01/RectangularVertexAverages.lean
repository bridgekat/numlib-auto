/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideMeans

/-!
# Nodal averaging on fitted rectangles

Choose one incident cell for each free vertex and use its volume mean.
Zero nodal data on the essential sides give the homogeneous trace.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

/-- Choose one of the physical cells incident to a vertex for its nodal average. -/
def poissonRectangleAveragingCell (x : M.Vertex) : I := (Classical.choose x.property).1

/-- The cell used for a nodal average contains that vertex among its corners. -/
theorem poissonRectangleAveragingCell_hasVertex (x : M.Vertex) :
    ∃ j : Fin 4, (M.cells (poissonRectangleAveragingCell M x)).vertex j = x.val :=
  ⟨(Classical.choose x.property).2, Classical.choose_spec x.property⟩

/-- At a nonessential vertex use an incident cell mean. Essential vertices
receive zero, so the assembled nodal function satisfies the homogeneous trace. -/
def poissonRectangleAveragingData (sides : Finset (I × Fin 4)) (f : V → ℝ) (x : V) : ℝ := by
  classical
  exact if x ∈ M.essentialSides sides then 0 else
    if hx : x ∈ M.vertexSet then
      poissonRectangleCellMean (M.cells (poissonRectangleAveragingCell M ⟨x, hx⟩)) f
    else 0

/-- At a free vertex the averaging data equal the mean of its chosen cell. -/
theorem poissonRectangleAveragingData_free (sides : Finset (I × Fin 4))
    (f : V → ℝ) (x : M.Vertex) (hx : x.val ∉ M.essentialSides sides) :
    poissonRectangleAveragingData M sides f x.val =
      poissonRectangleCellMean (M.cells (poissonRectangleAveragingCell M x)) f := by
  classical
  rw [poissonRectangleAveragingData, ite_eq_right hx, dite_eq_left x.property]

/-- The conforming nodal quasi-interpolant defined by incident-cell averages. -/
def poissonRectangleAveragingInterpolant (sides : Finset (I × Fin 4)) (f : V → ℝ) : H[Ω] :=
  M.q1Interp (poissonRectangleAveragingData M sides f)

/-- The averaging interpolant satisfies the homogeneous discrete Dirichlet
condition on the selected whole sides. -/
theorem poissonRectangleAveragingInterpolant_mem_testSpace
    {B : BoundaryData Ω} (T : B.TraceFamily) (sides : Finset (I × Fin 4)) (f : V → ℝ) :
    poissonRectangleAveragingInterpolant M sides f ∈ M.q1TestSpace T sides := by
  let d := poissonRectangleAveragingData M sides f
  refine ⟨M.q1Interp_mem d, ?_⟩
  have ha : M.AgreeOnSideVertices sides d 0 := by
    intro e he
    have hs : (M.cells e.1).edge e.2 ⊆ M.essentialSides sides := by
      intro p hp
      unfold PoissonRectangleQ1Mesh.essentialSides
      exact Set.mem_iUnion₂.mpr ⟨e, he, hp⟩
    have hP : (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2) ∈ M.essentialSides sides :=
      hs (left_mem_segment ℝ _ _)
    have hQ : (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2) ∈ M.essentialSides sides :=
      hs (right_mem_segment ℝ _ _)
    constructor
    · simp [d, poissonRectangleAveragingData, hP]
    · simp [d, poissonRectangleAveragingData, hQ]
  change poissonBoundaryTrace T (M.essentialSides sides) (M.q1Interp d) = 0
  rw [M.q1Interp_trace_eq_of_agree T sides ha, show M.q1Interp 0 = 0 from M.q1InterpLinear.map_zero,
    map_zero]

end
end ElmanSilvesterWathen.Chapter01
