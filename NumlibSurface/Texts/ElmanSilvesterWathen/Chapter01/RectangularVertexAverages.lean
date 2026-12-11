/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideMeans

/-!
# Elman, Silvester and Wathen, Chapter 1: Nodal averaging on fitted rectangles

Choose one incident cell for each free vertex and use its volume mean. Zero nodal data on the
essential sides give the homogeneous trace. This material accompanies Chapter 1 of
[elman2014finite].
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

variable (R : PoissonRectangleSideRefinement M)

/-- A free vertex's mean differs from the current cell mean by the
derivative bounds along any fitted side chain to its averaging cell. -/
theorem poissonRectangleAveragingData_free_error_le (sides : Finset (I × Fin 4))
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (z : M.Vertex)
    (hz : z.val ∉ M.essentialSides sides) {ρ : ℝ} (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (G : I → ℝ) (hG : ∀ i (a : Fin 2), Real.sqrt (∫ p in ((M.cells i).cell : Set V),
      (fderiv ℝ f p (EuclideanSpace.single a 1)) ^ 2) ≤ G i)
    (cells : ℕ → I) (m : ℕ) (hEnd : cells m = poissonRectangleAveragingCell M z)
    (hpath : ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1) :
    ‖poissonRectangleAveragingData M sides f z.val -
      poissonRectangleCellMean (M.cells (cells 0)) f‖ ≤
      Real.sqrt ρ * ∑ k ∈ Finset.range m, (G (cells k) + G (cells (k + 1))) := by
  rw [poissonRectangleAveragingData_free M sides f z hz, ← hEnd, norm_sub_rev]
  exact poissonRectangle_cellMean_le_of_sideChain M R hf ha G hG cells m hpath

/-- For an essential vertex, a side chain to a cell with a zero-trace
side bounds the discrepancy from the current cell mean. -/
theorem poissonRectangleAveragingData_essential_error_le (sides : Finset (I × Fin 4))
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (z : M.Vertex)
    (hz : z.val ∈ M.essentialSides sides) {ρ : ℝ} (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (G : I → ℝ) (hG : ∀ i (a : Fin 2), Real.sqrt (∫ p in ((M.cells i).cell : Set V),
      (fderiv ℝ f p (EuclideanSpace.single a 1)) ^ 2) ≤ G i)
    (cells : ℕ → I) (m : ℕ) (a : Fin 4)
    (hzero : Set.EqOn f 0 ((M.cells (cells m)).edge a))
    (hpath : ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1) :
    ‖poissonRectangleAveragingData M sides f z.val -
      poissonRectangleCellMean (M.cells (cells 0)) f‖ ≤
      Real.sqrt ρ * ((∑ k ∈ Finset.range m, (G (cells k) + G (cells (k + 1)))) + G (cells m)) := by
  classical
  rw [poissonRectangleAveragingData, ite_eq_left hz, zero_sub, norm_neg, mul_add]
  have hC := poissonRectangle_cellMean_le_of_sideChain M R hf ha G hG cells m hpath
  have hE := (poissonRectangle_cellMean_le_of_zero_on_side (M.cells (cells m)) a hf hzero).trans
    (mul_le_mul (Real.sqrt_le_sqrt (ha _)) (hG _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let b := poissonRectangleCellMean (M.cells (cells 0)) f
  let c := poissonRectangleCellMean (M.cells (cells m)) f
  calc
    ‖b‖ = ‖(b - c) + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖b - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hC hE
end
end ElmanSilvesterWathen.Chapter01
