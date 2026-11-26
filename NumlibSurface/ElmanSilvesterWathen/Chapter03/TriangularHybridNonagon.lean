/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularHybridBoundaryLeaf
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularPatchRealization

/-!
# A conforming nonagon instance of the hybrid boundary obstruction

The fitted seven-triangle nonagon has a boundary triangle with one interior
quadratic midpoint and a positive mesh minimum angle. Its mean-zero hybrid
pressure space contains a nonzero pressure annihilating all no-slip tests.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => stokesNonagonDomain
private abbrev mesh := stokesNonagonTriangulation
private abbrev leafCell := stokesNonagonCellEquiv (2 : Fin 7)

private theorem nonagon_regularOpen : interior (closure (D : Set V)) = (D : Set V) := by
  rw [closure_stokesNonagonDomain]
  rfl

private theorem nonagon_tip_unique (i : mesh.elems) (hi : i ≠ leafCell) (j : Fin 3) :
    i.val j ≠ leafCell.val 1 := by
  obtain ⟨k, rfl⟩ := stokesNonagonCellEquiv.surjective i
  have hk : k ≠ 2 := fun h => hi (congrArg stokesNonagonCellEquiv h)
  intro h
  have hx := congrArg (fun x : V => x 0) h
  change ((↑(_ : ℕ) : ℝ)) = (↑(1 : ℕ) : ℝ) at hx
  have hn := Nat.cast_injective (R := ℝ) hx
  fin_cases k <;> fin_cases j <;> first | exact hk rfl | exact (by decide : _ ≠ _) hn

private theorem nonagon_boundaryEdge_start : mesh.IsBoundaryEdge leafCell 0 := by
  intro i hi j k he
  exact nonagon_tip_unique i hi k he.2.symm

private theorem nonagon_boundaryEdge_finish : mesh.IsBoundaryEdge leafCell 1 := by
  intro i hi j k he
  exact nonagon_tip_unique i hi j he.1.symm

/-- The fitted nonagon has an outer corner at vertex 1 occurring only in
the triangle with vertices 0, 1 and 2. -/
def stokesNonagonHybridBoundaryLeaf : StokesTriangleBoundaryLeaf stokesNonagonTriangulation :=
  StokesTriangleBoundaryLeaf.of_exterior_sides leafCell (a := 0) (b := 2) (c := 1)
    (by decide) (by decide) (by decide)
    (by
      rw [segment_symm]
      exact mesh.segment_subset_frontier_of_isBoundaryEdge nonagon_boundaryEdge_start)
    (mesh.segment_subset_frontier_of_isBoundaryEdge nonagon_boundaryEdge_finish)
    nonagon_tip_unique

/-- The edge opposite the nonagon tip is shared with the triangle with
vertices 0, 2 and 3. Its midpoint is an interior velocity node. -/
theorem stokesNonagonHybridBoundaryLeaf_midpoint_mem :
    midpoint ℝ ((stokesNonagonCellEquiv 2).val 0) ((stokesNonagonCellEquiv 2).val 2) ∈ D := by
  have h : ¬ mesh.IsBoundaryEdge leafCell 2 := by
    intro hside
    exact hside (stokesNonagonCellEquiv 1)
      (fun he => (by decide : (1 : Fin 7) ≠ 2) (stokesNonagonCellEquiv.injective he))
      1 0 ⟨rfl, rfl⟩
  rw [midpoint_comm]
  exact (mesh.interiorEdgesSubset_of_regularOpen nonagon_regularOpen) leafCell 2 h
    (midpoint_mem_openSegment _ _)

/-- The frontier of the fitted nonagon consists of whole exterior edges. -/
theorem stokesNonagon_frontierSubsetEdges : stokesNonagonTriangulation.FrontierSubsetEdges :=
  mesh.frontierSubsetEdges_of_regularOpen nonagon_regularOpen

local instance : IsFiniteMeasure (volume.restrict (D : Set V)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact mesh.isBounded.measure_lt_top⟩

/-- The finitely many nondegenerate cells of the fitted nonagon share a
strictly positive lower angle bound. -/
theorem stokesNonagonHybrid_minAngle_bound :
    ∃ θ > 0, θ ≤ Real.pi / 3 ∧ ∀ i : stokesNonagonTriangulation.elems,
      θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex stokesNonagonTriangulation i) := by
  let f (i : mesh.elems) := poissonTriangleMinAngle (poissonTriangleSimplex mesh i)
  let s : Finset mesh.elems := Finset.univ
  have hs : s.Nonempty := ⟨leafCell, Finset.mem_univ _⟩
  have hle (i : mesh.elems) : s.inf' hs f ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
  exact ⟨s.inf' hs f, (Finset.lt_inf'_iff _).2 (fun i _ => poissonTriangleMinAngle_pos _),
    (hle leafCell).trans (poissonTriangleMinAngle_le_pi_div_three _), hle⟩

/-- On this fitted nonagon the enclosed quadratic/hybrid pair has no
positive inf–sup constant, even with the physical pressure mean fixed. -/
theorem stokesNonagonHybrid_no_infSup {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ p : stokesTriangleHybridMeanZero stokesNonagonTriangulation, β * ‖p‖ ≤
      ‖(stokesPressureForm D p.val).comp
        (stokesTriangleP2Velocity stokesNonagonTriangulation
          stokesNonagon_frontierSubsetEdges).subtypeL‖ :=
  stokesNonagonHybridBoundaryLeaf.no_infSup stokesNonagon_frontierSubsetEdges hβ

end
end ElmanSilvesterWathen.Chapter03
