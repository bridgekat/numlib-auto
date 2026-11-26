/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace

/-! # A fitted nonuniform square outlet grid -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain

private def xlo (right : Bool) : ℝ := if right then -(1 / 2) else -1
private def xhi (right : Bool) : ℝ := if right then 1 else -(1 / 2)
private def ylo (top : Bool) : ℝ := if top then 0 else -1
private def yhi (top : Bool) : ℝ := if top then 1 else 0

private def outletCell (i : Bool × Bool) : PoissonRectangle where
  center := planeVector (if i.1 then 1 / 4 else -(3 / 4)) (if i.2 then 1 / 2 else -(1 / 2))
  width := if i.1 then 3 / 2 else 1 / 2
  height := 1
  width_pos := by split_ifs <;> norm_num
  height_pos := by norm_num

private theorem outletCell_coords (i : Bool × Bool) :
    (outletCell i).coordLower 0 = xlo i.1 ∧ (outletCell i).coordUpper 0 = xhi i.1 ∧
    (outletCell i).coordLower 1 = ylo i.2 ∧ (outletCell i).coordUpper 1 = yhi i.2 := by
  rcases i with ⟨a, b⟩
  cases a <;> cases b <;> norm_num [outletCell, PoissonRectangle.coordLower,
    PoissonRectangle.coordUpper, xlo, xhi, ylo, yhi, planeVector_zero_coord, planeVector_one_coord]

private theorem outletCell_open (i : Bool × Bool) (x : V) :
    x ∈ ((outletCell i).cell : Set V) ↔
      x 0 ∈ Ioo (xlo i.1) (xhi i.1) ∧ x 1 ∈ Ioo (ylo i.2) (yhi i.2) := by
  obtain ⟨a, b, c, d⟩ := outletCell_coords i
  rw [PoissonRectangle.mem_cell_iff_coords, Fin.forall_fin_two, a, b, c, d]

private theorem outletCell_closed (i : Bool × Bool) (x : V) :
    x ∈ closure ((outletCell i).cell : Set V) ↔
      x 0 ∈ Icc (xlo i.1) (xhi i.1) ∧ x 1 ∈ Icc (ylo i.2) (yhi i.2) := by
  obtain ⟨a, b, c, d⟩ := outletCell_coords i
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two, a, b, c, d]

private theorem x_open_disjoint {a b : Bool} (hab : a ≠ b) :
    Disjoint (Ioo (xlo a) (xhi a)) (Ioo (xlo b) (xhi b)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  cases a <;> cases b
  · exact hab rfl
  · norm_num [xlo, xhi, mem_Ioo] at hx hy
    linarith only [hx.2, hy.1]
  · norm_num [xlo, xhi, mem_Ioo] at hx hy
    linarith only [hx.1, hy.2]
  · exact hab rfl

private theorem y_open_disjoint {a b : Bool} (hab : a ≠ b) :
    Disjoint (Ioo (ylo a) (yhi a)) (Ioo (ylo b) (yhi b)) := by
  rw [Set.disjoint_left]
  intro y hx hy
  cases a <;> cases b
  · exact hab rfl
  · norm_num [ylo, yhi, mem_Ioo] at hx hy
    linarith only [hx.2, hy.1]
  · norm_num [ylo, yhi, mem_Ioo] at hx hy
    linarith only [hx.1, hy.2]
  · exact hab rfl

private theorem x_touch {a b : Bool} (hab : a ≠ b) {x : ℝ}
    (ha : x ∈ Icc (xlo a) (xhi a)) (hb : x ∈ Icc (xlo b) (xhi b)) : x = -(1 / 2) := by
  cases a <;> cases b
  · exact (hab rfl).elim
  · norm_num [xlo, xhi, mem_Icc] at ha hb
    exact le_antisymm ha.2 hb.1
  · norm_num [xlo, xhi, mem_Icc] at ha hb
    exact le_antisymm hb.2 ha.1
  · exact (hab rfl).elim

private theorem y_touch {a b : Bool} (hab : a ≠ b) {y : ℝ}
    (ha : y ∈ Icc (ylo a) (yhi a)) (hb : y ∈ Icc (ylo b) (yhi b)) : y = 0 := by
  cases a <;> cases b
  · exact (hab rfl).elim
  · norm_num [ylo, yhi, mem_Icc] at ha hb
    exact le_antisymm ha.2 hb.1
  · norm_num [ylo, yhi, mem_Icc] at ha hb
    exact le_antisymm hb.2 ha.1
  · exact (hab rfl).elim

private theorem outletCells_disjoint :
    Pairwise (fun i j => Disjoint ((outletCell i).cell : Set V) ((outletCell j).cell : Set V)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx hy
  have h := (outletCell_open i x).mp hx
  have h' := (outletCell_open j x).mp hy
  by_cases he : i.1 = j.1
  · exact Set.disjoint_left.mp (y_open_disjoint (fun hy => hij (Prod.ext he hy))) h.2 h'.2
  · exact Set.disjoint_left.mp (x_open_disjoint he) h.1 h'.1

private theorem outletSquare_regular : interior (closure (S : Set V)) = (S : Set V) := by
  let C : PoissonRectangle := ⟨0, 2, 2, by norm_num, by norm_num⟩
  have he : C.cell = S := by
    ext x
    rw [PoissonRectangle.mem_cell_iff_coords, Fin.forall_fin_two]
    change (x 0 ∈ Ioo (C.coordLower 0) (C.coordUpper 0) ∧
      x 1 ∈ Ioo (C.coordLower 1) (C.coordUpper 1)) ↔
      x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1
    norm_num [C, PoissonRectangle.coordLower, PoissonRectangle.coordUpper]
  exact he ▸ C.regularOpen_cell

private theorem outletCells_cover :
    interior (⋃ i, closure ((outletCell i).cell : Set V)) = (S : Set V) := by
  have he : (⋃ i, closure ((outletCell i).cell : Set V)) = closure (S : Set V) := by
    ext x
    change x ∈ (⋃ i, closure ((outletCell i).cell : Set V)) ↔
      x ∈ closure (squareDomain : Set V)
    rw [mem_iUnion, mem_closure_squareDomain_iff]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨hx, hy⟩ := (outletCell_closed (a, b) x).mp h
      constructor
      · cases a
        · exact ⟨hx.1, hx.2.trans (by norm_num [xhi])⟩
        · exact ⟨(by norm_num [xlo] : (-1 : ℝ) ≤ xlo true).trans hx.1, hx.2⟩
      · cases b
        · exact ⟨hy.1, hy.2.trans (by norm_num [yhi])⟩
        · exact ⟨(by norm_num [ylo] : (-1 : ℝ) ≤ ylo true).trans hy.1, hy.2⟩
    · rintro ⟨hx, hy⟩
      have hxc : ∃ a, x 0 ∈ Icc (xlo a) (xhi a) := by
        rcases le_total (x 0) (-(1 / 2)) with h | h
        · exact ⟨false, hx.1, h⟩
        · exact ⟨true, h, hx.2⟩
      have hyc : ∃ b, x 1 ∈ Icc (ylo b) (yhi b) := by
        rcases le_total (x 1) 0 with h | h
        · exact ⟨false, hy.1, h⟩
        · exact ⟨true, h, hy.2⟩
      obtain ⟨a, ha⟩ := hxc
      obtain ⟨b, hb⟩ := hyc
      exact ⟨(a, b), (outletCell_closed (a, b) x).mpr ⟨ha, hb⟩⟩
  rw [he, outletSquare_regular]

private def outletPartition : PoissonRectanglePartition S (Bool × Bool) :=
  PoissonRectanglePartition.ofFitted outletCell outletCells_disjoint outletCells_cover

set_option maxHeartbeats 1500000 in
-- The four physical vertices are evaluated in their two Cartesian coordinates.
private theorem outletCell_vertex (i : Bool × Bool) (v : Fin 4) :
    (outletCell i).vertex v =
      (![planeVector (xlo i.1) (ylo i.2), planeVector (xhi i.1) (ylo i.2),
        planeVector (xhi i.1) (yhi i.2), planeVector (xlo i.1) (yhi i.2)] : Fin 4 → V) v := by
  rcases i with ⟨a, b⟩
  ext k
  cases a <;> cases b <;> fin_cases v <;> fin_cases k <;>
    norm_num [PoissonRectangle.vertex_apply, outletCell, xlo, xhi, ylo, yhi,
      quadrilateralVertexIndex, q1Axis, planeVector_zero_coord,
      planeVector_one_coord]

private theorem vertical_side (i : Bool × Bool) :
    let e : Fin 4 := if i.1 then 3 else 1
    (outletCell i).vertex (PoissonRectangle.edgeStart e) = planeVector (-(1 / 2)) (ylo i.2) ∧
      (outletCell i).vertex (PoissonRectangle.edgeEnd e) = planeVector (-(1 / 2)) (yhi i.2) := by
  rcases i with ⟨a, b⟩
  cases a <;> norm_num [outletCell_vertex, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
    xlo, xhi]

private theorem horizontal_side (i : Bool × Bool) :
    let e : Fin 4 := if i.2 then 0 else 2
    (outletCell i).vertex (PoissonRectangle.edgeStart e) = planeVector (xlo i.1) 0 ∧
      (outletCell i).vertex (PoissonRectangle.edgeEnd e) = planeVector (xhi i.1) 0 := by
  rcases i with ⟨a, b⟩
  cases b <;> norm_num [outletCell_vertex, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
    ylo, yhi]

private theorem meeting_vertex (i : Bool × Bool) :
    (outletCell i).vertex (if i.1 then (if i.2 then 0 else 3) else (if i.2 then 1 else 2)) =
      planeVector (-(1 / 2)) 0 := by
  rcases i with ⟨a, b⟩
  cases a <;> cases b <;> norm_num [outletCell_vertex, xlo, xhi, ylo, yhi]

private theorem mem_segment_of_axis {x p q : V} (i : Fin 2) (horder : p i < q i)
    (hx : x i ∈ Icc (p i) (q i)) (hother : ∀ j, j ≠ i → x j = p j ∧ p j = q j) :
    x ∈ segment ℝ p q := by
  let t := (x i - p i) / (q i - p i)
  have hpos : 0 < q i - p i := sub_pos.mpr horder
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith [hx.2])
  rw [segment_eq_image_lineMap]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  ext j
  rw [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  change (1 - t) * p j + t * q j = x j
  by_cases hj : j = i
  · subst j
    dsimp only [t]
    field_simp [hpos.ne']
    ring
  · obtain ⟨h₁, h₂⟩ := hother j hj
    rw [h₁, ← h₂]
    ring

private theorem outletPartition_faceToFace : outletPartition.FaceToFace := by
  intro i j hij x hx hy
  have hi := (outletCell_closed i x).mp hx
  have hj := (outletCell_closed j x).mp hy
  by_cases hxij : i.1 = j.1
  · have hyij : i.2 ≠ j.2 := fun h => hij (Prod.ext hxij h)
    have hcoord := y_touch hyij hi.2 hj.2
    obtain ⟨ha, hb⟩ := horizontal_side i
    obtain ⟨hc, hd⟩ := horizontal_side j
    rw [← hxij] at hc hd
    refine Or.inr ⟨_, _, ha.trans hc.symm, hb.trans hd.symm, ?_⟩
    change x ∈ segment ℝ ((outletCell i).vertex _) ((outletCell i).vertex _)
    rw [ha, hb]
    apply mem_segment_of_axis 0
    · simp only [planeVector_zero_coord]
      cases i.1 <;> norm_num [xlo, xhi]
    · simpa only [planeVector_zero_coord] using hi.1
    · intro k hk
      fin_cases k
      · exact (hk rfl).elim
      · simp [planeVector_one_coord, hcoord]
  · have hcoord := x_touch hxij hi.1 hj.1
    by_cases hyij : i.2 = j.2
    · obtain ⟨ha, hb⟩ := vertical_side i
      obtain ⟨hc, hd⟩ := vertical_side j
      rw [← hyij] at hc hd
      refine Or.inr ⟨_, _, ha.trans hc.symm, hb.trans hd.symm, ?_⟩
      change x ∈ segment ℝ ((outletCell i).vertex _) ((outletCell i).vertex _)
      rw [ha, hb]
      apply mem_segment_of_axis 1
      · simp only [planeVector_one_coord]
        cases i.2 <;> norm_num [ylo, yhi]
      · simpa only [planeVector_one_coord] using hi.2
      · intro k hk
        fin_cases k
        · simp [planeVector_zero_coord, hcoord]
        · exact (hk rfl).elim
    · have hv : x = planeVector (-(1 / 2)) 0 := by
        ext k
        fin_cases k
        · change x 0 = planeVector (-(1 / 2)) 0 0
          rw [planeVector_zero_coord]
          exact hcoord
        · change x 1 = planeVector (-(1 / 2)) 0 1
          rw [planeVector_one_coord]
          exact y_touch hyij hi.2 hj.2
      exact Or.inl ⟨_, _, hv.trans (meeting_vertex i).symm, hv.trans (meeting_vertex j).symm⟩

/-- The square cut at $x=-1/2$ and $y=0$, with matching rectangular sides. -/
def squareQ1OutletGradedMesh : PoissonRectangleQ1Mesh S (Bool × Bool) :=
  outletPartition.diagonalMesh outletPartition_faceToFace

/-- The diagonal refinement preserves every whole rectangular side. -/
def squareQ1OutletGradedRefinement : PoissonRectangleSideRefinement squareQ1OutletGradedMesh :=
  outletPartition.diagonalSideRefinement outletPartition_faceToFace

/-- The outlet example resolves the tent breakpoint, has aspect cap two,
and has unequal longest cell edges, one of them greater than one. -/
theorem squareQ1OutletGradedMesh_spec :
    (∀ i, (squareQ1OutletGradedMesh.cells i).aspect ≤ 2) ∧
      (∀ i, (squareQ1OutletGradedMesh.cells i).coordUpper 1 ≤ 0 ∨
        0 ≤ (squareQ1OutletGradedMesh.cells i).coordLower 1) ∧
      (squareQ1OutletGradedMesh.cells (false, false)).size <
        (squareQ1OutletGradedMesh.cells (true, false)).size ∧
      1 < (squareQ1OutletGradedMesh.cells (true, false)).size := by
  change (∀ i, (outletCell i).aspect ≤ 2) ∧
    (∀ i, (outletCell i).coordUpper 1 ≤ 0 ∨ 0 ≤ (outletCell i).coordLower 1) ∧
    (outletCell (false, false)).size < (outletCell (true, false)).size ∧
    1 < (outletCell (true, false)).size
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rcases i with ⟨a, b⟩
    cases a <;> norm_num [PoissonRectangle.aspect, PoissonRectangle.size, outletCell]
  · obtain ⟨_, _, hl, hh⟩ := outletCell_coords i
    rw [hl, hh]
    cases i.2 <;> norm_num [ylo, yhi]
  · norm_num [PoissonRectangle.size, outletCell]
  · norm_num [PoissonRectangle.size, outletCell]

end
end ElmanSilvesterWathen.Chapter03
