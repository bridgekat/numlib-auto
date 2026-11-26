/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityDiscreteStability

/-!
# Fitted vertical-strip meshes of the unit cavity

The mesh at level `n` has `n + 2` vertical strips, each split
along the southeast to northwest diagonal for its Sobolev refinement.
-/

open Function Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1

private theorem stripCount_pos (n : ℕ) : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity

private def stripCell (n : ℕ) (i : Fin (n + 2)) : PoissonRectangle :=
  let N : ℝ := (n + 2 : ℕ)
  ⟨planeVector ((i.val + 1 / 2 : ℝ) / N) (1 / 2), 1 / N, 1,
    div_pos zero_lt_one (stripCount_pos n), zero_lt_one⟩

private theorem stripLower_zero (n : ℕ) (i : Fin (n + 2)) :
    (stripCell n i).coordLower 0 = (i.val : ℝ) / ((n + 2 : ℕ) : ℝ) := by
  norm_num [stripCell, PoissonRectangle.coordLower, planeVector_zero_coord, div_eq_mul_inv]
  ring

private theorem stripUpper_zero (n : ℕ) (i : Fin (n + 2)) :
    (stripCell n i).coordUpper 0 = ((i.val : ℝ) + 1) / ((n + 2 : ℕ) : ℝ) := by
  norm_num [stripCell, PoissonRectangle.coordUpper, planeVector_zero_coord, div_eq_mul_inv]
  ring

private theorem stripLower_one (n : ℕ) (i : Fin (n + 2)) : (stripCell n i).coordLower 1 = 0 := by
  norm_num [stripCell, PoissonRectangle.coordLower, planeVector_one_coord]

private theorem stripUpper_one (n : ℕ) (i : Fin (n + 2)) : (stripCell n i).coordUpper 1 = 1 := by
  norm_num [stripCell, PoissonRectangle.coordUpper, planeVector_one_coord]

private theorem mem_stripClosure_iff (n : ℕ) (i : Fin (n + 2)) (x : V) :
    x ∈ closure ((stripCell n i).cell : Set V) ↔
      x 0 ∈ Icc ((i.val : ℝ) / ((n + 2 : ℕ) : ℝ))
        (((i.val : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) ∧ x 1 ∈ Icc 0 1 := by
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two,
    stripLower_zero, stripUpper_zero, stripLower_one, stripUpper_one]

private theorem mem_strip_iff (n : ℕ) (i : Fin (n + 2)) (x : V) :
    x ∈ ((stripCell n i).cell : Set V) ↔
      x 0 ∈ Ioo ((i.val : ℝ) / ((n + 2 : ℕ) : ℝ))
        (((i.val : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) ∧ x 1 ∈ Ioo 0 1 := by
  rw [PoissonRectangle.mem_cell_iff_coords, Fin.forall_fin_two,
    stripLower_zero, stripUpper_zero, stripLower_one, stripUpper_one]

private theorem stripCell_pairwise (n : ℕ) :
    Pairwise (Disjoint on fun i => ((stripCell n i).cell : Set V)) := by
  have hlt (i j : Fin (n + 2)) (hij : i < j) :
      Disjoint ((stripCell n i).cell : Set V) ((stripCell n j).cell : Set V) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hsep := div_le_div_of_nonneg_right hcast (stripCount_pos n).le
    exact (not_lt_of_ge hsep)
      ((((mem_strip_iff n j x).mp hj).1.1.trans ((mem_strip_iff n i x).mp hi).1.2))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private theorem strip_interval_cover (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ i : Fin (n + 2), x ∈ Icc ((i.val : ℝ) / ((n + 2 : ℕ) : ℝ))
      (((i.val : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) := by
  let N : ℝ := (n + 2 : ℕ)
  have hN : 0 < N := stripCount_pos n
  rcases lt_or_eq_of_le hx.2 with h | rfl
  · let y := x * N
    have hy : 0 ≤ y := mul_nonneg hx.1 hN.le
    have hyN : y < N := by
      calc
        y < 1 * N := mul_lt_mul_of_pos_right h hN
        _ = N := one_mul _
    let i : Fin (n + 2) := ⟨⌊y⌋₊, (Nat.floor_lt hy).mpr hyN⟩
    exact ⟨i, (div_le_iff₀ hN).mpr (Nat.floor_le hy),
      (le_div_iff₀ hN).mpr (Nat.lt_floor_add_one y).le⟩
  · let i : Fin (n + 2) := Fin.last (n + 1)
    have hiN : (i.val : ℝ) + 1 = N := by
      change (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ)
      push_cast
      ring
    exact ⟨i, (div_le_iff₀ hN).mpr (by rw [one_mul, ← hiN]; linarith),
      (le_div_iff₀ hN).mpr (by rw [one_mul, hiN])⟩

private theorem strip_cavity_regularOpen : interior (closure (G : Set V)) = (G : Set V) := by
  have hconv : Convex ℝ (G : Set V) :=
    ((convex_Ioo 0 (1 : ℝ)).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 (1 : ℝ)).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hne : (G : Set V).Nonempty := by
    refine ⟨planeVector (1 / 2) (1 / 2), ?_⟩
    change planeVector _ _ 0 ∈ Ioo 0 1 ∧ planeVector _ _ 1 ∈ Ioo 0 1
    norm_num [planeVector_zero_coord, planeVector_one_coord]
  have hi := (rectangularCavity 1 1).isOpen.interior_eq
  exact (hconv.interior_closure_eq_interior_of_nonempty_interior (hi.symm ▸ hne)).trans hi

private theorem strip_fitted (n : ℕ) :
    interior (⋃ i : Fin (n + 2), closure ((stripCell n i).cell : Set V)) = (G : Set V) := by
  have hcover : (⋃ i : Fin (n + 2), closure ((stripCell n i).cell : Set V)) =
      closure (G : Set V) := by
    ext x
    rw [closure_rectangularCavity zero_lt_one zero_lt_one]
    simp only [mem_iUnion, mem_stripClosure_iff, Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨i, ⟨hlo, hhi⟩, hy⟩
      have htop : (i.val : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast i.isLt
      exact ⟨⟨(div_nonneg (Nat.cast_nonneg _) (stripCount_pos n).le).trans hlo,
        hhi.trans ((div_le_iff₀ (stripCount_pos n)).mpr (by rwa [one_mul]))⟩, hy⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨i, hx'⟩ := strip_interval_cover n (x := x 0) hx
      exact ⟨i, hx', hy⟩
  rw [hcover, strip_cavity_regularOpen]

private def stripPartition (n : ℕ) : PoissonRectanglePartition G (Fin (n + 2)) :=
  PoissonRectanglePartition.ofFitted (stripCell n) (stripCell_pairwise n) (strip_fitted n)

private theorem strip_edge_vertices (n : ℕ) (i : Fin (n + 2)) :
    (stripCell n i).vertex (PoissonRectangle.edgeStart 1) =
        planeVector (((i.val : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) 0 ∧
    (stripCell n i).vertex (PoissonRectangle.edgeEnd 1) =
        planeVector (((i.val : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) 1 ∧
    (stripCell n i).vertex (PoissonRectangle.edgeStart 3) =
        planeVector ((i.val : ℝ) / ((n + 2 : ℕ) : ℝ)) 0 ∧
    (stripCell n i).vertex (PoissonRectangle.edgeEnd 3) =
        planeVector ((i.val : ℝ) / ((n + 2 : ℕ) : ℝ)) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;>
    norm_num [stripCell, PoissonRectangle.vertex, PoissonRectangle.refVertex,
      PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, PoissonRectangle.linearPart_apply,
      PiLp.add_apply, poissonReferenceTensorNode, Approximation.TensorLagrange.node,
      quadrilateralVertexIndex, q1Axis, planeVector_zero_coord, planeVector_one_coord,
      div_eq_mul_inv]
    <;> ring

private theorem strip_faceToFace (n : ℕ) : (stripPartition n).FaceToFace := by
  let N : ℝ := (n + 2 : ℕ)
  have hN := stripCount_pos n
  have meet (i j : Fin (n + 2)) (hij : i < j) (x : V)
      (hi : x ∈ closure ((stripCell n i).cell : Set V))
      (hj : x ∈ closure ((stripCell n j).cell : Set V)) :
      let a := ((i.val : ℝ) + 1) / N
      a = (j.val : ℝ) / N ∧ x ∈ segment ℝ (planeVector a 0) (planeVector a 1) := by
    intro a
    obtain ⟨hi, hy⟩ := (mem_stripClosure_iff n i x).mp hi
    have hj := ((mem_stripClosure_iff n j x).mp hj).1.1
    have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have ha : a ≤ (j.val : ℝ) / N := div_le_div_of_nonneg_right hc hN.le
    have he : a = (j.val : ℝ) / N := le_antisymm ha (hj.trans hi.2)
    have hx : x 0 = a := le_antisymm hi.2 (he.symm ▸ hj)
    refine ⟨he, ?_⟩
    rw [segment_eq_image_lineMap]
    refine ⟨x 1, hy, ?_⟩
    ext k
    rw [AffineMap.lineMap_apply_module]
    fin_cases k <;> simp [PiLp.add_apply, PiLp.smul_apply, planeVector_zero_coord,
      planeVector_one_coord, hx]; ring
  intro i j hij x hi hj
  change x ∈ closure ((stripCell n i).cell : Set V) at hi
  change x ∈ closure ((stripCell n j).cell : Set V) at hj
  obtain ⟨ir₀, ir₁, il₀, il₁⟩ := strip_edge_vertices n i
  obtain ⟨jr₀, jr₁, jl₀, jl₁⟩ := strip_edge_vertices n j
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨hpos, hseg⟩ := meet i j h x hi hj
    refine Or.inr ⟨1, 3, ?_, ?_, ?_⟩
    · change (stripCell n i).vertex (PoissonRectangle.edgeStart 1) =
        (stripCell n j).vertex (PoissonRectangle.edgeStart 3)
      rw [ir₀, jl₀, hpos]
    · change (stripCell n i).vertex (PoissonRectangle.edgeEnd 1) =
        (stripCell n j).vertex (PoissonRectangle.edgeEnd 3)
      rw [ir₁, jl₁, hpos]
    · change x ∈ (stripCell n i).edge 1
      rwa [PoissonRectangle.edge, ir₀, ir₁]
  · obtain ⟨hpos, hseg⟩ := meet j i h x hj hi
    refine Or.inr ⟨3, 1, ?_, ?_, ?_⟩
    · change (stripCell n i).vertex (PoissonRectangle.edgeStart 3) =
        (stripCell n j).vertex (PoissonRectangle.edgeStart 1)
      rw [il₀, jr₀, hpos]
    · change (stripCell n i).vertex (PoissonRectangle.edgeEnd 3) =
        (stripCell n j).vertex (PoissonRectangle.edgeEnd 1)
      rw [il₁, jr₁, hpos]
    · change x ∈ (stripCell n i).edge 3
      rwa [PoissonRectangle.edge, il₀, il₁, ← hpos]

/-- The unit cavity mesh with `n + 2` equal-width vertical strips. -/
def cavityStripMesh (n : ℕ) : PoissonRectangleQ1Mesh G (Fin (n + 2)) :=
  (stripPartition n).diagonalMesh (strip_faceToFace n)

/-- Coordinates of the physical center and four bounding lines of a strip. -/
theorem cavityStripMesh_cell_coordinates (n : ℕ) (i : Fin (n + 2)) :
    let K := (cavityStripMesh n).cells i
    K.center = planeVector ((i.val + 1 / 2 : ℝ) / ((n + 2 : ℕ) : ℝ)) (1 / 2) ∧
      K.coordLower 0 = (i.val : ℝ) / ((n + 2 : ℕ) : ℝ) ∧
      K.coordUpper 0 = ((i.val : ℝ) + 1) / ((n + 2 : ℕ) : ℝ) ∧
      K.coordLower 1 = 0 ∧ K.coordUpper 1 = 1 :=
  ⟨rfl, stripLower_zero n i, stripUpper_zero n i, stripLower_one n i, stripUpper_one n i⟩

/-- The conforming diagonal refinement of the strip mesh leaves each strip
side whole. -/
def cavityStripRefinement (n : ℕ) : PoissonRectangleSideRefinement (cavityStripMesh n) :=
  (stripPartition n).diagonalSideRefinement (strip_faceToFace n)

/-- The bottom-left pressure vertex of the strip mesh. -/
def cavityStripPressureAnchor (n : ℕ) : (cavityStripMesh n).Vertex :=
  ⟨((cavityStripMesh n).cells 0).vertex 0, ⟨(0, 0), rfl⟩⟩

end

end ElmanSilvesterWathen.Chapter11
