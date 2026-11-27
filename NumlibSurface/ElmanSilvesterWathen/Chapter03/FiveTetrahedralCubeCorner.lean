/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FiveTetrahedralCubeCells
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodCorner

/-! # A concrete corner pressure obstruction for the five-tetrahedron cube -/

namespace ElmanSilvesterWathen.Chapter03.FiveTetrahedralCube

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem vertex_sign_table :
    ∀ i j : CellIndex, ∀ b : Fin 4,
      (∀ a : Fin 4, 0 ≤ twiceWeight j (vertexCoord i a) b) ∨
      (∀ a : Fin 4, twiceWeight j (vertexCoord i a) b ≤ 0) := by
  decide

private theorem vertex_match_table :
    ∀ i j : CellIndex, ∀ a : Fin 4,
      (∀ b : Fin 4, 0 ≤ twiceWeight j (vertexCoord i a) b) →
      ∃ b : Fin 4, ∀ k : Fin 3, vertexCoord j b k = vertexCoord i a k := by
  decide

private theorem vertex_sign (i j : CellIndex) (b : Fin 4) :
    (∀ a, 0 ≤ tetrahedralAffineWeight (linear j) (origin j) (vertex i a) b) ∨
      (∀ a, tetrahedralAffineWeight (linear j) (origin j) (vertex i a) b ≤ 0) := by
  rcases vertex_sign_table i j b with h | h
  · refine Or.inl fun a => ?_
    have hh : 0 ≤ (twiceWeight j (vertexCoord i a) b : ℝ) := by exact_mod_cast h a
    rw [← twiceWeight_vertex] at hh
    linarith
  · refine Or.inr fun a => ?_
    have hh : (twiceWeight j (vertexCoord i a) b : ℝ) ≤ 0 := by exact_mod_cast h a
    rw [← twiceWeight_vertex] at hh
    linarith

private theorem vertex_match (i j : CellIndex) (a : Fin 4)
    (h : vertex i a ∈ closure (cell j : Set V)) : ∃ b, vertex j b = vertex i a := by
  have hnonneg := (mem_closedTetrahedron_iff_affineWeight (linear j) (origin j) _).1 h
  have htable (b : Fin 4) : 0 ≤ twiceWeight j (vertexCoord i a) b := by
    have hh : 0 ≤ (twiceWeight j (vertexCoord i a) b : ℝ) := by
      rw [← twiceWeight_vertex]
      exact mul_nonneg (by norm_num) (hnonneg b)
    exact_mod_cast hh
  obtain ⟨b, hb⟩ := vertex_match_table i j a htable
  refine ⟨b, ?_⟩
  ext k
  rw [vertex_coordinate, vertex_coordinate, hb]

/-- The five affine charts share whole faces, with matching physical
vertex sets on every closed-cell intersection. -/
theorem shared_faces (i j : CellIndex) :
    ∃ s t : Finset (Fin 4),
      closure (cell i : Set V) ∩ closure (cell j : Set V) =
        poissonTetrahedronFace (linear i) (origin i) s ∧
      vertex i '' (s : Set (Fin 4)) = vertex j '' (t : Set (Fin 4)) :=
  tetrahedralAffine_shared_faces_of_vertex_certificate _ _ _ _ (vertex_sign i j)
    (vertex_match i j) (vertex_match j i)

private theorem exists_boundary_coordinate {x : V} (hx : x ∈ frontier (cube : Set V)) :
    ∃ k : Fin 3, x k = 0 ∨ x k = 1 := by
  rw [frontier, cube.isOpen.interior_eq] at hx
  have hm : ¬ ∀ k : Fin 3, 0 < x k ∧ x k < 1 := fun h => hx.2 (mem_axisBox.2 h)
  obtain ⟨k, hk⟩ := not_forall.mp hm
  have hi := closure_axisBox_subset (fun _ => 0) (fun _ => 1) hx.1 k
  refine ⟨k, ?_⟩
  rcases eq_or_lt_of_le hi.1 with h0 | h0
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm hi.2 (not_lt.1 fun h => hk ⟨h0, h⟩))

private theorem mem_frontier_of_boundary_coordinate {x : V} (hx : x ∈ closure (cube : Set V))
    (k : Fin 3) (h : x k = 0 ∨ x k = 1) : x ∈ frontier (cube : Set V) := by
  rw [frontier, cube.isOpen.interior_eq]
  refine ⟨hx, fun hi => ?_⟩
  obtain ⟨hl, hu⟩ := mem_axisBox.1 hi k
  rcases h with h0 | h1
  · exact hl.ne' h0
  · exact hu.ne h1

private theorem boundary_face_of_coordinate (T : V ≃L[ℝ] V) (c : V)
    (hle : poissonAffineTetrahedron T c ≤ cube) {x : V}
    (hx : x ∈ closure (poissonAffineTetrahedron T c : Set V))
    (k : Fin 3) (h : x k = 0 ∨ x k = 1) :
    ∃ s : Finset (Fin 4), x ∈ poissonTetrahedronFace T c s ∧
      poissonTetrahedronFace T c s ⊆ frontier (cube : Set V) := by
  let L : V →ₗ[ℝ] ℝ := (EuclideanSpace.proj k).toLinearMap
  have hc : closure (poissonAffineTetrahedron T c : Set V) ⊆ closure (cube : Set V) :=
    closure_mono (SetLike.coe_subset_coe.2 hle)
  have hv (a : Fin 4) : poissonTetrahedronVertex T c a k ∈ Icc (0 : ℝ) 1 :=
    closure_axisBox_subset _ _ (hc (tetrahedralAffine_vertex_mem_closure _ _ _)) k
  rcases h with h0 | h1
  · have hpos (a : Fin 4) : 0 ≤ L (poissonTetrahedronVertex T c a) + 0 := by
      change 0 ≤ poissonTetrahedronVertex T c a k + 0
      rw [add_zero]
      exact (hv a).1
    have hz : L x + 0 = 0 := by change x k + 0 = 0; rwa [add_zero]
    obtain ⟨s, hs, hw⟩ := tetrahedralAffine_supporting_face _ _ _ hx L 0 hpos hz
    refine ⟨s, hs, fun y hy => mem_frontier_of_boundary_coordinate ?_ k (Or.inl ?_)⟩
    · exact hc ((mem_tetrahedronFace_iff_affineWeight _ _ _ _).1 hy).1
    · have he := hw y hy
      change y k + 0 = 0 at he
      rwa [add_zero] at he
  · have hpos (a : Fin 4) : 0 ≤ (-L) (poissonTetrahedronVertex T c a) + 1 := by
      change 0 ≤ -poissonTetrahedronVertex T c a k + 1
      linarith [(hv a).2]
    have hz : (-L) x + 1 = 0 := by change -x k + 1 = 0; rw [h1]; norm_num
    obtain ⟨s, hs, hw⟩ := tetrahedralAffine_supporting_face _ _ _ hx (-L) 1 hpos hz
    refine ⟨s, hs, fun y hy => mem_frontier_of_boundary_coordinate ?_ k (Or.inr ?_)⟩
    · exact hc ((mem_tetrahedronFace_iff_affineWeight _ _ _ _).1 hy).1
    · have he := hw y hy
      change -y k + 1 = 0 at he
      linarith

/-- For any closed affine tetrahedral cover of the cube, each boundary
point belongs to a cell face entirely contained in the cube boundary. -/
theorem cube_boundary_faces_of_closed_cover {I : Type*} (T : I → V ≃L[ℝ] V)
    (c : I → V) (hle : ∀ i, poissonAffineTetrahedron (T i) (c i) ≤ cube)
    (hcover : closure (cube : Set V) =
      ⋃ i, closure (poissonAffineTetrahedron (T i) (c i) : Set V)) :
    ∀ x ∈ frontier (cube : Set V), ∃ i : I, ∃ s : Finset (Fin 4),
      x ∈ poissonTetrahedronFace (T i) (c i) s ∧
        poissonTetrahedronFace (T i) (c i) s ⊆ frontier (cube : Set V) := by
  intro x hx
  have hc := frontier_subset_closure hx
  rw [hcover] at hc
  obtain ⟨i, hi⟩ := mem_iUnion.1 hc
  obtain ⟨k, hk⟩ := exists_boundary_coordinate hx
  exact ⟨i, boundary_face_of_coordinate (T i) (c i) (hle i) hi k hk⟩

/-- The exterior of the cube is covered by closed physical tetrahedral faces. -/
theorem boundary_faces :
    ∀ x ∈ frontier (cube : Set V), ∃ i : CellIndex, ∃ s : Finset (Fin 4),
      x ∈ poissonTetrahedronFace (linear i) (origin i) s ∧
        poissonTetrahedronFace (linear i) (origin i) s ⊆ frontier (cube : Set V) :=
  cube_boundary_faces_of_closed_cover linear origin cell_le_cube closure_cube_eq

/-- The actual conforming five-tetrahedron mesh of the physical unit cube. -/
def mesh : PoissonTetrahedralMesh cube CellIndex where
  linear := linear
  origin := origin
  cell_le := cell_le_cube
  closure_eq := closure_cube_eq
  cell_disjoint := pairwise_disjoint_cell
  bounded := axisBox_isBounded _ _
  shared_faces := shared_faces
  boundary_faces := boundary_faces

/-- The distinguished corner cell is the reference tetrahedron at the origin. -/
abbrev cornerCell : CellIndex := some (0 : Fin 4)

private theorem corner_vertex_table :
    ∀ j : CellIndex, j ≠ cornerCell → ∀ b : Fin 4,
      ∃ k : Fin 3, vertexCoord j b k ≠ vertexCoord cornerCell 0 k := by
  decide

/-- The origin vertex is incident to exactly the distinguished corner tetrahedron. -/
theorem corner_vertex_incidence (j : CellIndex) (hj : j ≠ cornerCell) (b : Fin 4) :
    vertex j b ≠ vertex cornerCell 0 := by
  obtain ⟨k, hk⟩ := corner_vertex_table j hj b
  intro h
  have he := congrArg (fun x : V => x k) h
  rw [vertex_coordinate, vertex_coordinate] at he
  exact hk (by exact_mod_cast he)

/-- The three faces of the distinguished tetrahedron meeting at the
origin are on the three coordinate planes of the physical cube. -/
theorem corner_boundary_faces (s : Fin 4) (hs : s ≠ 0) :
    poissonTetrahedronFace (linear cornerCell) (origin cornerCell)
      (Finset.univ.erase s) ⊆ frontier (cube : Set V) := by
  revert hs
  refine Fin.cases (fun h => (h rfl).elim) (fun k _ => ?_) s
  intro x hx
  obtain ⟨hc, hw⟩ := (mem_tetrahedronFace_iff_affineWeight _ _ _ _).1 hx
  have hv := hw k.succ (by simp)
  rw [tetrahedralAffineWeight_succ, corner_pullback] at hv
  have he : cornerLocal 0 x k = x k := by
    fin_cases k <;> norm_num [cornerLocal, cornerSign, cornerCoord]
  rw [he] at hv
  exact mem_frontier_of_boundary_coordinate
    (closure_mono (SetLike.coe_subset_coe.2 (cell_le_cube cornerCell)) hc) k (Or.inl hv)

/-- The unenriched Taylor–Hood pair on the actual five-cell cube has a
nonzero physical mean-zero pressure whose pairing with every homogeneous
quadratic velocity vanishes. -/
theorem corner_pressure_annihilator :
    ∃ q : StokesPressure cube, IsTetrahedronTaylorHoodPressure mesh q ∧ q ≠ 0 ∧
      ∀ u : stokesTetrahedronP2Velocity mesh, stokesPressureForm cube q u = 0 := by
  have hΩ : (cube : Set V).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin 3 => 1 / 2), mem_axisBox.2 fun _ => by norm_num⟩
  exact stokesTetrahedronTaylorHood_cornerPressureAnnihilator_of_boundary_faces mesh hΩ
    cornerCell 0 corner_vertex_incidence corner_boundary_faces


private theorem vertex_pair_cube_face_table :
    ∀ i : CellIndex, ∀ a b : Fin 4, ∃ k : Fin 3,
      vertexCoord i a k = vertexCoord i b k ∧
        (vertexCoord i a k = 0 ∨ vertexCoord i a k = 1) := by
  decide

private theorem vertex_closure_cube (i : CellIndex) (a : Fin 4) :
    vertex i a ∈ closure (cube : Set V) :=
  closure_mono (SetLike.coe_subset_coe.2 (cell_le_cube i))
    (tetrahedralAffine_vertex_mem_closure _ _ _)

private theorem vertex_pair_cube_face (i : CellIndex) (a b : Fin 4) :
    ∃ k : Fin 3, vertex i a k = vertex i b k ∧ (vertex i a k = 0 ∨ vertex i a k = 1) := by
  obtain ⟨k, hk, hc⟩ := vertex_pair_cube_face_table i a b
  refine ⟨k, ?_, ?_⟩
  · rw [vertex_coordinate, vertex_coordinate, hk]
  · rw [vertex_coordinate]
    exact hc.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)

/-- On this five-cell decomposition every local quadratic node lies on
the cube boundary, including the six edge midpoints of the central cell. -/
theorem quadratic_nodes_boundary (i : CellIndex) (a : P2Index 3) :
    stokesTetrahedronP2Node mesh i a ∈ frontier (cube : Set V) := by
  cases a with
  | inl a =>
    change vertex i a ∈ frontier (cube : Set V)
    obtain ⟨k, _, hk⟩ := vertex_pair_cube_face i a a
    exact mem_frontier_of_boundary_coordinate (vertex_closure_cube i a) k hk
  | inr e =>
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 e.card
    rw [stokesTetrahedronP2Node_edge_eq mesh i e hab he]
    change ((1 / 2 : ℝ) • (vertex i a + vertex i b)) ∈ frontier (cube : Set V)
    obtain ⟨k, hk, hface⟩ := vertex_pair_cube_face i a b
    refine mem_frontier_of_boundary_coordinate ?_ k ?_
    · apply (mem_closure_axisBox_iff (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one)).2
      intro l
      have ha := closure_axisBox_subset _ _ (vertex_closure_cube i a) l
      have hb := closure_axisBox_subset _ _ (vertex_closure_cube i b) l
      rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
    · rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← hk]
      rcases hface with h0 | h1
      · left
        rw [h0]
        norm_num
      · right
        rw [h1]
        norm_num

/-- The conforming homogeneous unenriched quadratic velocity space of the
five-cell example is zero. This records the coarse-mesh degeneracy explicitly. -/
theorem velocity_eq_bot : stokesTetrahedronP2Velocity mesh = ⊥ := by
  apply (Submodule.eq_bot_iff _).2
  intro u hu
  obtain ⟨a, ha⟩ := (mem_stokesTetrahedronP2Velocity_iff mesh u).1 hu
  have hempty (x : mesh.freeNodes (p2Node (d := 3))) : False := by
    obtain ⟨⟨i, b⟩, hb⟩ := x.property.1
    exact x.property.2 (hb ▸ quadratic_nodes_boundary i b)
  apply WithLp.ofLp_injective
  funext k
  have haz : a k = 0 := funext fun x => (hempty x).elim
  change u k = 0
  rw [ha k, haz, map_zero]
  rfl

end
end ElmanSilvesterWathen.Chapter03.FiveTetrahedralCube
