/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FiveTetrahedralCubeCentroid
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodPatchGraph

/-! # The cube corner pressure obstruction with a nonzero velocity space -/

namespace ElmanSilvesterWathen.Chapter03.FiveTetrahedralCube.CentroidSplit

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => tetrahedralAffineWeight
local notation "oldLinear" => FiveTetrahedralCube.linear
local notation "oldOrigin" => FiveTetrahedralCube.origin
local notation "oldCell" => FiveTetrahedralCube.cell

/-- Four corner cells and four centroid children of the central cell. -/
abbrev RefinedIndex := Sum (Fin 4) (Fin 4)

/-- The physical linear map of an unchanged corner or a centroid child. -/
def linear : RefinedIndex → V ≃L[ℝ] V
  | .inl i => oldLinear (some i)
  | .inr s => childLinear s

/-- The physical vertex to which the corresponding reference origin is mapped. -/
def origin : RefinedIndex → V
  | .inl i => oldOrigin (some i)
  | .inr s => childOrigin s

/-- The open physical cell of the centroid subdivision. -/
def cell (i : RefinedIndex) : Opens V := poissonAffineTetrahedron (linear i) (origin i)

/-- The physical vertex map of the centroid subdivision. -/
abbrev vertex (i : RefinedIndex) := poissonTetrahedronVertex (linear i) (origin i)

private theorem child_open_le (s : Fin 4) : cell (.inr s) ≤ oldCell none := by
  intro x hx
  have hw := (mem_openTetrahedron_iff_affineWeight (childLinear s) (childOrigin s) x).1 hx
  have h (a : Fin 4) := hw a
  simp only [child_weight] at h
  have hs := h s
  rw [ite_eq_left rfl] at hs
  apply (mem_openTetrahedron_iff_affineWeight (oldLinear none) (oldOrigin none) x).2
  intro a
  by_cases ha : a = s
  · subst a
    linarith
  · have hh := h a
    rw [ite_eq_right ha] at hh
    linarith

/-- Every refined open cell lies in the open physical cube. -/
theorem cell_le_cube (i : RefinedIndex) : cell i ≤ cube := by
  cases i with
  | inl i => exact FiveTetrahedralCube.cell_le_cube (some i)
  | inr s => exact (child_open_le s).trans (FiveTetrahedralCube.cell_le_cube none)

private theorem center_closure_covered {x : V} (hx : x ∈ closure (oldCell none : Set V)) :
    ∃ s : Fin 4, x ∈ closure (cell (.inr s) : Set V) := by
  let w := W (oldLinear none) (oldOrigin none) x
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hpos := (mem_closedTetrahedron_iff_affineWeight (oldLinear none) (oldOrigin none) x).1 hx
  refine ⟨s, (mem_closedTetrahedron_iff_affineWeight (childLinear s) (childOrigin s) x).2 ?_⟩
  intro a
  rw [child_weight]
  by_cases ha : a = s
  · rw [ite_eq_left ha]
    exact mul_nonneg (by norm_num) (hpos s)
  · rw [ite_eq_right ha]
    exact sub_nonneg.2 (hs a (Finset.mem_univ a))

/-- The closed refined tetrahedra cover the entire closed physical cube. -/
theorem closure_cube_eq :
    closure (cube : Set V) = ⋃ i : RefinedIndex, closure (cell i : Set V) := by
  apply Subset.antisymm
  · intro x hx
    rw [FiveTetrahedralCube.closure_cube_eq] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    apply mem_iUnion.2
    cases i with
    | none =>
      obtain ⟨s, hs⟩ := center_closure_covered hi
      exact ⟨.inr s, hs⟩
    | some i => exact ⟨.inl i, hi⟩
  · exact iUnion_subset fun i => closure_mono (SetLike.coe_subset_coe.2 (cell_le_cube i))

/-- Distinct refined tetrahedra have disjoint open interiors. -/
theorem pairwise_disjoint_cell :
    Pairwise (fun i j : RefinedIndex => Disjoint (cell i : Set V) (cell j : Set V)) := by
  intro i j hij
  refine disjoint_left.2 fun x hi hj => ?_
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hn : some i ≠ some j := by
        intro h
        exact hij (congrArg Sum.inl (Option.some.inj h))
      exact disjoint_left.1 (FiveTetrahedralCube.pairwise_disjoint_cell hn) hi hj
    | inr j =>
      exact disjoint_left.1 (FiveTetrahedralCube.pairwise_disjoint_cell
        (Option.some_ne_none i)) hi (child_open_le j hj)
  | inr i =>
    cases j with
    | inl j =>
      exact disjoint_left.1 (FiveTetrahedralCube.pairwise_disjoint_cell
        (fun h => Option.some_ne_none j h.symm)) (child_open_le i hi) hj
    | inr j =>
      have hn : i ≠ j := fun h => hij (congrArg Sum.inr h)
      have h₁ := (mem_openTetrahedron_iff_affineWeight (childLinear i) (childOrigin i) x).1 hi j
      have h₂ := (mem_openTetrahedron_iff_affineWeight (childLinear j) (childOrigin j) x).1 hj i
      rw [child_weight, ite_eq_right hn.symm] at h₁
      rw [child_weight, ite_eq_right hn] at h₂
      linarith

/-- Integral coordinates obtained by doubling the physical vertex positions. -/
def doubleVertexCoord : RefinedIndex → Fin 4 → Fin 3 → ℤ
  | .inl i, a, k => 2 * FiveTetrahedralCube.vertexCoord (some i) a k
  | .inr s, a, k => if a = s then 1 else 2 * FiveTetrahedralCube.vertexCoord none a k

theorem doubleVertexCoord_eq (i : RefinedIndex) (a : Fin 4) (k : Fin 3) :
    2 * vertex i a k = (doubleVertexCoord i a k : ℝ) := by
  cases i with
  | inl i =>
    change 2 * FiveTetrahedralCube.vertex (some i) a k =
      ((2 * FiveTetrahedralCube.vertexCoord (some i) a k : ℤ) : ℝ)
    rw [vertex_coordinate, Int.cast_mul, Int.cast_ofNat]
  | inr s =>
    change 2 * poissonTetrahedronVertex (childLinear s) (childOrigin s) a k = _
    rw [child_vertex, doubleVertexCoord]
    by_cases h : a = s
    · subst a
      rw [ite_eq_left rfl, childVertex, Function.update_self]
      change 2 * (1 / 2 : ℝ) = _
      norm_num
    · rw [ite_eq_right h, childVertex, Function.update_of_ne h, vertex_coordinate,
        Int.cast_mul, Int.cast_ofNat]

private def oldWeight4 (i : FiveTetrahedralCube.CellIndex) (z : Fin 3 → ℤ) (b : Fin 4) : ℤ :=
  twiceWeight i z b + twiceWeight i (fun _ => 0) b

private theorem oldWeight4_eq (i : FiveTetrahedralCube.CellIndex) (x : V) (z : Fin 3 → ℤ)
    (hx : ∀ k, 2 * x k = (z k : ℝ)) (b : Fin 4) :
    4 * W (oldLinear i) (oldOrigin i) x b = (oldWeight4 i z b : ℝ) := by
  let Z : V := WithLp.toLp 2 (fun k => (z k : ℝ))
  have he : x = (1 / 2 : ℝ) • (Z + 0) := by
    ext k
    rw [add_zero]
    change x k = 1 / 2 * (z k : ℝ)
    linarith [hx k]
  have hZ := twiceWeight_eq i Z z (fun _ => rfl) b
  have h0 := twiceWeight_eq i 0 (fun _ => 0) (fun k => by simp) b
  rw [he, tetrahedralAffine_weight_midpoint, oldWeight4, Int.cast_add]
  linarith

/-- The integer value of four times a refined weight at a doubled lattice coordinate. -/
def weight4 : RefinedIndex → (Fin 3 → ℤ) → Fin 4 → ℤ
  | .inl i, z, b => oldWeight4 (some i) z b
  | .inr s, z, b => if b = s then 4 * oldWeight4 none z s else
      oldWeight4 none z b - oldWeight4 none z s

theorem weight4_vertex (i j : RefinedIndex) (a b : Fin 4) :
    4 * W (linear j) (origin j) (vertex i a) b =
      (weight4 j (doubleVertexCoord i a) b : ℝ) := by
  let x := vertex i a
  let z := doubleVertexCoord i a
  cases j with
  | inl j => exact oldWeight4_eq (some j) x z (doubleVertexCoord_eq i a) b
  | inr s =>
    have he (k : Fin 4) := oldWeight4_eq none x z (doubleVertexCoord_eq i a) k
    change 4 * W (childLinear s) (childOrigin s) x b = (weight4 (.inr s) z b : ℝ)
    rw [child_weight, weight4]
    by_cases h : b = s
    · rw [ite_eq_left h, ite_eq_left h, Int.cast_mul, Int.cast_ofNat, ← he s]
    · rw [ite_eq_right h, ite_eq_right h, Int.cast_sub, ← he b, ← he s]
      ring

private theorem vertex_separation_table :
    ∀ i j : RefinedIndex, ∀ a : Fin 4,
      (¬ ∀ b : Fin 4, 0 ≤ weight4 j (doubleVertexCoord i a) b) →
      ∃ b : Fin 4, weight4 j (doubleVertexCoord i a) b < 0 ∧
        ∀ k : Fin 4, weight4 j (doubleVertexCoord i k) b ≤ 0 := by
  decide

private theorem vertex_match_table :
    ∀ i j : RefinedIndex, ∀ a : Fin 4,
      (∀ b : Fin 4, 0 ≤ weight4 j (doubleVertexCoord i a) b) →
      ∃ b : Fin 4, ∀ k : Fin 3, doubleVertexCoord j b k = doubleVertexCoord i a k := by
  decide

private theorem vertex_separation (i j : RefinedIndex) (a : Fin 4)
    (ha : vertex i a ∉ closure (cell j : Set V)) :
    ∃ b, W (linear j) (origin j) (vertex i a) b < 0 ∧
      ∀ k, W (linear j) (origin j) (vertex i k) b ≤ 0 := by
  have hn : ¬ ∀ b, 0 ≤ weight4 j (doubleVertexCoord i a) b := by
    intro h
    apply ha
    apply (mem_closedTetrahedron_iff_affineWeight (linear j) (origin j) _).2
    intro b
    have hh : 0 ≤ (weight4 j (doubleVertexCoord i a) b : ℝ) := by exact_mod_cast h b
    rw [← weight4_vertex] at hh
    linarith
  obtain ⟨b, hb, hk⟩ := vertex_separation_table i j a hn
  refine ⟨b, ?_, fun k => ?_⟩
  · have hh : (weight4 j (doubleVertexCoord i a) b : ℝ) < 0 := by exact_mod_cast hb
    rw [← weight4_vertex] at hh
    linarith
  · have hh : (weight4 j (doubleVertexCoord i k) b : ℝ) ≤ 0 := by exact_mod_cast hk k
    rw [← weight4_vertex] at hh
    linarith

private theorem vertex_match (i j : RefinedIndex) (a : Fin 4)
    (ha : vertex i a ∈ closure (cell j : Set V)) : ∃ b, vertex j b = vertex i a := by
  have hw := (mem_closedTetrahedron_iff_affineWeight (linear j) (origin j) _).1 ha
  have htable (b : Fin 4) : 0 ≤ weight4 j (doubleVertexCoord i a) b := by
    have hh : 0 ≤ (weight4 j (doubleVertexCoord i a) b : ℝ) := by
      rw [← weight4_vertex]
      exact mul_nonneg (by norm_num) (hw b)
    exact_mod_cast hh
  obtain ⟨b, hb⟩ := vertex_match_table i j a htable
  refine ⟨b, ?_⟩
  ext k
  have h₁ := doubleVertexCoord_eq j b k
  have h₂ := doubleVertexCoord_eq i a k
  rw [hb k] at h₁
  linarith

/-- The centroid subdivision is face-to-face in physical coordinates. -/
theorem shared_faces (i j : RefinedIndex) :
    ∃ s t : Finset (Fin 4),
      closure (cell i : Set V) ∩ closure (cell j : Set V) =
        poissonTetrahedronFace (linear i) (origin i) s ∧
      vertex i '' (s : Set (Fin 4)) = vertex j '' (t : Set (Fin 4)) :=
  tetrahedralAffine_shared_faces_of_separating_vertices _ _ _ _
    (vertex_separation i j) (vertex_match i j) (vertex_match j i)

/-- The eight tetrahedra form a conforming physical mesh of the unit cube. -/
def mesh : PoissonTetrahedralMesh cube RefinedIndex where
  linear := linear
  origin := origin
  cell_le := cell_le_cube
  closure_eq := closure_cube_eq
  cell_disjoint := pairwise_disjoint_cell
  bounded := axisBox_isBounded _ _
  shared_faces := shared_faces
  boundary_faces := cube_boundary_faces_of_closed_cover linear origin cell_le_cube closure_cube_eq

/-- The unchanged corner cell containing the origin. -/
abbrev cornerCell : RefinedIndex := .inl (0 : Fin 4)

private theorem corner_vertex_table :
    ∀ j : RefinedIndex, j ≠ cornerCell → ∀ a : Fin 4,
      ∃ k : Fin 3, doubleVertexCoord j a k ≠ doubleVertexCoord cornerCell 0 k := by
  decide

/-- Even after refining the central cell, only the unchanged corner
tetrahedron contains the origin as a vertex. -/
theorem corner_vertex_incidence (j : RefinedIndex) (hj : j ≠ cornerCell) (a : Fin 4) :
    vertex j a ≠ vertex cornerCell 0 := by
  obtain ⟨k, hk⟩ := corner_vertex_table j hj a
  intro h
  have hjk := doubleVertexCoord_eq j a k
  rw [h, doubleVertexCoord_eq] at hjk
  exact hk (by exact_mod_cast hjk.symm)

private theorem center_mem_cube : center ∈ (cube : Set V) :=
  mem_axisBox.2 fun _ => by norm_num [center]

/-- The identical corner pressure construction is a nonzero physical
mean-zero mode on the refined mesh and annihilates all no-slip velocities. -/
theorem corner_pressure_annihilator :
    ∃ q : StokesPressure cube, IsTetrahedronTaylorHoodPressure mesh q ∧ q ≠ 0 ∧
      ∀ u : stokesTetrahedronP2Velocity mesh, stokesPressureForm cube q u = 0 :=
  stokesTetrahedronTaylorHood_cornerPressureAnnihilator_of_boundary_faces mesh
    ⟨center, center_mem_cube⟩ cornerCell 0 corner_vertex_incidence
    FiveTetrahedralCube.corner_boundary_faces

/-- The physical centroid is an interior quadratic node of the subdivision. -/
theorem center_freeNode : center ∈ mesh.freeNodes (p2Node (d := 3)) := by
  constructor
  · refine ⟨⟨.inr (0 : Fin 4), .inl (0 : Fin 4)⟩, ?_⟩
    change poissonTetrahedronVertex (childLinear 0) (childOrigin 0) 0 = center
    rw [child_vertex, childVertex, Function.update_self]
  · intro h
    exact h.2 (cube.isOpen.interior_eq.symm ▸ center_mem_cube)

/-- The homogeneous conforming unenriched quadratic velocity space on
the eight-cell mesh is nonzero. A free quadratic basis function is
supported at the inserted interior vertex. -/
theorem velocity_ne_bot : stokesTetrahedronP2Velocity mesh ≠ ⊥ := by
  classical
  let a : mesh.freeNodes (p2Node (d := 3)) := ⟨center, center_freeNode⟩
  let z : (mesh.freeNodes (p2Node (d := 3))) → ℝ := Pi.single a 1
  let u := stokesTetrahedronP2VelocityExpansion mesh (fun _ => z)
  have hu : u ∈ stokesTetrahedronP2Velocity mesh := ⟨fun _ => z, rfl⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hu
  have he : (mesh.p2FreeExpansion z).val = 0 :=
    congrArg (fun v : StokesVelocity cube => v 0) hu
  have hp : mesh.p2FreeExpansion z = mesh.p2FreeExpansion 0 := by
    rw [map_zero]
    exact Subtype.ext he
  have hz := congrFun (mesh.p2FreeExpansion_injective hp) a
  simp [z] at hz

/-- The origin is isolated in the actual free-midpoint graph of its
one-ring facet patch. The only cell incident to it has boundary midpoints. -/
theorem corner_patchNeighborSet_eq_empty :
    (stokesTetrahedronFacetPatchFreeEdgeGraph mesh cornerCell).neighborSet
      (stokesTetrahedronFacetPatchCenterVertex mesh cornerCell 0) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  change (stokesTetrahedronFacetPatchFreeEdgeGraph mesh cornerCell).Adj
    (stokesTetrahedronFacetPatchCenterVertex mesh cornerCell 0) x at hx
  obtain ⟨_, j, _, a, b, hab, he, ha, _⟩ := hx
  have hj : j = cornerCell := by
    by_contra hn
    exact corner_vertex_incidence j hn a ha
  subst j
  exact ((mem_stokesTetrahedronFreeEdges mesh).1 he).2
    (FiveTetrahedralCube.quadratic_nodes_boundary FiveTetrahedralCube.cornerCell
      (.inr (stokesTetrahedronEdgeOf a b hab)))

/-- The eight-cell physical example is outside the proved stable
one-ring free-midpoint mesh class. -/
theorem not_facetPatchEdgeConnected : ¬ StokesTetrahedronFacetPatchEdgeConnected mesh := by
  intro h
  have hne : stokesTetrahedronFacetPatchCenterVertex mesh cornerCell 0 ≠
      stokesTetrahedronFacetPatchCenterVertex mesh cornerCell 1 := by
    intro he
    have hv : vertex cornerCell 0 = vertex cornerCell 1 :=
      congrArg Subtype.val he
    have h₀ := doubleVertexCoord_eq cornerCell (0 : Fin 4) (0 : Fin 3)
    have h₁ := doubleVertexCoord_eq cornerCell (1 : Fin 4) (0 : Fin 3)
    rw [hv] at h₀
    have hzero : doubleVertexCoord cornerCell 0 0 = 0 := by decide
    have htwo : doubleVertexCoord cornerCell 1 0 = 2 := by decide
    rw [hzero] at h₀
    rw [htwo] at h₁
    norm_num at h₀ h₁
    linarith
  exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hne
    corner_patchNeighborSet_eq_empty (h cornerCell 0 1)

end
end ElmanSilvesterWathen.Chapter03.FiveTetrahedralCube.CentroidSplit
