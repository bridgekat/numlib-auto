/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ParityTetrahedralCubePlanes

/-! # Actual conforming parity meshes and closed-cell refinement -/

namespace ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube

open Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => tetrahedralAffineWeight
local notation "refLinear" => FiveTetrahedralCube.linear
local notation "refOrigin" => FiveTetrahedralCube.origin

/-- The normalized chart vertex is the original vertex of the reference subdivision. -/
theorem localPoint_vertex {N : ℕ} (hN : 0 < N) (i : CellIndex N) (b : Fin 4) :
    localPoint hN i.1 (vertex hN i b) = FiveTetrahedralCube.vertex i.2 b := by
  ext k
  rw [localPoint_apply, relativeCoord, latticeVertex_eq, latticeVertex, Int.cast_add,
    add_sub_cancel_left, FiveTetrahedralCube.vertex_coordinate]
  by_cases hk : flips (parity i.1) k <;> simp [vertexBit, flipCoord, hk]

private def bitInt (z : Fin 3 → Fin 2) (k : Fin 3) : ℤ := (z k : ℕ)

private theorem vertexMatch_table :
    ∀ (i : FiveTetrahedralCube.CellIndex) (z : Fin 3 → Fin 2),
      (∀ a : Fin 4, 0 ≤ FiveTetrahedralCube.twiceWeight i (bitInt z) a) →
      ∃ b : Fin 4, ∀ k, FiveTetrahedralCube.vertexCoord i b k = bitInt z k := by
  decide

/-- Every grid point in a closed parity tetrahedron is a physical vertex of that cell. -/
theorem vertex_of_latticePoint {N : ℕ} (hN : 0 < N) (i : CellIndex N) {x : V}
    (hx : x ∈ closure (cell hN i : Set V)) (z : Fin 3 → ℤ)
    (hz : ∀ k, (N : ℝ) * x k = (z k : ℝ)) : ∃ b : Fin 4, vertex hN i b = x := by
  let u (k : Fin 3) : ℤ := flipCoord (parity i.1) k (z k - lower i.1 k)
  have hu (k : Fin 3) : localPoint hN i.1 x k = (u k : ℝ) := by
    rw [localPoint_apply, relativeCoord, hz]
    by_cases hk : flips (parity i.1) k <;> simp [u, flipCoord, hk]
  have hr := (mem_closure_cell_iff hN i x).1 hx
  have hc := closure_mono (SetLike.coe_subset_coe.2 (FiveTetrahedralCube.cell_le_cube i.2)) hr
  have hb (k : Fin 3) : u k = 0 ∨ u k = 1 := by
    have hh := closure_axisBox_subset (fun _ => 0) (fun _ => 1) hc k
    change 0 ≤ localPoint hN i.1 x k ∧ localPoint hN i.1 x k ≤ 1 at hh
    rw [hu] at hh
    have h₀ : 0 ≤ u k := by exact_mod_cast hh.1
    have h₁ : u k ≤ 1 := by exact_mod_cast hh.2
    omega
  let bits (k : Fin 3) : Fin 2 := ⟨(u k).toNat, by rcases hb k with h | h <;> simp [h]⟩
  have hbits (k : Fin 3) : bitInt bits k = u k := by
    change ((u k).toNat : ℤ) = u k
    rcases hb k with h | h <;> simp [h]
  have hw := (mem_closedTetrahedron_iff_affineWeight (refLinear i.2) (refOrigin i.2) _).1 hr
  have hz' (a : Fin 4) : 0 ≤ FiveTetrahedralCube.twiceWeight i.2 (bitInt bits) a := by
    have he := FiveTetrahedralCube.twiceWeight_eq i.2 (localPoint hN i.1 x) (bitInt bits)
      (fun k => by rw [hbits, hu]) a
    have hp : 0 ≤ (FiveTetrahedralCube.twiceWeight i.2 (bitInt bits) a : ℝ) := by
      rw [← he]
      exact mul_nonneg (by norm_num) (hw a)
    exact_mod_cast hp
  obtain ⟨b, he⟩ := vertexMatch_table i.2 bits hz'
  refine ⟨b, ?_⟩
  have heq : localPoint hN i.1 (vertex hN i b) = localPoint hN i.1 x := by
    rw [localPoint_vertex]
    ext k
    rw [FiveTetrahedralCube.vertex_coordinate, he, hbits, hu]
  exact localPoint_injective hN i.1 heq

private theorem physical_vertex_match {N : ℕ} (hN : 0 < N) (i j : CellIndex N) (a : Fin 4)
    (ha : vertex hN i a ∈ closure (cell hN j : Set V)) :
    ∃ b, vertex hN j b = vertex hN i a :=
  vertex_of_latticePoint hN j ha (latticeVertex i a) (latticeVertex_eq hN i a)

/-- All closed tetrahedral intersections are whole faces with identical physical vertices. -/
theorem shared_faces {N : ℕ} (hN : 0 < N) (i j : CellIndex N) :
    ∃ s t : Finset (Fin 4),
      closure (cell hN i : Set V) ∩ closure (cell hN j : Set V) =
        poissonTetrahedronFace (linear hN i) (origin hN i) s ∧
      vertex hN i '' (s : Set (Fin 4)) = vertex hN j '' (t : Set (Fin 4)) :=
  tetrahedralAffine_shared_faces_of_vertex_certificate _ _ _ _
    (weight_vertex_sign_of_odd_stride (m := 1) (by decide) (by decide) hN hN (by simp) j i)
    (physical_vertex_match hN i j) (physical_vertex_match hN j i)

/-- The conforming physical parity tetrahedral mesh for any positive Cartesian side count. -/
def mesh {N : ℕ} (hN : 0 < N) : PoissonTetrahedralMesh cube (CellIndex N) where
  linear := linear hN
  origin := origin hN
  cell_le := cell_le_cube hN
  closure_eq := closure_cube_eq hN
  cell_disjoint := pairwise_disjoint_cell hN
  bounded := axisBox_isBounded _ _
  shared_faces := shared_faces hN
  boundary_faces := FiveTetrahedralCube.cube_boundary_faces_of_closed_cover
    (linear hN) (origin hN) (cell_le_cube hN) (closure_cube_eq hN)

private theorem cell_nonempty {N : ℕ} (hN : 0 < N) (j : CellIndex N) :
    (cell hN j : Set V).Nonempty := by
  let u : V := WithLp.toLp 2 (fun _ => 1 / 4)
  refine ⟨linear hN j u + origin hN j, ?_⟩
  change (linear hN j).symm (linear hN j u + origin hN j) +
    -((linear hN j).symm (origin hN j)) ∈ referenceTetrahedron
  rw [map_add, add_neg_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact mem_referenceTetrahedron.2
    ⟨fun _ => by norm_num [u], by norm_num [u, Fin.sum_univ_three]⟩

/-- A positive odd integer subdivision stride yields actual closed-cell refinement. -/
theorem exists_coarse_cell_containing {m N M : ℕ} (hm : 0 < m) (hodd : (m : ℤ) % 2 = 1)
    (hN : 0 < N) (hM : 0 < M) (hMN : M = m * N) (j : CellIndex M) :
    ∃ i : CellIndex N, closure (cell hM j : Set V) ⊆ closure (cell hN i : Set V) := by
  obtain ⟨y, hy⟩ := cell_nonempty hM j
  have hc : y ∈ closure (cube : Set V) := subset_closure (cell_le_cube hM j hy)
  rw [closure_cube_eq hN] at hc
  obtain ⟨i, hi⟩ := mem_iUnion.1 hc
  refine ⟨i, fun x hx => (mem_closedTetrahedron_iff_affineWeight
    (linear hN i) (origin hN i) x).2 fun a => ?_⟩
  let w := W (linear hN i) (origin hN i)
  let f := W (linear hM j) (origin hM j)
  have hneg (h : ∀ b, w (vertex hM j b) a ≤ 0) (b : Fin 4) :
      0 ≤ w (vertex hM j b) a := by
    have hfy := (mem_openTetrahedron_iff_affineWeight (linear hM j) (origin hM j) y).1 hy
    have hwy := (mem_closedTetrahedron_iff_affineWeight (linear hN i) (origin hN i) y).1 hi a
    have hsum : (∑ k : Fin 4, f y k * -w (vertex hM j k) a) ≤ 0 := by
      simp only [mul_neg, Finset.sum_neg_distrib, f, w, tetrahedralAffine_weighted_weight]
      exact neg_nonpos.2 hwy
    have hs : f y b * -w (vertex hM j b) a ≤
        ∑ k : Fin 4, f y k * -w (vertex hM j k) a :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hfy k).le (neg_nonneg.2 (h k)))
        (Finset.mem_univ b)
    exact neg_nonpos.1 (nonpos_of_mul_nonpos_right (hs.trans hsum) (hfy b))
  have hv : ∀ b, 0 ≤ w (vertex hM j b) a :=
    (weight_vertex_sign_of_odd_stride hm hodd hN hM hMN i j a).elim id hneg
  have hfx := (mem_closedTetrahedron_iff_affineWeight (linear hM j) (origin hM j) x).1 hx
  rw [← tetrahedralAffine_weighted_weight (linear hM j) (linear hN i)
    (origin hM j) (origin hN i) x a]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (hfx b) (hv b)

end
end ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube
