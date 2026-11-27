/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralCells
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralFiniteFaceCertificate

/-! # The four corner tetrahedra and the central tetrahedron of the unit cube -/

namespace ElmanSilvesterWathen.Chapter03.FiveTetrahedralCube

open Approximation Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The physical domain is the open unit cube. -/
abbrev cube : Opens V := Chapter02.KuhnTetrahedra.unitCube

/-- The four corner cells are indexed by their even-parity cube vertices.
The remaining index stands for the central tetrahedron. -/
abbrev CellIndex := Option (Fin 4)

/-- The even-parity vertices in the order used by the central face equations. -/
def cornerCoord (i : Fin 4) : Fin 3 → ℤ :=
  ![![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] i

private theorem cornerCoord_cases : ∀ i k, cornerCoord i k = 0 ∨ cornerCoord i k = 1 := by
  decide

/-- A signed coordinate direction points from its corner into the cube. -/
def cornerSign (i : Fin 4) (k : Fin 3) : ℤ := 1 - 2 * cornerCoord i k

private theorem cornerSign_mul_self : ∀ i k, cornerSign i k * cornerSign i k = 1 := by
  decide

private def cornerLinearEquiv (i : Fin 4) : V ≃ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun k => (cornerSign i k : ℝ) * x k)
  invFun x := WithLp.toLp 2 (fun k => (cornerSign i k : ℝ) * x k)
  left_inv x := by
    ext k
    change (cornerSign i k : ℝ) * ((cornerSign i k : ℝ) * x k) = _
    have h : (cornerSign i k : ℝ) * (cornerSign i k : ℝ) = 1 := by
      exact_mod_cast cornerSign_mul_self i k
    rw [← mul_assoc, h, one_mul]
  right_inv x := by
    ext k
    change (cornerSign i k : ℝ) * ((cornerSign i k : ℝ) * x k) = _
    have h : (cornerSign i k : ℝ) * (cornerSign i k : ℝ) = 1 := by
      exact_mod_cast cornerSign_mul_self i k
    rw [← mul_assoc, h, one_mul]
  map_add' x y := by
    ext k
    change (cornerSign i k : ℝ) * (x + y) k =
      (cornerSign i k : ℝ) * x k + (cornerSign i k : ℝ) * y k
    rw [PiLp.add_apply, mul_add]
  map_smul' r x := by
    ext k
    change (cornerSign i k : ℝ) * (r • x) k = r * ((cornerSign i k : ℝ) * x k)
    rw [PiLp.smul_apply, smul_eq_mul]
    ring

private def centralLinear (x : V) : V :=
  WithLp.toLp 2 ![-x 1 - x 2, -x 0 - x 2, -x 0 - x 1]

private def centralInverse (x : V) : V :=
  WithLp.toLp 2 ![(x 0 - x 1 - x 2) / 2, (x 1 - x 0 - x 2) / 2, (x 2 - x 0 - x 1) / 2]

private def centralLinearEquiv : V ≃ₗ[ℝ] V where
  toFun := centralLinear
  invFun := centralInverse
  left_inv x := by
    ext k
    fin_cases k <;> simp [centralLinear, centralInverse] <;> ring
  right_inv x := by
    ext k
    fin_cases k <;> simp [centralLinear, centralInverse] <;> ring
  map_add' x y := by
    ext k
    fin_cases k <;> simp [centralLinear, PiLp.add_apply] <;> ring
  map_smul' r x := by
    ext k
    fin_cases k <;> simp [centralLinear, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The physical linear parts of all five affine tetrahedra. -/
def linear : CellIndex → V ≃L[ℝ] V
  | some i => (cornerLinearEquiv i).toContinuousLinearEquiv
  | none => centralLinearEquiv.toContinuousLinearEquiv

/-- The reference origin maps to its even corner or to the vertex $(1,1,1)$. -/
def origin : CellIndex → V
  | some i => WithLp.toLp 2 (fun k => (cornerCoord i k : ℝ))
  | none => WithLp.toLp 2 (fun _ => 1)

/-- An actual open tetrahedron of the five-cell cube subdivision. -/
def cell (i : CellIndex) : Opens V := poissonAffineTetrahedron (linear i) (origin i)

/-- The physical vertices of a chart in reference-simplex order. -/
abbrev vertex (i : CellIndex) (a : Fin 4) : V := poissonTetrahedronVertex (linear i) (origin i) a

/-- Signed distance from a corner along one coordinate, affine on the cube. -/
def cornerLocal (i : Fin 4) (x : V) (k : Fin 3) : ℝ :=
  (cornerSign i k : ℝ) * (x k - (cornerCoord i k : ℝ))

theorem corner_pullback (i : Fin 4) (x : V) (k : Fin 3) :
    (linear (some i)).symm (x - origin (some i)) k = cornerLocal i x k := rfl

private theorem cornerLocal_eq (i : Fin 4) (x : V) (k : Fin 3) :
    cornerLocal i x k = if cornerCoord i k = 0 then x k else 1 - x k := by
  rcases cornerCoord_cases i k with h | h
  · simp [cornerLocal, cornerSign, h]
  · simp [cornerLocal, cornerSign, h]

private theorem cornerLocal_Ioo (i : Fin 4) (x : V) (k : Fin 3) :
    cornerLocal i x k ∈ Ioo (0 : ℝ) 1 ↔ x k ∈ Ioo (0 : ℝ) 1 := by
  rw [cornerLocal_eq]
  split_ifs
  · rfl
  · rw [mem_Ioo, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem cornerLocal_Icc (i : Fin 4) (x : V) (k : Fin 3) :
    cornerLocal i x k ∈ Icc (0 : ℝ) 1 ↔ x k ∈ Icc (0 : ℝ) 1 := by
  rw [cornerLocal_eq]
  split_ifs
  · rfl
  · rw [mem_Icc, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The affine sum of the three signed distances from an even cube corner. -/
def cornerDistance (i : Fin 4) (x : V) : ℝ :=
  ![x 0 + x 1 + x 2, 2 + x 0 - x 1 - x 2, 2 - x 0 + x 1 - x 2,
    2 - x 0 - x 1 + x 2] i

theorem cornerDistance_eq_sum (i : Fin 4) (x : V) :
    cornerDistance i x = ∑ k, cornerLocal i x k := by
  fin_cases i <;>
    norm_num [cornerDistance, cornerLocal, cornerSign, cornerCoord, Fin.sum_univ_three] <;> ring

theorem corner_weight_zero (i : Fin 4) (x : V) :
    tetrahedralAffineWeight (linear (some i)) (origin (some i)) x 0 = 1 - cornerDistance i x := by
  rw [tetrahedralAffineWeight_zero, cornerDistance_eq_sum, Fin.sum_univ_three]
  simp only [corner_pullback]

/-- Each central face is the plane of constant unit distance from the
opposite even corner. The four barycentric weights use those same distances. -/
theorem central_weight (x : V) (i : Fin 4) :
    tetrahedralAffineWeight (linear none) (origin none) x i = (cornerDistance i x - 1) / 2 := by
  let y := x - origin none
  have hy (k : Fin 3) : y k = x k - 1 := rfl
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [tetrahedralAffineWeight_zero]
    change 1 - (centralInverse y 0 + centralInverse y 1 + centralInverse y 2) = _
    simp [centralInverse, hy, cornerDistance]
    ring
  · rw [tetrahedralAffineWeight_succ]
    change centralInverse y k = _
    fin_cases k <;> simp [centralInverse, hy, cornerDistance] <;> ring

private theorem mem_corner {i : Fin 4} {x : V} :
    x ∈ cell (some i) ↔
      (∀ k : Fin 3, 0 < cornerLocal i x k) ∧ cornerDistance i x < 1 := by
  change (linear (some i)).symm x + -(linear (some i)).symm (origin (some i)) ∈
    referenceTetrahedron ↔ _
  rw [← map_neg, ← map_add, ← sub_eq_add_neg, mem_referenceTetrahedron,
    cornerDistance_eq_sum, Fin.sum_univ_three]
  simp only [corner_pullback]

private theorem mem_closed_corner {i : Fin 4} {x : V} :
    x ∈ closure (cell (some i) : Set V) ↔
      (∀ k : Fin 3, 0 ≤ cornerLocal i x k) ∧ cornerDistance i x ≤ 1 := by
  rw [cell, mem_poissonAffineTetrahedron_closure, mem_closure_referenceTetrahedron_iff,
    cornerDistance_eq_sum, Fin.sum_univ_three]
  simp only [corner_pullback]

private theorem mem_center {x : V} :
    x ∈ cell none ↔ ∀ i, 1 < cornerDistance i x := by
  change x ∈ (poissonAffineTetrahedron (linear none) (origin none) : Set V) ↔ _
  rw [mem_openTetrahedron_iff_affineWeight]
  constructor
  · intro h i
    have hh := h i
    rw [central_weight] at hh
    linarith
  · intro h i
    rw [central_weight]
    linarith [h i]

private theorem mem_closed_center {x : V} :
    x ∈ closure (cell none : Set V) ↔ ∀ i, 1 ≤ cornerDistance i x := by
  rw [cell, mem_closedTetrahedron_iff_affineWeight]
  constructor
  · intro h i
    have hh := h i
    rw [central_weight] at hh
    linarith
  · intro h i
    rw [central_weight]
    linarith [h i]

/-- The actual affine open tetrahedra lie inside the physical cube. -/
theorem cell_le_cube (i : CellIndex) : cell i ≤ cube := by
  intro x hx
  apply mem_axisBox.2
  intro k
  cases i with
  | none =>
    have h := mem_center.1 hx
    have h0 : 1 < x 0 + x 1 + x 2 := h 0
    have h1 : 1 < 2 + x 0 - x 1 - x 2 := h 1
    have h2 : 1 < 2 - x 0 + x 1 - x 2 := h 2
    have h3 : 1 < 2 - x 0 - x 1 + x 2 := h 3
    fin_cases k
    · change 0 < x 0 ∧ x 0 < 1
      exact ⟨by linarith, by linarith⟩
    · change 0 < x 1 ∧ x 1 < 1
      exact ⟨by linarith, by linarith⟩
    · change 0 < x 2 ∧ x 2 < 1
      exact ⟨by linarith, by linarith⟩
  | some i =>
    obtain ⟨hp, hd⟩ := mem_corner.1 hx
    have hs : cornerLocal i x k ≤ cornerDistance i x := by
      rw [cornerDistance_eq_sum]
      exact Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ k)
    exact (cornerLocal_Ioo i x k).1 ⟨hp k, hs.trans_lt hd⟩

/-- The five closed affine tetrahedra cover the closed cube. -/
theorem closure_cube_eq :
    closure (cube : Set V) = ⋃ i : CellIndex, closure (cell i : Set V) := by
  classical
  apply Subset.antisymm
  · intro x hx
    by_cases h : ∀ i, 1 ≤ cornerDistance i x
    · exact mem_iUnion.2 ⟨none, mem_closed_center.2 h⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      refine mem_iUnion.2 ⟨some i, mem_closed_corner.2 ⟨fun k => ?_, le_of_lt (not_le.mp hi)⟩⟩
      exact ((cornerLocal_Icc i x k).2 (closure_axisBox_subset _ _ hx k)).1
  · exact iUnion_subset fun i => closure_mono (SetLike.coe_subset_coe.2 (cell_le_cube i))

private theorem cornerDistance_add_ge {i j : Fin 4} (hij : i ≠ j) {x : V}
    (hx : x ∈ cube) : 2 ≤ cornerDistance i x + cornerDistance j x := by
  have h (k : Fin 3) := mem_axisBox.1 hx k
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;> fin_cases j <;> first
  | exact (hij rfl).elim
  | simp [cornerDistance]; linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The five physical open tetrahedra have pairwise disjoint interiors. -/
theorem pairwise_disjoint_cell :
    Pairwise (fun i j : CellIndex => Disjoint (cell i : Set V) (cell j : Set V)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hx hy => ?_
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some j => exact ((mem_center.1 hx j).trans (mem_corner.1 hy).2).false
  | some i =>
    cases j with
    | none => exact ((mem_center.1 hy i).trans (mem_corner.1 hx).2).false
    | some j =>
      have hn : i ≠ j := fun h => hij (congrArg some h)
      have hd := cornerDistance_add_ge hn (cell_le_cube _ hx)
      linarith [(mem_corner.1 hx).2, (mem_corner.1 hy).2]


/-- Exact integral coordinates of all physical chart vertices. -/
def vertexCoord : CellIndex → Fin 4 → Fin 3 → ℤ
  | none, a => ![![1, 1, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] a
  | some i, a => Fin.cases (cornerCoord i)
      (fun j k => cornerCoord i k + if k = j then cornerSign i k else 0) a

/-- The integer vertex description represents precisely the physical chart vertices. -/
theorem vertex_coordinate (i : CellIndex) (a : Fin 4) (k : Fin 3) :
    vertex i a k = (vertexCoord i a k : ℝ) := by
  cases i with
  | none =>
    change centralLinear (WithLp.toLp 2 (SimplexLagrange.p1Node a)) k + 1 = _
    fin_cases a <;> fin_cases k <;>
      norm_num [centralLinear, vertexCoord, SimplexLagrange.p1Node, SimplexLagrange.point]
  | some i =>
    refine Fin.cases ?_ (fun j => ?_) a
    · change (cornerSign i k : ℝ) * SimplexLagrange.p1Node (0 : Fin 4) k +
        (cornerCoord i k : ℝ) = (cornerCoord i k : ℝ)
      simp [SimplexLagrange.p1Node, SimplexLagrange.point]
    · change (cornerSign i k : ℝ) * SimplexLagrange.p1Node j.succ k + (cornerCoord i k : ℝ) =
        ((cornerCoord i k + if k = j then cornerSign i k else 0 : ℤ) : ℝ)
      have h : SimplexLagrange.p1Node j.succ k = if k = j then (1 : ℝ) else 0 := by
        simp [SimplexLagrange.p1Node, SimplexLagrange.point]
      rw [h]
      by_cases he : k = j <;> simp [he, add_comm]

private def intLocal (i : Fin 4) (z : Fin 3 → ℤ) (k : Fin 3) : ℤ :=
  cornerSign i k * (z k - cornerCoord i k)

private def intDistance (i : Fin 4) (z : Fin 3 → ℤ) : ℤ := ∑ k, intLocal i z k

/-- Twice a reference weight at an integral physical point is integral
for each of the five explicit charts. -/
def twiceWeight : CellIndex → (Fin 3 → ℤ) → Fin 4 → ℤ
  | none, z, a => intDistance a z - 1
  | some i, z, a => Fin.cases (2 * (1 - intDistance i z)) (fun j => 2 * intLocal i z j) a

/-- The integer weight computation is exact at every integral physical point. -/
theorem twiceWeight_eq (j : CellIndex) (x : V) (z : Fin 3 → ℤ)
    (hz : ∀ k, x k = (z k : ℝ)) (b : Fin 4) :
    (2 : ℝ) * tetrahedralAffineWeight (linear j) (origin j) x b =
      (twiceWeight j z b : ℝ) := by
  have hlocal (k : Fin 4) (l : Fin 3) :
      (intLocal k z l : ℝ) = cornerLocal k x l := by
    rw [intLocal, Int.cast_mul, Int.cast_sub, cornerLocal, hz]
  have hdist (k : Fin 4) : (intDistance k z : ℝ) = cornerDistance k x := by
    rw [intDistance, Int.cast_sum, cornerDistance_eq_sum]
    exact Finset.sum_congr rfl fun l _ => hlocal k l
  change (2 : ℝ) * tetrahedralAffineWeight (linear j) (origin j) x b =
    (twiceWeight j z b : ℝ)
  cases j with
  | none =>
    rw [central_weight]
    change 2 * ((cornerDistance b x - 1) / 2) = ((intDistance b z - 1 : ℤ) : ℝ)
    rw [Int.cast_sub, Int.cast_one, hdist]
    ring
  | some j =>
    refine Fin.cases ?_ (fun k => ?_) b
    · rw [corner_weight_zero]
      change 2 * (1 - cornerDistance j x) = ((2 * (1 - intDistance j z) : ℤ) : ℝ)
      push_cast
      rw [hdist]
    · rw [tetrahedralAffineWeight_succ, corner_pullback]
      change 2 * cornerLocal j x k = ((2 * intLocal j z k : ℤ) : ℝ)
      push_cast
      rw [hlocal]

/-- The exact integer weight at a physical chart vertex. -/
theorem twiceWeight_vertex (i j : CellIndex) (a b : Fin 4) :
    (2 : ℝ) * tetrahedralAffineWeight (linear j) (origin j) (vertex i a) b =
      (twiceWeight j (vertexCoord i a) b : ℝ) :=
  twiceWeight_eq j (vertex i a) (vertexCoord i a) (vertex_coordinate i a) b

end
end ElmanSilvesterWathen.Chapter03.FiveTetrahedralCube
