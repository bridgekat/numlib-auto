/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularRedBoundaryLeaf

/-!
# Construction of conforming midpoint red refinements

Each child is described by barycentric inequalities in its parent triangle.
For a corner child the corresponding parent barycentric coordinate is at
least one half. The center child is characterized by upper bounds of one
half on all three parent coordinates. These descriptions give a conforming
subdivision, including on shared coarse edges. Iterating the construction
realizes the triangular pressure obstructions of §3.3.3 of [elman2014finite]
on a fixed domain with vanishing mesh size.
-/

namespace ElmanSilvesterWathen.Chapter03

open AffineMap Chapter01 EuclideanSpace Function MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

private def redReferenceVertices : Fin 4 → Fin 3 → V :=
  ![![!₂[0, 1 / 2], !₂[1 / 2, 0], !₂[1 / 2, 1 / 2]],
    ![!₂[0, 0], !₂[1 / 2, 0], !₂[0, 1 / 2]],
    ![!₂[1, 0], !₂[1 / 2, 1 / 2], !₂[1 / 2, 0]],
    ![!₂[0, 1], !₂[0, 1 / 2], !₂[1 / 2, 1 / 2]]]

private def redReferenceMap (i : Fin 4) : V → V :=
  triangleAffine (redReferenceVertices i 0) (redReferenceVertices i 1) (redReferenceVertices i 2)

private def redReferenceInv (i : Fin 4) (x : V) : V :=
  ![!₂[1 - 2 * x 1, 2 * (x 0 + x 1) - 1],
    !₂[2 * x 0, 2 * x 1],
    !₂[2 * x 1, 2 - 2 * (x 0 + x 1)],
    !₂[2 - 2 * (x 0 + x 1), 2 * x 0]] i

private theorem redReferenceMap_inv (i : Fin 4) (x : V) :
    redReferenceMap i (redReferenceInv i x) = x := by
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [redReferenceMap, redReferenceInv, redReferenceVertices, triangleAffine,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem redReferenceInv_map (i : Fin 4) (x : V) :
    redReferenceInv i (redReferenceMap i x) = x := by
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [redReferenceMap, redReferenceInv, redReferenceVertices, triangleAffine,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem mem_image_redReferenceMap (S : Set V) (i : Fin 4) (x : V) :
    x ∈ redReferenceMap i '' S ↔ redReferenceInv i x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [redReferenceInv_map]
  · intro h
    exact ⟨_, h, redReferenceMap_inv i x⟩

private theorem mem_closedReferenceTriangle_iff_baryCoord (x : V) :
    x ∈ closedReferenceTriangle ↔ ∀ j, 0 ≤ baryCoord j x := by
  change (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1) ↔ _
  constructor
  · intro hx j
    fin_cases j
    · change 0 ≤ 1 - x 0 - x 1
      linarith only [hx.2.2]
    · exact hx.1
    · exact hx.2.1
  · intro h
    have h₀ : 0 ≤ 1 - x 0 - x 1 := h 0
    exact ⟨h 1, h 2, by linarith only [h₀]⟩

private theorem redReferenceInv_center_baryCoord (x : V) (j : Fin 3) :
    baryCoord j (redReferenceInv 0 x) = 1 - 2 * baryCoord (j + 1) x := by
  fin_cases j <;> norm_num [redReferenceInv, baryCoord] <;> ring

private theorem redReferenceInv_corner_baryCoord (x : V) (a j : Fin 3) :
    baryCoord j (redReferenceInv a.succ x) =
      2 * baryCoord (j + a) x - if j = 0 then 1 else 0 := by
  fin_cases a <;> fin_cases j <;> norm_num [redReferenceInv, baryCoord] <;> ring

private theorem mem_redReferenceCenter_closed (x : V) :
    x ∈ redReferenceMap 0 '' closedReferenceTriangle ↔ ∀ j, baryCoord j x ≤ (1 / 2 : ℝ) := by
  rw [mem_image_redReferenceMap, mem_closedReferenceTriangle_iff_baryCoord]
  simp only [redReferenceInv_center_baryCoord]
  constructor
  · intro h k
    obtain ⟨j, hj⟩ := (Equiv.addRight (1 : Fin 3)).surjective k
    change j + 1 = k at hj
    linarith only [h j, show baryCoord (j + 1) x = baryCoord k x by rw [hj]]
  · intro h j
    linarith only [h (j + 1)]

private theorem mem_redReferenceCenter_open (x : V) :
    x ∈ redReferenceMap 0 '' referenceTriangle ↔ ∀ j, baryCoord j x < (1 / 2 : ℝ) := by
  rw [mem_image_redReferenceMap, mem_referenceTriangle_iff_baryCoord_pos]
  simp only [redReferenceInv_center_baryCoord]
  constructor
  · intro h k
    obtain ⟨j, hj⟩ := (Equiv.addRight (1 : Fin 3)).surjective k
    change j + 1 = k at hj
    linarith only [h j, show baryCoord (j + 1) x = baryCoord k x by rw [hj]]
  · intro h j
    linarith only [h (j + 1)]

private theorem mem_redReferenceCorner_closed (x : V) (a : Fin 3) :
    x ∈ redReferenceMap a.succ '' closedReferenceTriangle ↔
      (1 / 2 : ℝ) ≤ baryCoord a x ∧ ∀ j, 0 ≤ baryCoord j x := by
  rw [mem_image_redReferenceMap, mem_closedReferenceTriangle_iff_baryCoord]
  simp only [redReferenceInv_corner_baryCoord]
  constructor
  · intro h
    have ha := h 0
    simp only [zero_add, ite_true] at ha
    refine ⟨by linarith only [ha], fun k => ?_⟩
    obtain ⟨j, hj⟩ := (Equiv.addRight a).surjective k
    change j + a = k at hj
    have hj' := h j
    rw [hj] at hj'
    split at hj' <;> linarith only [hj']
  · rintro ⟨ha, h⟩ j
    split
    · rename_i hj
      rw [hj, zero_add]
      linarith only [ha]
    · linarith only [h (j + a)]

private theorem mem_redReferenceCorner_open (x : V) (a : Fin 3) :
    x ∈ redReferenceMap a.succ '' referenceTriangle ↔
      (1 / 2 : ℝ) < baryCoord a x ∧ ∀ j, 0 < baryCoord j x := by
  rw [mem_image_redReferenceMap, mem_referenceTriangle_iff_baryCoord_pos]
  simp only [redReferenceInv_corner_baryCoord]
  constructor
  · intro h
    have ha := h 0
    simp only [zero_add, ite_true] at ha
    refine ⟨by linarith only [ha], fun k => ?_⟩
    obtain ⟨j, hj⟩ := (Equiv.addRight a).surjective k
    change j + a = k at hj
    have hj' := h j
    rw [hj] at hj'
    split at hj' <;> linarith only [hj']
  · rintro ⟨ha, h⟩ j
    split
    · rename_i hj
      rw [hj, zero_add]
      linarith only [ha]
    · linarith only [h (j + a)]

variable {D : Opens V} (C : Triangulation D)

private theorem redReferenceVertices_affine (K : C.elems) (i : Fin 4) (j : Fin 3) :
    C.linearPart K (redReferenceVertices i j) + K.val 0 =
      stokesTriangleRedChildVertices C K i j := by
  have hmid (a b : Fin 3) :
      C.linearPart K (midpoint ℝ (referenceTriangleVertex a) (referenceTriangleVertex b)) +
        K.val 0 = midpoint ℝ (K.val a) (K.val b) := by
    rw [← C.affine_referenceTriangleVertex K a, ← C.affine_referenceTriangleVertex K b]
    simp only [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add]
    module
  have m₀₁ : midpoint ℝ (referenceTriangleVertex 0) (referenceTriangleVertex 1) =
      (!₂[1 / 2, 0] : V) := by
    ext k
    fin_cases k <;> norm_num [referenceTriangleVertex, midpoint_eq_smul_add, invOf_eq_inv,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have m₁₂ : midpoint ℝ (referenceTriangleVertex 1) (referenceTriangleVertex 2) =
      (!₂[1 / 2, 1 / 2] : V) := by
    ext k
    fin_cases k <;> norm_num [referenceTriangleVertex, midpoint_eq_smul_add, invOf_eq_inv,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have m₂₀ : midpoint ℝ (referenceTriangleVertex 2) (referenceTriangleVertex 0) =
      (!₂[0, 1 / 2] : V) := by
    ext k
    fin_cases k <;> norm_num [referenceTriangleVertex, midpoint_eq_smul_add, invOf_eq_inv,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have h₀₁ := hmid 0 1
  have h₁₂ := hmid 1 2
  have h₂₀ := hmid 2 0
  rw [m₀₁] at h₀₁
  rw [m₁₂] at h₁₂
  rw [m₂₀] at h₂₀
  fin_cases i <;> fin_cases j <;>
    first | exact h₀₁ | exact h₁₂ | exact h₂₀ | exact C.affine_referenceTriangleVertex K 0 |
      exact C.affine_referenceTriangleVertex K 1 | exact C.affine_referenceTriangleVertex K 2

private def redPhysicalMap (K : C.elems) (i : Fin 4) : V → V :=
  let v := stokesTriangleRedChildVertices C K i
  triangleAffine (v 0) (v 1) (v 2)

private theorem redPhysicalMap_eq (K : C.elems) (i : Fin 4) (x : V) :
    redPhysicalMap C K i x = C.linearPart K (redReferenceMap i x) + K.val 0 := by
  simp only [redPhysicalMap, ← redReferenceVertices_affine, redReferenceMap,
    triangleAffine, map_add, map_smul, map_sub]
  module

private def redParentRef (K : C.elems) (x : V) : V :=
  (C.linearPart K).symm (x - K.val 0)

private theorem redParentRef_affine (K : C.elems) (x : V) :
    redParentRef C K (C.linearPart K x + K.val 0) = x :=
  C.affine_symm K x

private theorem affine_redParentRef (K : C.elems) (x : V) :
    C.linearPart K (redParentRef C K x) + K.val 0 = x := by
  simp [redParentRef]

private theorem mem_redPhysicalMap_iff (K : C.elems) (i : Fin 4) (S : Set V) (x : V) :
    x ∈ redPhysicalMap C K i '' S ↔ redParentRef C K x ∈ redReferenceMap i '' S := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [redPhysicalMap_eq, redParentRef_affine]
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z, hz, by rw [redPhysicalMap_eq, he, affine_redParentRef]⟩

private def redOpen (K : C.elems) (i : Fin 4) : Set V :=
  redPhysicalMap C K i '' referenceTriangle

private def redClosed (K : C.elems) (i : Fin 4) : Set V :=
  redPhysicalMap C K i '' closedReferenceTriangle

private theorem redOpen_subset_parent (K : C.elems) (i : Fin 4) :
    redOpen C K i ⊆ C.K K := by
  intro x hx
  rw [redOpen, mem_redPhysicalMap_iff] at hx
  let p := redParentRef C K x
  have hp : p ∈ (referenceTriangle : Set V) := by
    rw [mem_referenceTriangle_iff_baryCoord_pos]
    refine Fin.cases ?_ (fun a => ?_) i hx
    · intro hm
      have h := (mem_redReferenceCenter_open p).mp hm
      have hs := sum_baryCoord p
      rw [Fin.sum_univ_three] at hs
      intro j
      fin_cases j
      · change 0 < baryCoord 0 p
        linarith only [hs, h 1, h 2]
      · change 0 < baryCoord 1 p
        linarith only [hs, h 0, h 2]
      · change 0 < baryCoord 2 p
        linarith only [hs, h 0, h 1]
    · intro hm
      exact ((mem_redReferenceCorner_open p a).mp hm).2
  change x ∈ (C.Kopens K : Set V)
  rw [← C.image_referenceTriangle K]
  exact ⟨p, hp, affine_redParentRef C K x⟩

private theorem redClosed_subset_parent (K : C.elems) (i : Fin 4) :
    redClosed C K i ⊆ C.closedK K := by
  intro x hx
  rw [redClosed, mem_redPhysicalMap_iff] at hx
  let p := redParentRef C K x
  have hp : p ∈ closedReferenceTriangle := by
    rw [mem_closedReferenceTriangle_iff_baryCoord]
    refine Fin.cases ?_ (fun a => ?_) i hx
    · intro hm
      have h := (mem_redReferenceCenter_closed p).mp hm
      have hs := sum_baryCoord p
      rw [Fin.sum_univ_three] at hs
      intro j
      fin_cases j
      · change 0 ≤ baryCoord 0 p
        linarith only [hs, h 1, h 2]
      · change 0 ≤ baryCoord 1 p
        linarith only [hs, h 0, h 2]
      · change 0 ≤ baryCoord 2 p
        linarith only [hs, h 0, h 1]
    · intro hm
      exact ((mem_redReferenceCorner_closed p a).mp hm).2
  rw [← C.image_closedReferenceTriangle K]
  exact ⟨p, hp, affine_redParentRef C K x⟩

private theorem parent_subset_iUnion_redClosed (K : C.elems) (x : V) (hx : x ∈ C.closedK K) :
    ∃ i : Fin 4, x ∈ redClosed C K i := by
  rw [← C.image_closedReferenceTriangle K] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hpos := (mem_closedReferenceTriangle_iff_baryCoord p).mp hp
  by_cases h : ∀ j, baryCoord j p ≤ (1 / 2 : ℝ)
  · refine ⟨0, ?_⟩
    rw [redClosed, mem_redPhysicalMap_iff, redParentRef_affine]
    exact (mem_redReferenceCenter_closed p).mpr h
  · push Not at h
    obtain ⟨a, ha⟩ := h
    refine ⟨a.succ, ?_⟩
    rw [redClosed, mem_redPhysicalMap_iff, redParentRef_affine]
    exact (mem_redReferenceCorner_closed p a).mpr ⟨ha.le, hpos⟩

private theorem baryCoord_add_le_one (p : V) (hp : ∀ j, 0 ≤ baryCoord j p)
    {a b : Fin 3} (hab : a ≠ b) : baryCoord a p + baryCoord b p ≤ 1 := by
  classical
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({a, b} : Finset (Fin 3))) (fun j _ _ => hp j)
  rw [Finset.sum_pair hab, sum_baryCoord] at hsum
  exact hsum

private theorem redOpen_disjoint_same_parent (K : C.elems) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (redOpen C K i) (redOpen C K j) := by
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  rw [redOpen, mem_redPhysicalMap_iff] at h₁ h₂
  let p := redParentRef C K x
  refine Fin.cases ?_ (fun a => ?_) i hij h₁
  · intro hi hx
    have h := (mem_redReferenceCenter_open p).mp hx
    refine Fin.cases ?_ (fun b => ?_) j hi h₂
    · exact fun hn _ => hn rfl
    · intro _ hy
      exact (not_lt_of_gt ((mem_redReferenceCorner_open p b).mp hy).1) (h b)
  · intro hi hx
    have ha := (mem_redReferenceCorner_open p a).mp hx
    refine Fin.cases ?_ (fun b => ?_) j hi h₂
    · intro _ hy
      exact (not_lt_of_gt ha.1) ((mem_redReferenceCenter_open p).mp hy a)
    · intro hn hy
      have hab : a ≠ b := fun h => hn (congrArg Fin.succ h)
      have hle := baryCoord_add_le_one p (fun k => (ha.2 k).le) hab
      have hb := (mem_redReferenceCorner_open p b).mp hy
      linarith only [ha.1, hb.1, hle]

private theorem redOpen_disjoint (K L : C.elems) (i j : Fin 4)
    (h : (K, i) ≠ (L, j)) : Disjoint (redOpen C K i) (redOpen C L j) := by
  by_cases hKL : K = L
  · subst L
    exact redOpen_disjoint_same_parent C K fun he => h (Prod.ext rfl he)
  · exact (C.pairwise_disjoint_K hKL).mono
      (redOpen_subset_parent C K i) (redOpen_subset_parent C L j)

private theorem redPhysicalMap_injective (K : C.elems) (i : Fin 4) :
    Injective (redPhysicalMap C K i) := by
  intro x y h
  rw [redPhysicalMap_eq, redPhysicalMap_eq] at h
  have he := (C.linearPart K).injective (add_right_cancel h)
  simpa only [redReferenceInv_map] using congrArg (redReferenceInv i) he

private theorem redChild_linearIndependent (K : C.elems) (i : Fin 4) :
    let v := stokesTriangleRedChildVertices C K i
    LinearIndependent ℝ ![v 1 - v 0, v 2 - v 0] := by
  intro v
  apply LinearIndependent.pair_iff.mpr
  intro r s h
  have hx := redPhysicalMap_injective C K i
    (show redPhysicalMap C K i (!₂[r, s] : V) = redPhysicalMap C K i (0 : V) by
      change v 0 + r • (v 1 - v 0) + s • (v 2 - v 0) =
        v 0 + (0 : ℝ) • (v 1 - v 0) + (0 : ℝ) • (v 2 - v 0)
      simpa only [zero_smul, add_zero, add_assoc] using congrArg (v 0 + ·) h)
  exact ⟨congrArg (fun q : V => q 0) hx, congrArg (fun q : V => q 1) hx⟩

private def redParentBary (K : C.elems) (x : V) (j : Fin 3) : ℝ :=
  baryCoord j (redParentRef C K x)

private theorem redParentBary_vertex (K : C.elems) (a j : Fin 3) :
    redParentBary C K (K.val a) j = if j = a then 1 else 0 := by
  rw [redParentBary, ← C.affine_referenceTriangleVertex K a, redParentRef_affine,
    baryCoord_apply_vertex]

private theorem redParentBary_lineMap (K : C.elems) {a b : Fin 3} (hab : a ≠ b)
    (t : ℝ) (j : Fin 3) :
    redParentBary C K (lineMap (K.val a) (K.val b) t) j =
      if j = a then 1 - t else if j = b then t else 0 := by
  have hmap : lineMap (K.val a) (K.val b) t =
      C.linearPart K (referenceTriangleVertex a +
        t • (referenceTriangleVertex b - referenceTriangleVertex a)) + K.val 0 := by
    rw [C.affine_vertex_lineMap, lineMap_apply_module', add_comm]
  rw [redParentBary, hmap, redParentRef_affine, baryCoord_lineMap,
    baryCoord_apply_vertex, baryCoord_apply_vertex]
  by_cases hj : j = a
  · subst j
    simp [hab, sub_eq_add_neg]
  · simp [hj]

private theorem redClosed_corner_mem (K : C.elems) (a : Fin 3) (x : V)
    (hx : x ∈ redClosed C K a.succ) :
    (1 / 2 : ℝ) ≤ redParentBary C K x a ∧ ∀ j, 0 ≤ redParentBary C K x j := by
  rw [redClosed, mem_redPhysicalMap_iff, mem_redReferenceCorner_closed] at hx
  exact hx

private theorem redClosed_center_mem (K : C.elems) (x : V) (hx : x ∈ redClosed C K 0) :
    ∀ j, redParentBary C K x j ≤ (1 / 2 : ℝ) := by
  rw [redClosed, mem_redPhysicalMap_iff, mem_redReferenceCenter_closed] at hx
  exact hx

private theorem redParentBary_nonneg (K : C.elems) (x : V) (hx : x ∈ C.closedK K) :
    ∀ j, 0 ≤ redParentBary C K x j := by
  rw [← C.image_closedReferenceTriangle K] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  simpa only [redParentBary, redParentRef_affine] using
    (mem_closedReferenceTriangle_iff_baryCoord p).mp hp

private theorem redChildVertex_corner_start (K : C.elems) (a : Fin 3) :
    stokesTriangleRedChildVertices C K a.succ 0 = K.val a := by
  fin_cases a <;> rfl

private theorem redChildVertex_corner_midpoint (K : C.elems) {a b : Fin 3} (hab : a ≠ b) :
    ∃ j : Fin 3, j ≠ 0 ∧
      stokesTriangleRedChildVertices C K a.succ j = midpoint ℝ (K.val a) (K.val b) := by
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, midpoint_comm (R := ℝ) _ _⟩
  · exact ⟨2, by decide, midpoint_comm (R := ℝ) _ _⟩
  · exact (hab rfl).elim
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, midpoint_comm (R := ℝ) _ _⟩
  · exact (hab rfl).elim

private theorem redChildVertex_center_midpoint (K : C.elems) {a b : Fin 3} (hab : a ≠ b) :
    ∃ j : Fin 3, stokesTriangleRedChildVertices C K 0 j = midpoint ℝ (K.val a) (K.val b) := by
  fin_cases a <;> fin_cases b
  all_goals first
  | exact (hab rfl).elim
  | exact ⟨0, rfl⟩
  | exact ⟨1, rfl⟩
  | exact ⟨2, rfl⟩
  | exact ⟨0, midpoint_comm (R := ℝ) _ _⟩
  | exact ⟨1, midpoint_comm (R := ℝ) _ _⟩
  | exact ⟨2, midpoint_comm (R := ℝ) _ _⟩

private theorem redClosed_child_at_vertex (K : C.elems) (a : Fin 3) (i : Fin 4)
    (hx : K.val a ∈ redClosed C K i) : i = a.succ := by
  refine Fin.cases ?_ (fun b => ?_) i hx
  · intro h
    have hle := redClosed_center_mem C K (K.val a) h a
    rw [redParentBary_vertex] at hle
    norm_num at hle
  · intro h
    have hle := (redClosed_corner_mem C K b (K.val a) h).1
    rw [redParentBary_vertex] at hle
    by_contra hn
    have hba : b ≠ a := fun he => hn (congrArg Fin.succ he)
    norm_num [hba] at hle

private theorem redClosed_child_at_left_half (K : C.elems) {a b : Fin 3} (hab : a ≠ b)
    (i : Fin 4) (t : ℝ) (ht : t < 1 / 2)
    (hx : lineMap (K.val a) (K.val b) t ∈ redClosed C K i) : i = a.succ := by
  set x : V := lineMap (K.val a) (K.val b) t with hxeq
  refine Fin.cases ?_ (fun c => ?_) i hx
  · intro h
    have hle := redClosed_center_mem C K x h a
    rw [hxeq, redParentBary_lineMap C K hab] at hle
    simp only [ite_true] at hle
    linarith only [hle, ht]
  · intro h
    have hle := (redClosed_corner_mem C K c x h).1
    rw [hxeq, redParentBary_lineMap C K hab] at hle
    by_contra hn
    have hca : c ≠ a := fun he => hn (congrArg Fin.succ he)
    simp only [ite_eq_right hca] at hle
    split at hle <;> linarith only [hle, ht]

private theorem midpoint_eq_lineMap_half (x y : V) :
    midpoint ℝ x y = lineMap x y (1 / 2 : ℝ) := by
  rw [midpoint, invOf_eq_inv, one_div]

private theorem redClosed_child_midpoint_vertex (K : C.elems) {a b : Fin 3} (hab : a ≠ b)
    (i : Fin 4) (hx : midpoint ℝ (K.val a) (K.val b) ∈ redClosed C K i) :
    ∃ j : Fin 3, stokesTriangleRedChildVertices C K i j = midpoint ℝ (K.val a) (K.val b) := by
  refine Fin.cases ?_ (fun c => ?_) i hx
  · exact fun _ => redChildVertex_center_midpoint C K hab
  · intro h
    have hle := (redClosed_corner_mem C K c _ h).1
    rw [midpoint_eq_lineMap_half, redParentBary_lineMap C K hab] at hle
    by_cases hca : c = a
    · subst c
      obtain ⟨j, _, hj⟩ := redChildVertex_corner_midpoint C K hab
      exact ⟨j, hj⟩
    by_cases hcb : c = b
    · subst c
      obtain ⟨j, _, hj⟩ := redChildVertex_corner_midpoint C K hab.symm
      exact ⟨j, hj.trans (midpoint_comm (R := ℝ) _ _)⟩
    norm_num [hca, hcb] at hle

private theorem redParentBary_sum (K : C.elems) (x : V) :
    ∑ j, redParentBary C K x j = 1 :=
  sum_baryCoord _

private theorem redParentBary_reconstruct (K : C.elems) (x : V) :
    (∑ j, redParentBary C K x j • K.val j) = x := by
  calc
    (∑ j, redParentBary C K x j • K.val j) =
        C.linearPart K (redParentRef C K x) + K.val 0 := by
      rw [show C.linearPart K (redParentRef C K x) + K.val 0 =
        triangleAffine (K.val 0) (K.val 1) (K.val 2) (redParentRef C K x) from
          congrFun (C.affine_eq_triangleAffine K) _, triangleAffine_eq_barycentric]
      exact Finset.sum_congr rfl fun j _ => by fin_cases j <;> rfl
    _ = x := affine_redParentRef C K x

private def redCellsMeet (v w : Fin 3 → V) (x : V) : Prop :=
  (∃ a b : Fin 3, x = v a ∧ v a = w b) ∨
    (∃ a b a' b' : Fin 3, a ≠ b ∧ v a = w a' ∧ v b = w b' ∧
      x ∈ segment ℝ (v a) (v b))

private theorem redCellsMeet_swap {v w : Fin 3 → V} {x : V}
    (hv : Injective v) (h : redCellsMeet v w x) : redCellsMeet w v x := by
  rcases h with ⟨a, b, hx, h⟩ | ⟨a, b, a', b', hab, ha, hb, hx⟩
  · exact Or.inl ⟨b, a, hx.trans h, h.symm⟩
  · refine Or.inr ⟨a', b', a, b, ?_, ha.symm, hb.symm, ?_⟩
    · exact fun he => hab (hv (ha.trans (he ▸ hb.symm)))
    · rwa [← ha, ← hb]

private theorem redChild_vertex_injective (K : C.elems) (i : Fin 4) :
    Injective (stokesTriangleRedChildVertices C K i) := by
  have he (a : Fin 3) : redPhysicalMap C K i (referenceTriangleVertex a) =
      stokesTriangleRedChildVertices C K i a := by
    rw [redPhysicalMap, triangleAffine_referenceTriangleVertex]
    fin_cases a <;> rfl
  intro a b hab
  have h := redPhysicalMap_injective C K i ((he a).trans (hab.trans (he b).symm))
  have h₀ := congrArg (fun x : V => x 0) h
  have h₁ := congrArg (fun x : V => x 1) h
  fin_cases a <;> fin_cases b <;> try rfl
  · norm_num [referenceTriangleVertex] at h₀
  · norm_num [referenceTriangleVertex] at h₁
  · norm_num [referenceTriangleVertex] at h₀
  · norm_num [referenceTriangleVertex] at h₀
  · norm_num [referenceTriangleVertex] at h₁
  · norm_num [referenceTriangleVertex] at h₀

private theorem midpoint_same_left_injective (x : V) : Injective (midpoint ℝ x) := by
  intro y z h
  have he := (midpoint_eq_midpoint_iff_vsub_eq_vsub ℝ).mp h
  have hs : z - y = 0 := by simpa only [vsub_eq_sub, sub_self] using he.symm
  exact (sub_eq_zero.mp hs).symm

private theorem redClosed_center_corner_meet (K : C.elems) (a : Fin 3) (x : V)
    (h₀ : x ∈ redClosed C K 0) (ha : x ∈ redClosed C K a.succ) :
    redCellsMeet (stokesTriangleRedChildVertices C K 0)
      (stokesTriangleRedChildVertices C K a.succ) x := by
  let weight := redParentBary C K x
  have hcenter := redClosed_center_mem C K x h₀
  have hcorner := redClosed_corner_mem C K a x ha
  have htip : weight a = 1 / 2 := le_antisymm (hcenter a) hcorner.1
  have hsum : weight a + weight (a + 1) + weight (a + 2) = 1 := by
    have h := (Equiv.sum_comp (Equiv.addLeft a) weight).trans (redParentBary_sum C K x)
    change (∑ j : Fin 3, weight (a + j)) = 1 at h
    rwa [Fin.sum_univ_three, add_zero] at h
  have hrep : weight a • K.val a + weight (a + 1) • K.val (a + 1) +
      weight (a + 2) • K.val (a + 2) = x := by
    let f : Fin 3 → V := fun j => weight j • K.val j
    have h := (Equiv.sum_comp (Equiv.addLeft a) f).trans (redParentBary_reconstruct C K x)
    change (∑ j : Fin 3, f (a + j)) = x at h
    rw [Fin.sum_univ_three, add_zero] at h
    exact h
  have ha₁ : ∀ a : Fin 3, a ≠ a + 1 := by decide
  have ha₂ : ∀ a : Fin 3, a ≠ a + 2 := by decide
  have hab : ∀ a : Fin 3, a + 1 ≠ a + 2 := by decide
  let A := K.val a
  let B := K.val (a + 1)
  let E := K.val (a + 2)
  obtain ⟨i, hi⟩ := redChildVertex_center_midpoint C K (ha₁ a)
  obtain ⟨j, hj⟩ := redChildVertex_center_midpoint C K (ha₂ a)
  obtain ⟨i', _, hi'⟩ := redChildVertex_corner_midpoint C K (ha₁ a)
  obtain ⟨j', _, hj'⟩ := redChildVertex_corner_midpoint C K (ha₂ a)
  refine Or.inr ⟨i, j, i', j', ?_, hi.trans hi'.symm, hj.trans hj'.symm, ?_⟩
  · intro h
    have he : midpoint ℝ A B = midpoint ℝ A E := hi.symm.trans (h ▸ hj)
    exact hab a ((poissonTriangleSimplex C K).independent.injective
      (midpoint_same_left_injective A he))
  · rw [hi, hj, segment_eq_image_lineMap]
    refine ⟨2 * weight (a + 2), ⟨by linarith only [hcorner.2 (a + 2)],
      by linarith only [hcenter (a + 2)]⟩, ?_⟩
    have hweight : weight (a + 1) = 1 / 2 - weight (a + 2) := by linarith only [hsum, htip]
    calc
      _ = weight a • A + weight (a + 1) • B + weight (a + 2) • E := by
        rw [lineMap_apply_module, midpoint_eq_smul_add, midpoint_eq_smul_add,
          htip, hweight]
        simp only [invOf_eq_inv]
        module
      _ = x := hrep

private theorem redClosed_distinct_corners_meet (K : C.elems) {a b : Fin 3} (hab : a ≠ b)
    (x : V) (ha : x ∈ redClosed C K a.succ) (hb : x ∈ redClosed C K b.succ) :
    redCellsMeet (stokesTriangleRedChildVertices C K a.succ)
      (stokesTriangleRedChildVertices C K b.succ) x := by
  classical
  let weight := redParentBary C K x
  let y := midpoint ℝ (K.val a) (K.val b)
  have hA := redClosed_corner_mem C K a x ha
  have hB := redClosed_corner_mem C K b x hb
  have hp : weight a + weight b ≤ 1 := baryCoord_add_le_one (redParentRef C K x) hA.2 hab
  have hqa : weight a = 1 / 2 := by linarith only [hA.1, hB.1, hp]
  have hqb : weight b = 1 / 2 := by linarith only [hA.1, hB.1, hp]
  have hcoord (j : Fin 3) : weight j = redParentBary C K y j := by
    rw [show y = lineMap (K.val a) (K.val b) (1 / 2 : ℝ) from midpoint_eq_lineMap_half _ _,
      redParentBary_lineMap C K hab]
    by_cases hj₁ : j = a
    · subst j
      norm_num [hqa]
    by_cases hj₂ : j = b
    · subst j
      simp [hj₁, hqb]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (insert j ({a, b} : Finset (Fin 3)))) (fun k _ _ => hA.2 k)
    have hj' : j ∉ ({a, b} : Finset (Fin 3)) := by simp [hj₁, hj₂]
    rw [Finset.sum_insert hj', Finset.sum_pair hab, redParentBary_sum] at hle
    simp only [ite_eq_right hj₁, ite_eq_right hj₂]
    exact le_antisymm (by linarith only [hle, hqa, hqb]) (hA.2 j)
  have he : x = y := calc
    x = ∑ j, weight j • K.val j := (redParentBary_reconstruct C K x).symm
    _ = ∑ j, redParentBary C K y j • K.val j := by simp only [hcoord]
    _ = y := redParentBary_reconstruct C K y
  obtain ⟨i, _, hi⟩ := redChildVertex_corner_midpoint C K hab
  obtain ⟨j, _, hj⟩ := redChildVertex_corner_midpoint C K hab.symm
  exact Or.inl ⟨i, j, he.trans hi.symm, hi.trans ((midpoint_comm (R := ℝ) _ _).trans hj.symm)⟩

private theorem redClosed_sameParent_meet (K : C.elems) {i j : Fin 4} (hij : i ≠ j) (x : V)
    (hi : x ∈ redClosed C K i) (hj : x ∈ redClosed C K j) :
    redCellsMeet (stokesTriangleRedChildVertices C K i)
      (stokesTriangleRedChildVertices C K j) x := by
  refine Fin.cases ?_ (fun a => ?_) i hij hi
  · intro hne h
    refine Fin.cases ?_ (fun b => ?_) j hne hj
    · exact fun hne _ => (hne rfl).elim
    · exact fun _ h' => redClosed_center_corner_meet C K _ x h h'
  · intro hne h
    refine Fin.cases ?_ (fun b => ?_) j hne hj
    · intro _ h'
      exact redCellsMeet_swap (redChild_vertex_injective C K 0)
        (redClosed_center_corner_meet C K a x h' h)
    · intro hne' h'
      exact redClosed_distinct_corners_meet C K
        (fun he => hne' (congrArg Fin.succ he)) x h h'

private theorem redClosed_commonEdge_left (K L : C.elems) {a b a' b' : Fin 3}
    (hab : a ≠ b) (hab' : a' ≠ b') (ha : K.val a = L.val a') (hb : K.val b = L.val b')
    (i j : Fin 4) (x : V) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t < 1 / 2)
    (hteq : x = lineMap (K.val a) (K.val b) t)
    (hi : x ∈ redClosed C K i) (hj : x ∈ redClosed C L j) :
    redCellsMeet (stokesTriangleRedChildVertices C K i)
      (stokesTriangleRedChildVertices C L j) x := by
  have hi' : i = a.succ :=
    redClosed_child_at_left_half C K hab i t ht₁ (hteq ▸ hi)
  have he : x = lineMap (L.val a') (L.val b') t := by rwa [← ha, ← hb]
  have hj' : j = a'.succ :=
    redClosed_child_at_left_half C L hab' j t ht₁ (he ▸ hj)
  subst i j
  obtain ⟨u, hu, hue⟩ := redChildVertex_corner_midpoint C K hab
  obtain ⟨v, _, hve⟩ := redChildVertex_corner_midpoint C L hab'
  have ha₀ := redChildVertex_corner_start C K a
  have ha₀' := redChildVertex_corner_start C L a'
  refine Or.inr ⟨0, u, 0, v, hu.symm, ha₀.trans (ha.trans ha₀'.symm), ?_, ?_⟩
  · rw [hue, hve, ha, hb]
  · rw [ha₀, hue, segment_eq_image_lineMap]
    refine ⟨2 * t, ⟨by linarith only [ht₀], by linarith only [ht₁]⟩, ?_⟩
    rw [hteq, lineMap_apply_module, midpoint_eq_smul_add, lineMap_apply_module]
    simp only [invOf_eq_inv]
    module

private theorem redClosed_distinctParents_meet (K L : C.elems) (hKL : K ≠ L)
    (i j : Fin 4) (x : V) (hi : x ∈ redClosed C K i) (hj : x ∈ redClosed C L j) :
    redCellsMeet (stokesTriangleRedChildVertices C K i)
      (stokesTriangleRedChildVertices C L j) x := by
  rcases C.conforming' hKL (redClosed_subset_parent C K i hi)
    (redClosed_subset_parent C L j hj) with
    ⟨a, b, hx, hab⟩ | ⟨a, b, a', b', hab, ha, hb, hx⟩
  · have hi' := redClosed_child_at_vertex C K a i (hx ▸ hi)
    have hj' := redClosed_child_at_vertex C L b j ((hx.trans hab) ▸ hj)
    subst i j
    have ha₀ := redChildVertex_corner_start C K a
    have hb₀ := redChildVertex_corner_start C L b
    exact Or.inl ⟨0, 0, hx.trans ha₀.symm, ha₀.trans (hab.trans hb₀.symm)⟩
  · have hab' : a' ≠ b' := by
      intro h
      exact hab ((poissonTriangleSimplex C K).independent.injective (ha.trans (h ▸ hb.symm)))
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, htEq⟩ := hx
    rcases lt_trichotomy t (1 / 2 : ℝ) with ht₁ | ht₁ | ht₁
    · exact redClosed_commonEdge_left C K L hab hab' ha hb i j x t ht.1 ht₁ htEq.symm hi hj
    · subst t
      have hmid : x = midpoint ℝ (K.val a) (K.val b) :=
        htEq.symm.trans (midpoint_eq_lineMap_half _ _).symm
      have hmid' : x = midpoint ℝ (L.val a') (L.val b') := by rwa [← ha, ← hb]
      obtain ⟨u, hu⟩ := redClosed_child_midpoint_vertex C K hab i (hmid ▸ hi)
      obtain ⟨v, hv⟩ := redClosed_child_midpoint_vertex C L hab' j (hmid' ▸ hj)
      exact Or.inl ⟨u, v, hmid.trans hu.symm, hu.trans (hmid.symm.trans (hmid'.trans hv.symm))⟩
    · have hrev : x = lineMap (K.val b) (K.val a) (1 - t) :=
        htEq.symm.trans (lineMap_apply_one_sub _ _ _).symm
      exact redClosed_commonEdge_left C K L hab.symm hab'.symm hb ha i j x (1 - t)
        (by linarith only [ht.2]) (by linarith only [ht₁]) hrev hi hj

private theorem redClosed_meet (K L : C.elems) (i j : Fin 4) (h : (K, i) ≠ (L, j))
    (x : V) (hi : x ∈ redClosed C K i) (hj : x ∈ redClosed C L j) :
    redCellsMeet (stokesTriangleRedChildVertices C K i)
      (stokesTriangleRedChildVertices C L j) x := by
  by_cases hKL : K = L
  · subst L
    exact redClosed_sameParent_meet C K (fun he => h (Prod.ext rfl he)) x hi hj
  · exact redClosed_distinctParents_meet C K L hKL i j x hi hj

private def redChildEmbedding : C.elems × Fin 4 ↪ (Fin 3 → V) where
  toFun p := stokesTriangleRedChildVertices C p.1 p.2
  inj' := by
    rintro ⟨K, i⟩ ⟨L, j⟩ hv
    change stokesTriangleRedChildVertices C K i = stokesTriangleRedChildVertices C L j at hv
    by_contra hn
    have hd := redOpen_disjoint C K L i j hn
    have he : redOpen C K i = redOpen C L j := by
      change triangleAffine (stokesTriangleRedChildVertices C K i 0)
        (stokesTriangleRedChildVertices C K i 1) (stokesTriangleRedChildVertices C K i 2) ''
        referenceTriangle = triangleAffine (stokesTriangleRedChildVertices C L j 0)
        (stokesTriangleRedChildVertices C L j 1) (stokesTriangleRedChildVertices C L j 2) ''
        referenceTriangle
      rw [hv]
    rw [← he] at hd
    have hx : (!₂[1 / 3, 1 / 3] : V) ∈ (referenceTriangle : Set V) := by
      rw [mem_referenceTriangle]
      norm_num
    exact Set.disjoint_left.mp hd
      ⟨_, hx, rfl⟩ ⟨_, hx, rfl⟩

/-- The conforming midpoint red refinement of a physical triangulation. Its
triangles are the four prescribed midpoint children of each coarse triangle. -/
def stokesTriangleRedMesh : Triangulation D where
  elems := Finset.univ.map (redChildEmbedding C)
  linearIndependent := by
    intro v hv
    obtain ⟨⟨K, i⟩, _, rfl⟩ := Finset.mem_map.mp hv
    exact redChild_linearIndependent C K i
  openTriangle_subset := by
    intro v hv
    obtain ⟨⟨K, i⟩, _, rfl⟩ := Finset.mem_map.mp hv
    exact (redOpen_subset_parent C K i).trans (C.K_subset K)
  subset_iUnion := by
    intro x hx
    obtain ⟨K, hxK⟩ := mem_iUnion.mp (C.subset_iUnion_closedK hx)
    obtain ⟨i, hxi⟩ := parent_subset_iUnion_redClosed C K x hxK
    exact mem_iUnion₂.mpr ⟨redChildEmbedding C (K, i),
      Finset.mem_map.mpr ⟨(K, i), Finset.mem_univ _, rfl⟩, hxi⟩
  disjoint := by
    intro v hv w hw hne
    obtain ⟨⟨K, i⟩, _, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨⟨L, j⟩, _, rfl⟩ := Finset.mem_map.mp hw
    exact redOpen_disjoint C K L i j (fun he => hne (congrArg (redChildEmbedding C) he))
  conforming := by
    intro v hv w hw hne x hx hy
    obtain ⟨⟨K, i⟩, _, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨⟨L, j⟩, _, rfl⟩ := Finset.mem_map.mp hw
    exact redClosed_meet C K L i j (fun he => hne (congrArg (redChildEmbedding C) he)) x hx hy

/-- The constructed fine mesh has the prescribed one-to-four coarse cell correspondence. -/
def stokesTriangleMidpointRedRefinement :
    StokesTriangleRedRefinement C (stokesTriangleRedMesh C) where
  cells := Equiv.ofBijective
    (fun p => ⟨redChildEmbedding C p, Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ he => (redChildEmbedding C).injective (congrArg Subtype.val he), fun w => by
      obtain ⟨p, _, he⟩ := Finset.mem_map.mp w.property
      exact ⟨p, Subtype.ext he⟩⟩
  vertices _ _ _ := rfl

/-- The sequence of physical midpoint red refinements of an initial mesh. -/
def stokesTriangleRedSequence : ℕ → Triangulation D
  | 0 => C
  | n + 1 => stokesTriangleRedMesh (stokesTriangleRedSequence n)

/-- Successive members of the constructed sequence have the midpoint refinement relation. -/
def stokesTriangleRedSequence_step (n : ℕ) :
    StokesTriangleRedRefinement (stokesTriangleRedSequence C n)
      (stokesTriangleRedSequence C (n + 1)) :=
  stokesTriangleMidpointRedRefinement (stokesTriangleRedSequence C n)

private theorem exists_initial_floor (f : C.elems → ℝ) (hf : ∀ K, 0 < f K) :
    ∃ δ > 0, ∀ K, δ ≤ f K := by
  classical
  let s := insert (1 : ℝ) (Finset.univ.image f)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  refine ⟨s.inf' hs id, (Finset.lt_inf'_iff hs).mpr ?_, fun K => ?_⟩
  · intro x hx
    rcases (Finset.mem_insert.mp hx) with rfl | hx
    · norm_num
    · obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hx
      exact hf K
  · have hmem : f K ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ K))
    exact Finset.inf'_le id hmem

/-- Repeated midpoint refinement of any fixed triangulation is shape regular
and quasi-uniform, with mesh parameters tending to zero. -/
theorem stokesTriangleRedSequence_regular :
    let T := stokesTriangleRedSequence C
    definition_1_15 T ∧ definition_1_31 T ∧
      Filter.Tendsto (fun n => (T n).meshSize) Filter.atTop (nhds 0) := by
  intro T
  let R := stokesTriangleRedSequence_step C
  obtain ⟨θ, hθ, hangle⟩ := exists_initial_floor C
    (fun K => poissonTriangleMinAngle (poissonTriangleSimplex C K))
    (fun K => poissonTriangleMinAngle_pos (poissonTriangleSimplex C K))
  refine ⟨stokesTriangleRedFamily_shapeRegular T R hθ hangle, ?_,
    stokesTriangleRedFamily_meshSize_tendsto T R⟩
  obtain ⟨δ, hδ, hsize⟩ := exists_initial_floor C (fun K => Metric.diam (C.K K)) fun K =>
    (poissonTriangleSize_eq_diam_K C K) ▸ (poissonTriangleSimplex C K).diam_pos
  let ρ := δ / (1 + C.meshSize)
  have hden : 0 < 1 + C.meshSize := by linarith only [C.meshSize_nonneg]
  refine ⟨ρ, div_pos hδ hden, fun n => ?_⟩
  induction n with
  | zero =>
    intro K
    exact (show ρ * C.meshSize ≤ δ by
      dsimp only [ρ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith only [hδ]).trans (hsize K)
  | succ n ih =>
    intro k
    obtain ⟨⟨K, i⟩, rfl⟩ := (R n).cells.surjective k
    rw [(R n).meshSize_eq_half, (R n).child_diam_eq_half K i, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ih K) (by norm_num)


section Nonagon

local notation "Ω" => stokesNonagonDomain
local notation "T" => stokesTriangleRedSequence stokesNonagonTriangulation
local notation "R" => stokesTriangleRedSequence_step stokesNonagonTriangulation

local instance : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact stokesNonagonTriangulation.isBounded.measure_lt_top⟩

/-- Red refinements of the fitted nonagon have a common positive lower angle
bound and mesh parameters tending to zero. -/
theorem stokesNonagonRedSequence_shapeRegular_and_tendsto :
    definition_1_15 T ∧ Filter.Tendsto (fun n => (T n).meshSize) Filter.atTop (nhds 0) := by
  obtain ⟨θ, hθ, _, hangle⟩ := stokesNonagonHybrid_minAngle_bound
  exact ⟨stokesTriangleRedFamily_shapeRegular T R hθ hangle,
    stokesTriangleRedFamily_meshSize_tendsto T R⟩

/-- On every member of the explicit nonagon sequence, the enclosed quadratic
velocity admits neither a hybrid nor an unenriched discontinuous-affine
pressure inf–sup bound with a positive constant. -/
theorem stokesNonagonRedSequence_no_infSup (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    let hfront :=
      stokesTriangleRedFamily_frontierSubsetEdges T R stokesNonagon_frontierSubsetEdges n
    (¬ ∀ p : stokesTriangleHybridMeanZero (T n), β * ‖p‖ ≤
      ‖(stokesPressureForm Ω p.val).comp (stokesTriangleP2Velocity (T n) hfront).subtypeL‖) ∧
      (¬ ∀ p : stokesTrianglePMinusOneMeanZero (T n), β * ‖p‖ ≤
        ‖(stokesPressureForm Ω p.val).comp (stokesTriangleP2Velocity (T n) hfront).subtypeL‖) :=
  stokesTriangleRedFamily_no_infSup T R stokesNonagon_frontierSubsetEdges
    stokesNonagonHybridBoundaryLeaf n hβ

end Nonagon

end

end ElmanSilvesterWathen.Chapter03
