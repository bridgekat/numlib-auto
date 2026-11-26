/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramBubbleBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralEssentialBoundary

/-!
# Assembled physical parallelogram bubble tests

The center bubble extends by zero from its cell. The midpoint associated
with a whole side is realized using the corresponding local midpoint in
each incident cell, and the physical traces agree across cell closures.
Both lifts lie in the assembled global biquadratic Sobolev space.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "E" => M.q2Assembly

private def grid : PoissonRectangleNodalGrid 2 :=
  PoissonRectangleNodalGrid.evenlySpaced (by decide)

private theorem reference_linearPart :
    poissonUnitReferenceRectangle.linearPart = ContinuousLinearEquiv.refl ℝ V := by
  ext x j
  rw [PoissonRectangle.linearPart_apply]
  fin_cases j <;> simp [poissonUnitReferenceRectangle]

private theorem bubble_eqOn_q2Shape (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (b : Option (Fin 4)) :
    EqOn (poissonParallelogramBubble (M.strictConvex i) b)
      ((E).shape i (poissonBubbleTensorIndex b)) (closure (K[i] : Set V)) := by
  rw [closure_quadrilateralOpenCell (M.strictConvex i)]
  rintro _ ⟨x, hx, rfl⟩
  rw [poissonParallelogramBubble_comp_chart (M.strictConvex i) hp]
  change _ = M.shape grid i (poissonBubbleTensorIndex b) _
  rw [M.shape_apply_of_mem_cell grid i _ ⟨x, hx, rfl⟩,
    quadrilateralReferenceCoords_leftInvOn (M.strictConvex i) hx]
  unfold poissonRectangleBubble
  rw [reference_linearPart]
  have hg : grid.axis = q2Axis := PoissonRectangleNodalGrid.evenlySpaced_two_axis
  rw [hg]
  simp [poissonUnitReferenceRectangle]

private def cellTest (i : I) (a : Option (Option (Fin 4))) : V → ℝ :=
  a.elim 0 (poissonParallelogramBubble (M.strictConvex i))

set_option maxHeartbeats 2000000 in
-- The nodal data live on the global closed mesh while the Sobolev function is on its open carrier.
private theorem exists_lift
    (hp : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (a : I → Option (Option (Fin 4))) (h : M.partition.Compatible fun i => cellTest M i (a i)) :
    ∃ (b : H[Ω]) (F : V → ℝ),
      b ∈ LinearMap.range ((E).sobolevInterpolate (by decide) 2) ∧
      fn b =ᵐ[μ[Ω]] F ∧ ContinuousOn F (closure (Ω : Set V)) ∧
      ∀ i, EqOn F (cellTest M i (a i)) (closure (K[i] : Set V)) := by
  classical
  let U := M.partition.glue fun i => cellTest M i (a i)
  let F := (E).interpolate U
  refine ⟨(E).sobolevInterpolate (by decide) 2 U, F, ⟨U, rfl⟩,
    (E).fn_sobolevInterpolate (by decide) 2 U, (E).interpolate_continuousOn U, ?_⟩
  intro i x hx
  have hU (j : Fin 2 → Fin 3) : U ((E).node i j) = cellTest M i (a i) ((E).node i j) :=
    M.partition.glue_eqOn h i ((E).node_mem i j)
  have hF := (E).interpolate_eqOn U i hx
  change F x = _ at hF
  rw [hF, nodalInterp_apply]
  cases hy : a i with
  | none =>
    have hz (j : Fin 2 → Fin 3) : U ((E).node i j) = 0 := by rw [hU, hy]; rfl
    simp [hz, cellTest]
  | some k =>
    have hn (j : Fin 2 → Fin 3) :
        U ((E).node i j) = if poissonBubbleTensorIndex k = j then 1 else 0 := by
      rw [hU, hy]
      change poissonParallelogramBubble (M.strictConvex i) k ((E).node i j) = _
      rw [bubble_eqOn_q2Shape M i (hp i) k ((E).node_mem i j)]
      split_ifs with he
      · subst j
        exact ((E).nodal i).eval_self _
      · exact ((E).nodal i).eval_of_ne _ _ he
    rw [Finset.sum_eq_single (poissonBubbleTensorIndex k)]
    · rw [hn, ite_eq_left rfl, smul_eq_mul, mul_one]
      exact (bubble_eqOn_q2Shape M i (hp i) k hx).symm
    · intro j _ hj
      rw [hn, ite_eq_right (Ne.symm hj), smul_zero]
    · simp

omit [Finite I] in
private theorem frontier_of_mem_otherClosure {i j : I} (hij : i ≠ j)
    {x : V} (hi : x ∈ closure (K[i] : Set V)) (hj : x ∈ closure (K[j] : Set V)) :
    x ∈ frontier (K[i] : Set V) := by
  rw [(K[i]).isOpen.frontier_eq]
  exact ⟨hi, fun hx => Set.disjoint_left.mp
    ((M.cell_disjoint hij).closure_right (K[i]).isOpen) hx hj⟩

/-- The assembled physical $Q_2$ center bubble is supported in its
closed cell and vanishes on the entire global boundary. -/
theorem exists_poissonParallelogramCenterTest
    (hp : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3) (i : I) :
    ∃ (b : H[Ω]) (F : V → ℝ),
      b ∈ LinearMap.range ((E).sobolevInterpolate (by decide) 2) ∧
      fn b =ᵐ[μ[Ω]] F ∧ ContinuousOn F (closure (Ω : Set V)) ∧
      EqOn F 0 (frontier (Ω : Set V)) ∧
      EqOn F (poissonParallelogramBubble (M.strictConvex i) none) (closure (K[i] : Set V)) ∧
      ∀ j ≠ i, EqOn F 0 (closure (K[j] : Set V)) := by
  classical
  let a (j : I) : Option (Option (Fin 4)) := if j = i then some none else none
  have h : M.partition.Compatible fun j => cellTest M j (a j) := by
    intro j l x hx
    by_cases hj : j = i
    · subst j
      by_cases hl : l = i
      · subst l
        rfl
      · simp only [a, ite_true, cellTest, Option.elim, ite_eq_right hl, Pi.zero_apply]
        exact poissonParallelogramBubble_center_eq_zero_on_frontier (M.strictConvex i) (hp i)
          (frontier_of_mem_otherClosure M (Ne.symm hl) hx.1 hx.2)
    · by_cases hl : l = i
      · subst l
        simp only [a, ite_eq_right hj, ite_true, cellTest, Option.elim, Pi.zero_apply]
        exact (poissonParallelogramBubble_center_eq_zero_on_frontier (M.strictConvex i) (hp i)
          (frontier_of_mem_otherClosure M (Ne.symm hj) hx.2 hx.1)).symm
      · simp [a, hj, hl, cellTest]
  obtain ⟨b, F, hb, hF, hc, hs⟩ := exists_lift M hp a h
  have hi : EqOn F (poissonParallelogramBubble (M.strictConvex i) none)
      (closure (K[i] : Set V)) := by simpa only [a, ite_true, cellTest, Option.elim] using hs i
  have hj (j : I) (hj : j ≠ i) : EqOn F 0 (closure (K[j] : Set V)) := by
    simpa only [a, ite_eq_right hj, cellTest, Option.elim] using hs j
  refine ⟨b, F, hb, hF, hc, ?_, hi, hj⟩
  intro x hx
  have hcl := frontier_subset_closure hx
  rw [M.partition.closure_eq] at hcl
  obtain ⟨j, hjx⟩ := mem_iUnion.mp hcl
  by_cases he : j = i
  · subst j
    rw [Ω.isOpen.frontier_eq] at hx
    have hnot : x ∉ (K[i] : Set V) := fun hm => hx.2 (M.cell_le i hm)
    rw [hi hjx]
    exact poissonParallelogramBubble_center_eq_zero_on_frontier (M.strictConvex i) (hp i)
      ((K[i]).isOpen.frontier_eq.symm ▸ ⟨hjx, hnot⟩)
  · exact hj j he hjx

omit [Finite I] in
/-- The physical midpoint of the indicated side incidence. -/
def poissonParallelogramSideMidpoint (e : I × Fin 4) : V :=
  affineEdgePoint (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1)) 0

private theorem reverse_param (x y : V) (s : ℝ) :
    affineEdgePoint x y s = affineEdgePoint y x (-s) := by
  simp only [affineEdgePoint, AffineMap.lineMap_apply_module]
  module

omit [Finite I] in
/-- The midpoint is independent of the ordering of the endpoints. -/
theorem poissonParallelogramSideMidpoint_eq_of_endpoints (e g : I × Fin 4)
    (h : (M.vertex e.1 e.2 = M.vertex g.1 g.2 ∧
          M.vertex e.1 (e.2 + 1) = M.vertex g.1 (g.2 + 1)) ∨
         (M.vertex e.1 e.2 = M.vertex g.1 (g.2 + 1) ∧
          M.vertex e.1 (e.2 + 1) = M.vertex g.1 g.2)) :
    poissonParallelogramSideMidpoint M e = poissonParallelogramSideMidpoint M g := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [poissonParallelogramSideMidpoint, h₁, h₂]
  · simp only [poissonParallelogramSideMidpoint, h₁, h₂]
    simpa only [neg_zero] using reverse_param (M.vertex g.1 (g.2 + 1)) (M.vertex g.1 g.2) 0

omit [Finite I] in
private theorem midpoint_injective (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3) :
    Function.Injective (fun a : Fin 4 => poissonParallelogramSideMidpoint M (i, a)) := by
  let v := M.vertex i
  let L := parallelogramLinearPart (M.strictConvex i)
  have hmap : Function.Injective (quadrilateralElementMap v) := by
    intro x y he
    change quadrilateralElementMap (M.vertex i) x = quadrilateralElementMap (M.vertex i) y at he
    rw [← parallelogramLinearPart_add_center (M.strictConvex i) hp x,
      ← parallelogramLinearPart_add_center (M.strictConvex i) hp y] at he
    exact L.injective (add_right_cancel he)
  intro a b he
  change affineEdgePoint (v a) (v (a + 1)) 0 = affineEdgePoint (v b) (v (b + 1)) 0 at he
  rw [← quadrilateralElementMap_affineEdgePoint v a 0,
    ← quadrilateralElementMap_affineEdgePoint v b 0] at he
  have h := hmap he
  have h₀ := congrArg (fun x : V => x 0) h
  have h₁ := congrArg (fun x : V => x 1) h
  change (affineEdgePoint (quadrilateralReferenceVertex a)
    (quadrilateralReferenceVertex (a + 1)) 0) 0 = _ at h₀
  change (affineEdgePoint (quadrilateralReferenceVertex a)
    (quadrilateralReferenceVertex (a + 1)) 0) 1 = _ at h₁
  rw [quadrilateralReferenceEdgePoint_coords, quadrilateralReferenceEdgePoint_coords] at h₀ h₁
  fin_cases a <;> fin_cases b <;> (
    try rfl
    all_goals norm_num at h₀
    all_goals norm_num at h₁)

/-- The incident cells of a physical midpoint, identified by their
side midpoints. -/
def poissonParallelogramMidpointCells (e : I × Fin 4) : Finset I :=
  (Set.toFinite {j | ∃ a : Fin 4, poissonParallelogramSideMidpoint M (j, a) =
    poissonParallelogramSideMidpoint M e}).toFinset

/-- The incidence set contains exactly the cells with the selected midpoint. -/
theorem mem_poissonParallelogramMidpointCells (e : I × Fin 4) (j : I) :
    j ∈ poissonParallelogramMidpointCells M e ↔
      ∃ a : Fin 4, poissonParallelogramSideMidpoint M (j, a) =
        poissonParallelogramSideMidpoint M e := Set.Finite.mem_toFinset _

/-- The local side index corresponding to the given physical midpoint.
The value away from the incidence set is unused. -/
def poissonParallelogramMidpointSide (e : I × Fin 4) (j : I) : Fin 4 := by
  classical
  exact if h : j ∈ poissonParallelogramMidpointCells M e then
    ((mem_poissonParallelogramMidpointCells M e j).mp h).choose else 0

/-- The selected local side has the prescribed physical midpoint. -/
theorem poissonParallelogramMidpointSide_spec (e : I × Fin 4) (j : I)
    (h : j ∈ poissonParallelogramMidpointCells M e) :
    poissonParallelogramSideMidpoint M (j, poissonParallelogramMidpointSide M e j) =
      poissonParallelogramSideMidpoint M e := by
  unfold poissonParallelogramMidpointSide
  rw [dite_eq_left h]
  exact ((mem_poissonParallelogramMidpointCells M e j).mp h).choose_spec

set_option maxHeartbeats 5500000 in
-- The physical trace formulas match either orientation of the common segment.
/-- The assembled midpoint test equals the mapped midpoint polynomial on
each incident closed cell, is zero on every other closed cell, and vanishes
on every physical side with a different midpoint. -/
theorem exists_poissonParallelogramMidpointTest
    (hp : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3) (e : I × Fin 4) :
    ∃ (b : H[Ω]) (F : V → ℝ),
      b ∈ LinearMap.range ((E).sobolevInterpolate (by decide) 2) ∧
      fn b =ᵐ[μ[Ω]] F ∧ ContinuousOn F (closure (Ω : Set V)) ∧
      (∀ j ∈ poissonParallelogramMidpointCells M e,
        EqOn F (poissonParallelogramBubble (M.strictConvex j)
          (some (poissonParallelogramMidpointSide M e j))) (closure (K[j] : Set V))) ∧
      (∀ j ∉ poissonParallelogramMidpointCells M e, EqOn F 0 (closure (K[j] : Set V))) ∧
      (∀ (j : I) (a : Fin 4), poissonParallelogramSideMidpoint M (j, a) ≠
        poissonParallelogramSideMidpoint M e →
          EqOn F 0 (segment ℝ (M.vertex j a) (M.vertex j (a + 1)))) := by
  classical
  let J := poissonParallelogramMidpointCells M e
  let A := poissonParallelogramMidpointSide M e
  let l (j : I) : Option (Option (Fin 4)) := if j ∈ J then some (some (A j)) else none
  let g (j : I) := cellTest M j (l j)
  let m := poissonParallelogramSideMidpoint M
  have hside (j : I) (a : Fin 4) (s : ℝ) :
      g j (affineEdgePoint (M.vertex j a) (M.vertex j (a + 1)) s) =
        if m (j, a) = m e then 1 - s ^ 2 else 0 := by
    by_cases hj : j ∈ J
    · dsimp only [g, l]
      rw [ite_eq_left hj]
      change poissonParallelogramBubble (M.strictConvex j) (some (A j)) _ = _
      rw [poissonParallelogramBubble_on_side (M.strictConvex j) (hp j)]
      have hm := poissonParallelogramMidpointSide_spec M e j hj
      by_cases he : m (j, a) = m e
      · have ha : A j = a := midpoint_injective M j (hp j) (hm.trans he.symm)
        simp [ha, he]
      · have ha : A j ≠ a := fun h => he (h ▸ hm)
        simp [ha, he]
    · have ha : m (j, a) ≠ m e := fun h =>
        hj ((mem_poissonParallelogramMidpointCells M e j).mpr ⟨a, h⟩)
      simp [g, l, hj, ha, cellTest]
  have hvertex (j : I) (a : Fin 4) : g j (M.vertex j a) = 0 := by
    have hh := hside j a (-1)
    simpa [affineEdgePoint] using hh
  have hcompat : M.partition.Compatible g := by
    intro j i x hx
    by_cases hh : j = i
    · subst i
      rfl
    change x ∈ closure (K[j] : Set V) ∩ closure (K[i] : Set V) at hx
    rw [closure_quadrilateralOpenCell (M.strictConvex j),
      closure_quadrilateralOpenCell (M.strictConvex i)] at hx
    rcases M.shared_faces hh x hx with ⟨a, c, hxj, hxi⟩ | ⟨a, c, hseg, he⟩
    · exact (hxj ▸ hvertex j a).trans (hxi ▸ hvertex i c).symm
    · rw [← affineEdgePoint_image] at hseg
      obtain ⟨s, _, rfl⟩ := hseg
      have hm : m (j, a) = m (i, c) :=
        poissonParallelogramSideMidpoint_eq_of_endpoints M (j, a) (i, c) he
      rw [hside, hm]
      rcases he with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · rw [ha, hc, hside]
      · rw [ha, hc, reverse_param, hside, neg_sq]
  obtain ⟨b, F, hb, hF, hc, hs⟩ := exists_lift M hp l hcompat
  refine ⟨b, F, hb, hF, hc, ?_, ?_, ?_⟩
  · intro j hj
    change j ∈ J at hj
    simpa only [l, ite_eq_left hj, cellTest, Option.elim] using hs j
  · intro j hj
    change j ∉ J at hj
    simpa only [l, ite_eq_right hj, cellTest, Option.elim] using hs j
  · intro j a ha x hx
    have hxcl : x ∈ closure (K[j] : Set V) := by
      rw [closure_quadrilateralOpenCell (M.strictConvex j),
        quadrilateralCell_eq_convexHull (M.strictConvex j)]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (mem_range_self a))
        (subset_convexHull ℝ _ (mem_range_self (a + 1))) hx
    rw [hs j hxcl]
    rw [← affineEdgePoint_image] at hx
    obtain ⟨s, _, rfl⟩ := hx
    exact (hside j a s).trans (ite_eq_right ha)

omit [Finite I] in
/-- A side is contained in the closure of its open physical cell. -/
theorem poissonParallelogramSide_subset_closure (i : I) (a : Fin 4) :
    segment ℝ (M.vertex i a) (M.vertex i (a + 1)) ⊆ closure (K[i] : Set V) := by
  rw [closure_quadrilateralOpenCell (M.strictConvex i),
    quadrilateralCell_eq_convexHull (M.strictConvex i)]
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (mem_range_self a)) (subset_convexHull ℝ _ (mem_range_self (a + 1)))

omit [Finite I] in
private theorem midpoint_eq_sidePoint (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (a b : Fin 4) (s : ℝ)
    (h : poissonParallelogramSideMidpoint M (i, a) =
      affineEdgePoint (M.vertex i b) (M.vertex i (b + 1)) s) :
    a = b ∧ s = 0 := by
  let v := M.vertex i
  have hmap : Function.Injective (quadrilateralElementMap v) := by
    intro x y he
    change quadrilateralElementMap (M.vertex i) x = quadrilateralElementMap (M.vertex i) y at he
    rw [← parallelogramLinearPart_add_center (M.strictConvex i) hp x,
      ← parallelogramLinearPart_add_center (M.strictConvex i) hp y] at he
    exact (parallelogramLinearPart (M.strictConvex i)).injective (add_right_cancel he)
  change affineEdgePoint (v a) (v (a + 1)) 0 = affineEdgePoint (v b) (v (b + 1)) s at h
  rw [← quadrilateralElementMap_affineEdgePoint v a 0,
    ← quadrilateralElementMap_affineEdgePoint v b s] at h
  have hx := hmap h
  have h₀ := congrArg (fun x : V => x 0) hx
  have h₁ := congrArg (fun x : V => x 1) hx
  change (affineEdgePoint (quadrilateralReferenceVertex a)
    (quadrilateralReferenceVertex (a + 1)) 0) 0 = _ at h₀
  change (affineEdgePoint (quadrilateralReferenceVertex a)
    (quadrilateralReferenceVertex (a + 1)) 0) 1 = _ at h₁
  rw [quadrilateralReferenceEdgePoint_coords, quadrilateralReferenceEdgePoint_coords] at h₀ h₁
  fin_cases a <;> fin_cases b <;> (
    norm_num at h₀
    all_goals norm_num at h₁
    all_goals constructor
    all_goals first | rfl | linarith)

omit [Finite I] in
/-- Consecutive vertices of an affine parallelogram are distinct. -/
theorem poissonParallelogramSide_vertices_ne (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3) (a : Fin 4) :
    M.vertex i (a + 1) ≠ M.vertex i a := by
  intro he
  have hm : poissonParallelogramSideMidpoint M (i, a) =
      affineEdgePoint (M.vertex i a) (M.vertex i (a + 1)) 1 := by
    simp [poissonParallelogramSideMidpoint, affineEdgePoint, he]
  have h := (midpoint_eq_sidePoint M i hp a a 1 hm).2
  norm_num at h

omit [Finite I] in
private theorem sideMidpoint_mem_segment (e : I × Fin 4) :
    poissonParallelogramSideMidpoint M e ∈
      segment ℝ (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1)) := by
  rw [← affineEdgePoint_image]
  exact ⟨0, by norm_num, rfl⟩

omit [Finite I] in
/-- Two sides with the same physical midpoint on a fitted
parallelogram mesh have the same endpoints up to reversal. -/
theorem poissonParallelogramSide_endpoints_of_midpoint_eq
    (hp : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (e g : I × Fin 4)
    (h : poissonParallelogramSideMidpoint M e = poissonParallelogramSideMidpoint M g) :
    (M.vertex e.1 e.2 = M.vertex g.1 g.2 ∧
        M.vertex e.1 (e.2 + 1) = M.vertex g.1 (g.2 + 1)) ∨
      (M.vertex e.1 e.2 = M.vertex g.1 (g.2 + 1) ∧
        M.vertex e.1 (e.2 + 1) = M.vertex g.1 g.2) := by
  obtain ⟨i, a⟩ := e
  obtain ⟨j, b⟩ := g
  by_cases hij : i = j
  · subst j
    have hab := midpoint_injective M i (hp i) h
    subst b
    exact Or.inl ⟨rfl, rfl⟩
  let x := poissonParallelogramSideMidpoint M (i, a)
  have hxi := poissonParallelogramSide_subset_closure M i a (sideMidpoint_mem_segment M (i, a))
  have hxj' : x ∈ closure (K[j] : Set V) := by
    change poissonParallelogramSideMidpoint M (i, a) ∈ _
    rw [h]
    exact poissonParallelogramSide_subset_closure M j b (sideMidpoint_mem_segment M (j, b))
  have hcl : x ∈ quadrilateralCell (M.vertex i) ∩ quadrilateralCell (M.vertex j) :=
    ⟨closure_quadrilateralOpenCell (M.strictConvex i) ▸ hxi,
      closure_quadrilateralOpenCell (M.strictConvex j) ▸ hxj'⟩
  rcases M.shared_faces hij x hcl with ⟨c, _, hc, _⟩ | ⟨c, d, hseg, hedges⟩
  · have he : x = affineEdgePoint (M.vertex i c) (M.vertex i (c + 1)) (-1) := by
      simpa [affineEdgePoint] using hc
    have hn := (midpoint_eq_sidePoint M i (hp i) a c (-1) he).2
    norm_num at hn
  · rw [← affineEdgePoint_image] at hseg
    obtain ⟨s, _, hs⟩ := hseg
    have ha := (midpoint_eq_sidePoint M i (hp i) a c s hs.symm).1
    subst c
    have hm := poissonParallelogramSideMidpoint_eq_of_endpoints M (i, a) (j, d) hedges
    have hb := midpoint_injective M j (hp j) (hm.symm.trans h)
    subst d
    exact hedges

omit [Finite I] in
/-- The physical arclength measure of a side incidence. -/
def poissonParallelogramSideMeasure (e : I × Fin 4) : Measure V :=
  EuclideanSpace.edgeMeasure (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1))

omit [Finite I] in
/-- The physical arclength measure is common to all incidences of a side. -/
theorem poissonParallelogramSideMeasure_eq_of_midpoint_eq
    (hp : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (e g : I × Fin 4)
    (h : poissonParallelogramSideMidpoint M e = poissonParallelogramSideMidpoint M g) :
    poissonParallelogramSideMeasure M e = poissonParallelogramSideMeasure M g := by
  rcases poissonParallelogramSide_endpoints_of_midpoint_eq M hp e g h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [poissonParallelogramSideMeasure, h₁, h₂]
  · simp only [poissonParallelogramSideMeasure, h₁, h₂, EuclideanSpace.edgeMeasure_symm]

/-- The selected midpoint side is the actual local side with that midpoint. -/
theorem poissonParallelogramMidpointSide_eq
    (hp : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (e : I × Fin 4) (j : I) (a : Fin 4)
    (h : poissonParallelogramSideMidpoint M (j, a) = poissonParallelogramSideMidpoint M e) :
    poissonParallelogramMidpointSide M e j = a := by
  have hj := (mem_poissonParallelogramMidpointCells M e j).mpr ⟨a, h⟩
  exact midpoint_injective M j (hp j)
    ((poissonParallelogramMidpointSide_spec M e j hj).trans h.symm)

end

end ElmanSilvesterWathen.Chapter01
