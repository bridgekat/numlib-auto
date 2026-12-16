/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon.RegularOpenTriangulation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleCoordinates
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ResidualLocalization

/-!
# Elman, Silvester and Wathen, Chapter 1: Whole-side triangular refinement of rectangular meshes

This module accompanies Chapter 1 of [elman2014finite]. The two physical vertex triples obtained by
cutting a rectangle from its southeast corner to its northwest corner.
-/

open EuclideanSpace Function MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

namespace PoissonRectangle

/-- The two physical vertex triples obtained by cutting a rectangle from its
southeast corner to its northwest corner. -/
def diagonalTriangle (T : PoissonRectangle) (upper : Bool) : Fin 3 → V :=
  if upper then ![T.vertex 2, T.vertex 3, T.vertex 1] else ![T.vertex 0, T.vertex 1, T.vertex 3]

private abbrev openHalf (T : PoissonRectangle) (b : Bool) : Set V :=
  openTriangle (T.diagonalTriangle b 0) (T.diagonalTriangle b 1) (T.diagonalTriangle b 2)

private abbrev closedHalf (T : PoissonRectangle) (b : Bool) : Set V :=
  closedTriangle (T.diagonalTriangle b 0) (T.diagonalTriangle b 1) (T.diagonalTriangle b 2)

/-- The closure of a physical rectangle is the product of its closed coordinate intervals. -/
theorem mem_closure_cell_iff_coords (T : PoissonRectangle) (x : V) :
    x ∈ closure (T.cell : Set V) ↔ ∀ k : Fin 2, x k ∈ Icc (T.coordLower k) (T.coordUpper k) := by
  let p := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  let J (k : Fin 2) := Ioo (T.coordLower k) (T.coordUpper k)
  have he : (T.cell : Set V) = p ⁻¹' Set.pi univ J := by
    ext y
    rw [T.mem_cell_iff_coords]
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, J]
    rfl
  rw [he, ← p.preimage_closure, closure_pi_set]
  have hJ (k : Fin 2) : closure (J k) = Icc (T.coordLower k) (T.coordUpper k) :=
    closure_Ioo (T.coordLower_lt_upper k).ne
  simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, hJ]
  rfl

private def highCorner (a : Fin 4) (k : Fin 2) : Bool :=
  (![![false, false], ![true, false], ![true, true], ![false, true]] :
    Fin 4 → Fin 2 → Bool) a k

private theorem vertex_coord (T : PoissonRectangle) (a : Fin 4) (k : Fin 2) :
    T.vertex a k = if highCorner a k then T.coordUpper k else T.coordLower k := by
  change (T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex a)) +
    T.center) k = _
  rw [PiLp.add_apply, T.linearPart_apply]
  fin_cases a <;> fin_cases k <;>
    norm_num [highCorner, coordLower, coordUpper, poissonReferenceTensorNode,
      Approximation.TensorLagrange.node, quadrilateralVertexIndex, q1Axis] <;> ring_nf <;> rfl

private def scaledCoord (T : PoissonRectangle) (x : V) (k : Fin 2) : ℝ :=
  (x k - T.coordLower k) / (T.coordUpper k - T.coordLower k)

private theorem scaledCoord_mem_Icc (T : PoissonRectangle) (x : V) (k : Fin 2) :
    T.scaledCoord x k ∈ Icc 0 1 ↔ x k ∈ Icc (T.coordLower k) (T.coordUpper k) := by
  have hp := sub_pos.mpr (T.coordLower_lt_upper k)
  simp [scaledCoord, le_div_iff₀ hp, div_le_iff₀ hp]

private theorem scaledCoord_mem_Ioo (T : PoissonRectangle) (x : V) (k : Fin 2) :
    T.scaledCoord x k ∈ Ioo 0 1 ↔ x k ∈ Ioo (T.coordLower k) (T.coordUpper k) := by
  have hp := sub_pos.mpr (T.coordLower_lt_upper k)
  simp [scaledCoord, lt_div_iff₀ hp, div_lt_iff₀ hp]

private theorem scaledCoord_vertex (T : PoissonRectangle) (a : Fin 4) (k : Fin 2) :
    T.scaledCoord (T.vertex a) k = if highCorner a k then 1 else 0 := by
  simp only [scaledCoord, vertex_coord]
  split <;> simp [(sub_pos.mpr (T.coordLower_lt_upper k)).ne']

private def halfCoord (b : Bool) (s : ℝ) : ℝ := if b then 1 - s else s

private theorem halfCoord_halfCoord (b : Bool) (s : ℝ) : halfCoord b (halfCoord b s) = s := by
  cases b <;> simp [halfCoord]

private theorem affine_iff_scaledCoords (T : PoissonRectangle) (b : Bool) (s t : ℝ) (x : V) :
    x = T.diagonalTriangle b 0 + s • (T.diagonalTriangle b 1 - T.diagonalTriangle b 0)
        + t • (T.diagonalTriangle b 2 - T.diagonalTriangle b 0) ↔
      T.scaledCoord x 0 = halfCoord b s ∧ T.scaledCoord x 1 = halfCoord b t := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  have hp (k : Fin 2) := (sub_pos.mpr (T.coordLower_lt_upper k)).ne'
  simp only [scaledCoord, div_eq_iff (hp 0), div_eq_iff (hp 1), PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  cases b <;>
    norm_num [diagonalTriangle, halfCoord, vertex_coord, highCorner] <;>
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith only [h₁, h₂]

private theorem half_linearIndependent (T : PoissonRectangle) (b : Bool) :
    LinearIndependent ℝ ![T.diagonalTriangle b 1 - T.diagonalTriangle b 0,
      T.diagonalTriangle b 2 - T.diagonalTriangle b 0] := by
  refine Fintype.linearIndependent_iff.mpr fun a ha k => ?_
  have hx := congrArg (fun x : V => x k) ha
  rw [Fin.sum_univ_two] at hx
  have hz : (0 : V) k = 0 := rfl
  rw [hz] at hx
  have hp₀ := T.coordLower_lt_upper 0
  have hp₁ := T.coordLower_lt_upper 1
  cases b <;> fin_cases k <;>
    norm_num [diagonalTriangle, vertex_coord, highCorner, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at hx ⊢ <;>
    exact hx.resolve_right (by linarith)

private theorem mem_closedHalf (T : PoissonRectangle) (b : Bool) (x : V) :
    x ∈ T.closedHalf b ↔
      let u := halfCoord b (T.scaledCoord x 0)
      let v := halfCoord b (T.scaledCoord x 1)
      0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 := by
  rw [mem_closedTriangle]
  simp only [affine_iff_scaledCoords]
  constructor
  · rintro ⟨s, t, hs, ht, hst, h₀, h₁⟩
    simpa only [h₀, h₁, halfCoord_halfCoord] using And.intro hs (And.intro ht hst)
  · rintro ⟨hs, ht, hst⟩
    exact ⟨_, _, hs, ht, hst, (halfCoord_halfCoord _ _).symm, (halfCoord_halfCoord _ _).symm⟩

private theorem mem_openHalf (T : PoissonRectangle) (b : Bool) (x : V) :
    x ∈ T.openHalf b ↔
      let u := halfCoord b (T.scaledCoord x 0)
      let v := halfCoord b (T.scaledCoord x 1)
      0 < u ∧ 0 < v ∧ u + v < 1 := by
  rw [mem_openTriangle]
  simp only [affine_iff_scaledCoords]
  constructor
  · rintro ⟨s, t, hs, ht, hst, h₀, h₁⟩
    simpa only [h₀, h₁, halfCoord_halfCoord] using And.intro hs (And.intro ht hst)
  · rintro ⟨hs, ht, hst⟩
    exact ⟨_, _, hs, ht, hst, (halfCoord_halfCoord _ _).symm, (halfCoord_halfCoord _ _).symm⟩

/-- The open halves lie in the open physical rectangle. -/
theorem openDiagonalTriangle_subset_cell (T : PoissonRectangle) (b : Bool) :
    T.openHalf b ⊆ T.cell := by
  intro x hx
  rw [T.mem_openHalf] at hx
  rw [T.mem_cell_iff_coords]
  simp only [Fin.forall_fin_two, ← T.scaledCoord_mem_Ioo, mem_Ioo]
  cases b <;> dsimp [halfCoord] at hx <;>
    exact ⟨⟨by linarith [hx.1, hx.2.1, hx.2.2], by linarith [hx.1, hx.2.1, hx.2.2]⟩,
      ⟨by linarith [hx.1, hx.2.1, hx.2.2], by linarith [hx.1, hx.2.1, hx.2.2]⟩⟩

/-- The two closed physical halves cover the closed rectangle. -/
theorem union_closedDiagonalTriangle_eq_closure_cell (T : PoissonRectangle) :
    T.closedHalf false ∪ T.closedHalf true = closure (T.cell : Set V) := by
  apply le_antisymm
  · apply union_subset
    all_goals
      unfold closedHalf
      rw [← closure_openTriangle]
      exact closure_mono (T.openDiagonalTriangle_subset_cell _)
  · intro x hx
    have h₀ := (T.scaledCoord_mem_Icc x 0).2 (T.coords_of_mem_closure 0 hx)
    have h₁ := (T.scaledCoord_mem_Icc x 1).2 (T.coords_of_mem_closure 1 hx)
    rcases le_total (T.scaledCoord x 0 + T.scaledCoord x 1) 1 with h | h
    · exact Or.inl ((T.mem_closedHalf false x).2 ⟨h₀.1, h₁.1, h⟩)
    · refine Or.inr ((T.mem_closedHalf true x).2 ?_)
      change 0 ≤ 1 - T.scaledCoord x 0 ∧ 0 ≤ 1 - T.scaledCoord x 1 ∧
        1 - T.scaledCoord x 0 + (1 - T.scaledCoord x 1) ≤ 1
      exact ⟨by linarith [h₀.2], by linarith [h₁.2], by linarith⟩

/-- The boundary of an axis-aligned rectangle is null for planar volume. -/
theorem volume_frontier_cell (T : PoissonRectangle) : volume (frontier (T.cell : Set V)) = 0 := by
  have hnull (b : Bool) : volume (T.closedHalf b \ (T.cell : Set V)) = 0 := by
    refine measure_mono_null (sdiff_subset_sdiff_right (T.openDiagonalTriangle_subset_cell b)) ?_
    unfold closedHalf openHalf
    rw [← closure_openTriangle,
      ← (isOpen_openTriangle _ _ _ (T.half_linearIndependent b)).frontier_eq]
    exact volume_frontier_openTriangle _ _ _
  rw [T.cell.isOpen.frontier_eq, ← T.union_closedDiagonalTriangle_eq_closure_cell,
    union_sdiff_distrib]
  exact measure_union_null (hnull false) (hnull true)

private theorem closedHalf_subset_cellClosure (T : PoissonRectangle) (b : Bool) :
    T.closedHalf b ⊆ closure (T.cell : Set V) := by
  rw [← T.union_closedDiagonalTriangle_eq_closure_cell]
  cases b
  · exact subset_union_left
  · exact subset_union_right

private theorem disjoint_openHalves (T : PoissonRectangle) :
    Disjoint (T.openHalf false) (T.openHalf true) := by
  rw [Set.disjoint_left]
  intro x h₀ h₁
  rw [T.mem_openHalf] at h₀ h₁
  dsimp [halfCoord] at h₀ h₁
  linarith only [h₀.2.2, h₁.2.2]


private theorem scaledCoord_lineMap (T : PoissonRectangle) (p q : V) (s : ℝ) (k : Fin 2) :
    T.scaledCoord (AffineMap.lineMap p q s) k =
      (1 - s) * T.scaledCoord p k + s * T.scaledCoord q k := by
  rw [AffineMap.lineMap_apply_module]
  simp only [scaledCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem vertex_in_range_of_mem_closedHalf (T : PoissonRectangle) (b : Bool) (a : Fin 4)
    (h : T.vertex a ∈ T.closedHalf b) : ∃ j : Fin 3, T.vertex a = T.diagonalTriangle b j := by
  rw [T.mem_closedHalf] at h
  -- Each case names its index; trying wrong indices by `rfl` unfolds real vectors.
  cases b <;> fin_cases a
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · norm_num [scaledCoord_vertex, highCorner, halfCoord] at h
  · exact ⟨2, rfl⟩
  · norm_num [scaledCoord_vertex, highCorner, halfCoord] at h
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- The half and triangle edge index containing each whole rectangular side. -/
def diagonalSide (e : Fin 4) : Bool × Fin 3 :=
  ![(false, 0), (true, 2), (true, 0), (false, 2)] e

private theorem diagonalSide_endpoints (T : PoissonRectangle) (e : Fin 4) :
    let b := (diagonalSide e).1
    let a := (diagonalSide e).2
    (T.diagonalTriangle b a = T.vertex (edgeStart e) ∧
      T.diagonalTriangle b (a + 1) = T.vertex (edgeEnd e)) ∨
    (T.diagonalTriangle b a = T.vertex (edgeEnd e) ∧
      T.diagonalTriangle b (a + 1) = T.vertex (edgeStart e)) := by
  fin_cases e
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem half_of_mem_openSide (T : PoissonRectangle) {b : Bool} {e : Fin 4} {x : V}
    (h : x ∈ T.closedHalf b)
    (hx : x ∈ openSegment ℝ (T.vertex (edgeStart e)) (T.vertex (edgeEnd e))) :
    b = (diagonalSide e).1 := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hx
  rw [T.mem_closedHalf] at h
  simp only [scaledCoord_lineMap, scaledCoord_vertex] at h
  cases b <;> fin_cases e <;>
    first
    | rfl
    | norm_num [highCorner, edgeStart, edgeEnd, halfCoord] at h
      linarith only [h.2, ht₀, ht₁]

private theorem endpoints_in_range_of_mem_openSide (T : PoissonRectangle) {b : Bool}
    {e : Fin 4} {x : V} (h : x ∈ T.closedHalf b)
    (hx : x ∈ openSegment ℝ (T.vertex (edgeStart e)) (T.vertex (edgeEnd e))) :
    ∃ a c : Fin 3, a ≠ c ∧ T.diagonalTriangle b a = T.vertex (edgeStart e) ∧
      T.diagonalTriangle b c = T.vertex (edgeEnd e) := by
  rw [T.half_of_mem_openSide h hx]
  rcases T.diagonalSide_endpoints e with h | h
  · exact ⟨_, _, fin3_ne_add_one _, h.1, h.2⟩
  · exact ⟨_, _, (fin3_ne_add_one _).symm, h.2, h.1⟩

private theorem mem_diagonal_of_mem_closedHalves (T : PoissonRectangle) {x : V}
    (h₀ : x ∈ T.closedHalf false) (h₁ : x ∈ T.closedHalf true) :
    x ∈ segment ℝ (T.vertex 1) (T.vertex 3) := by
  rw [T.mem_closedHalf] at h₀ h₁
  dsimp [halfCoord] at h₀ h₁
  let t := T.scaledCoord x 1
  have hsum : T.scaledCoord x 0 = 1 - t := by
    dsimp [t]
    linarith only [h₀.2.2, h₁.2.2]
  rw [segment_eq_image_lineMap]
  refine ⟨t, ⟨h₀.2.1, by dsimp [t]; linarith only [h₀.1, h₀.2.2]⟩, ?_⟩
  symm
  have he := (T.affine_iff_scaledCoords false (1 - t) t x).2 ⟨hsum, rfl⟩
  rw [he, AffineMap.lineMap_apply_module]
  change T.vertex 0 + (1 - t) • (T.vertex 1 - T.vertex 0) +
    t • (T.vertex 3 - T.vertex 0) = (1 - t) • T.vertex 1 + t • T.vertex 3
  module

end PoissonRectangle

namespace PoissonRectanglePartition

variable {D : Opens V} {I : Type*} (P : PoissonRectanglePartition D I)

/-- Distinct closed rectangles of a face-to-face partition meet only at a
common corner or along a whole side with the same two ordered endpoints. -/
def FaceToFace : Prop :=
  ∀ i j, i ≠ j → ∀ x, x ∈ closure ((P.cells i).cell : Set V) →
    x ∈ closure ((P.cells j).cell : Set V) →
    (∃ a b, x = (P.cells i).vertex a ∧ x = (P.cells j).vertex b) ∨
    (∃ e f, (P.cells i).vertex (PoissonRectangle.edgeStart e) =
        (P.cells j).vertex (PoissonRectangle.edgeStart f) ∧
      (P.cells i).vertex (PoissonRectangle.edgeEnd e) =
        (P.cells j).vertex (PoissonRectangle.edgeEnd f) ∧ x ∈ (P.cells i).edge e)

variable [Fintype I]

/-- The interior of the finite closed-cell union carries the rectangular
partition induced by the physical cells. -/
def ofFitted (cells : I → PoissonRectangle)
    (hd : Pairwise (Disjoint on fun i => ((cells i).cell : Set V)))
    (hD : interior (⋃ i, closure ((cells i).cell : Set V)) = (D : Set V)) :
    PoissonRectanglePartition D I where
  cells := cells
  cell_le i := by
    change ((cells i).cell : Set V) ⊆ (D : Set V)
    rw [← hD]
    exact ((cells i).cell.isOpen.subset_interior_iff).mpr
      (subset_closure.trans (subset_iUnion (fun j => closure ((cells j).cell : Set V)) i))
  pairwise_disjoint := hd
  ae_union := by
    have h : (⋃ i, closure ((cells i).cell : Set V)) =ᵐ[volume]
        (⋃ i, ((cells i).cell : Set V)) :=
      Filter.EventuallyEqSet.iUnion fun i =>
        closure_ae_eq_of_null_frontier (cells i).volume_frontier_cell
    filter_upwards [h] with x hx
    refine ⟨?_, fun hDmem => hx.mp (interior_subset (hD.symm ▸ hDmem))⟩
    intro hmem
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    rw [← hD]
    exact ((cells i).cell.isOpen.subset_interior_iff).mpr
      (subset_closure.trans (subset_iUnion (fun j => closure ((cells j).cell : Set V)) i)) hi

omit [Fintype I] in
/-- A finite almost-everywhere partition by open rectangles covers the
whole domain closure by the physical closed rectangles. -/
theorem closure_eq_iUnion_closedCells [Finite I] :
    closure (D : Set V) = ⋃ i, closure ((P.cells i).cell : Set V) := by
  let U := ⋃ i, closure ((P.cells i).cell : Set V)
  have hU : IsClosed U := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hsub : (⋃ i, ((P.cells i).cell : Set V)) ⊆ U :=
    iUnion_mono fun _ => subset_closure
  have hnull : volume ((D : Set V) \ U) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_right hsub) (ae_eq_set.mp P.ae_union).2
  have hempty := (D.isOpen.sdiff hU).eq_empty_of_measure_zero hnull
  apply Subset.antisymm
  · exact closure_minimal (Set.sdiff_eq_empty.mp hempty) hU
  · exact iUnion_subset fun i => closure_mono (P.cell_le i)

private abbrev halfVertices (p : I × Bool) : Fin 3 → V :=
  (P.cells p.1).diagonalTriangle p.2

private abbrev openHalf (p : I × Bool) : Set V := (P.cells p.1).openHalf p.2

private abbrev closedHalf (p : I × Bool) : Set V := (P.cells p.1).closedHalf p.2

omit [Fintype I] in
private theorem disjoint_halves : Pairwise (Disjoint on P.openHalf) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  by_cases hij : i = j
  · subst j
    have hbc : b ≠ c := fun he => h (Prod.ext rfl he)
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact (P.cells i).disjoint_openHalves
    · exact (P.cells i).disjoint_openHalves.symm
    · exact (hbc rfl).elim
  · exact (P.pairwise_disjoint hij).mono ((P.cells i).openDiagonalTriangle_subset_cell b)
      ((P.cells j).openDiagonalTriangle_subset_cell c)

omit [Fintype I] in
private theorem openHalf_nonempty (p : I × Bool) : (P.openHalf p).Nonempty := by
  refine ⟨_, mem_openTriangle.mpr ⟨(1 : ℝ) / 3, (1 : ℝ) / 3, by norm_num, by norm_num,
    by norm_num, rfl⟩⟩

omit [Fintype I] in
private theorem halfVertices_injective : Function.Injective P.halfVertices := by
  intro p q h
  by_contra hn
  obtain ⟨x, hx⟩ := P.openHalf_nonempty p
  have hEq : P.openHalf p = P.openHalf q := by
    change openTriangle (P.halfVertices p 0) (P.halfVertices p 1) (P.halfVertices p 2) =
      openTriangle (P.halfVertices q 0) (P.halfVertices q 1) (P.halfVertices q 2)
    rw [h]
  exact Set.disjoint_left.mp (P.disjoint_halves hn) hx (hEq ▸ hx)

omit [Fintype I] in
private theorem meet_halves (hF : P.FaceToFace) {p q : I × Bool} (hpq : p ≠ q) {x : V}
    (hp : x ∈ P.closedHalf p) (hq : x ∈ P.closedHalf q) :
    (∃ a b : Fin 3, x = P.halfVertices p a ∧ P.halfVertices p a = P.halfVertices q b) ∨
    (∃ a b a' b' : Fin 3, a ≠ b ∧ P.halfVertices p a = P.halfVertices q a' ∧
      P.halfVertices p b = P.halfVertices q b' ∧
      x ∈ segment ℝ (P.halfVertices p a) (P.halfVertices p b)) := by
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  let T := P.cells i
  let S := P.cells j
  change x ∈ T.closedHalf b at hp
  change x ∈ S.closedHalf c at hq
  by_cases hij : i = j
  · subst j
    have hbc : b ≠ c := fun he => hpq (Prod.ext rfl he)
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact Or.inr ⟨1, 2, 2, 1, by decide, rfl, rfl, T.mem_diagonal_of_mem_closedHalves hp hq⟩
    · exact Or.inr ⟨2, 1, 1, 2, by decide, rfl, rfl, T.mem_diagonal_of_mem_closedHalves hq hp⟩
    · exact (hbc rfl).elim
  · have hcorner {a d : Fin 4} (ha : x = T.vertex a) (hd : x = S.vertex d) :
        ∃ r s : Fin 3, x = T.diagonalTriangle b r ∧
          T.diagonalTriangle b r = S.diagonalTriangle c s := by
      obtain ⟨r, hr⟩ := T.vertex_in_range_of_mem_closedHalf b a (ha ▸ hp)
      obtain ⟨s, hs⟩ := S.vertex_in_range_of_mem_closedHalf c d (hd ▸ hq)
      exact ⟨r, s, ha.trans hr, (ha.trans hr).symm.trans (hd.trans hs)⟩
    have hmeet := hF i j hij x (T.closedHalf_subset_cellClosure b hp)
      (S.closedHalf_subset_cellClosure c hq)
    rcases hmeet with ⟨a, d, ha, hd⟩ | ⟨e, f, h₀, h₁, hx⟩
    · exact Or.inl (hcorner ha hd)
    · change x ∈ segment ℝ (T.vertex (PoissonRectangle.edgeStart e))
        (T.vertex (PoissonRectangle.edgeEnd e)) at hx
      have hseg := hx
      rw [← insert_endpoints_openSegment] at hx
      rcases hx with hx | hx | hx
      · exact Or.inl (hcorner hx (hx.trans h₀))
      · exact Or.inl (hcorner hx (hx.trans h₁))
      · have hy := hx
        rw [h₀, h₁] at hy
        obtain ⟨a, d, had, ha, hd⟩ := T.endpoints_in_range_of_mem_openSide hp hx
        obtain ⟨a', d', _, ha', hd'⟩ := S.endpoints_in_range_of_mem_openSide hq hy
        refine Or.inr ⟨a, d, a', d', had, ha.trans (h₀.trans ha'.symm),
          hd.trans (h₁.trans hd'.symm), ?_⟩
        change x ∈ segment ℝ (T.diagonalTriangle b a) (T.diagonalTriangle b d)
        rw [ha, hd]
        exact hseg

private def halfEmbedding : (I × Bool) ↪ (Fin 3 → V) :=
  ⟨P.halfVertices, P.halfVertices_injective⟩

/-- The diagonal refinement of a finite face-to-face rectangular partition. -/
def diagonalTriangulation (hF : P.FaceToFace) : Triangulation D where
  elems := Finset.univ.map P.halfEmbedding
  linearIndependent T hT := by
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_map.mp hT
    exact (P.cells i).half_linearIndependent b
  openTriangle_subset T hT := by
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_map.mp hT
    exact ((P.cells i).openDiagonalTriangle_subset_cell b).trans (P.cell_le i)
  subset_iUnion := by
    intro x hx
    have hc := subset_closure hx
    rw [P.closure_eq_iUnion_closedCells] at hc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hc
    rw [← (P.cells i).union_closedDiagonalTriangle_eq_closure_cell] at hi
    have hb : ∃ b : Bool, x ∈ P.closedHalf (i, b) :=
      hi.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨b, hb⟩ := hb
    exact mem_iUnion₂.mpr ⟨P.halfEmbedding (i, b),
      Finset.mem_map.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩, hb⟩
  disjoint T hT S hS hTS := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hS
    exact P.disjoint_halves (fun h => hTS (congrArg P.halfEmbedding h))
  conforming T hT S hS hTS x hx hy := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hS
    exact P.meet_halves hF (fun h => hTS (congrArg P.halfEmbedding h)) hx hy

/-- Cells and their two halves index the vertices of each physical triangle. -/
def diagonalIndex (hF : P.FaceToFace) : (I × Bool) ≃ (P.diagonalTriangulation hF).elems := by
  let f (p : I × Bool) : (P.diagonalTriangulation hF).elems :=
    ⟨P.halfEmbedding p, Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => P.halfEmbedding.injective (congrArg Subtype.val h), ?_⟩
  intro t
  obtain ⟨p, _, hp⟩ := Finset.mem_map.mp t.property
  exact ⟨p, Subtype.ext hp⟩

/-- The triangle index uses the physical vertices of its diagonal half. -/
@[simp] theorem diagonalIndex_val (hF : P.FaceToFace) (p : I × Bool) :
    (P.diagonalIndex hF p).val = (P.cells p.1).diagonalTriangle p.2 := rfl

/-- The diagonal refinement supplies a physical conforming Q₁ mesh on the
original domain and with the original rectangular cells. -/
def diagonalMesh (hF : P.FaceToFace) : PoissonRectangleQ1Mesh D I where
  toPoissonRectanglePartition := P
  triangulation := P.diagonalTriangulation hF
  owner t := (P.diagonalIndex hF).symm t |>.1
  triangle_in_cell t := by
    obtain ⟨p, rfl⟩ := (P.diagonalIndex hF).surjective t
    simp only [Equiv.symm_apply_apply]
    exact (P.cells p.1).closedHalf_subset_cellClosure p.2
  cell_covered i x hx := by
    rw [← (P.cells i).union_closedDiagonalTriangle_eq_closure_cell] at hx
    have hb : ∃ b : Bool, x ∈ P.closedHalf (i, b) :=
      hx.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨b, hb⟩ := hb
    exact ⟨P.diagonalIndex hF (i, b),
      congrArg Prod.fst ((P.diagonalIndex hF).symm_apply_apply _), hb⟩
  meet := hF

/-- Each diagonal half belongs to its original rectangle. -/
@[simp] theorem diagonalMesh_owner (hF : P.FaceToFace) (p : I × Bool) :
    (P.diagonalMesh hF).owner (P.diagonalIndex hF p) = p.1 := by
  exact congrArg Prod.fst ((P.diagonalIndex hF).symm_apply_apply p)

variable {P}

private theorem diagonalSide_injective : Function.Injective PoissonRectangle.diagonalSide := by
  decide

private theorem exists_diagonalSide (b : Bool) (a : Fin 3) (ha : a ≠ 1) :
    ∃ e : Fin 4, PoissonRectangle.diagonalSide e = (b, a) := by
  revert b a
  decide

private theorem diagonalSide_ne_one (e : Fin 4) : (PoissonRectangle.diagonalSide e).2 ≠ 1 := by
  revert e
  decide

variable (P) (hF : P.FaceToFace)

private theorem diagonal_partner (i : I) (b : Bool) :
    (P.diagonalTriangulation hF).IsPartner (P.diagonalIndex hF (i, b)) 1
      (P.diagonalIndex hF (i, !b)) 1 := by
  refine ⟨fun h => ?_, Or.inr ?_⟩
  · have hb := congrArg Prod.snd ((P.diagonalIndex hF).injective h)
    cases b <;> cases hb
  · cases b <;> exact ⟨rfl, rfl⟩

private theorem diagonal_segment (i : I) (b : Bool) :
    let T := P.diagonalIndex hF (i, b)
    segment ℝ (T.val 1) (T.val (1 + 1)) =
      segment ℝ ((P.cells i).vertex 1) ((P.cells i).vertex 3) := by
  cases b
  · rfl
  · exact segment_symm _ _ _

private theorem partner_different_owner_of_ne_diagonal {i : I} {b : Bool} {a c : Fin 3}
    {S : (P.diagonalTriangulation hF).elems} (ha : a ≠ 1)
    (h : (P.diagonalTriangulation hF).IsPartner (P.diagonalIndex hF (i, b)) a S c) :
    (P.diagonalMesh hF).owner (P.diagonalIndex hF (i, b)) ≠ (P.diagonalMesh hF).owner S := by
  obtain ⟨⟨j, d⟩, rfl⟩ := (P.diagonalIndex hF).surjective S
  intro hij
  simp only [diagonalMesh_owner] at hij
  subst j
  have hbd : b ≠ d := fun he => h.1 (by rw [he])
  let T := P.diagonalIndex hF (i, b)
  set x := midpoint ℝ (T.val a) (T.val (a + 1))
  have hx : x ∈ openSegment ℝ (T.val a) (T.val (a + 1)) := midpoint_mem_openSegment _ _
  have hx' : x ∈ openSegment ℝ ((P.diagonalIndex hF (i, d)).val c)
      ((P.diagonalIndex hF (i, d)).val (c + 1)) := h.openSegment_eq ▸ hx
  have h₁ := (P.diagonalTriangulation hF).segment_subset_closedK T a (a + 1)
    (openSegment_subset_segment ℝ _ _ hx)
  have h₂ := (P.diagonalTriangulation hF).segment_subset_closedK (P.diagonalIndex hF (i, d))
    c (c + 1) (openSegment_subset_segment ℝ _ _ hx')
  have hs : x ∈ segment ℝ ((P.cells i).vertex 1) ((P.cells i).vertex 3) := by
    cases b <;> cases d
    · exact (hbd rfl).elim
    · exact (P.cells i).mem_diagonal_of_mem_closedHalves h₁ h₂
    · exact (P.cells i).mem_diagonal_of_mem_closedHalves h₂ h₁
    · exact (hbd rfl).elim
  exact (Triangulation.notMem_segment_of_ne T ha.symm hx) ((P.diagonal_segment hF i b).symm ▸ hs)

private theorem physicalIncidence_iff_ne_diagonal (i : I) (b : Bool) (a : Fin 3) :
    (P.diagonalMesh hF).IsPhysicalIncidence (P.diagonalIndex hF (i, b), a) ↔ a ≠ 1 := by
  let M := P.diagonalMesh hF
  let T := P.diagonalIndex hF (i, b)
  change M.triangulation.IsBoundaryEdge T a ∨
    (∃ S c, M.triangulation.IsPartner T a S c ∧ M.owner T ≠ M.owner S) ↔ a ≠ 1
  constructor
  · rintro (h | ⟨S, c, h, ho⟩) rfl
    · exact (P.diagonal_partner hF i b).not_isBoundaryEdge h
    · have he := (Triangulation.partner_unique (P.diagonal_partner hF i b) h).1
      exact ho (by rw [he, diagonalMesh_owner, diagonalMesh_owner])
  · intro ha
    by_cases hb : M.triangulation.IsBoundaryEdge T a
    · exact Or.inl hb
    · obtain ⟨S, c, hc⟩ := (Triangulation.not_isBoundaryEdge_iff_exists_partner T a).mp hb
      exact Or.inr ⟨S, c, hc, P.partner_different_owner_of_ne_diagonal hF ha hc⟩

private def liftSide (e : I × Fin 4) :
    {s : (P.diagonalTriangulation hF).elems × Fin 3 // (P.diagonalMesh hF).IsPhysicalIncidence s} :=
  let b := PoissonRectangle.diagonalSide e.2
  ⟨(P.diagonalIndex hF (e.1, b.1), b.2),
    (P.physicalIncidence_iff_ne_diagonal hF e.1 b.1 b.2).2 (diagonalSide_ne_one e.2)⟩

private theorem liftSide_bijective : Function.Bijective (P.liftSide hF) := by
  constructor
  · intro e f he
    have ht := (P.diagonalIndex hF).injective (congrArg (fun s => s.val.1) he)
    have ha := congrArg (fun s => s.val.2) he
    have howner : e.1 = f.1 := congrArg (fun p : I × Bool => p.1) ht
    have hhalf : (PoissonRectangle.diagonalSide e.2).1 = (PoissonRectangle.diagonalSide f.2).1 :=
      congrArg (fun p : I × Bool => p.2) ht
    exact Prod.ext howner (diagonalSide_injective (Prod.ext hhalf ha))
  · rintro ⟨⟨t, a⟩, ht⟩
    obtain ⟨⟨i, b⟩, rfl⟩ := (P.diagonalIndex hF).surjective t
    obtain ⟨e, he⟩ := exists_diagonalSide b a ((P.physicalIncidence_iff_ne_diagonal hF i b a).mp ht)
    exact ⟨(i, e), Subtype.ext (by change (_, _) = (_, _); simp only [he])⟩

/-- Each physical rectangle side is a single triangle incidence of that
cell, with the same endpoints. The only removed incidences are the two
copies of each cell's diagonal. -/
def diagonalSideRefinement : PoissonRectangleSideRefinement (P.diagonalMesh hF) where
  side := Equiv.ofBijective (P.liftSide hF) (P.liftSide_bijective hF)
  owner_side e := P.diagonalMesh_owner hF (e.1, (PoissonRectangle.diagonalSide e.2).1)
  endpoints e := (P.cells e.1).diagonalSide_endpoints e.2

/-- Each lifted triangle edge is exactly the original physical rectangle side. -/
theorem diagonalSideRefinement_segment (e : I × Fin 4) :
    let R := P.diagonalSideRefinement hF
    let s := (R.side e).val
    (P.cells e.1).edge e.2 = segment ℝ (s.1.val s.2) (s.1.val (s.2 + 1)) := by
  rcases (P.diagonalSideRefinement hF).endpoints e with h | h
  · exact congrArg₂ (segment ℝ) h.1.symm h.2.symm
  · exact (segment_symm _ _ _).trans (congrArg₂ (segment ℝ) h.1.symm h.2.symm)

/-- On a fitted domain, the frontier is exactly the union of complete
exterior rectangular sides. -/
theorem diagonalMesh_frontier_eq_iUnion_boundarySides
    (hD : interior (⋃ i, closure ((P.cells i).cell : Set V)) = (D : Set V)) :
    frontier (D : Set V) =
      ⋃ e : I × Fin 4, ⋃ _ : poissonRectangleIsBoundarySide
        (P.diagonalMesh hF) (P.diagonalSideRefinement hF) e, (P.cells e.1).edge e.2 := by
  classical
  let M := P.diagonalMesh hF
  let R := P.diagonalSideRefinement hF
  have hreg : interior (closure (D : Set V)) = (D : Set V) :=
    P.closure_eq_iUnion_closedCells.symm ▸ hD
  rw [M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    have hB := Triangulation.mem_boundaryEdges.mp hs
    let e := R.side.symm ⟨s, Or.inl hB⟩
    have he : (R.side e).val = s := congrArg Subtype.val (R.side.apply_symm_apply _)
    have hbe : poissonRectangleIsBoundarySide M R e := by
      change M.triangulation.IsBoundaryEdge (R.side e).val.1 (R.side e).val.2
      rw [he]
      exact hB
    refine mem_iUnion₂.mpr ⟨e, hbe, ?_⟩
    rw [P.diagonalSideRefinement_segment hF e, he]
    exact hx
  · intro x hx
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨(R.side e).val, Triangulation.mem_boundaryEdges.mpr he,
      P.diagonalSideRefinement_segment hF e ▸ hx⟩

/-- The boundary-side condition for Q₁ essential traces is exactly that each
selected physical side has an exterior incidence in the refinement. -/
theorem diagonalMesh_areBoundarySides_iff (sides : Finset (I × Fin 4)) :
    (P.diagonalMesh hF).AreBoundarySides sides ↔
      ∀ e ∈ sides, poissonRectangleIsBoundarySide (P.diagonalMesh hF)
        (P.diagonalSideRefinement hF) e := by
  let M := P.diagonalMesh hF
  let R := P.diagonalSideRefinement hF
  have hseg := P.diagonalSideRefinement_segment hF
  constructor
  · intro h e he
    obtain ⟨t, a, hb, hseg'⟩ := h e he
    change (P.cells e.1).edge e.2 = _ at hseg'
    let s := (R.side e).val
    change M.triangulation.IsBoundaryEdge s.1 s.2
    by_contra hs
    obtain ⟨t', a', hp⟩ := (Triangulation.not_isBoundaryEdge_iff_exists_partner s.1 s.2).mp hs
    let x := midpoint ℝ (t.val a) (t.val (a + 1))
    have hx : x ∈ openSegment ℝ (t.val a) (t.val (a + 1)) := midpoint_mem_openSegment _ _
    have hx₁ : x ∈ M.triangulation.closedK s.1 := by
      apply M.triangulation.segment_subset_closedK s.1 s.2 (s.2 + 1)
      rw [← hseg e, hseg']
      exact openSegment_subset_segment ℝ _ _ hx
    have hst : s.1 = t := by
      by_contra hne
      obtain ⟨k, l, hk, hl⟩ := Triangulation.exists_eq_vertex_of_mem_closedK hne hx hx₁
      exact hb s.1 hne k l ⟨hk, hl⟩
    rcases hp with ⟨hne, hmatch | hmatch⟩
    all_goals
      subst t
      have hax : a = s.2 := by
        by_contra hne'
        exact (Triangulation.notMem_segment_of_ne s.1 (Ne.symm hne') hx) (by
          rw [← hseg e, hseg']
          exact openSegment_subset_segment ℝ _ _ hx)
      subst a
    · exact hb t' hne a' (a' + 1) hmatch
    · exact hb t' hne (a' + 1) a' hmatch
  · intro h e he
    exact ⟨(R.side e).val.1, (R.side e).val.2, h e he, hseg e⟩

end PoissonRectanglePartition

/-- Every finite face-to-face physical rectangular partition admits a
conforming Q₁ mesh with the original partition and a whole-side refinement.
Each rectangle is split along its southeast–northwest diagonal. -/
theorem poissonRectangleQ1Refinement {D : Opens V} {I : Type*} [Finite I]
    (P : PoissonRectanglePartition D I) (hF : P.FaceToFace) :
    ∃ M : PoissonRectangleQ1Mesh D I, M.toPoissonRectanglePartition = P ∧
      Nonempty (PoissonRectangleSideRefinement M) := by
  let _ := Fintype.ofFinite I
  exact ⟨P.diagonalMesh hF, rfl, ⟨P.diagonalSideRefinement hF⟩⟩

/-- A domain fitted to the finite closed-cell union admits the whole-side
refinement with the polygon frontier and no-slit conditions. -/
theorem poissonRectangleQ1Refinement_of_fitted {D : Opens V} {I : Type*} [Finite I]
    (P : PoissonRectanglePartition D I) (hF : P.FaceToFace)
    (hD : interior (⋃ i, closure ((P.cells i).cell : Set V)) = (D : Set V)) :
    ∃ M : PoissonRectangleQ1Mesh D I, M.toPoissonRectanglePartition = P ∧
      Nonempty (PoissonRectangleSideRefinement M) ∧ M.triangulation.FrontierSubsetEdges ∧
      M.triangulation.InteriorEdgesSubset := by
  let _ := Fintype.ofFinite I
  have hreg : interior (closure (D : Set V)) = (D : Set V) :=
    P.closure_eq_iUnion_closedCells.symm ▸ hD
  let M := P.diagonalMesh hF
  exact ⟨M, rfl, ⟨P.diagonalSideRefinement hF⟩,
    M.triangulation.frontierSubsetEdges_of_regularOpen hreg,
    M.triangulation.interiorEdgesSubset_of_regularOpen hreg⟩

end
end ElmanSilvesterWathen.Chapter01
