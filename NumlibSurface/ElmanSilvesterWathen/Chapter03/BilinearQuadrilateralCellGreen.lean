/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Join
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralEdgeTrace

/-! # Green's identity on a strictly convex bilinear quadrilateral -/

namespace ElmanSilvesterWathen.Chapter03.BilinearQuadrilateral

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff InnerProductSpace ENNReal

noncomputable section

local notation "V" => FlowSpace 2

variable {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)

local notation "K" => quadrilateralOpenCell v
local notation "T₀" => openTriangle (v 0) (v 1) (v 2)
local notation "T₁" => openTriangle (v 2) (v 3) (v 0)
local notation "C₀" => closedTriangle (v 0) (v 1) (v 2)
local notation "C₁" => closedTriangle (v 2) (v 3) (v 0)

private def orientedDet (s : ℝ) (A B C : V) : ℝ := s * (triangleJacobian A B C).det

private theorem orientedDet_rotate (s : ℝ) (A B C : V) :
    orientedDet s B C A = orientedDet s A B C := by
  simp only [orientedDet, triangleJacobian_det]
  ring

private theorem orientedDet_swap_last (s : ℝ) (A B C : V) :
    orientedDet s A C B = -orientedDet s A B C := by
  simp only [orientedDet, triangleJacobian_det]
  ring

private theorem orientedDet_left (s : ℝ) (A B : V) : orientedDet s A B A = 0 := by
  simp [orientedDet, triangleJacobian_det]

private theorem orientedDet_right (s : ℝ) (A B : V) : orientedDet s A B B = 0 := by
  simp only [orientedDet, triangleJacobian_det]
  ring

private theorem orientedDet_lineMap (s : ℝ) (A B P Q : V) (t : ℝ) :
    orientedDet s A B (AffineMap.lineMap P Q t) =
      (1 - t) * orientedDet s A B P + t * orientedDet s A B Q := by
  simp only [orientedDet, triangleJacobian_det, AffineMap.lineMap_apply_module,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem orientedDet_triangle (s : ℝ) (A B P Q : V) (p q : ℝ) :
    orientedDet s A B (A + p • (P - A) + q • (Q - A)) =
      p * orientedDet s A B P + q * orientedDet s A B Q := by
  simp only [orientedDet, triangleJacobian_det, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private theorem inner_perp_eq_neg_det (A B C : V) :
    ⟪perp (B - A), C - A⟫_ℝ = -(triangleJacobian A B C).det := by
  rw [inner_perp_eq, triangleJacobian_det]
  simp only [PiLp.sub_apply]
  ring

include hv in
private theorem exists_positive_orientation :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ (a b : Fin 4), b ≠ a → b ≠ a + 1 →
      0 < orientedDet s (v a) (v (a + 1)) (v b) := by
  rcases hv with h | h
  · exact ⟨1, one_ne_zero, fun a b hab hb => by
      simpa only [orientedDet, one_mul] using h a b hab hb⟩
  · exact ⟨-1, by norm_num, fun a b hab hb => by
      simpa only [orientedDet, neg_mul, one_mul, neg_pos] using h a b hab hb⟩

private theorem exists_lineMap_of_orientedDet_eq_zero {s : ℝ} (hs : s ≠ 0)
    {A B C x : V} (h : orientedDet s A B C ≠ 0) (hx : orientedDet s A B x = 0) :
    ∃ t : ℝ, AffineMap.lineMap A B t = x := by
  have hdet : (triangleJacobian A B C).det ≠ 0 := by
    intro hz
    exact h (by simp [orientedDet, hz])
  have hli : LinearIndependent ℝ ![B - A, C - A] :=
    (linearIndependent_pair_iff_inner_perp_ne_zero _ _).2 (by
      rw [inner_perp_eq_neg_det, neg_ne_zero]
      exact hdet)
  let L := triangleEquiv A B C hli
  let w := L.symm (x - A)
  have he : x - A = w 0 • (B - A) + w 1 • (C - A) := by
    rw [← triangleEquiv_apply A B C hli]
    exact (L.apply_symm_apply (x - A)).symm
  have hp : ⟪perp (B - A), x - A⟫_ℝ = 0 := by
    rw [inner_perp_eq_neg_det, (mul_eq_zero.mp hx).resolve_left hs, neg_zero]
  rw [he, inner_add_right, inner_smul_right, inner_perp_self, mul_zero, zero_add,
    inner_smul_right, inner_perp_eq_neg_det] at hp
  have hw : w 1 = 0 := (mul_eq_zero.mp hp).resolve_right (neg_ne_zero.mpr hdet)
  rw [hw, zero_smul, add_zero] at he
  exact ⟨w 0, (AffineMap.lineMap_apply_module' A B (w 0)).trans
    (sub_eq_iff_eq_add.1 he).symm⟩

include hv in
private theorem diagonals_intersect :
    (segment ℝ (v 0) (v 2) ∩ segment ℝ (v 1) (v 3)).Nonempty := by
  obtain ⟨s, hs, hp⟩ := exists_positive_orientation hv
  let a := orientedDet s (v 0) (v 1) (v 2)
  let b := orientedDet s (v 2) (v 3) (v 0)
  have ha : 0 < a := hp 0 2 (by decide) (by decide)
  have hb : 0 < b := hp 2 0 (by decide) (by decide)
  let t := a / (a + b)
  let x := AffineMap.lineMap (v 1) (v 3) t
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.le (add_pos ha hb).le,
      (div_le_one (add_pos ha hb)).2 (le_add_of_nonneg_right hb.le)⟩
  have hzero : orientedDet s (v 0) (v 2) x = 0 := by
    rw [show x = AffineMap.lineMap (v 1) (v 3) t from rfl, orientedDet_lineMap,
      orientedDet_swap_last s (v 0) (v 1) (v 2),
      ← orientedDet_rotate s (v 0) (v 2) (v 3)]
    change (1 - a / (a + b)) * (-a) + (a / (a + b)) * b = 0
    field_simp [(add_pos ha hb).ne']
    ring
  have hneq : orientedDet s (v 0) (v 2) (v 1) ≠ 0 := by
    rw [orientedDet_swap_last]
    exact neg_ne_zero.mpr ha.ne'
  obtain ⟨w, hw⟩ := exists_lineMap_of_orientedDet_eq_zero hs hneq hzero
  have hPQ : 0 ≤ orientedDet s (v 0) (v 1) x := by
    rw [show x = AffineMap.lineMap (v 1) (v 3) t from rfl, orientedDet_lineMap,
      orientedDet_right, mul_zero, zero_add]
    exact mul_nonneg ht.1 (hp 0 3 (by decide) (by decide)).le
  have hQR : 0 ≤ orientedDet s (v 1) (v 2) x := by
    rw [show x = AffineMap.lineMap (v 1) (v 3) t from rfl, orientedDet_lineMap,
      orientedDet_left, mul_zero, zero_add]
    exact mul_nonneg ht.1 (hp 1 3 (by decide) (by decide)).le
  rw [← hw, orientedDet_lineMap, orientedDet_left, mul_zero, zero_add] at hPQ
  rw [← hw, orientedDet_lineMap, orientedDet_right, mul_zero, add_zero] at hQR
  have hw₀ := nonneg_of_mul_nonneg_left hPQ ha
  have hw₁ := sub_nonneg.1 (nonneg_of_mul_nonneg_left hQR (hp 1 0 (by decide) (by decide)))
  refine ⟨x, ?_, ?_⟩ <;> rw [segment_eq_image_lineMap]
  · exact ⟨w, ⟨hw₀, hw₁⟩, hw⟩
  · exact ⟨t, ht, rfl⟩

private theorem segment_subset_split {P Q x : V} (hx : x ∈ segment ℝ P Q) :
    segment ℝ P Q ⊆ segment ℝ P x ∪ segment ℝ x Q := by
  have hx' : x ∈ range (AffineMap.lineMap P Q : ℝ → V) := by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, _, ht⟩ := hx
    exact ⟨t, ht⟩
  rw [← insert_endpoints_openSegment]
  rintro y (rfl | rfl | hy)
  · exact Or.inl (left_mem_segment _ _ _)
  · exact Or.inr (right_mem_segment _ _ _)
  · rcases openSegment_subset_union P Q hx' hy with rfl | hy' | hy'
    · exact Or.inl (right_mem_segment _ _ _)
    · exact Or.inl (openSegment_subset_segment _ _ _ hy')
    · exact Or.inr (openSegment_subset_segment _ _ _ hy')

private theorem middleVertex_mem_closedTriangle (A B C : V) :
    B ∈ closedTriangle A B C :=
  segment_subset_closedTriangle A B C 0 1 (right_mem_segment ℝ A B)

include hv in
/-- The actual closed quadrilateral is the union of the two triangles along its 0–2 diagonal. -/
theorem closedCell_eq_diagonalTriangles : quadrilateralCell v = C₀ ∪ C₁ := by
  obtain ⟨x, hx, hx'⟩ := diagonals_intersect hv
  have hT₀ := closedTriangle_subset_quadrilateralCell hv 0 1 2
  have hT₁ := closedTriangle_subset_quadrilateralCell hv 2 3 0
  have hr : range v = {v 0, v 2, v 1, v 3} := by
    ext y
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
  refine Subset.antisymm ?_ (union_subset hT₀ hT₁)
  rw [quadrilateralCell_eq_convexHull hv, hr, ← convexJoin_segments]
  have hD₀ : segment ℝ (v 0) (v 2) ⊆ C₀ := segment_subset_closedTriangle _ _ _ 0 2
  have hD₁ : segment ℝ (v 0) (v 2) ⊆ C₁ := segment_subset_closedTriangle _ _ _ 2 0
  have hQx : segment ℝ (v 1) x ⊆ C₀ :=
    (convex_closedTriangle _ _ _).segment_subset (middleVertex_mem_closedTriangle _ _ _) (hD₀ hx)
  have hxS : segment ℝ x (v 3) ⊆ C₁ :=
    (convex_closedTriangle _ _ _).segment_subset (hD₁ hx) (middleVertex_mem_closedTriangle _ _ _)
  refine (convexJoin_mono_right (segment_subset_split hx')).trans ?_
  rw [convexJoin_union_right]
  exact union_subset
    ((convexJoin_subset hD₀ hQx (convex_closedTriangle _ _ _)).trans subset_union_left)
    ((convexJoin_subset hD₁ hxS (convex_closedTriangle _ _ _)).trans subset_union_right)

include hv in
/-- The two triangles along the physical diagonal have disjoint interiors. -/
theorem diagonalTriangles_disjoint : Disjoint T₀ T₁ := by
  obtain ⟨s, _, hp⟩ := exists_positive_orientation hv
  have hQ : orientedDet s (v 0) (v 2) (v 1) < 0 := by
    rw [orientedDet_swap_last, neg_lt_zero]
    exact hp 0 2 (by decide) (by decide)
  have hS : 0 < orientedDet s (v 0) (v 2) (v 3) := by
    rw [← orientedDet_rotate]
    exact hp 2 0 (by decide) (by decide)
  refine Set.disjoint_left.2 fun x hx hy => ?_
  rw [openTriangle_rotate (v 0) (v 2) (v 3)] at hy
  obtain ⟨a, b, ha, _, _, he⟩ := mem_openTriangle.1 hx
  obtain ⟨c, d, _, hd, _, he'⟩ := mem_openTriangle.1 hy
  have hl : orientedDet s (v 0) (v 2) x < 0 := by
    rw [he, orientedDet_triangle, orientedDet_right, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg ha hQ
  have hu : 0 < orientedDet s (v 0) (v 2) x := by
    rw [he', orientedDet_triangle, orientedDet_right, mul_zero, zero_add]
    exact mul_pos hd hS
  exact hu.not_gt hl

include hv in
/-- The two open triangles cover the open bilinear cell up to a Lebesgue-null set. -/
theorem cell_ae_eq_diagonalTriangles : (K : Set V) =ᵐ[volume] T₀ ∪ T₁ := by
  have ht₀ : T₀ ⊆ (K : Set V) :=
    openTriangle_subset_quadrilateralOpenCell hv (quadrilateralSideTriangle_linearIndependent hv 0)
  have ht₁ : T₁ ⊆ (K : Set V) :=
    openTriangle_subset_quadrilateralOpenCell hv (quadrilateralSideTriangle_linearIndependent hv 2)
  have hA : ∀ᵐ x ∂(volume : Measure V), x ∉ frontier T₀ :=
    ae_iff.2 (by simpa using volume_frontier_openTriangle (v 0) (v 1) (v 2))
  have hB : ∀ᵐ x ∂(volume : Measure V), x ∉ frontier T₁ :=
    ae_iff.2 (by simpa using volume_frontier_openTriangle (v 2) (v 3) (v 0))
  filter_upwards [hA, hB] with x ha hb
  apply propext
  refine ⟨fun hx => ?_, fun hx => (union_subset ht₀ ht₁) hx⟩
  have hcl : x ∈ quadrilateralCell v := interior_subset hx
  rw [closedCell_eq_diagonalTriangles hv] at hcl
  rcases hcl with h | h
  · apply Or.inl
    have hopen : IsOpen T₀ :=
      isOpen_openTriangle _ _ _ (quadrilateralSideTriangle_linearIndependent hv 0)
    rw [hopen.frontier_eq, closure_openTriangle] at ha
    by_contra hn
    exact ha ⟨h, hn⟩
  · apply Or.inr
    have hopen : IsOpen T₁ :=
      isOpen_openTriangle _ _ _ (quadrilateralSideTriangle_linearIndependent hv 2)
    rw [hopen.frontier_eq, closure_openTriangle] at hb
    by_contra hn
    exact hb ⟨h, hn⟩

private theorem orientedDet_mul (s : ℝ) (A B C D : V) :
    orientedDet s A B C * orientedDet s A B D =
      (s * s) * (⟪perp (B - A), C - A⟫_ℝ * ⟪perp (B - A), D - A⟫_ℝ) := by
  rw [inner_perp_eq_neg_det, inner_perp_eq_neg_det]
  unfold orientedDet
  ring

include hv in
private theorem edgeNormal_eq_sideNormal (a b : Fin 4) (hb : b ≠ a) (hb' : b ≠ a + 1) :
    edgeNormal (v a) (v (a + 1)) (v b) = sideNormal v a := by
  have hthird : a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by fin_cases a <;> decide
  obtain ⟨s, _, hp⟩ := exists_positive_orientation hv
  have he := mul_pos (hp a _ hthird.1 hthird.2) (hp a b hb hb')
  rw [orientedDet_mul] at he
  exact edgeNormal_eq_of_mul_pos (pos_of_mul_pos_right he (mul_self_nonneg s))

include hv in
private theorem diagonalNormals_oppose :
    edgeNormal (v 0) (v 2) (v 3) = -edgeNormal (v 2) (v 0) (v 1) := by
  obtain ⟨s, hs, hp⟩ := exists_positive_orientation hv
  have hQ : orientedDet s (v 0) (v 2) (v 1) < 0 := by
    rw [orientedDet_swap_last, neg_lt_zero]
    exact hp 0 2 (by decide) (by decide)
  have hS : 0 < orientedDet s (v 0) (v 2) (v 3) := by
    rw [← orientedDet_rotate]
    exact hp 2 0 (by decide) (by decide)
  have hm := mul_neg_of_neg_of_pos hQ hS
  rw [orientedDet_mul] at hm
  have hp' : 0 < s * s := mul_self_pos.mpr hs
  have hopp :
      ⟪perp (v 2 - v 0), v 1 - v 0⟫_ℝ * ⟪perp (v 2 - v 0), v 3 - v 0⟫_ℝ < 0 :=
    (mul_lt_mul_iff_right₀ hp').1 (by simpa only [mul_zero] using hm)
  rw [edgeNormal_symm (left_ne_zero_of_mul hopp.ne)]
  exact edgeNormal_eq_neg_of_mul_neg hopp

private theorem cell_bounded : Bornology.IsBounded (K : Set V) :=
  (compact_quadrilateralCell v).isBounded.subset interior_subset

include hv in
private theorem cell_convex : Convex ℝ (K : Set V) := by
  change Convex ℝ (interior (quadrilateralCell v))
  rw [quadrilateralCell_eq_convexHull hv]
  exact (convex_convexHull ℝ _).interior

/-- The actual outward flux through one of the quadrilateral's four sides. -/
def sideFlux (v : Fin 4 → V) (F : V → V) (a : Fin 4) : ℝ :=
  ∫ x, ⟪F x, sideNormal v a⟫_ℝ ∂sideMeasure v a

include hv in
/-- Classical Gauss–Green on the bilinear cell, with the four actual
straight-side arclength fluxes and physical unit normals. -/
theorem integral_div_eq_sum_sideFlux (F : V → V)
    (hF : ContinuousOn F (closure (K : Set V))) (hd : ContDiffOnClosure ℝ 1 F (K : Set V)) :
    (∫ x in (K : Set V), EuclideanSpace.div F x) = ∑ a : Fin 4, sideFlux v F a := by
  have hli₀ : LinearIndependent ℝ ![v 1 - v 0, v 2 - v 0] :=
    quadrilateralSideTriangle_linearIndependent hv 0
  have hli₁ : LinearIndependent ℝ ![v 3 - v 2, v 0 - v 2] :=
    quadrilateralSideTriangle_linearIndependent hv 2
  have hT₀ : T₀ ⊆ (K : Set V) :=
    openTriangle_subset_quadrilateralOpenCell hv (a := 0) (b := 1) (c := 2) hli₀
  have hT₁ : T₁ ⊆ (K : Set V) :=
    openTriangle_subset_quadrilateralOpenCell hv (a := 2) (b := 3) (c := 0) hli₁
  have hf₀ : ContinuousOn F C₀ := hF.mono (by
    rw [closure_quadrilateralOpenCell hv]
    exact closedTriangle_subset_quadrilateralCell hv 0 1 2)
  have hf₁ : ContinuousOn F C₁ := hF.mono (by
    rw [closure_quadrilateralOpenCell hv]
    exact closedTriangle_subset_quadrilateralCell hv 2 3 0)
  have hint := hd.integrableOn_div (K).isOpen cell_bounded
  calc
    _ = ∫ x in T₀ ∪ T₁, EuclideanSpace.div F x :=
      setIntegral_congr_set (cell_ae_eq_diagonalTriangles hv)
    _ = (∫ x in T₀, EuclideanSpace.div F x) + ∫ x in T₁, EuclideanSpace.div F x :=
      setIntegral_union (diagonalTriangles_disjoint hv)
        (isOpen_openTriangle _ _ _ hli₁).measurableSet (hint.mono_set hT₀) (hint.mono_set hT₁)
    _ = _ := by
      rw [integral_div_openTriangle hli₀ hf₀ (hd.mono hT₀),
        integral_div_openTriangle hli₁ hf₁ (hd.mono hT₁),
        integral_inner_triangleNormal hli₀ hf₀, integral_inner_triangleNormal hli₁ hf₁,
        Fin.sum_univ_four]
      have h₁ : edgeNormal (v 1) (v 2) (v 0) = sideNormal v 1 :=
        edgeNormal_eq_sideNormal hv 1 0 (by decide) (by decide)
      have h₃ : edgeNormal (v 3) (v 0) (v 2) = sideNormal v 3 :=
        edgeNormal_eq_sideNormal hv 3 2 (by decide) (by decide)
      rw [h₁, h₃, diagonalNormals_oppose hv, edgeMeasure_symm (v 0) (v 2)]
      simp only [inner_neg_right, integral_neg]
      change sideFlux v F 0 + sideFlux v F 1 +
          (∫ x, ⟪F x, edgeNormal (v 2) (v 0) (v 1)⟫_ℝ ∂edgeMeasure (v 0) (v 2)) +
        (sideFlux v F 2 + sideFlux v F 3 -
          ∫ x, ⟪F x, edgeNormal (v 2) (v 0) (v 1)⟫_ℝ ∂edgeMeasure (v 0) (v 2)) = _
      abel

include hv in
private theorem inner_sideNormal_sub_neg (a : Fin 4) {x : V} (hx : x ∈ K) :
    ⟪sideNormal v a, x - v a⟫_ℝ < 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (K).isOpen x hx
  let n := sideNormal v a
  let y := x + (r / 2) • n
  have hn : ‖n‖ = 1 := norm_sideNormal hv a
  have hy : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [y]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), hn, mul_one]
    exact half_lt_self hr
  have h := inner_sideNormal_sub_nonpos hv a (interior_subset (hball hy))
  change ⟪n, y - v a⟫_ℝ ≤ 0 at h
  rw [show y - v a = (x - v a) + (r / 2) • n by dsimp [y]; abel,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at h
  change ⟪n, x - v a⟫_ℝ < 0
  linarith

include hv in
/-- The entire straight side belongs to the frontier of the actual physical cell. -/
theorem segment_subset_cellFrontier (a : Fin 4) :
    segment ℝ (v a) (v (a + 1)) ⊆ frontier (K : Set V) := by
  intro x hx
  rw [(K).isOpen.frontier_eq, closure_quadrilateralOpenCell hv]
  refine ⟨quadrilateralEdge_subset_cell v a hx, fun h => ?_⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have he := inner_sideNormal_sub_neg hv a h
  rw [sideNormal, inner_edgeNormal_lineMap_sub, sub_self, inner_zero_right] at he
  exact lt_irrefl _ he

include hv in
/-- The physical frontier consists of the four closed sides. -/
theorem cellFrontier_eq_union_sides :
    frontier (K : Set V) = ⋃ a : Fin 4, segment ℝ (v a) (v (a + 1)) :=
  (quadrilateralOpenCell_frontier_subset_edges hv).antisymm
    (iUnion_subset (segment_subset_cellFrontier hv))

private def openSide (v : Fin 4 → V) (a : Fin 4) : Set V := openSegment ℝ (v a) (v (a + 1))

private theorem endpoint_not_on_other_side (a b : Fin 4) (h : a ≠ b) :
    (b ≠ a ∧ b ≠ a + 1) ∨ (b + 1 ≠ a ∧ b + 1 ≠ a + 1) := by
  revert a b
  decide

include hv in
/-- An open side of a strictly convex cell misses every other closed side. -/
theorem openSegment_disjoint_otherSegment {a b : Fin 4} (hab : b ≠ a) :
    Disjoint (openSegment ℝ (v b) (v (b + 1))) (segment ℝ (v a) (v (a + 1))) := by
  obtain ⟨s, _, hp⟩ := exists_positive_orientation hv
  refine Set.disjoint_left.2 fun x hy hx => ?_
  have hn (c : Fin 4) : 0 ≤ orientedDet s (v a) (v (a + 1)) (v c) := by
    by_cases hc : c = a
    · rw [hc, orientedDet_left]
    by_cases hc' : c = a + 1
    · rw [hc', orientedDet_right]
    exact (hp a c hc hc').le
  have hz : orientedDet s (v a) (v (a + 1)) x = 0 := by
    change x ∈ segment ℝ (v a) (v (a + 1)) at hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, _, rfl⟩ := hx
    rw [orientedDet_lineMap, orientedDet_left, orientedDet_right, mul_zero, mul_zero, add_zero]
  change x ∈ openSegment ℝ (v b) (v (b + 1)) at hy
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  rw [orientedDet_lineMap] at hz
  rcases endpoint_not_on_other_side a b hab.symm with h | h
  · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht.2) (hp a b h.1 h.2))
      (mul_nonneg ht.1.le (hn (b + 1)))).ne' hz
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2.le) (hn b))
      (mul_pos ht.1 (hp a (b + 1) h.1 h.2))).ne' hz

include hv in
private theorem openSide_disjoint : Pairwise (fun a b : Fin 4 =>
    Disjoint (openSide v a) (openSide v b)) :=
  fun a b hab => (openSegment_disjoint_otherSegment hv (a := b) (b := a) hab).mono_right
    (openSegment_subset_segment ℝ (v b) (v (b + 1)))

include hv in
private theorem ae_mem_openSide (a : Fin 4) :
    ∀ᵐ x ∂sideMeasure v a, x ∈ openSide v a :=
  ae_mem_openSegment (ne_of_inner_perp_ne_zero
    ((linearIndependent_pair_iff_inner_perp_ne_zero _ _).1
      (quadrilateralSideTriangle_linearIndependent hv a)))

/-- The physical boundary measure sums arclength on the four actual sides. -/
def surfaceMeasure (v : Fin 4 → V) : Measure V := ∑ a : Fin 4, sideMeasure v a

local instance (a : Fin 4) : IsFiniteMeasure (sideMeasure v a) :=
  inferInstanceAs (IsFiniteMeasure (edgeMeasure (v a) (v (a + 1))))

instance : IsFiniteMeasure (surfaceMeasure v) := by
  unfold surfaceMeasure
  infer_instance

/-- The physical outward normal on the relative interiors of the four sides. -/
def outwardNormal (v : Fin 4 → V) (x : V) : V := by
  classical
  exact if h : ∃ a : Fin 4, x ∈ openSide v a then sideNormal v h.choose else 0

include hv in
private theorem outwardNormal_eq (a : Fin 4) {x : V} (hx : x ∈ openSide v a) :
    outwardNormal v x = sideNormal v a := by
  have h : ∃ b : Fin 4, x ∈ openSide v b := ⟨a, hx⟩
  rw [outwardNormal, dite_eq_left h]
  congr 1
  by_contra hne
  exact Set.disjoint_left.1 (openSide_disjoint hv hne) h.choose_spec hx

include hv in
private theorem normal_ae_eq (a : Fin 4) :
    outwardNormal v =ᵐ[sideMeasure v a] fun _ => sideNormal v a :=
  (ae_mem_openSide hv a).mono fun _ hx => outwardNormal_eq hv a hx

include hv in
private theorem ae_mem_frontier : ∀ᵐ x ∂surfaceMeasure v, x ∈ frontier (K : Set V) := by
  rw [surfaceMeasure, ae_finsetSum_measure_iff]
  intro a _
  exact (ae_mem_openSide hv a).mono fun _ hx =>
    segment_subset_cellFrontier hv a (openSegment_subset_segment _ _ _ hx)

include hv in
private theorem normal_aestronglyMeasurable :
    AEStronglyMeasurable (outwardNormal v) (surfaceMeasure v) := by
  rw [surfaceMeasure]
  exact aestronglyMeasurable_finsetSum_measure fun a _ =>
    (aestronglyMeasurable_const (b := sideNormal v a)).congr (normal_ae_eq hv a).symm

include hv in
private theorem ae_norm_normal : ∀ᵐ x ∂surfaceMeasure v, ‖outwardNormal v x‖ = 1 := by
  rw [surfaceMeasure, ae_finsetSum_measure_iff]
  exact fun a _ => (normal_ae_eq hv a).mono fun _ hx =>
    (congrArg norm hx).trans (norm_sideNormal hv a)

include hv in
private theorem integral_normalFlux_eq_sum_sideFlux (F : V → V)
    (hF : ContinuousOn F (closure (K : Set V))) :
    (∫ x, ⟪F x, outwardNormal v x⟫_ℝ ∂surfaceMeasure v) = ∑ a : Fin 4, sideFlux v F a := by
  have hEq (a : Fin 4) : (fun x => ⟪F x, outwardNormal v x⟫_ℝ) =ᵐ[sideMeasure v a]
      fun x => ⟪F x, sideNormal v a⟫_ℝ :=
    (normal_ae_eq hv a).mono fun x hx => congrArg (fun n => ⟪F x, n⟫_ℝ) hx
  rw [surfaceMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun a _ => integral_congr_ae (hEq a)
  · intro a _
    have hs : segment ℝ (v a) (v (a + 1)) ⊆ closure (K : Set V) :=
      (segment_subset_cellFrontier hv a).trans frontier_subset_closure
    exact (integrable_edgeMeasure_of_continuousOn
      ((hF.mono hs).inner continuousOn_const)).congr (hEq a).symm

/-- The actual boundary data of one physical strictly convex bilinear quadrilateral. -/
def boundaryData : BoundaryData K where
  σ := surfaceMeasure v
  ν := outwardNormal v
  isBounded := cell_bounded
  isFiniteMeasure := inferInstance
  measure_compl_frontier := ae_iff.1 (ae_mem_frontier hv)
  aestronglyMeasurable_ν := normal_aestronglyMeasurable hv
  ae_norm_ν := ae_norm_normal hv
  integral_div_eq F hF hd :=
    (integral_div_eq_sum_sideFlux hv F hF hd).trans
      (integral_normalFlux_eq_sum_sideFlux hv F hF).symm

/-- Each physical side carries a summand of the actual cell surface measure. -/
theorem sideMeasure_le_boundaryData (a : Fin 4) : sideMeasure v a ≤ (boundaryData hv).σ := by
  change sideMeasure v a ≤ ∑ b : Fin 4, sideMeasure v b
  rw [← Measure.sum_fintype]
  exact Measure.le_sum (sideMeasure v) a

/-- The cell boundary normal equals the outward side normal arclength almost everywhere. -/
theorem boundaryData_normal_ae_eq (a : Fin 4) :
    (boundaryData hv).ν =ᵐ[sideMeasure v a] fun _ => sideNormal v a :=
  normal_ae_eq hv a

/-- The cell boundary measure is the sum of the four physical side measures. -/
theorem boundaryData_measure : (boundaryData hv).σ = ∑ a : Fin 4, sideMeasure v a := rfl

/-- Integrating with the physical cell boundary measure is the sum of the
four side integrals. -/
theorem integral_boundary_eq_sum_sides (f : V → ℝ) (hf : Integrable f (boundaryData hv).σ) :
    (∫ x, f x ∂(boundaryData hv).σ) = ∑ a : Fin 4, ∫ x, f x ∂sideMeasure v a := by
  calc
    _ = ∫ x, f x ∂(∑ a : Fin 4, sideMeasure v a) :=
      congrArg (fun μ : Measure V => ∫ x, f x ∂μ) (boundaryData_measure hv)
    _ = _ := integral_finsetSum_measure fun a _ =>
      hf.mono_measure (sideMeasure_le_boundaryData hv a)

include hv in
private theorem cell_nonempty : (K : Set V).Nonempty := nonempty_interior_quadrilateralCell hv

private theorem hasTransversalField : (boundaryData hv).HasTransversalField := by
  obtain ⟨c, hc⟩ := cell_nonempty hv
  let d (a : Fin 4) := ⟪v a - c, sideNormal v a⟫_ℝ
  have hd (a : Fin 4) : 0 < d a := by
    have hz := inner_sideNormal_sub_neg hv a hc
    change 0 < ⟪v a - c, sideNormal v a⟫_ℝ
    rw [real_inner_comm, ← neg_sub c (v a), inner_neg_right]
    exact neg_pos.2 hz
  let m := ∑ a : Fin 4, (d a)⁻¹
  obtain ⟨R, hR⟩ := (compact_quadrilateralCell v).isBounded.subset_closedBall c
  let χ : ContDiffBump c := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨fun x => χ x • (m • (x - c)),
    χ.contDiff.smul ((contDiff_id.sub contDiff_const).const_smul m),
    χ.hasCompactSupport.smul_right, ?_⟩
  change ∀ᵐ x ∂surfaceMeasure v, 1 ≤ ⟪χ x • (m • (x - c)), outwardNormal v x⟫_ℝ
  rw [surfaceMeasure, ae_finsetSum_measure_iff]
  intro a _
  refine (ae_mem_openSide hv a).mono fun x hx => ?_
  have hs : x ∈ segment ℝ (v a) (v (a + 1)) := openSegment_subset_segment _ _ _ hx
  have hχ : χ x = 1 := χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
    (by linarith [le_max_left R 0]) (hR (quadrilateralEdge_subset_cell v a hs)))
  rw [hχ, one_smul, outwardNormal_eq hv a hx, real_inner_smul_left]
  have hplane : ⟪x - c, sideNormal v a⟫_ℝ = d a := by
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨t, _, rfl⟩ := hs
    rw [real_inner_comm, sideNormal, inner_edgeNormal_lineMap_sub, real_inner_comm]
    rfl
  rw [hplane, ← div_le_iff₀ (hd a), one_div]
  exact Finset.single_le_sum (fun b _ => inv_nonneg.2 (hd b).le) (Finset.mem_univ a)

/-- The physical Sobolev trace family and weak Green formulas on the actual cell. -/
def traceFamily : (boundaryData hv).TraceFamily :=
  (boundaryData hv).traceFamily (hasTransversalField hv)
    (fun _ _ hp => Convex.hasSmoothDensity cell_bounded (cell_convex hv) (cell_nonempty hv) hp)
    (fun _ _ hp =>
      Convex.hasUniformSmoothDensity cell_bounded (cell_convex hv) (cell_nonempty hv) hp)

local notation "H[" n "]" => SobolevEuclidean 2 n 2 K
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)
local notation "Basis2" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

/-- The restriction of the cell's weak L² trace to a side agrees with the
physical trace previously constructed using the incident triangle. -/
theorem traceL_ae_eq_sideTraceL (a : Fin 4) (u : H[1]) :
    ((traceFamily hv).traceL 2 p₂ u : V → ℝ) =ᵐ[sideMeasure v a] sideTraceL hv a u := by
  let L := (Lp.monoMeasureL (sideMeasure_le_boundaryData hv a)).comp ((traceFamily hv).traceL 2 p₂)
  let E := sideTraceL hv a
  have hd := Convex.hasSmoothDensity cell_bounded (cell_convex hv) (cell_nonempty hv) p₂
  obtain ⟨f, hf, _, w, hw, hlim⟩ := hd.exists_seq_contDiff_one u
  have he (j : ℕ) : L (w j) = E (w j) := by
    have hL := ((traceFamily hv).traceL_ae_eq 2 p₂ (w j) (f j) (hw j)
      (hf j).continuous.continuousOn).filter_mono (ae_mono (sideMeasure_le_boundaryData hv a))
    have hE := sideTraceL_ae_eq_of_continuousOn hv a (w j) (f j) (hw j)
      (hf j).continuous.continuousOn
    exact Lp.ext ((Lp.coeFn_monoMeasureL (sideMeasure_le_boundaryData hv a) _).trans
      (hL.trans hE.symm))
  have h := tendsto_nhds_unique_of_eventuallyEq (L.continuous.continuousAt.tendsto.comp hlim)
    (E.continuous.continuousAt.tendsto.comp hlim) (Eventually.of_forall he)
  have hcoe := Lp.coeFn_monoMeasureL (sideMeasure_le_boundaryData hv a)
    ((traceFamily hv).traceL 2 p₂ u)
  change (L u : V → ℝ) =ᵐ[sideMeasure v a] _ at hcoe
  rw [h] at hcoe
  exact hcoe.symm

/-- The product of two cell traces against a component of the physical
normal splits into the four actual side trace pairings. -/
theorem integral_traceL_mul_traceL_normal_eq_sum_sideTraces (u w : H[1]) (j : Fin 2) :
    (∫ x, (traceFamily hv).traceL 2 p₂ u x * (traceFamily hv).traceL 2 p₂ w x *
      (boundaryData hv).ν x j ∂(boundaryData hv).σ) =
      ∑ a : Fin 4, ∫ x, sideTraceL hv a u x * sideTraceL hv a w x *
        sideNormal v a j ∂sideMeasure v a := by
  let T := traceFamily hv
  have hint : Integrable (fun x => T.traceL 2 p₂ u x * T.traceL 2 p₂ w x *
      (boundaryData hv).ν x j) (boundaryData hv).σ :=
    (boundaryData hv).integrable_mul_ν_apply
      ((Lp.memLp (T.traceL 2 p₂ u)).integrable_mul (Lp.memLp (T.traceL 2 p₂ w))) j
  rw [integral_boundary_eq_sum_sides hv _ hint]
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  filter_upwards [traceL_ae_eq_sideTraceL hv a u, traceL_ae_eq_sideTraceL hv a w,
    boundaryData_normal_ae_eq hv a] with x hu hw hn
  change T.traceL 2 p₂ u x * T.traceL 2 p₂ w x * (boundaryData hv).ν x j =
    sideTraceL hv a u x * sideTraceL hv a w x * sideNormal v a j
  rw [hu, hw, hn]

/-- Weak first-order Green's identity with two physical H¹ functions and
the four actual side traces. -/
theorem green_eq_sum_sideTraces (u w : H[1]) (j : Fin 2) :
    (∫ x in (K : Set V), weakDeriv u (MultiIndexLE.single j) x * fn w x) +
      (∫ x in (K : Set V), fn u x * weakDeriv w (MultiIndexLE.single j) x) =
        ∑ a : Fin 4, ∫ x, sideTraceL hv a u x * sideTraceL hv a w x *
          sideNormal v a j ∂sideMeasure v a :=
  ((traceFamily hv).green 2 2 p₂ p₂ u w j).trans
    (integral_traceL_mul_traceL_normal_eq_sum_sideTraces hv u w j)

/-- The normal derivative of a physical H² function on an actual side. -/
def sideNormalTrace (a : Fin 4) (u : H[2]) (x : V) : ℝ :=
  ∑ j : Fin 2, sideNormal v a j *
    sideTraceL hv a (partialDerivL ℝ Basis2 2 K volume j u) x

/-- The normal trace from the whole cell restricts to the actual side normal trace. -/
theorem normalTrace_ae_eq_sideNormalTrace (a : Fin 4) (u : H[2]) :
    (traceFamily hv).normalTrace u =ᵐ[sideMeasure v a] sideNormalTrace hv a u := by
  have he (j : Fin 2) := traceL_ae_eq_sideTraceL hv a (partialDerivL ℝ Basis2 2 K volume j u)
  filter_upwards [ae_all_iff.2 he, boundaryData_normal_ae_eq hv a] with x hx hn
  unfold BoundaryData.TraceFamily.normalTrace sideNormalTrace
  exact Finset.sum_congr rfl fun j _ => by rw [hx j, hn]

/-- The H²–H¹ normal derivative boundary pairing equals its four physical
side integrals. -/
theorem integral_normalTrace_mul_traceL_eq_sum_sideTraces (u : H[2]) (w : H[1]) :
    (∫ x, (traceFamily hv).normalTrace u x *
      (traceFamily hv).traceL 2 p₂ w x ∂(boundaryData hv).σ) =
      ∑ a : Fin 4, ∫ x, sideNormalTrace hv a u x * sideTraceL hv a w x ∂sideMeasure v a := by
  let T := traceFamily hv
  have hint : Integrable (fun x => T.normalTrace u x * T.traceL 2 p₂ w x)
      (boundaryData hv).σ :=
    (T.memLp_normalTrace u).integrable_mul (Lp.memLp (T.traceL 2 p₂ w))
  rw [integral_boundary_eq_sum_sides hv _ hint]
  exact Finset.sum_congr rfl fun a _ => integral_congr_ae
    ((normalTrace_ae_eq_sideNormalTrace hv a u).mul (traceL_ae_eq_sideTraceL hv a w))

/-- Green's identity for a physical H² trial and H¹ test, with the weak
Laplacian in the cell and the four actual side normal-derivative pairings. -/
theorem green_laplacian_eq_sum_sideTraces (u : H[2]) (w : H[1]) :
    (∫ x in (K : Set V), (∑ j : Fin 2, weakDeriv (partialDerivL ℝ Basis2 2 K volume j u)
      (MultiIndexLE.single j) x) * fn w x) +
    (∫ x in (K : Set V), ∑ j : Fin 2, weakDeriv u (MultiIndexLE.singleLE j) x *
      weakDeriv w (MultiIndexLE.single j) x) =
      ∑ a : Fin 4, ∫ x, sideNormalTrace hv a u x * sideTraceL hv a w x ∂sideMeasure v a :=
  ((traceFamily hv).green_laplacian u w).trans
    (integral_normalTrace_mul_traceL_eq_sum_sideTraces hv u w)

end

end ElmanSilvesterWathen.Chapter03.BilinearQuadrilateral
