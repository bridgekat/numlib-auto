/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularPatchObstruction

/-! # A convex nonagon realizing the seven-cell macroelement obstruction -/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)
private def parabolaPoint (a : ℝ) : V := WithLp.toLp 2 ![a, a ^ 2]

@[simp] private theorem parabolaPoint_zero (a : ℝ) : parabolaPoint a 0 = a := rfl
@[simp] private theorem parabolaPoint_one (a : ℝ) : parabolaPoint a 1 = a ^ 2 := rfl

private theorem parabolaPoint_li {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    LinearIndependent ℝ ![parabolaPoint b - parabolaPoint a,
      parabolaPoint c - parabolaPoint a] := by
  rw [linearIndependent_pair_iff_inner_perp_ne_zero, inner_perp_eq]
  simp only [PiLp.sub_apply, parabolaPoint_zero, parabolaPoint_one]
  have h : 0 < (b - a) * (c - a) * (c - b) :=
    mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))) (sub_pos.mpr hbc)
  convert (neg_ne_zero.mpr h.ne') using 1
  ring

private def chord (a b : ℝ) (x : V) : ℝ := x 1 - (a + b) * x 0 + a * b

private def parabolaAffine (a b c s t : ℝ) : V :=
  parabolaPoint a + s • (parabolaPoint b - parabolaPoint a) +
    t • (parabolaPoint c - parabolaPoint a)

private theorem chord_parabolaAffine (p q a b c s t : ℝ) :
    chord p q (parabolaAffine a b c s t) =
      (1 - s - t) * ((a - p) * (a - q)) +
        s * ((b - p) * (b - q)) + t * ((c - p) * (c - q)) := by
  simp only [chord, parabolaAffine, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, parabolaPoint_zero, parabolaPoint_one]
  ring

private theorem parabolaAffine_surjective {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (x : V) : ∃ s t, x = parabolaAffine a b c s t := by
  obtain ⟨v, hv⟩ := (triangleEquiv _ _ _ (parabolaPoint_li hab hbc)).surjective
    (x - parabolaPoint a)
  refine ⟨v 0, v 1, ?_⟩
  rw [triangleEquiv_apply] at hv
  unfold parabolaAffine
  rw [add_assoc, hv]
  abel

private theorem chord_left (a b c s t : ℝ) :
    chord a b (parabolaAffine a b c s t) = t * ((c - a) * (c - b)) := by
  rw [chord_parabolaAffine]
  ring

private theorem chord_right (a b c s t : ℝ) :
    chord b c (parabolaAffine a b c s t) = (1 - s - t) * ((b - a) * (c - a)) := by
  rw [chord_parabolaAffine]
  ring

private theorem chord_top (a b c s t : ℝ) :
    -chord a c (parabolaAffine a b c s t) = s * ((b - a) * (c - b)) := by
  rw [chord_parabolaAffine]
  ring

private theorem mem_parabolaTriangle {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : V) :
    x ∈ closedTriangle (parabolaPoint a) (parabolaPoint b) (parabolaPoint c) ↔
      0 ≤ chord a b x ∧ 0 ≤ chord b c x ∧ chord a c x ≤ 0 := by
  rw [mem_closedTriangle]
  have h₁ := mul_pos (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hbc)
  have h₂ := mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
  have h₃ := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    change 0 ≤ chord a b (parabolaAffine a b c s t) ∧
      0 ≤ chord b c (parabolaAffine a b c s t) ∧ chord a c (parabolaAffine a b c s t) ≤ 0
    refine ⟨?_, ?_, neg_nonneg.mp ?_⟩
    · rw [chord_left]; exact mul_nonneg ht h₁.le
    · rw [chord_right]; exact mul_nonneg (by linarith) h₂.le
    · rw [chord_top]; exact mul_nonneg hs h₃.le
  · obtain ⟨s, t, rfl⟩ := parabolaAffine_surjective hab hbc x
    rintro ⟨hl, hr, hu⟩
    have hu' := neg_nonneg.mpr hu
    rw [chord_left] at hl
    rw [chord_right] at hr
    rw [chord_top] at hu'
    refine ⟨s, t, nonneg_of_mul_nonneg_left hu' h₃, nonneg_of_mul_nonneg_left hl h₁, ?_, rfl⟩
    have := nonneg_of_mul_nonneg_left hr h₂
    linarith

private theorem mem_parabolaTriangle_open {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : V) :
    x ∈ openTriangle (parabolaPoint a) (parabolaPoint b) (parabolaPoint c) ↔
      0 < chord a b x ∧ 0 < chord b c x ∧ chord a c x < 0 := by
  rw [mem_openTriangle]
  have h₁ := mul_pos (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hbc)
  have h₂ := mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
  have h₃ := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    change 0 < chord a b (parabolaAffine a b c s t) ∧
      0 < chord b c (parabolaAffine a b c s t) ∧ chord a c (parabolaAffine a b c s t) < 0
    refine ⟨?_, ?_, neg_pos.mp ?_⟩
    · rw [chord_left]; exact mul_pos ht h₁
    · rw [chord_right]; exact mul_pos (by linarith) h₂
    · rw [chord_top]; exact mul_pos hs h₃
  · obtain ⟨s, t, rfl⟩ := parabolaAffine_surjective hab hbc x
    rintro ⟨hl, hr, hu⟩
    have hu' := neg_pos.mpr hu
    rw [chord_left] at hl
    rw [chord_right] at hr
    rw [chord_top] at hu'
    refine ⟨s, t, pos_of_mul_pos_left hu' h₃.le, pos_of_mul_pos_left hl h₁.le, ?_, rfl⟩
    have := pos_of_mul_pos_left hr h₂.le
    linarith

/-- The nine vertices of the nonagon, in cyclic order on the parabola. -/
def stokesNonagonVertex (i : Fin 9) : V := parabolaPoint i.val

private theorem stokesNonagonVertex_injective : Function.Injective stokesNonagonVertex := by
  intro i j h
  apply Fin.ext
  have h₀ : (i.val : ℝ) = j.val := congrArg (fun x : V => x 0) h
  exact_mod_cast h₀

private def nonagonCellVertex : Fin 7 → Fin 3 → Fin 9 :=
  ![![0, 3, 6], ![0, 2, 3], ![0, 1, 2], ![3, 5, 6], ![3, 4, 5], ![0, 6, 8], ![6, 7, 8]]

private def nonagonCell (i : Fin 7) (a : Fin 3) : V :=
  stokesNonagonVertex (nonagonCellVertex i a)

private theorem nonagonCell_injective : Function.Injective nonagonCell := by
  intro i j h
  have h₁ := stokesNonagonVertex_injective (congrFun h 1)
  exact (by decide : ∀ i j, nonagonCellVertex i 1 = nonagonCellVertex j 1 → i = j) i j h₁

private theorem nonagonCell_vertex_ne {i : Fin 7} {a b : Fin 3} (hab : a ≠ b) :
    nonagonCell i a ≠ nonagonCell i b := by
  intro h
  apply hab
  exact (by decide : ∀ i a b, nonagonCellVertex i a = nonagonCellVertex i b → a = b)
    i a b (stokesNonagonVertex_injective h)

private theorem nonagonCell_order (i : Fin 7) :
    ((nonagonCellVertex i 0).val : ℝ) < (nonagonCellVertex i 1).val ∧
      ((nonagonCellVertex i 1).val : ℝ) < (nonagonCellVertex i 2).val := by
  constructor <;> exact_mod_cast (by
    fin_cases i <;> decide : _ < _)

private theorem nonagonCell_li (i : Fin 7) :
    LinearIndependent ℝ ![nonagonCell i 1 - nonagonCell i 0,
      nonagonCell i 2 - nonagonCell i 0] :=
  parabolaPoint_li (nonagonCell_order i).1 (nonagonCell_order i).2

private def nonagonClosedCell (i : Fin 7) : Set V :=
  closedTriangle (nonagonCell i 0) (nonagonCell i 1) (nonagonCell i 2)

private def nonagonOpenCell (i : Fin 7) : Set V :=
  openTriangle (nonagonCell i 0) (nonagonCell i 1) (nonagonCell i 2)

private theorem mem_nonagonClosedCell (i : Fin 7) (x : V) :
    x ∈ nonagonClosedCell i ↔
      0 ≤ chord (nonagonCellVertex i 0).val (nonagonCellVertex i 1).val x ∧
      0 ≤ chord (nonagonCellVertex i 1).val (nonagonCellVertex i 2).val x ∧
      chord (nonagonCellVertex i 0).val (nonagonCellVertex i 2).val x ≤ 0 :=
  mem_parabolaTriangle (nonagonCell_order i).1 (nonagonCell_order i).2 x

private theorem mem_nonagonOpenCell (i : Fin 7) (x : V) :
    x ∈ nonagonOpenCell i ↔
      0 < chord (nonagonCellVertex i 0).val (nonagonCellVertex i 1).val x ∧
      0 < chord (nonagonCellVertex i 1).val (nonagonCellVertex i 2).val x ∧
      chord (nonagonCellVertex i 0).val (nonagonCellVertex i 2).val x < 0 :=
  mem_parabolaTriangle_open (nonagonCell_order i).1 (nonagonCell_order i).2 x

private theorem nonagonOpenCell_disjoint (i j : Fin 7) (hij : i ≠ j) :
    Disjoint (nonagonOpenCell i) (nonagonOpenCell j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  rw [mem_nonagonOpenCell] at hi hj
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals
    norm_num [nonagonCellVertex, chord] at hi hj
    rcases hi with ⟨hi₁, hi₂, hi₃⟩
    rcases hj with ⟨hj₁, hj₂, hj₃⟩
    linarith

private theorem chord_nonneg_on_hull (p q sign : ℝ)
    (h : ∀ k : Fin 9, 0 ≤ sign * (((k.val : ℝ) - p) * ((k.val : ℝ) - q))) :
    convexHull ℝ (range stokesNonagonVertex) ⊆ {x | 0 ≤ sign * chord p q x} := by
  refine convexHull_min ?_ ?_
  · rintro x ⟨k, rfl⟩
    change 0 ≤ sign * chord p q (parabolaPoint k.val)
    convert h k using 2
    simp only [chord, parabolaPoint_zero, parabolaPoint_one]
    ring
  · intro x hx y hy a b ha hb hab
    change 0 ≤ sign * chord p q x at hx
    change 0 ≤ sign * chord p q y at hy
    change 0 ≤ sign * chord p q (a • x + b • y)
    have he : chord p q (a • x + b • y) = a * chord p q x + b * chord p q y := by
      simp only [chord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(p * q) * hab
    rw [he, show sign * (a * chord p q x + b * chord p q y) =
      a * (sign * chord p q x) + b * (sign * chord p q y) by ring]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem nonagonClosedCell_cover {x : V}
    (hx : x ∈ convexHull ℝ (range stokesNonagonVertex)) :
    ∃ i, x ∈ nonagonClosedCell i := by
  have hLower (p : Fin 8) : 0 ≤ chord p.val (p.val + 1) x := by
    have h := chord_nonneg_on_hull p.val (p.val + 1) 1 (by
      intro k
      fin_cases p <;> fin_cases k <;> norm_num) hx
    simpa using h
  have hUpper : chord 0 8 x ≤ 0 := by
    have h := chord_nonneg_on_hull 0 8 (-1) (by
      intro k
      fin_cases k <;> norm_num) hx
    simpa using h
  by_cases h₀₃ : 0 ≤ chord 0 3 x
  · by_cases h₃₆ : 0 ≤ chord 3 6 x
    · by_cases h₀₆ : chord 0 6 x ≤ 0
      · refine ⟨0, (mem_nonagonClosedCell 0 x).2 ?_⟩
        norm_num [nonagonCellVertex]
        exact ⟨h₀₃, h₃₆, h₀₆⟩
      · by_cases h₆₈ : 0 ≤ chord 6 8 x
        · refine ⟨5, (mem_nonagonClosedCell 5 x).2 ?_⟩
          norm_num [nonagonCellVertex]
          exact ⟨le_of_not_ge h₀₆, h₆₈, hUpper⟩
        · refine ⟨6, (mem_nonagonClosedCell 6 x).2 ?_⟩
          have h := And.intro (hLower 6) (And.intro (hLower 7) (le_of_not_ge h₆₈))
          norm_num [nonagonCellVertex] at h ⊢
          exact h
    · by_cases h₃₅ : 0 ≤ chord 3 5 x
      · refine ⟨3, (mem_nonagonClosedCell 3 x).2 ?_⟩
        have h := And.intro h₃₅ (And.intro (hLower 5) (le_of_not_ge h₃₆))
        norm_num [nonagonCellVertex] at h ⊢
        exact h
      · refine ⟨4, (mem_nonagonClosedCell 4 x).2 ?_⟩
        have h := And.intro (hLower 3) (And.intro (hLower 4) (le_of_not_ge h₃₅))
        norm_num [nonagonCellVertex] at h ⊢
        exact h
  · by_cases h₀₂ : 0 ≤ chord 0 2 x
    · refine ⟨1, (mem_nonagonClosedCell 1 x).2 ?_⟩
      have h := And.intro h₀₂ (And.intro (hLower 2) (le_of_not_ge h₀₃))
      norm_num [nonagonCellVertex] at h ⊢
      exact h
    · refine ⟨2, (mem_nonagonClosedCell 2 x).2 ?_⟩
      have h := And.intro (hLower 0) (And.intro (hLower 1) (le_of_not_ge h₀₂))
      norm_num [nonagonCellVertex] at h ⊢
      exact h

private theorem nonagonClosedCell_subset_hull (i : Fin 7) :
    nonagonClosedCell i ⊆ convexHull ℝ (range stokesNonagonVertex) := by
  intro x hx
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := mem_closedTriangle.mp hx
  have hvertex (a : Fin 3) :
      nonagonCell i a ∈ convexHull ℝ (range stokesNonagonVertex) :=
    subset_convexHull ℝ _ ⟨nonagonCellVertex i a, rfl⟩
  have hw : ∀ a : Fin 3, 0 ≤ (![1 - s - t, s, t] : Fin 3 → ℝ) a := by
    intro a
    fin_cases a
    · simpa using (show 0 ≤ 1 - s - t by linarith)
    · exact hs
    · exact ht
  have hsum : ∑ a : Fin 3, (![1 - s - t, s, t] : Fin 3 → ℝ) a = 1 := by
    simp [Fin.sum_univ_three]
    ring
  have he : (1 - s - t) • nonagonCell i 0 + s • nonagonCell i 1 + t • nonagonCell i 2 ∈
      convexHull ℝ (range stokesNonagonVertex) := by
    simpa [Fin.sum_univ_three] using
      (convex_convexHull ℝ (range stokesNonagonVertex)).sum_mem
        (t := Finset.univ) (fun a _ => hw a) hsum (fun a _ => hvertex a)
  convert he using 1
  module

private theorem nonagonCell_eq_of_coords {i : Fin 7} {a : Fin 3} {x : V}
    (h₀ : x 0 = (nonagonCellVertex i a).val)
    (h₁ : x 1 = ((nonagonCellVertex i a).val : ℝ) ^ 2) : x = nonagonCell i a := by
  apply PiLp.ext
  intro k
  fin_cases k
  · exact h₀
  · exact h₁

private theorem mem_segment_parabolaPoint {a b : ℝ} {x : V}
    (hab : a < b) (hl : a ≤ x 0) (hr : x 0 ≤ b) (he : chord a b x = 0) :
    x ∈ segment ℝ (parabolaPoint a) (parabolaPoint b) := by
  let t := (x 0 - a) / (b - a)
  have hd : 0 < b - a := sub_pos.mpr hab
  have ht : t * (b - a) = x 0 - a := div_mul_cancel₀ _ hd.ne'
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨1 - t, t, sub_nonneg.mpr ht₁, ht₀, by ring, ?_⟩
  apply PiLp.ext
  intro k
  fin_cases k
  · change (1 - t) * a + t * b = x 0
    linear_combination ht
  · change (1 - t) * a ^ 2 + t * b ^ 2 = x 1
    unfold chord at he
    linear_combination (a + b) * ht - he

private theorem nonagonCell_mem_edge {i : Fin 7} {a b : Fin 3} {x : V}
    (hab : ((nonagonCellVertex i a).val : ℝ) < (nonagonCellVertex i b).val)
    (hl : (nonagonCellVertex i a).val ≤ x 0) (hr : x 0 ≤ (nonagonCellVertex i b).val)
    (he : chord (nonagonCellVertex i a).val (nonagonCellVertex i b).val x = 0) :
    x ∈ segment ℝ (nonagonCell i a) (nonagonCell i b) :=
  mem_segment_parabolaPoint hab hl hr he

private def NonagonCellsConform (i j : Fin 7) (x : V) : Prop :=
  (∃ a b : Fin 3, x = nonagonCell i a ∧ nonagonCell i a = nonagonCell j b) ∨
  (∃ a b a' b' : Fin 3, nonagonCell i a ≠ nonagonCell i b ∧
    nonagonCell i a = nonagonCell j a' ∧ nonagonCell i b = nonagonCell j b' ∧
    x ∈ segment ℝ (nonagonCell i a) (nonagonCell i b))

private theorem NonagonCellsConform.symm {i j : Fin 7} {x : V}
    (h : NonagonCellsConform i j x) : NonagonCellsConform j i x := by
  rcases h with ⟨a, b, hx, h⟩ | ⟨a, b, a', b', hab, ha, hb, hx⟩
  · exact Or.inl ⟨b, a, hx.trans h, h.symm⟩
  · exact Or.inr ⟨a', b', a, b, by rwa [← ha, ← hb], ha.symm, hb.symm, by rwa [← ha, ← hb]⟩

private theorem nonagonClosedCells_conform_ordered (i j : Fin 7) (hij : i < j) {x : V}
    (hi : x ∈ nonagonClosedCell i) (hj : x ∈ nonagonClosedCell j) :
    NonagonCellsConform i j x := by
  rw [mem_nonagonClosedCell] at hi hj
  fin_cases i <;> fin_cases j <;> try exact ((by decide : ¬ _ < _) hij).elim
  all_goals
    norm_num [nonagonCellVertex, chord] at hi hj
    rcases hi with ⟨hi₁, hi₂, hi₃⟩
    rcases hj with ⟨hj₁, hj₂, hj₃⟩
  · refine Or.inr ⟨0, 1, 0, 2, nonagonCell_vertex_ne (by decide), rfl, rfl, ?_⟩
    apply nonagonCell_mem_edge <;> norm_num [nonagonCellVertex, chord] <;> linarith
  · refine Or.inl ⟨0, 0, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · refine Or.inr ⟨1, 2, 0, 2, nonagonCell_vertex_ne (by decide), rfl, rfl, ?_⟩
    apply nonagonCell_mem_edge <;> norm_num [nonagonCellVertex, chord] <;> linarith
  · refine Or.inl ⟨1, 0, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · refine Or.inr ⟨0, 2, 0, 1, nonagonCell_vertex_ne (by decide), rfl, rfl, ?_⟩
    apply nonagonCell_mem_edge <;> norm_num [nonagonCellVertex, chord] <;> linarith
  · refine Or.inl ⟨2, 0, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · refine Or.inr ⟨0, 1, 0, 2, nonagonCell_vertex_ne (by decide), rfl, rfl, ?_⟩
    apply nonagonCell_mem_edge <;> norm_num [nonagonCellVertex, chord] <;> linarith
  · refine Or.inl ⟨2, 0, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · refine Or.inl ⟨2, 0, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · refine Or.inl ⟨0, 0, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · exfalso
    linarith
  · exfalso
    linarith
  · exfalso
    linarith
  · refine Or.inl ⟨0, 0, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · exfalso
    linarith
  · refine Or.inr ⟨0, 1, 0, 2, nonagonCell_vertex_ne (by decide), rfl, rfl, ?_⟩
    apply nonagonCell_mem_edge <;> norm_num [nonagonCellVertex, chord] <;> linarith
  · refine Or.inl ⟨2, 1, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · refine Or.inl ⟨2, 0, ?_, rfl⟩
    apply nonagonCell_eq_of_coords <;> norm_num [nonagonCellVertex] <;> linarith
  · exfalso
    linarith
  · exfalso
    linarith
  · refine Or.inr ⟨1, 2, 0, 2, nonagonCell_vertex_ne (by decide), rfl, rfl, ?_⟩
    apply nonagonCell_mem_edge <;> norm_num [nonagonCellVertex, chord] <;> linarith

private theorem nonagonClosedCells_conform (i j : Fin 7) (hij : i ≠ j) {x : V}
    (hi : x ∈ nonagonClosedCell i) (hj : x ∈ nonagonClosedCell j) :
    NonagonCellsConform i j x :=
  (lt_or_gt_of_ne hij).elim
    (fun h => nonagonClosedCells_conform_ordered i j h hi hj)
    (fun h => (nonagonClosedCells_conform_ordered j i h hj hi).symm)

/-- The open domain bounded by the nine parabola vertices in cyclic order. -/
def stokesNonagonDomain : Opens V := ⟨interior (convexHull ℝ (range stokesNonagonVertex)),
  isOpen_interior⟩

/-- The seven closed triangles cover the convex hull of the nine vertices
and meet face to face. The central triangle has vertices `0, 3, 6`. -/
def stokesNonagonTriangulation : Triangulation stokesNonagonDomain where
  elems := Finset.univ.map ⟨nonagonCell, nonagonCell_injective⟩
  linearIndependent := by
    intro T hT
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hT
    exact nonagonCell_li i
  openTriangle_subset := by
    intro T hT
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hT
    change nonagonOpenCell i ⊆ interior (convexHull ℝ (range stokesNonagonVertex))
    exact interior_maximal
      ((openTriangle_subset_closedTriangle _ _ _).trans (nonagonClosedCell_subset_hull i))
      (isOpen_openTriangle _ _ _ (nonagonCell_li i))
  subset_iUnion := by
    intro x hx
    obtain ⟨i, hi⟩ := nonagonClosedCell_cover (interior_subset hx)
    exact mem_iUnion₂.mpr ⟨nonagonCell i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
  disjoint := by
    intro T hT S hS hTS
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hS
    exact nonagonOpenCell_disjoint i j (fun h => hTS (congrArg nonagonCell h))
  conforming := by
    intro T hT S hS hTS x hxT hxS
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hS
    rcases nonagonClosedCells_conform i j (fun h => hTS (congrArg nonagonCell h)) hxT hxS with
      h | ⟨a, b, a', b', hab, ha, hb, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, a', b', fun h => hab (congrArg (nonagonCell i) h), ha, hb, hx⟩

/-- The indices of the center and three arms enumerate the seven physical cells. -/
def stokesNonagonCellEquiv : Fin 7 ≃ stokesNonagonTriangulation.elems :=
  Equiv.ofBijective
    (fun i => ⟨nonagonCell i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => nonagonCell_injective (congrArg Subtype.val h), fun T => by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp T.property
      exact ⟨i, Subtype.ext hi⟩⟩

/-- The closure of the domain is the entire convex hull of the nine vertices. -/
theorem closure_stokesNonagonDomain :
    closure (stokesNonagonDomain : Set V) = convexHull ℝ (range stokesNonagonVertex) := by
  rw [stokesNonagonTriangulation.closure_eq_iUnion_closedK]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨T, hxT⟩ := mem_iUnion.mp hx
    obtain ⟨i, rfl⟩ := stokesNonagonCellEquiv.surjective T
    exact nonagonClosedCell_subset_hull i hxT
  · intro x hx
    obtain ⟨i, hi⟩ := nonagonClosedCell_cover hx
    exact mem_iUnion.mpr ⟨stokesNonagonCellEquiv i, hi⟩

private theorem nonagonCell_eq_iff (i j : Fin 7) (a b : Fin 3) :
    nonagonCell i a = nonagonCell j b ↔ nonagonCellVertex i a = nonagonCellVertex j b :=
  stokesNonagonVertex_injective.eq_iff

/-- The whole-edge adjacency graph of the physical nonagon triangulation,
using the cell labels of `stokesNonagonCellEquiv`. -/
def stokesNonagonCellGraph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j =>
    ∃ a b a' b' : Fin 3, a ≠ b ∧
      (stokesNonagonCellEquiv i).val a = (stokesNonagonCellEquiv j).val a' ∧
      (stokesNonagonCellEquiv i).val b = (stokesNonagonCellEquiv j).val b'

/-- The physical whole-edge adjacency is precisely the seven-cell dual graph. -/
theorem stokesNonagonCellGraph_eq : stokesNonagonCellGraph = stokesSevenTriangleDualGraph := by
  ext i j
  change (i ≠ j ∧
    ((∃ a b a' b' : Fin 3, a ≠ b ∧
        nonagonCell i a = nonagonCell j a' ∧ nonagonCell i b = nonagonCell j b') ∨
      (∃ a b a' b' : Fin 3, a ≠ b ∧
        nonagonCell j a = nonagonCell i a' ∧ nonagonCell j b = nonagonCell i b'))) ↔
    stokesSevenTriangleDualGraph.Adj i j
  simp only [nonagonCell_eq_iff, stokesSevenTriangleDualGraph_adj_iff]
  revert i j
  decide

/-- The conforming convex nonagon triangulation has no disjoint partition
into whole-edge connected patches of three, four, or five triangles. -/
theorem stokesNonagon_no_small_macroelementPartition :
    stokesNonagonCellGraph.Connected ∧
      ¬∃ P, CartesianMacroelementPartition stokesNonagonCellGraph {3, 4, 5} P := by
  rw [stokesNonagonCellGraph_eq]
  exact stokesSevenTriangle_no_small_macroelementPartition

end

end ElmanSilvesterWathen.Chapter03
