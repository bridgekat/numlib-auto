/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TrapezoidPairConservativeTransfer

/-! # A four-cell fitted nonaffine quadrilateral assembly -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "I" => Fin 2 × Bool
local notation "Slope" => Icc (-(1 / 2) : ℝ) (1 / 2)

private def lo (e : Fin 2) : ℝ := if e = 0 then -1 else 0
private def hi (e : Fin 2) : ℝ := if e = 0 then 0 else 1
private def xL : V →L[ℝ] ℝ := EuclideanSpace.proj 0
private def yL : V →L[ℝ] ℝ := EuclideanSpace.proj 1

private def region (t l r : ℝ) : Set V :=
  (xL ⁻¹' Icc l r) ∩ ((yL - t • xL) ⁻¹' Iic 1) ∩ ((-yL - t • xL) ⁻¹' Iic 1)

private theorem mem_region {t l r : ℝ} {x : V} :
    x ∈ region t l r ↔ x 0 ∈ Icc l r ∧ x 1 ∈ Icc (-(1 + t * x 0)) (1 + t * x 0) := by
  change ((x 0 ∈ Icc l r ∧ x 1 - t * x 0 ≤ 1) ∧ -x 1 - t * x 0 ≤ 1) ↔ _
  constructor
  · exact fun h => ⟨h.1.1, by linarith [h.2], by linarith [h.1.2]⟩
  · exact fun h => ⟨⟨h.1, by linarith [h.2.2]⟩, by linarith [h.2.1]⟩

private def strip (t l r : ℝ) : Opens V := ⟨interior (region t l r), isOpen_interior⟩

private theorem mem_strip {t l r : ℝ} {x : V} :
    x ∈ (strip t l r : Set V) ↔ x 0 ∈ Ioo l r ∧ x 1 ∈ Ioo (-(1 + t * x 0)) (1 + t * x 0) := by
  have hx : Function.Surjective xL := fun a => ⟨WithLp.toLp 2 ![a, 0], rfl⟩
  have hy : Function.Surjective (yL - t • xL) := fun a =>
    ⟨WithLp.toLp 2 ![0, a], by change a - t * 0 = a; ring⟩
  have hn : Function.Surjective (-yL - t • xL) := fun a =>
    ⟨WithLp.toLp 2 ![0, -a], by change -(-a) - t * 0 = a; ring⟩
  change x ∈ interior (region t l r) ↔ _
  simp only [region, interior_inter, xL.interior_preimage hx,
    (yL - t • xL).interior_preimage hy, (-yL - t • xL).interior_preimage hn,
    interior_Icc, interior_Iic]
  change ((x 0 ∈ Ioo l r ∧ x 1 - t * x 0 < 1) ∧ -x 1 - t * x 0 < 1) ↔ _
  constructor
  · exact fun h => ⟨h.1.1, by linarith [h.2], by linarith [h.1.2]⟩
  · exact fun h => ⟨⟨h.1, by linarith [h.2.2]⟩, by linarith [h.2.1]⟩

private theorem negSlope {t : ℝ} (ht : t ∈ Slope) : -t ∈ Slope := by
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

private def vertices (t : ℝ) (i : I) : Fin 4 → V :=
  if i.2 then fun a => -trapezoidPairVertex (-t) i.1.rev a
  else trapezoidPairVertex t i.1

private theorem neg_cell (v : Fin 4 → V) :
    quadrilateralCell (fun a => -v a) = (fun x : V => -x) '' quadrilateralCell v := by
  simpa only [zero_add, neg_one_smul] using quadrilateralCell_similarity 0 (-1) v

private theorem neg_segment (a b : V) :
    (fun x : V => -x) '' segment ℝ a b = segment ℝ (-a) (-b) := by
  simpa only [AffineEquiv.coe_toAffineMap, AffineEquiv.coe_constVSub, vsub_eq_sub, zero_sub] using
    image_segment ℝ (AffineEquiv.constVSub ℝ (0 : V)).toAffineMap a b

private theorem mem_neg_image (s : Set V) (x : V) :
    x ∈ (fun y : V => -y) '' s ↔ -x ∈ s := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [neg_neg] using hy
  · exact fun h => ⟨-x, h, neg_neg x⟩

private theorem strictConvex {t : ℝ} (ht : t ∈ Slope) (i : I) :
    IsCyclicStrictConvexQuadrilateral (vertices t i) := by
  obtain ⟨e, b⟩ := i
  cases b
  · exact trapezoidPair_strictConvex ht e
  · apply (isCyclicStrictConvexQuadrilateral_iff_corner_det_sign _).mpr
    refine Or.inl fun j => ?_
    have h := quadrilateralJacobian_similarity 0 (-1)
      (trapezoidPairVertex (-t) e.rev) (quadrilateralReferenceVertex j)
    simp only [zero_add, neg_one_smul] at h
    change 0 < (quadrilateralJacobian (fun a => -trapezoidPairVertex (-t) e.rev a)
      (quadrilateralReferenceVertex j)).det
    rw [h, Matrix.det_neg, Fintype.card_fin]
    simpa using (by norm_num : (0 : ℝ) < 1 / 8).trans_le
      (trapezoidPair_jacobian_margin (negSlope ht) e.rev (quadrilateralReferenceVertex_mem_cell j))

private theorem closed_cell {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) (b : Bool) (x : V) :
    x ∈ quadrilateralCell (vertices t (e, b)) ↔
      x 0 ∈ Icc (lo e) (hi e) ∧
      x 1 ∈ (if b then Icc (-(1 + t * x 0)) 0 else Icc 0 (1 + t * x 0)) := by
  cases b
  · exact trapezoidPair_closedCell_iff ht e x
  · change x ∈ quadrilateralCell (fun a => -trapezoidPairVertex (-t) e.rev a) ↔ _
    rw [neg_cell, mem_neg_image, trapezoidPair_closedCell_iff (negSlope ht)]
    fin_cases e <;> simp only [PiLp.neg_apply, lo, hi, Fin.rev] <;> norm_num <;>
      constructor <;> rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem open_cell {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) (b : Bool) (x : V) :
    x ∈ (quadrilateralOpenCell (vertices t (e, b)) : Set V) ↔
      x 0 ∈ Ioo (lo e) (hi e) ∧
      x 1 ∈ (if b then Ioo (-(1 + t * x 0)) 0 else Ioo 0 (1 + t * x 0)) := by
  cases b
  · exact trapezoidPair_openCell_iff ht e x
  · change x ∈ interior (quadrilateralCell (fun a => -trapezoidPairVertex (-t) e.rev a)) ↔ _
    rw [neg_cell]
    change x ∈ interior ((Homeomorph.neg V) '' quadrilateralCell
      (trapezoidPairVertex (-t) e.rev)) ↔ _
    rw [← (Homeomorph.neg V).image_interior]
    change (x ∈ (fun y : V => -y) '' (quadrilateralOpenCell
      (trapezoidPairVertex (-t) e.rev) : Set V)) ↔ _
    rw [mem_neg_image, trapezoidPair_openCell_iff (negSlope ht)]
    fin_cases e <;> simp only [PiLp.neg_apply, lo, hi, Fin.rev] <;> norm_num <;>
      constructor <;> rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The physical domain of the stacked pair has two sloping exterior sides
and two vertical ends. -/
def stokesStackedTrapezoidDomain (t : ℝ) : Opens V := strip t (-1) 1

private theorem roof_pos {t s : ℝ} (ht : t ∈ Slope) (hx : s ∈ Icc (-1 : ℝ) 1) :
    0 < 1 + t * s := by
  have h : |t * s| ≤ (1 / 2 : ℝ) := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_le.mpr ht) (abs_le.mpr hx) (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp h).1]

private theorem horizontal_cover {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ e : Fin 2, s ∈ Icc (lo e) (hi e) := by
  by_cases h : s ≤ 0
  · exact ⟨0, hs.1, h⟩
  · exact ⟨1, (lt_of_not_ge h).le, hs.2⟩

private theorem horizontal_le {s : ℝ} {e : Fin 2} (hs : s ∈ Icc (lo e) (hi e)) :
    s ∈ Icc (-1 : ℝ) 1 := by
  fin_cases e <;> norm_num [lo, hi] at hs
  · exact ⟨hs.1, by linarith [hs.2]⟩
  · exact ⟨by linarith [hs.1], hs.2⟩

private theorem horizontal_lt {s : ℝ} {e : Fin 2} (hs : s ∈ Ioo (lo e) (hi e)) :
    s ∈ Ioo (-1 : ℝ) 1 := by
  fin_cases e <;> norm_num [lo, hi] at hs
  · exact ⟨hs.1, by linarith [hs.2]⟩
  · exact ⟨by linarith [hs.1], hs.2⟩

private theorem cell_le {t : ℝ} (ht : t ∈ Slope) (i : I) :
    quadrilateralOpenCell (vertices t i) ≤ stokesStackedTrapezoidDomain t := by
  intro x hx
  obtain ⟨e, b⟩ := i
  obtain ⟨hx, hy⟩ := (open_cell ht e b x).mp hx
  have h := roof_pos ht (horizontal_le ⟨hx.1.le, hx.2.le⟩)
  refine mem_strip.mpr ⟨horizontal_lt hx, ?_⟩
  cases b
  · exact ⟨by linarith [hy.1], hy.2⟩
  · exact ⟨hy.1, by linarith [hy.2]⟩

private theorem closed_cover {t : ℝ} (ht : t ∈ Slope) :
    (⋃ i : I, quadrilateralCell (vertices t i)) = region t (-1) 1 := by
  ext x
  rw [mem_iUnion, mem_region]
  constructor
  · rintro ⟨⟨e, b⟩, hx⟩
    obtain ⟨hx, hy⟩ := (closed_cell ht e b x).mp hx
    have h := roof_pos ht (horizontal_le hx)
    refine ⟨horizontal_le hx, ?_⟩
    cases b
    · exact ⟨by linarith [hy.1], hy.2⟩
    · exact ⟨hy.1, by linarith [hy.2]⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨e, he⟩ := horizontal_cover hx
    by_cases hn : 0 ≤ x 1
    · exact ⟨(e, false), (closed_cell ht e false x).mpr ⟨he, hn, hy.2⟩⟩
    · exact ⟨(e, true), (closed_cell ht e true x).mpr ⟨he, hy.1, (lt_of_not_ge hn).le⟩⟩

private theorem domain_closure {t : ℝ} (ht : t ∈ Slope) :
    closure (stokesStackedTrapezoidDomain t : Set V) = region t (-1) 1 := by
  rw [← closed_cover ht]
  apply Subset.antisymm
  · exact closure_minimal (by rw [closed_cover ht]; exact interior_subset)
      (isClosed_iUnion_of_finite fun i => (compact_quadrilateralCell (vertices t i)).isClosed)
  · refine iUnion_subset fun i => ?_
    rw [← closure_quadrilateralOpenCell (strictConvex ht i)]
    exact closure_mono (cell_le ht i)

private theorem disjoint_cells {t : ℝ} (ht : t ∈ Slope) :
    Pairwise fun i j : I => Disjoint
      (quadrilateralOpenCell (vertices t i) : Set V)
      (quadrilateralOpenCell (vertices t j) : Set V) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ hne
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨hx, hu⟩ := (open_cell ht e b x).mp hx
  obtain ⟨hy, hv⟩ := (open_cell ht f c x).mp hy
  by_cases h : e = f
  · subst f
    cases b <;> cases c <;> try contradiction
    · exact (not_lt_of_ge hu.1.le) hv.2
    · exact (not_lt_of_ge hv.1.le) hu.2
  · fin_cases e <;> fin_cases f <;> try contradiction
    all_goals norm_num [lo, hi] at hx hy
    all_goals linarith [hx.1, hx.2, hy.1, hy.2]


private def meetsAt (v w : Fin 4 → V) (x : V) : Prop :=
  (∃ a b : Fin 4, x = v a ∧ x = w b) ∨
  (∃ a b : Fin 4, x ∈ segment ℝ (v a) (v (a + 1)) ∧
    ((v a = w b ∧ v (a + 1) = w (b + 1)) ∨ (v a = w (b + 1) ∧ v (a + 1) = w b)))

private theorem meetsAt_symm {v w : Fin 4 → V} {x : V} (h : meetsAt v w x) :
    meetsAt w v x := by
  rcases h with ⟨a, b, ha, hb⟩ | ⟨a, b, hx, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
  · exact Or.inl ⟨b, a, hb, ha⟩
  · exact Or.inr ⟨b, a, ha ▸ hb ▸ hx, Or.inl ⟨ha.symm, hb.symm⟩⟩
  · refine Or.inr ⟨b, a, ?_, Or.inr ⟨hb.symm, ha.symm⟩⟩
    rw [← ha, ← hb, segment_symm]
    exact hx

private theorem meetsAt_neg {v w : Fin 4 → V} {x : V} (h : meetsAt v w (-x)) :
    meetsAt (fun a => -v a) (fun a => -w a) x := by
  rcases h with ⟨a, b, ha, hb⟩ | ⟨a, b, hx, h⟩
  · exact Or.inl ⟨a, b, by simpa using congrArg Neg.neg ha, by simpa using congrArg Neg.neg hb⟩
  · refine Or.inr ⟨a, b, ?_, ?_⟩
    · rw [← neg_segment, mem_neg_image]
      exact hx
    · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨congrArg Neg.neg ha, congrArg Neg.neg hb⟩
      · exact Or.inr ⟨congrArg Neg.neg ha, congrArg Neg.neg hb⟩

private def basePoint (s : ℝ) : V := WithLp.toLp 2 ![s, 0]

private theorem flat_zero (t : ℝ) (e : Fin 2) :
    trapezoidPairVertex t e 0 = basePoint (lo e) := rfl

private theorem flat_one (t : ℝ) (e : Fin 2) :
    trapezoidPairVertex t e 1 = basePoint (hi e) := by
  fin_cases e
  · ext k
    fin_cases k
    · change (-1 : ℝ) + 1 = 0
      norm_num
    · rfl
  · ext k
    fin_cases k
    · change (0 : ℝ) + 1 = 1
      norm_num
    · rfl

private theorem basePoint_neg (s : ℝ) : -basePoint s = basePoint (-s) := by
  ext k
  fin_cases k
  · rfl
  · change -(0 : ℝ) = 0
    norm_num

private theorem shared_flat_zero (t : ℝ) (e : Fin 2) :
    vertices t (e, false) 0 = vertices t (e, true) 1 := by
  change trapezoidPairVertex t e 0 = -trapezoidPairVertex (-t) e.rev 1
  rw [flat_zero, flat_one, basePoint_neg]
  congr 1
  fin_cases e <;> norm_num [lo, hi, Fin.rev]

private theorem shared_flat_one (t : ℝ) (e : Fin 2) :
    vertices t (e, false) 1 = vertices t (e, true) 0 := by
  change trapezoidPairVertex t e 1 = -trapezoidPairVertex (-t) e.rev 0
  rw [flat_zero, flat_one, basePoint_neg]
  congr 1
  fin_cases e <;> norm_num [lo, hi, Fin.rev]

private theorem cross_meet {t : ℝ} (ht : t ∈ Slope) (e f : Fin 2) (x : V)
    (hu : x ∈ quadrilateralCell (vertices t (e, false)))
    (hl : x ∈ quadrilateralCell (vertices t (f, true))) :
    meetsAt (vertices t (e, false)) (vertices t (f, true)) x := by
  obtain ⟨hx, hu⟩ := (closed_cell ht e false x).mp hu
  obtain ⟨hy, hl⟩ := (closed_cell ht f true x).mp hl
  have hz : x 1 = 0 := le_antisymm hl.2 hu.1
  by_cases h : e = f
  · subst f
    refine Or.inr ⟨0, 0, ?_, Or.inr ⟨shared_flat_zero t e, shared_flat_one t e⟩⟩
    exact (trapezoidPair_horizontalSide_iff t e false x).mpr ⟨hx, hz⟩
  · have he : x 0 = 0 := by
      fin_cases e <;> fin_cases f <;> try contradiction
      all_goals norm_num [lo, hi] at hx hy
      · exact le_antisymm hx.2 hy.1
      · exact le_antisymm hy.2 hx.1
    have hpt : x = basePoint 0 := by
      ext k
      fin_cases k
      · exact he
      · exact hz
    fin_cases e <;> fin_cases f <;> try contradiction
    · refine Or.inl ⟨1, 1, ?_, ?_⟩
      · exact hpt.trans (flat_one t 0).symm
      · rw [← shared_flat_zero]
        exact hpt.trans (flat_zero t 1).symm
    · refine Or.inl ⟨0, 0, ?_, ?_⟩
      · exact hpt.trans (flat_zero t 1).symm
      · rw [← shared_flat_one]
        exact hpt.trans (flat_one t 0).symm

private theorem shared_faces {t : ℝ} (ht : t ∈ Slope) {i j : I} (hne : i ≠ j)
    (x : V) (hx : x ∈ quadrilateralCell (vertices t i) ∩ quadrilateralCell (vertices t j)) :
    meetsAt (vertices t i) (vertices t j) x := by
  obtain ⟨e, b⟩ := i
  obtain ⟨f, c⟩ := j
  cases b <;> cases c
  · exact (trapezoidPairMesh ht).shared_faces (fun h => hne (Prod.ext h rfl)) x hx
  · exact cross_meet ht e f x hx.1 hx.2
  · exact meetsAt_symm (cross_meet ht f e x hx.2 hx.1)
  · have h (k : Fin 2) : quadrilateralCell (vertices t (k, true)) =
        (fun y : V => -y) '' quadrilateralCell (trapezoidPairVertex (-t) k.rev) :=
      neg_cell _
    have he : e.rev ≠ f.rev := fun hh => hne (Prod.ext (Fin.rev_injective hh) rfl)
    exact meetsAt_neg ((trapezoidPairMesh (negSlope ht)).shared_faces he (-x)
      ⟨(mem_neg_image _ _).mp (h e ▸ hx.1), (mem_neg_image _ _).mp (h f ▸ hx.2)⟩)

private def upperExterior (t : ℝ) (x : V) : Prop :=
  x 0 = -1 ∨ x 0 = 1 ∨ x 1 = 1 + t * x 0

private theorem top_boundary_segment {t : ℝ} (ht : t ∈ Slope) (x : V)
    (hx : x 0 ∈ Icc (-1 : ℝ) 1) (hy : x 1 ∈ Icc 0 (1 + t * x 0))
    (he : upperExterior t x) :
    ∃ e a, x ∈ segment ℝ (trapezoidPairVertex t e a) (trapezoidPairVertex t e (a + 1)) ∧
      ∀ y ∈ segment ℝ (trapezoidPairVertex t e a) (trapezoidPairVertex t e (a + 1)),
        upperExterior t y := by
  rcases he with he | he | he
  · refine ⟨0, 3, (trapezoidPair_outerVerticalSide_iff ht 0 x).mpr ⟨he, ?_⟩, ?_⟩
    · rw [← he]
      exact hy
    · exact fun y hy => Or.inl ((trapezoidPair_outerVerticalSide_iff ht 0 y).mp hy).1
  · refine ⟨1, 1, (trapezoidPair_outerVerticalSide_iff ht 1 x).mpr ⟨he, ?_⟩, ?_⟩
    · have h := hy
      rw [he] at h
      exact h
    · exact fun y hy => Or.inr (Or.inl ((trapezoidPair_outerVerticalSide_iff ht 1 y).mp hy).1)
  · obtain ⟨e, h⟩ := horizontal_cover hx
    refine ⟨e, 2, (trapezoidPair_horizontalSide_iff t e true x).mpr ⟨h, he⟩, ?_⟩
    exact fun y hy => Or.inr (Or.inr ((trapezoidPair_horizontalSide_iff t e true y).mp hy).2)

private theorem frontier_iff {t : ℝ} (ht : t ∈ Slope) {x : V} :
    x ∈ frontier (stokesStackedTrapezoidDomain t : Set V) ↔
      x ∈ region t (-1) 1 ∧ (upperExterior t x ∨ x 1 = -(1 + t * x 0)) := by
  rw [frontier, (stokesStackedTrapezoidDomain t).isOpen.interior_eq, domain_closure ht]
  have hopen := (@mem_strip t (-1) 1 x)
  change (_ ∧ x ∉ (strip t (-1) 1 : Set V)) ↔ _
  rw [hopen, mem_region]
  unfold upperExterior
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    by_contra hn
    push Not at hn
    exact h ⟨⟨lt_of_le_of_ne hx.1 hn.1.1.symm, lt_of_le_of_ne hx.2 hn.1.2.1⟩,
      lt_of_le_of_ne hy.1 hn.2.symm, lt_of_le_of_ne hy.2 hn.1.2.2⟩
  · rintro ⟨h, he⟩
    refine ⟨h, fun hi => ?_⟩
    rcases he with (he | he | he) | he
    · exact hi.1.1.ne he.symm
    · exact hi.1.2.ne he
    · exact hi.2.2.ne he
    · exact hi.2.1.ne he.symm

private theorem edge_mem_region {t : ℝ} (ht : t ∈ Slope) (i : I) (a : Fin 4)
    {y : V} (hy : y ∈ segment ℝ (vertices t i a) (vertices t i (a + 1))) :
    y ∈ region t (-1) 1 := by
  rw [← closed_cover ht]
  exact mem_iUnion.mpr ⟨i, quadrilateralEdge_subset_cell _ a hy⟩

private theorem boundary_faces {t : ℝ} (ht : t ∈ Slope) (x : V)
    (hx : x ∈ frontier (stokesStackedTrapezoidDomain t : Set V)) :
    ∃ i a, x ∈ segment ℝ (vertices t i a) (vertices t i (a + 1)) ∧
      segment ℝ (vertices t i a) (vertices t i (a + 1)) ⊆
        frontier (stokesStackedTrapezoidDomain t : Set V) := by
  obtain ⟨hx, he⟩ := (frontier_iff ht).mp hx
  obtain ⟨hx, hy⟩ := mem_region.mp hx
  have hroof := roof_pos ht hx
  by_cases hs : 0 ≤ x 1
  · have h : upperExterior t x := he.resolve_right (by linarith)
    obtain ⟨e, a, hmem, hf⟩ := top_boundary_segment ht x hx ⟨hs, hy.2⟩ h
    refine ⟨(e, false), a, hmem, fun y hy => (frontier_iff ht).mpr ?_⟩
    exact ⟨edge_mem_region ht (e, false) a hy, Or.inl (hf y hy)⟩
  · have hnegX : (-x) 0 ∈ Icc (-1 : ℝ) 1 := by
      rw [PiLp.neg_apply]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hnegY : (-x) 1 ∈ Icc 0 (1 + (-t) * (-x) 0) := by
      simp only [PiLp.neg_apply, neg_mul_neg]
      exact ⟨by linarith, by linarith [hy.1]⟩
    have h : upperExterior (-t) (-x) := by
      unfold upperExterior at he ⊢
      simp only [PiLp.neg_apply, neg_mul_neg]
      rcases he with (h | h | h) | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
      · linarith
      · exact Or.inr (Or.inr (by linarith))
    obtain ⟨e, a, hmem, hf⟩ := top_boundary_segment (negSlope ht) (-x) hnegX hnegY h
    have htrans : segment ℝ (vertices t (e.rev, true) a) (vertices t (e.rev, true) (a + 1)) =
        (fun y : V => -y) '' segment ℝ (trapezoidPairVertex (-t) e a)
          (trapezoidPairVertex (-t) e (a + 1)) := by
      rw [neg_segment]
      simp [vertices]
    refine ⟨(e.rev, true), a, htrans.symm ▸ (mem_neg_image _ _).mpr hmem, ?_⟩
    intro y hy
    refine (frontier_iff ht).mpr ⟨edge_mem_region ht (e.rev, true) a hy, ?_⟩
    rw [htrans, mem_neg_image] at hy
    have hy := hf (-y) hy
    unfold upperExterior at hy ⊢
    simp only [PiLp.neg_apply, neg_mul_neg] at hy
    rcases hy with h | h | h
    · exact Or.inl (Or.inr (Or.inl (by linarith)))
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr (by linarith)

/-- Four actual fitted bilinear cells obtained by joining the two normalized
trapezoids to the oppositely sloped pair rotated through a half turn. -/
def stokesStackedTrapezoidMesh {t : ℝ} (ht : t ∈ Slope) :
    PoissonConvexQuadrilateralMesh (stokesStackedTrapezoidDomain t) I where
  vertex := vertices t
  strictConvex := strictConvex ht
  cell_le := cell_le ht
  closure_eq := (domain_closure ht).trans (closed_cover ht).symm
  cell_disjoint := disjoint_cells ht
  shared_faces := by
    intro i j hij x hx
    exact shared_faces ht hij x hx
  boundary_faces := boundary_faces ht

/-- The entire upper trapezoid pair is an actual matching subpatch of the
four-cell deformed mesh. -/
def stokesStackedTrapezoidTopEmbedding {t : ℝ} (ht : t ∈ Slope) :
    StokesQuadrilateralPatchEmbedding (stokesStackedTrapezoidMesh ht) (trapezoidPairMesh ht) where
  domain_le := by
    intro x hx
    change ((-1 < x 0 ∧ x 0 < 1) ∧ 0 < x 1) ∧ x 1 - t * x 0 < 1 at hx
    exact mem_strip.mpr ⟨hx.1.1, by linarith [hx.1.2, hx.2], by linarith [hx.2]⟩
  fine := ⟨fun j => (j, false), fun _ _ h => congrArg Prod.fst h⟩
  vertex_eq _ := rfl


/-- Every cell of a nonzero-slope stacked mesh is genuinely nonaffine. -/
theorem stokesStackedTrapezoid_nonParallelogram {t : ℝ} (ht : t ∈ Slope) (hne : t ≠ 0) (i : I) :
    let v := (stokesStackedTrapezoidMesh ht).vertex i
    v 0 + v 2 ≠ v 1 + v 3 := by
  obtain ⟨e, b⟩ := i
  cases b
  · exact trapezoidPair_not_parallelogram hne e
  · change -trapezoidPairVertex (-t) e.rev 0 + -trapezoidPairVertex (-t) e.rev 2 ≠
      -trapezoidPairVertex (-t) e.rev 1 + -trapezoidPairVertex (-t) e.rev 3
    intro h
    rw [← neg_add, ← neg_add, neg_inj] at h
    exact trapezoidPair_not_parallelogram (neg_ne_zero.mpr hne) e.rev h

private def macrotile (t : ℝ) (e : Fin 2) : Opens V := strip t (lo e) (hi e)

private theorem macrotile_le (t : ℝ) (e : Fin 2) :
    macrotile t e ≤ stokesStackedTrapezoidDomain t := by
  intro x hx
  obtain ⟨h₀, h₁⟩ := mem_strip.mp hx
  exact mem_strip.mpr ⟨horizontal_lt h₀, h₁⟩

private theorem fine_le_macrotile {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) (b : Bool) :
    (stokesStackedTrapezoidMesh ht).partition.cell (e, b) ≤ macrotile t e := by
  intro x hx
  obtain ⟨h₀, h₁⟩ := (open_cell ht e b x).mp hx
  have hp := roof_pos ht (horizontal_le ⟨h₀.1.le, h₀.2.le⟩)
  refine mem_strip.mpr ⟨h₀, ?_⟩
  cases b
  · exact ⟨by linarith [h₁.1], h₁.2⟩
  · exact ⟨h₁.1, by linarith [h₁.2]⟩

private theorem macrotile_disjoint (t : ℝ) :
    Pairwise fun e f => Disjoint (macrotile t e : Set V) (macrotile t f : Set V) := by
  intro e f hne
  apply Set.disjoint_left.mpr
  intro x hz hq
  have hx := (mem_strip.mp hz).1
  have hy := (mem_strip.mp hq).1
  fin_cases e <;> fin_cases f <;> try contradiction
  all_goals norm_num [lo, hi] at hx hy
  all_goals linarith [hx.1, hx.2, hy.1, hy.2]

/-- The left and right physical macroelements each group the two stacked
trapezoids in their column, up to the null fitted interfaces. -/
def stokesStackedTrapezoidPartition {t : ℝ} (ht : t ∈ Slope) :
    StokesElementPartition (stokesStackedTrapezoidDomain t) (Fin 2) where
  cell := macrotile t
  cell_le := macrotile_le t
  disjoint := fun _ _ h => (macrotile_disjoint t h).aedisjoint
  cover := by
    filter_upwards [(stokesStackedTrapezoidMesh ht).partition.iUnion_cell_ae_eq] with x hx
    apply propext
    constructor
    · intro h
      obtain ⟨e, he⟩ := mem_iUnion.mp h
      exact macrotile_le t e he
    · intro h
      obtain ⟨⟨e, b⟩, hb⟩ := mem_iUnion.mp (hx ▸ h)
      exact mem_iUnion.mpr ⟨e, fine_le_macrotile ht e b hb⟩

private theorem macrotile_cover {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) :
    (⋃ b : Bool, ((stokesStackedTrapezoidMesh ht).partition.cell (e, b) : Set V)) =ᵐ[volume]
      (macrotile t e : Set V) := by
  filter_upwards [(stokesStackedTrapezoidMesh ht).partition.iUnion_cell_ae_eq] with x hx
  apply propext
  constructor
  · intro h
    obtain ⟨b, hb⟩ := mem_iUnion.mp h
    exact fine_le_macrotile ht e b hb
  · intro h
    obtain ⟨⟨f, b⟩, hb⟩ := mem_iUnion.mp (hx ▸ macrotile_le t e h)
    have hf : e = f := by
      by_contra hne
      exact Set.disjoint_left.mp (macrotile_disjoint t hne) h (fine_le_macrotile ht f b hb)
    subst f
    exact mem_iUnion.mpr ⟨b, hb⟩

private theorem macrotile_volume {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) :
    volume.restrict (macrotile t e : Set V) =
      ∑ b : Bool, volume.restrict
        ((stokesStackedTrapezoidMesh ht).partition.cell (e, b) : Set V) := by
  rw [← Measure.restrict_congr_set (macrotile_cover ht e), Measure.restrict_iUnion,
    Measure.sum_fintype]
  · intro b c h
    exact (stokesStackedTrapezoidMesh ht).partition.cell_disjoint
      (fun he => h (congrArg Prod.snd he))
  · exact fun b => ((stokesStackedTrapezoidMesh ht).partition.cell (e, b)).isOpen.measurableSet


private theorem domain_subset_ball {t : ℝ} (ht : t ∈ Slope) :
    (stokesStackedTrapezoidDomain t : Set V) ⊆ Metric.ball 0 3 := by
  intro x hx
  obtain ⟨hx, hy⟩ := mem_strip.mp hx
  have h₀ : |x 0| < 1 := abs_lt.mpr hx
  have htx : |t * x 0| ≤ (1 / 2 : ℝ) := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_le.mpr ht) h₀.le (abs_nonneg _) (by norm_num)
  have h₁ : |x 1| < 2 := abs_lt.mpr
    ⟨by linarith [hy.1, le_abs_self (t * x 0)], by linarith [hy.2, le_abs_self (t * x 0)]⟩
  rw [Metric.mem_ball, dist_zero_right]
  have he : ‖x‖ ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).mp
  have h₀' := (sq_lt_sq₀ (abs_nonneg (x 0)) (by norm_num : (0 : ℝ) ≤ 1)).mpr h₀
  have h₁' := (sq_lt_sq₀ (abs_nonneg (x 1)) (by norm_num : (0 : ℝ) ≤ 2)).mpr h₁
  linarith

private theorem finiteVolume {t : ℝ} (ht : t ∈ Slope) :
    IsFiniteMeasure (volume.restrict (stokesStackedTrapezoidDomain t : Set V)) := by
  have hb := (stokesStackedTrapezoidMesh ht).partition.bounded
  exact isFiniteMeasure_restrict.mpr (hb.measure_lt_top (μ := volume)).ne

open SobolevMultiIndex
open scoped InnerProductSpace RealInnerProductSpace

set_option maxHeartbeats 850000 in
-- The moment bound compares the physical indicator and weighted volume divergence.
private theorem moment_bound {t : ℝ} (ht : t ∈ Slope)
    [IsFiniteMeasure (volume.restrict (stokesStackedTrapezoidDomain t : Set V))]
    (e : Fin 2) (u : StokesVelocity (stokesStackedTrapezoidDomain t)) :
    ‖(stokesIntegratedDivergenceL (macrotile t e)) u‖ ≤
      (2 * Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal)) * ‖u‖ := by
  let μ := volume.restrict (stokesStackedTrapezoidDomain t : Set V)
  let p : StokesPressure (stokesStackedTrapezoidDomain t) :=
    indicatorConstLp 2 (macrotile t e).isOpen.measurableSet (measure_lt_top μ _).ne 1
  have hp : ‖p‖ ≤ Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal) := by
    change ‖indicatorConstLp 2 (macrotile t e).isOpen.measurableSet
      (measure_lt_top μ _).ne (1 : ℝ)‖ ≤ _
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [Real.norm_eq_abs, abs_one, one_mul, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
    have hsub : (macrotile t e : Set V) ⊆ Metric.ball 0 3 :=
      fun _ hx => domain_subset_ball ht (macrotile_le t e hx)
    have hf : volume (Metric.ball (0 : V) 3) ≠ ⊤ :=
      (Metric.isBounded_ball (x := (0 : V)) (r := 3)).measure_lt_top.ne
    have hμ : μ ≤ volume := Measure.restrict_le_self
    have hm : μ (macrotile t e : Set V) ≤ volume (Metric.ball (0 : V) 3) :=
      (hμ _).trans (measure_mono hsub)
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hf hm) (by norm_num)
  have hd : ‖stokesDivergence (stokesStackedTrapezoidDomain t) u‖ ≤ 2 * ‖u‖ := by
    rw [stokesDivergence_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, ‖u‖ := Finset.sum_le_sum fun a _ =>
        (norm_weakDeriv_single_le_gradNorm _ _).trans ((gradNorm_le_norm _).trans
          (PiLp.norm_apply_le u a))
      _ = _ := by rw [Fin.sum_univ_two, two_mul]
  change ‖⟪p, stokesDivergence (stokesStackedTrapezoidDomain t) u⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm p _).trans
    ((mul_le_mul hp hd (norm_nonneg _) (by positivity)).trans_eq (by ring))

private theorem moment_sum_zero {t : ℝ} (ht : t ∈ Slope)
    [IsFiniteMeasure (volume.restrict (stokesStackedTrapezoidDomain t : Set V))]
    (u : stokesZeroBoundaryVelocity (stokesStackedTrapezoidDomain t)) :
    (∑ e : Fin 2, (stokesIntegratedDivergenceL (macrotile t e))
      (u : StokesVelocity (stokesStackedTrapezoidDomain t))) = 0 := by
  let D := stokesStackedTrapezoidDomain t
  let μ (e : Fin 2) := volume.restrict (macrotile t e : Set V)
  have hi : Integrable (stokesDivergence D u : V → ℝ) (volume.restrict (D : Set V)) :=
    (Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hμ : volume.restrict (D : Set V) = ∑ e, μ e := by
    rw [← Measure.restrict_congr_set (stokesStackedTrapezoidPartition ht).cover]
    exact (Measure.restrict_iUnion (macrotile_disjoint t)
      (fun e => (macrotile t e).isOpen.measurableSet)).trans (Measure.sum_fintype _)
  simp_rw [fun e : Fin 2 => stokesIntegratedDivergenceL_apply (macrotile_le t e)
    (u : StokesVelocity D)]
  have hs := integral_finsetSum_measure (μ := μ) (s := Finset.univ)
    (fun e _ => hi.mono_measure (Measure.restrict_mono (macrotile_le t e) le_rfl))
  refine hs.symm.trans ?_
  rw [← hμ]
  exact (mem_stokesMeanZeroPressure D _).mp
    (stokesDivergence_mem_meanZero_of_zeroBoundary (d := 0) u)

private theorem embedded_seam_moments {t : ℝ} (ht : t ∈ Slope)
    [IsFiniteMeasure (volume.restrict (stokesStackedTrapezoidDomain t : Set V))]
    (v : StokesVelocity (stokesStackedTrapezoidDomain t))
    (ha : ∀ e : Fin 2,
      (∫ x in ((stokesStackedTrapezoidMesh ht).partition.cell (e, false) : Set V),
        stokesDivergence (stokesStackedTrapezoidDomain t) v x) =
          if e = 0 then (2 / 3 : ℝ) else -(2 / 3))
    (hb : ∀ e : Fin 2,
      (∫ x in ((stokesStackedTrapezoidMesh ht).partition.cell (e, true) : Set V),
        stokesDivergence (stokesStackedTrapezoidDomain t) v x) = 0)
    (e : Fin 2) :
    (stokesIntegratedDivergenceL (macrotile t e)) v = if e = 0 then (2 / 3 : ℝ) else -(2 / 3) := by
  let D := stokesStackedTrapezoidDomain t
  let μ (b : Bool) := volume.restrict
    ((stokesStackedTrapezoidMesh ht).partition.cell (e, b) : Set V)
  let f : V → ℝ := stokesDivergence D v
  have hi : Integrable f (volume.restrict (D : Set V)) :=
    (Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [stokesIntegratedDivergenceL_apply (macrotile_le t e), macrotile_volume ht e]
  have hs := integral_finsetSum_measure (μ := μ) (f := f) (s := Finset.univ)
    (fun b _ => hi.mono_measure (Measure.restrict_mono
      ((stokesStackedTrapezoidMesh ht).partition.cell_le (e, b)) le_rfl))
  change (∫ x, f x ∂(∑ b, μ b)) = _
  rw [hs, Fintype.sum_bool]
  change (∫ x in ((stokesStackedTrapezoidMesh ht).partition.cell (e, true) : Set V), f x) +
    (∫ x in ((stokesStackedTrapezoidMesh ht).partition.cell (e, false) : Set V), f x) = _
  rw [ha e, hb e, zero_add]

set_option maxHeartbeats 1200000 in
-- The transfer uses the actual embedded seam and the two physical coarse volume measures.
/-- A single uniform bound works for the continuous linear conservative
transfer on every deformed four-cell mesh in the compact slope interval.
The two moments are the integrated weak divergence on the left and right
physical macroelements. -/
theorem stokesStackedTrapezoid_uniform_conservativeTransfer :
    ∃ C > 0, ∀ (t : ℝ) (ht : t ∈ Slope),
      ∃ T : stokesZeroBoundaryVelocity (stokesStackedTrapezoidDomain t) →L[ℝ]
          stokesQuadrilateralQ2VelocitySpace (stokesStackedTrapezoidMesh ht),
        (∀ u, ‖T u‖ ≤ C * ‖u‖) ∧ ∀ u e,
          (∫ x in ((stokesStackedTrapezoidPartition ht).cell e : Set V),
            stokesDivergence (stokesStackedTrapezoidDomain t) (T u) x) =
          ∫ x in ((stokesStackedTrapezoidPartition ht).cell e : Set V),
            stokesDivergence (stokesStackedTrapezoidDomain t) u x := by
  obtain ⟨B, hB, hseam⟩ := trapezoidPair_uniform_embedded_seamLift
  let R := Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal)
  refine ⟨3 * R * B + 1, by positivity, fun t ht => ?_⟩
  let D := stokesStackedTrapezoidDomain t
  let E := stokesStackedTrapezoidTopEmbedding ht
  let _ := finiteVolume ht
  obtain ⟨w, hw, htop, hrest⟩ := hseam t ht E
  have hbot (e : Fin 2) : (e, true) ∉ range E.fine := by
    rintro ⟨j, hj⟩
    have h : false = true := congrArg Prod.snd hj
    contradiction
  have hm := embedded_seam_moments ht (w : StokesVelocity D) htop
    (fun e => hrest (e, true) (hbot e))
  let L (e : Fin 2) : StokesVelocity D →L[ℝ] ℝ := stokesIntegratedDivergenceL (macrotile t e)
  let F := (L 0).comp (stokesZeroBoundaryVelocity D).subtypeL
  let T := ((3 / 2 : ℝ) • F).smulRight w
  refine ⟨T, fun u => ?_, fun u e => ?_⟩
  · change ‖((3 / 2 : ℝ) * L 0 u) • w‖ ≤ _
    rw [norm_smul, norm_mul, show ‖(3 / 2 : ℝ)‖ = 3 / 2 by norm_num]
    calc
      _ ≤ (3 / 2 : ℝ) * ((2 * R) * ‖u‖) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left (moment_bound ht 0 _) (by norm_num))
          hw (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [show (3 / 2 : ℝ) * (2 * R * ‖u‖) * B = (3 * R * B) * ‖u‖ by ring]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  · have he (a : Fin 2) (z : StokesVelocity D) :
        L a z = ∫ x in ((stokesStackedTrapezoidPartition ht).cell a : Set V),
          stokesDivergence D z x := stokesIntegratedDivergenceL_apply (macrotile_le t a) z
    rw [← he e (T u : StokesVelocity D), ← he e (u : StokesVelocity D)]
    change L e (((3 / 2 : ℝ) * L 0 u) • (w : StokesVelocity D)) = L e u
    rw [map_smul, smul_eq_mul, hm e]
    fin_cases e
    · norm_num
      ring
    · have hzero := moment_sum_zero ht u
      rw [Fin.sum_univ_two] at hzero
      change L 0 u + L 1 u = 0 at hzero
      norm_num
      linarith


private theorem column_closed_cover {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) :
    (⋃ b : Bool, quadrilateralCell (vertices t (e, b))) = region t (lo e) (hi e) := by
  ext x
  rw [mem_iUnion, mem_region]
  constructor
  · rintro ⟨b, hx⟩
    obtain ⟨h₀, h₁⟩ := (closed_cell ht e b x).mp hx
    have hh := roof_pos ht (horizontal_le h₀)
    refine ⟨h₀, ?_⟩
    cases b
    · exact ⟨by linarith [h₁.1], h₁.2⟩
    · exact ⟨h₁.1, by linarith [h₁.2]⟩
  · rintro ⟨hx, hy⟩
    by_cases hn : 0 ≤ x 1
    · exact ⟨false, (closed_cell ht e false x).mpr ⟨hx, hn, hy.2⟩⟩
    · exact ⟨true, (closed_cell ht e true x).mpr ⟨hx, hy.1, (lt_of_not_ge hn).le⟩⟩

private theorem column_closure {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) :
    closure (macrotile t e : Set V) = region t (lo e) (hi e) := by
  rw [← column_closed_cover ht e]
  apply Subset.antisymm
  · exact closure_minimal (by rw [column_closed_cover ht e]; exact interior_subset)
      (isClosed_iUnion_of_finite fun b => (compact_quadrilateralCell (vertices t (e, b))).isClosed)
  · refine iUnion_subset fun b => ?_
    rw [← closure_quadrilateralOpenCell (strictConvex ht (e, b))]
    exact closure_mono (fine_le_macrotile ht e b)

private def columnUpperExterior (t : ℝ) (e : Fin 2) (x : V) : Prop :=
  x 0 = lo e ∨ x 0 = hi e ∨ x 1 = 1 + t * x 0

private theorem column_frontier_iff {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) {x : V} :
    x ∈ frontier (macrotile t e : Set V) ↔
      x ∈ region t (lo e) (hi e) ∧ (columnUpperExterior t e x ∨ x 1 = -(1 + t * x 0)) := by
  rw [frontier, (macrotile t e).isOpen.interior_eq, column_closure ht e]
  change (_ ∧ x ∉ (strip t (lo e) (hi e) : Set V)) ↔ _
  rw [mem_strip, mem_region]
  unfold columnUpperExterior
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    by_contra hn
    push Not at hn
    exact h ⟨⟨lt_of_le_of_ne hx.1 hn.1.1.symm, lt_of_le_of_ne hx.2 hn.1.2.1⟩,
      lt_of_le_of_ne hy.1 hn.2.symm, lt_of_le_of_ne hy.2 hn.1.2.2⟩
  · rintro ⟨h, he⟩
    refine ⟨h, fun hi => ?_⟩
    rcases he with (he | he | he) | he
    · exact hi.1.1.ne he.symm
    · exact hi.1.2.ne he
    · exact hi.2.2.ne he
    · exact hi.2.1.ne he.symm

private theorem column_top_segment {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) (x : V)
    (hx : x 0 ∈ Icc (lo e) (hi e)) (hy : x 1 ∈ Icc 0 (1 + t * x 0))
    (he : columnUpperExterior t e x) :
    ∃ a, x ∈ segment ℝ (trapezoidPairVertex t e a) (trapezoidPairVertex t e (a + 1)) ∧
      ∀ y ∈ segment ℝ (trapezoidPairVertex t e a) (trapezoidPairVertex t e (a + 1)),
        columnUpperExterior t e y := by
  have hL (y : V) :
      y ∈ segment ℝ (trapezoidPairVertex t e 3) (trapezoidPairVertex t e 0) ↔
        y 0 = lo e ∧ y 1 ∈ Icc 0 (1 + t * lo e) := by
    simpa only [Bool.false_eq_true, ite_false, add_zero, lo, show (3 + 1 : Fin 4) = 0 by decide]
      using (trapezoidPair_verticalSide_iff ht e false y)
  have hR (y : V) :
      y ∈ segment ℝ (trapezoidPairVertex t e 1) (trapezoidPairVertex t e 2) ↔
        y 0 = hi e ∧ y 1 ∈ Icc 0 (1 + t * hi e) := by
    fin_cases e
    · simpa [hi] using (trapezoidPair_verticalSide_iff ht 0 true y)
    · simpa [hi] using (trapezoidPair_verticalSide_iff ht 1 true y)
  rcases he with he | he | he
  · refine ⟨3, (hL x).mpr ⟨he, ?_⟩, fun y hy => Or.inl ((hL y).mp hy).1⟩
    simpa only [he] using hy
  · refine ⟨1, (hR x).mpr ⟨he, ?_⟩, fun y hy => Or.inr (Or.inl ((hR y).mp hy).1)⟩
    simpa only [he] using hy
  · refine ⟨2, (trapezoidPair_horizontalSide_iff t e true x).mpr ⟨hx, he⟩, ?_⟩
    exact fun y hy => Or.inr (Or.inr ((trapezoidPair_horizontalSide_iff t e true y).mp hy).2)

private theorem lo_rev (e : Fin 2) : lo e.rev = -hi e := by
  fin_cases e <;> norm_num [lo, hi, Fin.rev]

private theorem hi_rev (e : Fin 2) : hi e.rev = -lo e := by
  fin_cases e <;> norm_num [lo, hi, Fin.rev]

private theorem column_edge_mem {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) (b : Bool)
    (a : Fin 4) {y : V}
    (hy : y ∈ segment ℝ (vertices t (e, b) a) (vertices t (e, b) (a + 1))) :
    y ∈ region t (lo e) (hi e) := by
  rw [← column_closed_cover ht e]
  exact mem_iUnion.mpr ⟨b, quadrilateralEdge_subset_cell _ a hy⟩

private theorem column_boundary {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) (x : V)
    (hx : x ∈ frontier (macrotile t e : Set V)) :
    ∃ b a, x ∈ segment ℝ (vertices t (e, b) a) (vertices t (e, b) (a + 1)) ∧
      segment ℝ (vertices t (e, b) a) (vertices t (e, b) (a + 1)) ⊆
        frontier (macrotile t e : Set V) := by
  obtain ⟨hx, he⟩ := (column_frontier_iff ht e).mp hx
  obtain ⟨hx, hy⟩ := mem_region.mp hx
  have hroof := roof_pos ht (horizontal_le hx)
  by_cases hs : 0 ≤ x 1
  · have h : columnUpperExterior t e x := he.resolve_right (by linarith)
    obtain ⟨a, hmem, hf⟩ := column_top_segment ht e x hx ⟨hs, hy.2⟩ h
    refine ⟨false, a, hmem, fun y hy => (column_frontier_iff ht e).mpr ?_⟩
    exact ⟨column_edge_mem ht e false a hy, Or.inl (hf y hy)⟩
  · have hnegX : (-x) 0 ∈ Icc (lo e.rev) (hi e.rev) := by
      rw [PiLp.neg_apply, lo_rev, hi_rev]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hnegY : (-x) 1 ∈ Icc 0 (1 + (-t) * (-x) 0) := by
      simp only [PiLp.neg_apply, neg_mul_neg]
      exact ⟨by linarith, by linarith [hy.1]⟩
    have h : columnUpperExterior (-t) e.rev (-x) := by
      unfold columnUpperExterior at he ⊢
      simp only [PiLp.neg_apply, neg_mul_neg, lo_rev, hi_rev]
      rcases he with (h | h | h) | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
      · linarith
      · exact Or.inr (Or.inr (by linarith))
    obtain ⟨a, hmem, hf⟩ := column_top_segment (negSlope ht) e.rev (-x) hnegX hnegY h
    have htrans : segment ℝ (vertices t (e, true) a) (vertices t (e, true) (a + 1)) =
        (fun y : V => -y) '' segment ℝ (trapezoidPairVertex (-t) e.rev a)
          (trapezoidPairVertex (-t) e.rev (a + 1)) := (neg_segment _ _).symm
    refine ⟨true, a, htrans.symm ▸ (mem_neg_image _ _).mpr hmem, ?_⟩
    intro y hy
    refine (column_frontier_iff ht e).mpr ⟨column_edge_mem ht e true a hy, ?_⟩
    rw [htrans, mem_neg_image] at hy
    have hy := hf (-y) hy
    unfold columnUpperExterior at hy ⊢
    simp only [PiLp.neg_apply, neg_mul_neg, lo_rev, hi_rev] at hy
    rcases hy with h | h | h
    · exact Or.inl (Or.inr (Or.inl (by linarith)))
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr (by linarith)

/-- Each physical column has its own two-cell fitted mesh with the exact
ordered charts inherited from the ambient stacked mesh. -/
def stokesStackedTrapezoidColumnMesh {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) :
    PoissonConvexQuadrilateralMesh ((stokesStackedTrapezoidPartition ht).cell e) Bool where
  vertex b := vertices t (e, b)
  strictConvex b := strictConvex ht (e, b)
  cell_le := fine_le_macrotile ht e
  closure_eq := (column_closure ht e).trans (column_closed_cover ht e).symm
  cell_disjoint := fun _ _ h => disjoint_cells ht (fun he => h (congrArg Prod.snd he))
  shared_faces := by
    intro b c h x hx
    exact shared_faces ht (fun he => h (congrArg Prod.snd he)) x hx
  boundary_faces := column_boundary ht e

/-- The column meshes embed into the actual ambient mesh with matching charts. -/
def stokesStackedTrapezoidColumnEmbedding {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) :
    StokesQuadrilateralPatchEmbedding (stokesStackedTrapezoidMesh ht)
      (stokesStackedTrapezoidColumnMesh ht e) where
  domain_le := macrotile_le t e
  fine := ⟨(e, ·), fun _ _ h => congrArg Prod.snd h⟩
  vertex_eq _ := rfl

/-- The upper cell uses the original trapezoid chart and the lower cell
uses the half-turned chart of the opposite slope. -/
theorem stokesStackedTrapezoidColumn_vertices {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) (b : Bool) :
    (stokesStackedTrapezoidColumnMesh ht e).vertex b =
      if b then (fun a => -trapezoidPairVertex (-t) e.rev a) else trapezoidPairVertex t e := rfl

/-- The column domain has the exact open lateral interval and both
affine sloping bounds. -/
theorem stokesStackedTrapezoidColumn_mem {t : ℝ} (ht : t ∈ Slope) (e : Fin 2) (x : V) :
    x ∈ ((stokesStackedTrapezoidPartition ht).cell e : Set V) ↔
      x 0 ∈ Ioo (if e = 0 then -1 else 0) (if e = 0 then 0 else 1) ∧
        x 1 ∈ Ioo (-(1 + t * x 0)) (1 + t * x 0) := mem_strip


/-- The same physical ball contains the whole compact stacked family. -/
theorem stokesStackedTrapezoid_subset_ball {t : ℝ} (ht : t ∈ Slope) :
    (stokesStackedTrapezoidDomain t : Set V) ⊆ Metric.ball 0 3 := domain_subset_ball ht

/-- The two physical column macroelements have disjoint open interiors. -/
theorem stokesStackedTrapezoid_disjoint_columns {t : ℝ} (ht : t ∈ Slope) :
    Pairwise fun e f : Fin 2 => Disjoint
      ((stokesStackedTrapezoidPartition ht).cell e : Set V)
      ((stokesStackedTrapezoidPartition ht).cell f : Set V) :=
  macrotile_disjoint t


/-- The zero-extended midpoint test has the same signed moments on the
two columns, with a norm bound independent of the slope. -/
theorem stokesStackedTrapezoid_uniform_columnSeamLift :
    ∃ C > 0, ∀ (t : ℝ) (ht : t ∈ Slope),
      ∃ w : stokesQuadrilateralQ2VelocitySpace (stokesStackedTrapezoidMesh ht),
        ‖w‖ ≤ C ∧ ∀ e : Fin 2,
          (∫ x in ((stokesStackedTrapezoidPartition ht).cell e : Set V),
            stokesDivergence (stokesStackedTrapezoidDomain t) w x) =
            if e = 0 then (2 / 3 : ℝ) else -(2 / 3) := by
  obtain ⟨C, hC, hseam⟩ := trapezoidPair_uniform_embedded_seamLift
  refine ⟨C, hC, fun t ht => ?_⟩
  let _ := finiteVolume ht
  let E := stokesStackedTrapezoidTopEmbedding ht
  obtain ⟨w, hw, htop, hrest⟩ := hseam t ht E
  have hbot (e : Fin 2) : (e, true) ∉ range E.fine := by
    rintro ⟨j, hj⟩
    have h : false = true := congrArg Prod.snd hj
    contradiction
  have hm := embedded_seam_moments ht (w : StokesVelocity (stokesStackedTrapezoidDomain t))
    htop (fun e => hrest (e, true) (hbot e))
  refine ⟨w, hw, fun e => ?_⟩
  exact (stokesIntegratedDivergenceL_apply (macrotile_le t e)
    (w : StokesVelocity (stokesStackedTrapezoidDomain t))).symm.trans (hm e)

end
end ElmanSilvesterWathen.Chapter03
