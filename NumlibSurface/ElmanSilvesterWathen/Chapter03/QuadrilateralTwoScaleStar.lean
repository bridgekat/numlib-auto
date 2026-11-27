/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralStarDefect

/-! # A fitted rectangular grid with two independently sized seams -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "I" => Fin 4 × Fin 2

private def point (x y : ℝ) : V := WithLp.toLp 2 ![x, y]

private def rectangle (a b c d : ℝ) (hx : a < b) (hy : c < d) : PoissonRectangle where
  center := point ((a + b) / 2) ((c + d) / 2)
  width := b - a
  height := d - c
  width_pos := sub_pos.mpr hx
  height_pos := sub_pos.mpr hy

private theorem rectangle_vertex {a b c d : ℝ} (hx : a < b) (hy : c < d) (k : Fin 4) :
    (rectangle a b c d hx hy).vertex k =
      ![point a c, point b c, point b d, point a d] k := by
  ext j
  fin_cases k <;> fin_cases j <;>
    norm_num [rectangle, point, PoissonRectangle.vertex, PoissonRectangle.refVertex,
      PoissonRectangle.linearPart_apply, PiLp.add_apply, poissonReferenceTensorNode,
      TensorLagrange.node, quadrilateralVertexIndex, q1Axis] <;> ring

private theorem rectangle_cell {a b c d : ℝ} (hx : a < b) (hy : c < d) (x : V) :
    x ∈ ((rectangle a b c d hx hy).cell : Set V) ↔ x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d := by
  rw [PoissonRectangle.mem_cell_iff_coords, Fin.forall_fin_two]
  simp only [Fin.isValue, mem_Ioo, rectangle, point, PoissonRectangle.coordLower,
    PoissonRectangle.coordUpper, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem rectangle_closed {a b c d : ℝ} (hx : a < b) (hy : c < d) (x : V) :
    x ∈ closure ((rectangle a b c d hx hy).cell : Set V) ↔
      x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d := by
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two]
  simp only [Fin.isValue, mem_Icc, rectangle, point, PoissonRectangle.coordLower,
    PoissonRectangle.coordUpper, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem point_eq {x : V} {a b : ℝ} (hx : x 0 = a) (hy : x 1 = b) :
    x = point a b := by
  ext j
  fin_cases j
  · exact hx
  · exact hy

private theorem vertical {a b c : ℝ} (h : b < c) {x : V}
    (hx : x 0 = a) (hy : x 1 ∈ Icc b c) : x ∈ segment ℝ (point a b) (point a c) := by
  have hp : 0 < c - b := sub_pos.mpr h
  let t := (x 1 - b) / (c - b)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) hp.le, (div_le_iff₀ hp).mpr (by linarith [hy.2])⟩
  rw [segment_eq_image_lineMap]
  refine ⟨t, ht, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  ext j
  fin_cases j
  · change (1 - t) * a + t * a = x 0
    rw [hx]
    ring
  · change (1 - t) * b + t * c = x 1
    have he : t * (c - b) = x 1 - b := div_mul_cancel₀ _ hp.ne'
    linarith

private theorem horizontal {a b c : ℝ} (h : a < b) {x : V}
    (hx : x 0 ∈ Icc a b) (hy : x 1 = c) : x ∈ segment ℝ (point a c) (point b c) := by
  have hp : 0 < b - a := sub_pos.mpr h
  let t := (x 0 - a) / (b - a)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le, (div_le_iff₀ hp).mpr (by linarith [hx.2])⟩
  rw [segment_eq_image_lineMap]
  refine ⟨t, ht, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  ext j
  fin_cases j
  · change (1 - t) * a + t * b = x 0
    have he : t * (b - a) = x 0 - a := div_mul_cancel₀ _ hp.ne'
    linarith
  · change (1 - t) * c + t * c = x 1
    rw [hy]
    ring

private theorem axis_meet {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : StrictMono k)
    {i j : Fin n} (hij : i < j) {x : ℝ}
    (hi : x ∈ Icc (k i.castSucc) (k i.succ)) (hj : x ∈ Icc (k j.castSucc) (k j.succ)) :
    i.succ = j.castSucc ∧ x = k i.succ := by
  have hle : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact hij
  have hidx : i.succ = j.castSucc := by
    by_contra hne
    exact (not_lt_of_ge (hj.1.trans hi.2)) (hk (lt_of_le_of_ne hle hne))
  exact ⟨hidx, le_antisymm hi.2 (hidx.symm ▸ hj.1)⟩

private def xKnot (s t : ℝ) : Fin 5 → ℝ := ![0, s, 2 * s, 2 * s + t, 2 * s + 2 * t]
private def yKnot (s t : ℝ) : Fin 3 → ℝ := ![0, s, s + t]

private theorem xKnot_mono {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : StrictMono (xKnot s t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [xKnot] <;> linarith

private theorem yKnot_mono {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : StrictMono (yKnot s t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [yKnot] <;> linarith

variable {s t : ℝ} (hs : 0 < s) (ht : 0 < t)

local notation "X" => xKnot s t
local notation "Y" => yKnot s t

private def gridCell (i : I) : PoissonRectangle :=
  rectangle (X i.1.castSucc) (X i.1.succ) (Y i.2.castSucc) (Y i.2.succ)
    (xKnot_mono hs ht Fin.castSucc_lt_succ) (yKnot_mono hs ht Fin.castSucc_lt_succ)

local notation "R[" i "]" => gridCell hs ht i

private theorem grid_closed (i : I) (x : V) :
    x ∈ closure (R[i].cell : Set V) ↔
      x 0 ∈ Icc (X i.1.castSucc) (X i.1.succ) ∧ x 1 ∈ Icc (Y i.2.castSucc) (Y i.2.succ) :=
  rectangle_closed _ _ x

private theorem grid_open (i : I) (x : V) :
    x ∈ (R[i].cell : Set V) ↔
      x 0 ∈ Ioo (X i.1.castSucc) (X i.1.succ) ∧ x 1 ∈ Ioo (Y i.2.castSucc) (Y i.2.succ) :=
  rectangle_cell _ _ x

private theorem grid_vertex (i : I) (a : Fin 4) :
    R[i].vertex a =
      ![point (X i.1.castSucc) (Y i.2.castSucc), point (X i.1.succ) (Y i.2.castSucc),
        point (X i.1.succ) (Y i.2.succ), point (X i.1.castSucc) (Y i.2.succ)] a :=
  rectangle_vertex _ _ a

private theorem interiors_disjoint :
    Pairwise fun i j : I => Disjoint (R[i].cell : Set V) (R[j].cell : Set V) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  obtain ⟨h₀, h₁⟩ := (grid_open hs ht i x).mp hi
  obtain ⟨h₂, h₃⟩ := (grid_open hs ht j x).mp hj
  have key {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : StrictMono k) {i j : Fin n} {p : ℝ}
      (hi : p ∈ Ioo (k i.castSucc) (k i.succ)) (hj : p ∈ Ioo (k j.castSucc) (k j.succ)) :
      i = j := by
    by_contra h
    obtain hh | hh := lt_or_gt_of_ne h
    · exact hi.2.ne (axis_meet hk hh ⟨hi.1.le, hi.2.le⟩ ⟨hj.1.le, hj.2.le⟩).2
    · exact hj.2.ne (axis_meet hk hh ⟨hj.1.le, hj.2.le⟩ ⟨hi.1.le, hi.2.le⟩).2
  exact hij (Prod.ext (key (xKnot_mono hs ht) h₀ h₂) (key (yKnot_mono hs ht) h₁ h₃))

private def gridMeet (i j : I) (x : V) : Prop :=
  (∃ a b, x = R[i].vertex a ∧ x = R[j].vertex b) ∨
    (∃ e f, R[i].vertex (PoissonRectangle.edgeStart e) =
      R[j].vertex (PoissonRectangle.edgeStart f) ∧
      R[i].vertex (PoissonRectangle.edgeEnd e) = R[j].vertex (PoissonRectangle.edgeEnd f) ∧
      x ∈ R[i].edge e)

private theorem gridMeet_symm {i j : I} {x : V} (h : gridMeet hs ht i j x) :
    gridMeet hs ht j i x := by
  rcases h with ⟨a, b, ha, hb⟩ | ⟨e, f, he, hf, hx⟩
  · exact Or.inl ⟨b, a, hb, ha⟩
  · exact Or.inr ⟨f, e, he.symm, hf.symm, by simpa only [PoissonRectangle.edge, he, hf] using hx⟩

set_option maxHeartbeats 1400000 in
-- The contact cases use the physical intervals and the cyclic vertex order.
private theorem meet_ordered {i j : I} {x : V}
    (hij : i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2)
    (hI : x ∈ closure (R[i].cell : Set V)) (hJ : x ∈ closure (R[j].cell : Set V)) :
    gridMeet hs ht i j x := by
  obtain ⟨hi₀, hi₁⟩ := (grid_closed hs ht i x).mp hI
  obtain ⟨hj₀, hj₁⟩ := (grid_closed hs ht j x).mp hJ
  rcases hij with h₀ | ⟨h₀, h₁⟩
  · obtain ⟨he, hx⟩ := axis_meet (xKnot_mono hs ht) h₀ hi₀ hj₀
    rcases lt_trichotomy i.2 j.2 with h | h | h
    · obtain ⟨hf, hy⟩ := axis_meet (yKnot_mono hs ht) h hi₁ hj₁
      exact Or.inl ⟨2, 0, by simpa [grid_vertex] using point_eq hx hy,
        by simpa [grid_vertex, ← he, ← hf] using point_eq hx hy⟩
    · refine Or.inr ⟨1, 3, ?_, ?_, ?_⟩
      · simp [PoissonRectangle.edgeStart, grid_vertex, he, h]
      · simp [PoissonRectangle.edgeEnd, grid_vertex, he, h]
      · simpa [PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
          grid_vertex] using vertical (yKnot_mono hs ht Fin.castSucc_lt_succ) hx hi₁
    · obtain ⟨hf, hy⟩ := axis_meet (yKnot_mono hs ht) h hj₁ hi₁
      exact Or.inl ⟨1, 3, by simpa [grid_vertex, hf] using point_eq hx hy,
        by simpa [grid_vertex, ← he] using point_eq hx hy⟩
  · obtain ⟨he, hy⟩ := axis_meet (yKnot_mono hs ht) h₁ hi₁ hj₁
    refine Or.inr ⟨2, 0, ?_, ?_, ?_⟩
    · simp [PoissonRectangle.edgeStart, grid_vertex, he, h₀]
    · simp [PoissonRectangle.edgeEnd, grid_vertex, he, h₀]
    · simpa [PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        grid_vertex] using horizontal (xKnot_mono hs ht Fin.castSucc_lt_succ) hi₀ hy

private theorem grid_faceToFace {i j : I} (hij : i ≠ j) (x : V)
    (hi : x ∈ closure (R[i].cell : Set V)) (hj : x ∈ closure (R[j].cell : Set V)) :
    gridMeet hs ht i j x := by
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact meet_ordered hs ht (Or.inl h) hi hj
  · obtain h' | h' := lt_or_gt_of_ne (fun he => hij (Prod.ext h he))
    · exact meet_ordered hs ht (Or.inr ⟨h, h'⟩) hi hj
    · exact gridMeet_symm hs ht (meet_ordered hs ht (Or.inr ⟨h.symm, h'⟩) hj hi)
  · exact gridMeet_symm hs ht (meet_ordered hs ht (Or.inl h) hj hi)

private def hull : PoissonRectangle :=
  rectangle 0 (2 * s + 2 * t) 0 (s + t) (by positivity) (by positivity)

/-- The connected rectangular enclosure of the two independent square-pair seams. -/
def stokesTwoScaleStarDomain : Opens V := (hull hs ht).cell

local notation "D" => stokesTwoScaleStarDomain hs ht

private theorem axes_cover {x y : ℝ} (hx : x ∈ Icc 0 (2 * s + 2 * t))
    (hy : y ∈ Icc 0 (s + t)) :
    ∃ i : I, x ∈ Icc (X i.1.castSucc) (X i.1.succ) ∧
      y ∈ Icc (Y i.2.castSucc) (Y i.2.succ) := by
  have h₀ : ∃ i : Fin 4, x ∈ Icc (X i.castSucc) (X i.succ) := by
    by_cases h0 : x ≤ s
    · exact ⟨0, by simpa [xKnot] using And.intro hx.1 h0⟩
    by_cases h1 : x ≤ 2 * s
    · exact ⟨1, by simpa [xKnot] using And.intro (le_of_not_ge h0) h1⟩
    by_cases h2 : x ≤ 2 * s + t
    · exact ⟨2, by simpa [xKnot] using And.intro (le_of_not_ge h1) h2⟩
    exact ⟨3, by simpa [xKnot] using And.intro (le_of_not_ge h2) hx.2⟩
  have h₁ : ∃ j : Fin 2, y ∈ Icc (Y j.castSucc) (Y j.succ) := by
    by_cases h : y ≤ s
    · exact ⟨0, by simpa [yKnot] using And.intro hy.1 h⟩
    · exact ⟨1, by simpa [yKnot] using And.intro (le_of_not_ge h) hy.2⟩
  obtain ⟨i, hi⟩ := h₀
  obtain ⟨j, hj⟩ := h₁
  exact ⟨(i, j), hi, hj⟩

private theorem grid_cover : (⋃ i : I, closure (R[i].cell : Set V)) = closure (D : Set V) := by
  ext x
  rw [mem_iUnion]
  change _ ↔ x ∈ closure (rectangle 0 (2 * s + 2 * t) 0 (s + t) _ _).cell
  rw [rectangle_closed]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨h₀, h₁⟩ := (grid_closed hs ht i x).mp hi
    exact ⟨⟨(xKnot_mono hs ht).monotone (Fin.zero_le _)|>.trans h₀.1,
      h₀.2.trans ((xKnot_mono hs ht).monotone (Fin.le_last _))⟩,
      ⟨(yKnot_mono hs ht).monotone (Fin.zero_le _)|>.trans h₁.1,
      h₁.2.trans ((yKnot_mono hs ht).monotone (Fin.le_last _))⟩⟩
  · rintro ⟨h₀, h₁⟩
    obtain ⟨i, hi, hj⟩ := axes_cover h₀ h₁
    exact ⟨i, (grid_closed hs ht i x).mpr ⟨hi, hj⟩⟩

private def rectangleGrid : PoissonRectanglePartition D I :=
  PoissonRectanglePartition.ofFitted (gridCell hs ht) (interiors_disjoint hs ht)
    (by rw [grid_cover hs ht]; exact PoissonRectangle.regularOpen_cell (hull hs ht))

/-- The physical four-by-two face-to-face grid with independently sized
square pairs in opposite corners. -/
def stokesTwoScaleStarMesh : PoissonConvexQuadrilateralMesh D I :=
  PoissonRectanglePartition.toFittedQuadrilateralMesh (rectangleGrid hs ht)
    (fun i j => grid_faceToFace hs ht (i := i) (j := j))
    (PoissonRectangle.regularOpen_cell (hull hs ht))

/-- Each edge runs from its own square leaf to the root patch. The root owns
the six remaining grid cells, including the second square of each seam. -/
def stokesTwoScaleStarOwner (i : I) : Option (Fin 2) :=
  if i = (0, 0) then some 0 else if i = (2, 1) then some 1 else none

local notation "Owned[" a "]" => {i : I // stokesTwoScaleStarOwner i = a}

private def patchDomain (a : Option (Fin 2)) : Opens V :=
  ⟨interior (⋃ i : Owned[a], closure (R[i.val].cell : Set V)), isOpen_interior⟩

private theorem patch_le (a : Option (Fin 2)) : patchDomain hs ht a ≤ D := by
  change interior (⋃ i : Owned[a], closure (R[i.val].cell : Set V)) ⊆ ((hull hs ht).cell : Set V)
  rw [← (hull hs ht).regularOpen_cell]
  apply interior_mono
  exact iUnion_subset fun i => closure_mono ((rectangleGrid hs ht).cell_le i.val)

private theorem patch_regular (a : Option (Fin 2)) :
    interior (closure (patchDomain hs ht a : Set V)) = (patchDomain hs ht a : Set V) := by
  apply Subset.antisymm
  · change interior (closure (patchDomain hs ht a : Set V)) ⊆
      interior (⋃ i : Owned[a], closure (R[i.val].cell : Set V))
    exact interior_mono
      (closure_minimal interior_subset (isClosed_iUnion_of_finite fun _ => isClosed_closure))
  · exact (patchDomain hs ht a).isOpen.subset_interior_iff.mpr subset_closure

private def patchRectangles (a : Option (Fin 2)) :
    PoissonRectanglePartition (patchDomain hs ht a) Owned[a] :=
  PoissonRectanglePartition.ofFitted (fun i => R[i.val])
    (fun _ _ h => interiors_disjoint hs ht fun he => h (Subtype.ext he)) rfl

/-- The actual open macroelement cover obtained by grouping the closed fine
cells by owner and taking interiors. -/
def stokesTwoScaleStarPartition : StokesElementPartition D (Option (Fin 2)) where
  cell := patchDomain hs ht
  cell_le := patch_le hs ht
  cover := by
    refine (EventuallyEqSet.iUnion fun a => (patchRectangles hs ht a).ae_union.symm).trans ?_
    have h : (⋃ a : Option (Fin 2), ⋃ i : Owned[a], (R[i.val].cell : Set V)) =
        ⋃ i : I, (R[i].cell : Set V) := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨_, i, hi⟩ => ⟨i, hi⟩,
        fun ⟨i, hi⟩ => ⟨stokesTwoScaleStarOwner i, ⟨i, rfl⟩, hi⟩⟩
    change (⋃ a : Option (Fin 2), ⋃ i : Owned[a], (R[i.val].cell : Set V)) =ᵐ[volume] _
    rw [h]
    exact (rectangleGrid hs ht).ae_union
  disjoint := by
    intro a b hab
    change AEDisjoint volume (patchDomain hs ht a : Set V) (patchDomain hs ht b : Set V)
    apply AEDisjoint.congr ?_ (patchRectangles hs ht a).ae_union.symm
      (patchRectangles hs ht b).ae_union.symm
    apply Disjoint.aedisjoint
    change Disjoint (⋃ i : Owned[a], (R[i.val].cell : Set V))
      (⋃ j : Owned[b], (R[j.val].cell : Set V))
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hne : i.val ≠ j.val := fun he =>
      hab (i.property.symm.trans ((congrArg stokesTwoScaleStarOwner he).trans j.property))
    exact Set.disjoint_left.mp (interiors_disjoint hs ht hne) hi hj

local notation "T" => stokesTwoScaleStarPartition hs ht
local notation "M" => stokesTwoScaleStarMesh hs ht

/-- Every coarse patch is fitted by its owned fine rectangles. -/
def stokesTwoScaleStarPatchMesh (a : Option (Fin 2)) :
    PoissonConvexQuadrilateralMesh ((T).cell a) Owned[a] :=
  PoissonRectanglePartition.toFittedQuadrilateralMesh (patchRectangles hs ht a)
    (fun _ _ h => grid_faceToFace hs ht (fun he => h (Subtype.ext he))) (patch_regular hs ht a)

/-- The macroelement restriction and zero-extension hypotheses hold through
matching ordered fine charts. -/
def stokesTwoScaleStarPatchEmbedding (a : Option (Fin 2)) :
    StokesQuadrilateralPatchEmbedding M (stokesTwoScaleStarPatchMesh hs ht a) where
  domain_le := (T).cell_le a
  fine := ⟨Subtype.val, Subtype.val_injective⟩
  vertex_eq _ := rfl

private theorem owner_iff (i : I) (a : Option (Fin 2)) :
    i ∈ range (stokesTwoScaleStarPatchEmbedding hs ht a).fine ↔ stokesTwoScaleStarOwner i = a :=
  ⟨fun ⟨j, h⟩ => h ▸ j.property, fun h => ⟨⟨i, h⟩, rfl⟩⟩

/-- The positive length scale of the bottom-left and top-right square-pair
seams is, respectively, the first and second physical size parameter. -/
def stokesTwoScaleStarLength (s t : ℝ) (e : Fin 2) : ℝ := if e = 0 then s else t

include hs ht in
private theorem length_pos (e : Fin 2) : 0 < stokesTwoScaleStarLength s t e := by
  fin_cases e <;> simp [stokesTwoScaleStarLength, hs, ht]

private def seamFine (e : Fin 2) : Fin 2 ↪ I :=
  ⟨fun j => (⟨2 * e.val + j.val, by omega⟩, e), by
    intro j k he
    apply Fin.ext
    have h := congrArg (fun i : I => i.1.val) he
    change 2 * e.val + j.val = 2 * e.val + k.val at h
    omega⟩

private def seamCenter (e : Fin 2) : V :=
  if e = 0 then point s 0 else point (2 * s + t) s

private theorem zeroSlope : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by norm_num

private def seamMesh (e : Fin 2) :
    PoissonConvexQuadrilateralMesh
      (stokesQuadrilateralHomotheticDomain (trapezoidPairDomain 0) (length_pos hs ht e)
        (seamCenter (s := s) (t := t) e)) (Fin 2) :=
  PoissonConvexQuadrilateralMesh.homothetic (trapezoidPairMesh zeroSlope) (length_pos hs ht e)
    (seamCenter (s := s) (t := t) e)

private def refX (i : Fin 2) (j : Fin 4) : ℝ :=
  (![![-1, 0, 0, -1], ![0, 1, 1, 0]] i : Fin 4 → ℝ) j

private theorem ref_vertex (i : Fin 2) (j : Fin 4) :
    trapezoidPairVertex 0 i j = point (refX i j) (![0, 0, 1, 1] j) := by
  fin_cases i <;> fin_cases j <;> ext a <;> fin_cases a <;>
    norm_num [trapezoidPairVertex, refX, point] <;>
    first | rfl | (change (-1 : ℝ) + 1 = 0; norm_num) | (change (0 : ℝ) + 1 = 1; norm_num)

set_option maxHeartbeats 2300000 in
-- These finitely many coordinates certify both independent physical seams.
private theorem seam_vertices (e j : Fin 2) :
    (M).vertex (seamFine e j) = (seamMesh hs ht e).vertex j := by
  funext a
  change R[seamFine e j].vertex a = seamCenter (s := s) (t := t) e +
    stokesTwoScaleStarLength s t e • trapezoidPairVertex 0 j a
  rw [grid_vertex, ref_vertex]
  fin_cases e <;> fin_cases j <;> fin_cases a <;> ext k <;> fin_cases k <;>
    norm_num [seamFine, seamCenter, stokesTwoScaleStarLength, refX, point, xKnot, yKnot,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Each of the two independently rescaled square-pair seams is actually
embedded in the same connected fitted fine mesh. -/
def stokesTwoScaleStarSeamEmbedding (e : Fin 2) :
    StokesQuadrilateralPatchEmbedding M (seamMesh hs ht e) where
  fine := seamFine e
  vertex_eq := seam_vertices hs ht e
  domain_le := by
    let U := stokesQuadrilateralHomotheticDomain (trapezoidPairDomain 0) (length_pos hs ht e)
      (seamCenter (s := s) (t := t) e)
    change (U : Set V) ⊆ ((hull hs ht).cell : Set V)
    rw [← (hull hs ht).regularOpen_cell]
    apply U.isOpen.subset_interior_iff.mpr
    refine subset_closure.trans ?_
    rw [(seamMesh hs ht e).closure_eq]
    refine iUnion_subset fun j => ?_
    rw [← seam_vertices hs ht e j]
    change quadrilateralCell (R[seamFine e j].vertex) ⊆ _
    rw [quadrilateralCell_rectangle_eq_closure]
    exact closure_mono ((rectangleGrid hs ht).cell_le _)

private theorem leaf_owner_iff (e : Fin 2) (i : I) :
    stokesTwoScaleStarOwner i = some e ↔ i = seamFine e 0 := by
  fin_cases e
  · change stokesTwoScaleStarOwner i = some 0 ↔ i = (0, 0)
    unfold stokesTwoScaleStarOwner
    split_ifs <;> simp_all
  · change stokesTwoScaleStarOwner i = some 1 ↔ i = (2, 1)
    unfold stokesTwoScaleStarOwner
    split_ifs <;> simp_all

private theorem root_owner (e : Fin 2) : stokesTwoScaleStarOwner (seamFine e 1) = none := by
  fin_cases e <;> decide

private theorem leaf_cell (e : Fin 2) : (T).cell (some e) = R[seamFine e 0].cell := by
  apply Opens.ext
  change interior (⋃ i : Owned[some e], closure (R[i.val].cell : Set V)) = _
  have h : (⋃ i : Owned[some e], closure (R[i.val].cell : Set V)) =
      closure (R[seamFine e 0].cell : Set V) := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ((leaf_owner_iff e i.val).mp i.property) ▸ hi,
      fun hx => ⟨⟨seamFine e 0, (leaf_owner_iff e _).mpr rfl⟩, hx⟩⟩
  rw [h, PoissonRectangle.regularOpen_cell]

private theorem rectangle_area {a b c d : ℝ} (hx : a < b) (hy : c < d) :
    (volume ((rectangle a b c d hx hy).cell : Set V)).toReal = (b - a) * (d - c) := by
  let S : Fin 2 → Set ℝ := ![Ioo a b, Ioo c d]
  have hS (j : Fin 2) : MeasurableSet (S j) := by fin_cases j <;> exact measurableSet_Ioo
  have he : ((rectangle a b c d hx hy).cell : Set V) =
      WithLp.ofLp ⁻¹' Set.pi univ S := by
    ext x
    rw [rectangle_cell hx hy, mem_preimage, mem_univ_pi, Fin.forall_fin_two]
    rfl
  rw [he, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi hS).nullMeasurableSet, volume_pi_pi, Fin.prod_univ_two]
  change (volume (Ioo a b) * volume (Ioo c d)).toReal = _
  rw [Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le), ENNReal.toReal_ofReal (sub_nonneg.mpr hy.le)]

/-- Each physical leaf area is exactly the square of its seam's own length
scale. Consequently the leaf-volume to squared-flux ratio is 9/4. -/
theorem stokesTwoScaleStar_leafArea (e : Fin 2) :
    (volume ((T).cell (some e) : Set V)).toReal = stokesTwoScaleStarLength s t e ^ 2 := by
  rw [leaf_cell hs ht e]
  change (volume ((rectangle _ _ _ _ _ _).cell : Set V)).toReal = _
  rw [rectangle_area]
  fin_cases e <;>
    norm_num [seamFine, xKnot, yKnot, stokesTwoScaleStarLength] <;> ring

private theorem finiteVolume : IsFiniteMeasure (volume.restrict (D : Set V)) :=
  isFiniteMeasure_restrict.mpr ((M).partition.bounded.measure_lt_top (μ := volume)).ne

set_option maxHeartbeats 1400000 in
-- Substitute the exact physical leaf areas and the two independent flux scales.
/-- The connected grid with two independently sized seams satisfies the
weighted star defect estimate with constant 3/2 for every mean-zero
physical volume defect. -/
theorem stokesTwoScaleStar_weighted_defect :
    let _ : IsFiniteMeasure (volume.restrict (D : Set V)) := finiteVolume hs ht
    ∀ (p : stokesMeanZeroPressure D) (z : Option (Fin 2) → ℝ),
      |∑ a, (∫ x in ((T).cell a : Set V), (p : StokesPressure D) x) * z a| ≤
        (3 / 2 : ℝ) * ‖p‖ * ‖(WithLp.toLp 2 fun e =>
          (stokesTwoScaleStarLength s t e * (2 / 3)) * (z (some e) - z none) :
            EuclideanSpace ℝ (Fin 2))‖ := by
  intro hfinite p z
  let _ : IsFiniteMeasure (volume.restrict (D : Set V)) := hfinite
  exact stokesMacroelement_starGraph_defect T _
    (fun e => mul_pos (length_pos hs ht e) (by norm_num)) (by norm_num)
    (fun e => by
      rw [stokesTwoScaleStar_leafArea hs ht e]
      ring_nf
      exact le_rfl) p z

private theorem domain_subset_ball {R : ℝ} (hR : 0 < R) (hcap : s + t ≤ R) :
    (D : Set V) ⊆ Metric.ball 0 (3 * R) := by
  intro x hx
  have h := (rectangle_cell (by positivity : 0 < 2 * s + 2 * t)
    (by positivity : 0 < s + t) x).mp hx
  have hb₀ : x 0 ≤ 2 * R := (h.1.2 : x 0 < 2 * s + 2 * t).le.trans (by linarith)
  have hb₁ : x 1 ≤ R := h.2.2.le.trans hcap
  have h₀ := pow_le_pow_left₀ h.1.1.le hb₀ 2
  have h₁ := pow_le_pow_left₀ h.2.1.le hb₁ 2
  rw [Metric.mem_ball, dist_zero_right]
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [h₀, h₁, sq_pos_of_pos hR]

private theorem uniform_coercive {R : ℝ} (hR : 0 < R) (hcap : s + t ≤ R)
    (w : stokesQuadrilateralQ2VelocitySpace M) :
    (1 / (1 + (6 * R) ^ 2)) * ‖w‖ ^ 2 ≤ stokesVelocityForm D w w := by
  have hsq : ‖w‖ ^ 2 ≤ (1 + (6 * R) ^ 2) * stokesVelocityForm D w w := by
    change ‖(w : StokesVelocity D)‖ ^ 2 ≤ _
    rw [PiLp.norm_sq_eq_of_L2, stokesVelocityForm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Elliptic.dirichletForm_self_eq]
    obtain ⟨z, _, hz⟩ := w.property a
    change z.val = (w : StokesVelocity D) a at hz
    rw [← hz]
    have h := SobolevEuclideanZero.norm_sq_le_sum_norm_weakDeriv_single_sq (d := 1)
      (by positivity : 0 ≤ 3 * R) (domain_subset_ball hs ht hR hcap) z
    rw [show 2 * (3 * R) = 6 * R by ring] at h
    exact h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < 1 + (6 * R) ^ 2), mul_comm]
  exact hsq

set_option maxHeartbeats 2500000 in
-- Assemble the two real local seam tests with their separate flux scales and exact owners.
open scoped Classical in
/-- A fixed upper bound on the sum of the two positive physical lengths
gives one conservative H¹ transfer constant for the connected fitted
two-scale family. Each physical macroelement divergence moment is preserved. -/
theorem stokesTwoScaleStar_uniform_conservativeTransfer (R : ℝ) (hR : 0 < R) :
    ∃ K > 0, ∀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t), s + t ≤ R →
      ∃ transfer : stokesZeroBoundaryVelocity (stokesTwoScaleStarDomain hs ht) →
          stokesQuadrilateralQ2VelocitySpace (stokesTwoScaleStarMesh hs ht),
        (∀ u, ‖transfer u‖ ≤ K * ‖u‖) ∧
        ∀ u a, (∫ x in ((stokesTwoScaleStarPartition hs ht).cell a : Set V),
          stokesDivergence (stokesTwoScaleStarDomain hs ht) (transfer u) x) =
          ∫ x in ((stokesTwoScaleStarPartition hs ht).cell a : Set V),
            stokesDivergence (stokesTwoScaleStarDomain hs ht) u x := by
  obtain ⟨B, hB, hseams⟩ := stokesTrapezoidPair_uniform_homothetic_seam
  let α := 1 / (1 + (6 * R) ^ 2)
  have hα : 0 < α := by dsimp only [α]; positivity
  refine ⟨Real.sqrt (((1 : ℕ) : ℝ) * B / α) * (2 * (3 / 2)), by positivity, ?_⟩
  intro s t hs ht hcap
  let D' := stokesTwoScaleStarDomain hs ht
  let M' := stokesTwoScaleStarMesh hs ht
  let T' := stokesTwoScaleStarPartition hs ht
  let _ : IsFiniteMeasure (volume.restrict (D' : Set V)) := finiteVolume hs ht
  have hex (e : Fin 2) :=
    hseams 0 zeroSlope (stokesTwoScaleStarLength s t e) (length_pos hs ht e)
      (seamCenter (s := s) (t := t) e) (stokesTwoScaleStarSeamEmbedding hs ht e)
  choose S hFine hFlux hE using hex
  have hf (e : Fin 2) : (S e).embedding.fine = seamFine e := hFine e
  refine stokesQuadrilateral_conservativeTransfer_of_starGeometry M' S T'
    (stokesTwoScaleStarPatchMesh hs ht) (stokesTwoScaleStarPatchEmbedding hs ht)
    stokesTwoScaleStarOwner (owner_iff hs ht) ?_ ?_ 1 ?_ hB.le hα
    (show (0 : ℝ) ≤ 3 / 2 by norm_num) hE ?_ (uniform_coercive hs ht hR hcap)
  · intro e
    rw [hf e]
    exact (leaf_owner_iff e _).mpr rfl
  · intro e
    rw [hf e]
    exact root_owner e
  · intro i
    apply Finset.card_le_one.mpr
    intro e he f hfe
    rw [Finset.filter_congr_decidable] at he hfe
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hfe).2
    rw [hf e] at he'
    rw [hf f] at hf'
    obtain ⟨j, hj⟩ := he'
    obtain ⟨k, hk⟩ := hf'
    exact congrArg Prod.snd (hj.trans hk.symm)
  · intro e
    rw [stokesTwoScaleStar_leafArea hs ht e, hFlux e]
    ring_nf
    exact le_rfl

end
end ElmanSilvesterWathen.Chapter03
