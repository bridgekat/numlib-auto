/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFaceGeometry

/-! # Physical Cartesian charts from fitted brick tensor knots -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

/-- The Cartesian cell numbering uses the literal interval count in each direction. -/
abbrev StokesBrickFineTensorIndex (nx ny nz : ℕ) := Fin nx × Fin ny × Fin nz

/-- The number of fine cells in each physical direction. -/
def stokesBrickFineTensorCount (nx ny nz : ℕ) : Fin 3 → ℕ :=
  ![nx, ny, nz]

/-- The fine-brick lower knot indices, one in each physical direction. -/
def stokesBrickFineTensorCoord {nx ny nz : ℕ} (i : StokesBrickFineTensorIndex nx ny nz) :
    Fin 3 → ℕ :=
  ![i.1.val, i.2.1.val, i.2.2.val]

/-- Each lower knot index precedes the last knot of that direction. -/
theorem stokesBrickFineTensorCoord_lt {nx ny nz : ℕ} (i : StokesBrickFineTensorIndex nx ny nz)
    (k : Fin 3) : stokesBrickFineTensorCoord i k < stokesBrickFineTensorCount nx ny nz k := by
  fin_cases k
  · exact i.1.isLt
  · exact i.2.1.isLt
  · exact i.2.2.isLt


variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}

/-- Ordered physical tensor knots of an existing fitted brick mesh. The
knot function is used at indices from zero to the last knot on each axis.
The inverse affine charts use the physical axis order. -/
structure StokesBrickTaylorHoodTensorGrid (M : PoissonBrickMesh Ω I) (nx ny nz : ℕ) where
  cells : StokesBrickFineTensorIndex nx ny nz ≃ I
  knot : Fin 3 → ℕ → ℝ
  knot_lt : ∀ k {i j : ℕ}, i < j → j ≤ stokesBrickFineTensorCount nx ny nz k → knot k i < knot k j
  domain_eq : Ω = axisBox (fun k => knot k 0)
    (fun k => knot k (stokesBrickFineTensorCount nx ny nz k))
  coords_eq : ∀ (i : StokesBrickFineTensorIndex nx ny nz) (x : V) (k : Fin 3),
    poissonBrickCoords (M.linear (cells i)) (M.origin (cells i)) x k =
      2 * ((x k - knot k (stokesBrickFineTensorCoord i k)) /
        (knot k (stokesBrickFineTensorCoord i k + 1) - knot k (stokesBrickFineTensorCoord i k))) - 1

/-- The paired plate layout has twice the plate count in its two long directions. -/
abbrev StokesBrickTaylorHoodPairedTensorGrid (M : PoissonBrickMesh Ω I) (nx ny nz : ℕ) :=
  StokesBrickTaylorHoodTensorGrid M nx (2 * ny) (2 * nz)

namespace StokesBrickTaylorHoodTensorGrid

variable (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

/-- The physical coordinate of a fine brick's lower side. -/
def lower (i : StokesBrickFineTensorIndex nx ny nz) (k : Fin 3) : ℝ :=
  G.knot k (stokesBrickFineTensorCoord i k)

/-- The physical width of a fine brick between consecutive knots. -/
def width (i : StokesBrickFineTensorIndex nx ny nz) (k : Fin 3) : ℝ :=
  G.knot k (stokesBrickFineTensorCoord i k + 1) - G.lower i k

/-- The prescribed finite part of the knot sequence is nondecreasing. -/
theorem knot_le (k : Fin 3) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ stokesBrickFineTensorCount nx ny nz k) :
    G.knot k i ≤ G.knot k j :=
  (lt_or_eq_of_le hij).elim (fun h => (G.knot_lt k h hj).le)
    (fun h => le_of_eq (congrArg (G.knot k) h))

/-- Every fine width is positive. -/
theorem width_pos (i : StokesBrickFineTensorIndex nx ny nz) (k : Fin 3) : 0 < G.width i k :=
  sub_pos.2 (G.knot_lt k (Nat.lt_succ_self _) (stokesBrickFineTensorCoord_lt i k))

/-- The actual fine cell is the open box between its tensor knots. -/
theorem cell_eq (i : StokesBrickFineTensorIndex nx ny nz) :
    M.partition.cell (G.cells i) = axisBox (G.lower i) (G.lower i + G.width i) := by
  ext x
  change (x ∈ (poissonAffineBrick (M.linear (G.cells i)) (M.origin (G.cells i)) : Set V)) ↔ _
  rw [poissonAffineBrick]
  change (M.linear (G.cells i) |>.symm) x + -(M.linear (G.cells i) |>.symm) (M.origin (G.cells i)) ∈
    (poissonReferenceBrick : Set V) ↔ _
  rw [← map_neg, ← map_add, ← sub_eq_add_neg, poissonReferenceBrick]
  have hbox {a b : Fin 3 → ℝ} {y : V} :
      y ∈ (axisBox a b : Set V) ↔ ∀ k, a k < y k ∧ y k < b k := mem_axisBox
  simp only [hbox]
  change (∀ k, -1 < poissonBrickCoords (M.linear (G.cells i)) (M.origin (G.cells i)) x k ∧
    poissonBrickCoords (M.linear (G.cells i)) (M.origin (G.cells i)) x k < 1) ↔
    ∀ k, G.lower i k < x k ∧ x k < G.lower i k + G.width i k
  simp_rw [G.coords_eq]
  constructor
  · intro hx k
    have h := hx k
    change -1 < 2 * ((x k - G.lower i k) / G.width i k) - 1 ∧
      2 * ((x k - G.lower i k) / G.width i k) - 1 < 1 at h
    have h0 : 0 < (x k - G.lower i k) / G.width i k := by linarith only [h.1]
    have h1 : (x k - G.lower i k) / G.width i k < 1 := by linarith only [h.2]
    exact ⟨sub_pos.1 ((div_pos_iff_of_pos_right (G.width_pos i k)).1 h0),
      by linarith only [(div_lt_iff₀ (G.width_pos i k)).1 h1]⟩
  · intro hx k
    have h := hx k
    change -1 < 2 * ((x k - G.lower i k) / G.width i k) - 1 ∧
      2 * ((x k - G.lower i k) / G.width i k) - 1 < 1
    have h0 := div_pos (sub_pos.2 h.1) (G.width_pos i k)
    have h1 : (x k - G.lower i k) / G.width i k < 1 :=
      (div_lt_iff₀ (G.width_pos i k)).2 (by linarith only [h.2])
    constructor <;> linarith only [h0, h1]

/-- The verified Cartesian chart of an actual fine brick. -/
def cartesianCell (i : StokesBrickFineTensorIndex nx ny nz) {e : I} (he : e = G.cells i) :
    StokesBrickCartesianCell M e where
  lower := G.lower i
  width := G.width i
  width_pos := G.width_pos i
  cell_eq := by rw [he]; exact G.cell_eq i
  coords_eq x _ k := by rw [he]; exact G.coords_eq i x k

/-- The consecutive cells agree at their common normal knot. -/
theorem normal_eq {i j : StokesBrickFineTensorIndex nx ny nz} {a : Fin 3}
    (h : stokesBrickFineTensorCoord j a = stokesBrickFineTensorCoord i a + 1) :
    G.lower i a + G.width i a = G.lower j a := by
  simp only [width, lower, h]
  ring

/-- A shared tangential lower index gives the same physical interval. -/
theorem tangent_eq {i j : StokesBrickFineTensorIndex nx ny nz} {k : Fin 3}
    (h : stokesBrickFineTensorCoord j k = stokesBrickFineTensorCoord i k) :
    G.lower i k = G.lower j k ∧ G.width i k = G.width j k := by
  simp [lower, width, h]

/-- The upper face center of a fine brick with a next normal neighbor is
strictly inside the physical tensor domain. -/
theorem faceCenter_mem {i j : StokesBrickFineTensorIndex nx ny nz} {e : I}
    (he : e = G.cells i) {a : Fin 3}
    (h : stokesBrickFineTensorCoord j a = stokesBrickFineTensorCoord i a + 1) :
    (G.cartesianCell i he).faceCenter a true ∈ (Ω : Set V) := by
  let x := (G.cartesianCell i he).faceCenter a true
  change x ∈ (Ω : Set V)
  rw [G.domain_eq]
  apply mem_axisBox.2
  intro k
  change G.knot k 0 <
      G.lower i k + (if k = a then (1 : ℝ) else 1 / 2) * G.width i k ∧
    G.lower i k + (if k = a then (1 : ℝ) else 1 / 2) * G.width i k <
      G.knot k (stokesBrickFineTensorCount nx ny nz k)
  by_cases hk : k = a
  · subst k
    rw [ite_eq_left rfl, one_mul, G.normal_eq h]
    unfold lower
    have hj := stokesBrickFineTensorCoord_lt j a
    refine ⟨G.knot_lt a ?_ hj.le, G.knot_lt a hj le_rfl⟩
    omega
  · rw [ite_eq_right hk]
    have hi := stokesBrickFineTensorCoord_lt i k
    have hl : G.knot k 0 ≤ G.lower i k := G.knot_le k (Nat.zero_le _) hi.le
    have hr := G.knot_le k (Nat.succ_le_of_lt hi) le_rfl
    have hwidth := G.width_pos i k
    have heq : G.lower i k + G.width i k = G.knot k (stokesBrickFineTensorCoord i k + 1) := by
      unfold width
      ring
    constructor <;> linarith only [hl, hr, hwidth, heq]

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
