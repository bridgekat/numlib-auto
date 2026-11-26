/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotCellGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorKnotPlates

/-! # Physical face-to-face Cartesian brick meshes and paired plates from knots -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Set TopologicalSpace StokesBrickKnotGeometry

noncomputable section

local notation "V" => FlowSpace 3
variable {nx ny nz : ℕ} (knot : Fin 3 → ℕ → ℝ)
local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "nc" => stokesBrickFineTensorCount nx ny nz
local notation "ix[" i "," k "]" => stokesBrickFineTensorCoord i k
local notation "D" => StokesBrickKnotGeometry.domain knot nx ny nz
variable (h : ∀ k, StrictMonoOn (knot k) (Iic (stokesBrickFineTensorCount nx ny nz k)))
local notation "B[" i "]" => poissonAffineBrick (linear knot h i) (origin knot i)
local notation "K[" i "]" => closure (B[i] : Set V)
local notation "F[" i "," s "]" => poissonBrickFace (linear knot h i) (origin knot i) s

include h in
private theorem knot_le (k : Fin 3) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nc k) :
    knot k a ≤ knot k b := by
  rcases lt_or_eq_of_le hab with hh | rfl
  · exact (h k (hab.trans hb) hb hh).le
  · exact le_rfl

private theorem cell_le (i : J) : B[i] ≤ D := by
  rw [affine_eq_axisBox]
  intro x hx
  apply mem_axisBox.2
  intro k
  have hi := stokesBrickFineTensorCoord_lt i k
  have hK := mem_axisBox.1 hx k
  exact ⟨(knot_le knot h k (Nat.zero_le _) hi.le).trans_lt hK.1,
    hK.2.trans_le (knot_le knot h k hi le_rfl)⟩

private theorem cell_disjoint {i j : J} (hij : i ≠ j) : Disjoint (B[i] : Set V) (B[j] : Set V) := by
  rw [affine_eq_axisBox, affine_eq_axisBox]
  apply Set.disjoint_left.2
  intro x hi hj
  have hidx (k : Fin 3) : ix[i,k] = ix[j,k] := by
    have hx := mem_axisBox.1 hi k
    have hy := mem_axisBox.1 hj k
    rcases lt_trichotomy ix[i,k] ix[j,k] with hlt | he | hgt
    · have he : upper knot i k ≤ lower knot j k :=
        knot_le knot h k hlt (stokesBrickFineTensorCoord_lt j k).le
      exact (lt_irrefl _ (hy.1.trans (hx.2.trans_le he))).elim
    · exact he
    · have he : upper knot j k ≤ lower knot i k :=
        knot_le knot h k hgt (stokesBrickFineTensorCoord_lt i k).le
      exact (lt_irrefl _ (hx.1.trans (hy.2.trans_le he))).elim
  exact hij (Prod.ext (Fin.ext (hidx 0)) (Prod.ext (Fin.ext (hidx 1)) (Fin.ext (hidx 2))))

private theorem common_index_cases {i j : J} {x : V} (hi : x ∈ K[i]) (hj : x ∈ K[j])
    (k : Fin 3) : ix[i,k] = ix[j,k] ∨ ix[i,k] + 1 = ix[j,k] ∨ ix[j,k] + 1 = ix[i,k] := by
  have hI := (mem_closed_cell_iff knot h i x).1 hi k
  have hJ := (mem_closed_cell_iff knot h j x).1 hj k
  by_contra hh
  have ht : ix[i,k] + 1 < ix[j,k] ∨ ix[j,k] + 1 < ix[i,k] := by omega
  rcases ht with he | he
  · have hlt : upper knot i k < lower knot j k :=
      h k (stokesBrickFineTensorCoord_lt i k) (stokesBrickFineTensorCoord_lt j k).le he
    exact (not_lt_of_ge (hJ.1.trans hI.2)) hlt
  · have hlt : upper knot j k < lower knot i k :=
      h k (stokesBrickFineTensorCoord_lt j k) (stokesBrickFineTensorCoord_lt i k).le he
    exact (not_lt_of_ge (hI.1.trans hJ.2)) hlt

private def sharedSide (i j : J) (k : Fin 3) : Option Bool :=
  if ix[i,k] < ix[j,k] then some true else if ix[j,k] < ix[i,k] then some false else none

private theorem side_upper {i j : J} {k : Fin 3} (he : ix[i,k] + 1 = ix[j,k]) :
    sharedSide i j k = some true := by
  rw [sharedSide, ite_eq_left (by omega)]

private theorem side_lower {i j : J} {k : Fin 3} (he : ix[j,k] + 1 = ix[i,k]) :
    sharedSide i j k = some false := by
  rw [sharedSide, ite_eq_right (by omega), ite_eq_left (by omega)]

set_option maxHeartbeats 1500000 in
-- On each axis either the interval is identical or the two endpoints coincide.
private theorem shared_eq {i j : J}
    (hadj : ∀ k, ix[i,k] = ix[j,k] ∨ ix[i,k] + 1 = ix[j,k] ∨ ix[j,k] + 1 = ix[i,k]) :
    K[i] ∩ K[j] = F[i,sharedSide i j] := by
  ext x
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨hi, fun k b hb => (coord_endpoint_iff knot h i x k b).2 ?_⟩
    have hI := (mem_closed_cell_iff knot h i x).1 hi k
    have hJ := (mem_closed_cell_iff knot h j x).1 hj k
    rcases hadj k with he | he | he
    · simp [sharedSide, he] at hb
    · rw [side_upper he] at hb
      have hbe : true = b := Option.some.inj hb
      have htouch : upper knot i k = lower knot j k := congrArg (knot k) he
      rw [← hbe]
      change x k = upper knot i k
      exact le_antisymm hI.2 (htouch.symm ▸ hJ.1)
    · rw [side_lower he] at hb
      have hbe : false = b := Option.some.inj hb
      have htouch : upper knot j k = lower knot i k := congrArg (knot k) he
      rw [← hbe]
      change x k = lower knot i k
      exact le_antisymm (htouch ▸ hJ.2) hI.1
  · intro hx
    refine ⟨hx.1, (mem_closed_cell_iff knot h j x).2 fun k => ?_⟩
    have hI := (mem_closed_cell_iff knot h i x).1 hx.1 k
    rcases hadj k with he | he | he
    · simpa only [lower, upper, he] using hI
    · have htouch : upper knot i k = lower knot j k := congrArg (knot k) he
      have hxk := (coord_endpoint_iff knot h i x k true).1 (hx.2 k true (side_upper he))
      change x k = upper knot i k at hxk
      rw [htouch] at hxk
      rw [hxk]
      exact ⟨le_rfl, (sub_pos.1 (width_pos knot h j k)).le⟩
    · have htouch : upper knot j k = lower knot i k := congrArg (knot k) he
      have hxk := (coord_endpoint_iff knot h i x k false).1 (hx.2 k false (side_lower he))
      change x k = lower knot i k at hxk
      rw [← htouch] at hxk
      rw [hxk]
      exact ⟨(sub_pos.1 (width_pos knot h j k)).le, le_rfl⟩

private theorem shared_coords {i j : J} {x : V}
    (hadj : ∀ k, ix[i,k] = ix[j,k] ∨ ix[i,k] + 1 = ix[j,k] ∨ ix[j,k] + 1 = ix[i,k])
    (hx : x ∈ F[i,sharedSide i j]) :
    poissonBrickCoords (linear knot h j) (origin knot j) x = TensorLagrange.signedReindex
      (Equiv.refl _) (fun k => decide (ix[i,k] ≠ ix[j,k]))
      (poissonBrickCoords (linear knot h i) (origin knot i) x) := by
  funext k
  simp only [TensorLagrange.signedReindex, Equiv.refl_apply, decide_eq_true_eq]
  rcases hadj k with he | he | he
  · rw [ite_eq_right (fun hne => hne he), coords_eq, coords_eq]
    simp only [width, lower, upper, he]
  · have htouch : upper knot i k = lower knot j k := congrArg (knot k) he
    have hI := hx.2 k true (side_upper he)
    have hxi := (coord_endpoint_iff knot h i x k true).1 hI
    change x k = upper knot i k at hxi
    rw [htouch] at hxi
    have hJ := (coord_endpoint_iff knot h j x k false).2 hxi
    rw [ite_eq_left (by omega), hI, hJ]
    norm_num [poissonBrickEndpoint]
  · have htouch : upper knot j k = lower knot i k := congrArg (knot k) he
    have hI := hx.2 k false (side_lower he)
    have hxi := (coord_endpoint_iff knot h i x k false).1 hI
    change x k = lower knot i k at hxi
    rw [← htouch] at hxi
    have hJ := (coord_endpoint_iff knot h j x k true).2 hxi
    rw [ite_eq_left (by omega), hI, hJ]
    norm_num [poissonBrickEndpoint]

private def boundarySide (k : Fin 3) (b : Bool) (l : Fin 3) : Option Bool :=
  if l = k then some b else none

private theorem whole_facet_at_boundary (i : J) (k : Fin 3) (b : Bool)
    (hb : (if b then upper knot i k else lower knot i k) =
      if b then knot k (nc k) else knot k 0) :
    F[i,boundarySide k b] ⊆ frontier (D : Set V) := by
  intro x hx
  have he := (coord_endpoint_iff knot h i x k b).1 (hx.2 k b (by simp [boundarySide]))
  rw [hb] at he
  have hop : interior (D : Set V) = (D : Set V) := (domain knot nx ny nz).isOpen.interior_eq
  rw [frontier, hop]
  refine ⟨closure_mono (cell_le knot h i) hx.1, fun hd => ?_⟩
  have hk := mem_axisBox.1 hd k
  cases b
  · exact (ne_of_lt hk.1) he.symm
  · exact (ne_of_lt hk.2) he

private theorem boundary_faces (hcount : ∀ k, 0 < nc k) (x : V) (hx : x ∈ frontier (D : Set V)) :
    ∃ i : J, ∃ side, x ∈ F[i,side] ∧ F[i,side] ⊆ frontier (D : Set V) := by
  have hop : interior (D : Set V) = (D : Set V) := (domain knot nx ny nz).isOpen.interior_eq
  rw [frontier, hop] at hx
  obtain ⟨i, hi⟩ := exists_mem_closed_cell knot h hcount hx.1
  have hbound : ∀ k, knot k 0 < knot k (nc k) :=
    fun k => h k (Nat.zero_le _) (Set.mem_Iic.2 le_rfl) (hcount k)
  have hD := (mem_closure_axisBox_iff _ _ hbound).1 hx.1
  have he : ∃ k, x k = knot k 0 ∨ x k = knot k (nc k) := by
    by_contra hn
    push Not at hn
    exact hx.2 (mem_axisBox.2 fun k =>
      ⟨lt_of_le_of_ne (hD k).1 (hn k).1.symm, lt_of_le_of_ne (hD k).2 (hn k).2⟩)
  obtain ⟨k, hk⟩ := he
  have hI := (mem_closed_cell_iff knot h i x).1 hi k
  have hidx := stokesBrickFineTensorCoord_lt i k
  obtain ⟨b, hxb, hb⟩ : ∃ b : Bool,
      x k = (if b then upper knot i k else lower knot i k) ∧
        (if b then upper knot i k else lower knot i k) =
          (if b then knot k (nc k) else knot k 0) := by
    rcases hk with hl | hu
    · have hL : lower knot i k = knot k 0 :=
        le_antisymm (hl ▸ hI.1) (knot_le knot h k (Nat.zero_le _) hidx.le)
      exact ⟨false, hl.trans hL.symm, hL⟩
    · have hU : upper knot i k = knot k (nc k) :=
        le_antisymm (knot_le knot h k hidx le_rfl) (hu ▸ hI.2)
      exact ⟨true, hu.trans hU.symm, hU⟩
  refine ⟨i, boundarySide k b, ⟨hi, ?_⟩, whole_facet_at_boundary knot h i k b hb⟩
  intro l c hc
  by_cases hl : l = k
  · subst l
    have heq : b = c := Option.some.inj (by simpa only [boundarySide, eq_self, ite_true] using hc)
    subst c
    exact (coord_endpoint_iff knot h i x k b).2 hxb
  · simp [boundarySide, hl] at hc

/-- Strictly ordered Cartesian knots give an actual physical face-to-face
brick mesh, including common edges, vertices, and whole exterior facets. -/
def stokesBrickMeshOfKnots (hcount : ∀ k, 0 < nc k) : PoissonBrickMesh D J where
  linear := linear knot h
  origin := origin knot
  cell_le := cell_le knot h
  closure_eq := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.2 (exists_mem_closed_cell knot h hcount hx)
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact closure_mono (cell_le knot h i) hi
  cell_disjoint := fun _ _ he => cell_disjoint knot h he
  bounded := axisBox_isBounded _ _
  shared_faces i j := by
    by_cases hd : Disjoint K[i] K[j]
    · exact Or.inl hd
    · obtain ⟨x, hi, hj⟩ := Set.not_disjoint_iff.1 hd
      have hadj := common_index_cases knot h hi hj
      exact Or.inr ⟨sharedSide i j, Equiv.refl _, fun k => decide (ix[i,k] ≠ ix[j,k]),
        shared_eq knot h hadj, fun _ hx => shared_coords knot h hadj hx⟩
  boundary_faces := boundary_faces knot h hcount

/-- The cells of the constructed mesh are exactly the open physical knot boxes. -/
theorem stokesBrickMeshOfKnots_cell_eq (hcount : ∀ k, 0 < nc k) (i : J) :
    (stokesBrickMeshOfKnots knot h hcount).partition.cell i =
      axisBox (lower knot i) (upper knot i) :=
  affine_eq_axisBox knot h i

/-- The constructed mesh has the exact fitted grid and physical inverse charts. -/
def stokesBrickTensorGridOfKnots (hcount : ∀ k, 0 < nc k) :
    StokesBrickTaylorHoodTensorGrid (stokesBrickMeshOfKnots knot h hcount) nx ny nz where
  cells := Equiv.refl _
  knot := knot
  knot_lt k _ _ hij hj := h k (hij.le.trans hj) hj hij
  domain_eq := rfl
  coords_eq := StokesBrickKnotGeometry.coords_eq knot h

/-- When the two long fine counts are even, ordered knots give the actual
paired Q₂–Q₁ plates on the constructed physical mesh. -/
def stokesBrickPairedTilingOfKnots
    (hp : ∀ k, StrictMonoOn (knot k) (Iic (stokesBrickFineTensorCount nx (2 * ny) (2 * nz) k)))
    (hn : ∀ k, 0 < stokesBrickFineTensorCount nx (2 * ny) (2 * nz) k) :
    StokesBrickTaylorHoodTensorTiling (stokesBrickTensorGridOfKnots knot hp hn) :=
  (stokesBrickTensorGridOfKnots knot hp hn).pairedTiling

end
end ElmanSilvesterWathen.Chapter03
