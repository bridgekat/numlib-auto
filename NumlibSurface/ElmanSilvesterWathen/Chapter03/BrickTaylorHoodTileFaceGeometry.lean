/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFace

/-! # Cartesian geometry of the free Q₂ node on an interior brick face -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I A : Type*} {M : PoissonBrickMesh Ω I}

local notation "K" e => (M.partition.cell e : Set V)
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily

namespace StokesBrickCartesianCell

variable {e : I} (C : StokesBrickCartesianCell M e)

/-- The center of a physical Cartesian face, including its normal endpoint. -/
def faceCenter (a : Fin 3) (upper : Bool) : V :=
  WithLp.toLp 2 fun k => C.lower k + (if k = a then (if upper then 1 else 0) else 1 / 2) *
    C.width k

private theorem coords_eq_closed {x : V} (hx : x ∈ closure (K e)) (k : Fin 3) :
    poissonBrickCoords (M.linear e) (M.origin e) x k =
      2 * stokesBrickUnitCoordinates C.lower C.width x k - 1 := by
  have h : EqOn (fun y => poissonBrickCoords (M.linear e) (M.origin e) y k)
      (fun y => 2 * stokesBrickUnitCoordinates C.lower C.width y k - 1) (K e) :=
    fun y hy => C.coords_eq y hy k
  apply h.of_subset_closure _ _ subset_closure Subset.rfl hx
  · unfold poissonBrickCoords
    fun_prop
  · unfold stokesBrickUnitCoordinates
    fun_prop

/-- The actual Q₂ tensor node in the face slot is its physical face center. -/
theorem node_face_eq (a : Fin 3) (upper : Bool) :
    (E₂).node e (stokesBrickFaceQ2Slot a upper) = C.faceCenter a upper := by
  ext k
  let b := stokesBrickFaceQ2Slot a upper
  let x := (E₂).node e b
  have hx := C.coords_eq_closed ((E₂).node_mem e b) k
  change poissonBrickCoords (M.linear e) (M.origin e)
    (poissonQ2BrickFamily.node (M.linear e) (M.origin e) b) k = _ at hx
  rw [PoissonBrickNodalFamily.node, poissonBrickCoords_apply_map] at hx
  change q2Axis (b k) = 2 * ((x k - C.lower k) / C.width k) - 1 at hx
  have hfrac : (x k - C.lower k) / C.width k = (q2Axis (b k) + 1) / 2 := by
    linarith only [hx]
  have hval := (div_eq_iff (C.width_pos k).ne').1 hfrac
  change x k = C.lower k + (if k = a then (if upper then 1 else 0) else 1 / 2) * C.width k
  by_cases hk : k = a
  · cases upper <;> simp [b, stokesBrickFaceQ2Slot, hk, q2Axis] at hval ⊢ <;> linarith
  · simp [b, stokesBrickFaceQ2Slot, hk, q2Axis] at hval ⊢
    linarith

end StokesBrickCartesianCell

namespace StokesBrickTaylorHoodTileInterface

variable {i j : I} (L : StokesBrickCartesianCell M i) (R : StokesBrickCartesianCell M j)
  (a : Fin 3)
  (hn : L.lower a + L.width a = R.lower a)
  (hl : ∀ k ≠ a, L.lower k = R.lower k)
  (hw : ∀ k ≠ a, L.width k = R.width k)

include hn hl hw in
private theorem centers_eq : L.faceCenter a true = R.faceCenter a false := by
  ext k
  change L.lower k + (if k = a then (1 : ℝ) else 1 / 2) * L.width k =
    R.lower k + (if k = a then (0 : ℝ) else 1 / 2) * R.width k
  by_cases hk : k = a
  · subst k
    simpa using hn
  · rw [hl k hk, hw k hk, ite_eq_right hk, ite_eq_right hk]

set_option maxHeartbeats 1300000 in
-- The center is inside a box split by the common face. Any open third brick
-- accumulating there would meet one of the two open halves.
include R hn hl hw in
private theorem center_not_mem_closure (e : I) (hi : e ≠ i) (hj : e ≠ j) :
    L.faceCenter a true ∉ closure (K e) := by
  let U := axisBox L.lower (R.lower + R.width)
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj a
  have hP : Function.Surjective P := fun t => ⟨single a t, by simp [P]⟩
  have hc : L.faceCenter a true ∈ (U : Set V) := by
    apply mem_axisBox.2
    intro k
    change L.lower k <
        L.lower k + (if k = a then (1 : ℝ) else 1 / 2) * L.width k ∧
      L.lower k + (if k = a then (1 : ℝ) else 1 / 2) * L.width k < R.lower k + R.width k
    by_cases hk : k = a
    · subst k
      rw [ite_eq_left rfl, one_mul, hn]
      exact ⟨by linarith only [hn, L.width_pos a], by linarith only [R.width_pos a]⟩
    · rw [ite_eq_right hk, ← hl k hk, ← hw k hk]
      constructor <;> linarith only [L.width_pos k]
  intro he
  obtain ⟨y, hy⟩ := mem_closure_iff.1 he (U : Set V) U.isOpen hc
  have hop : IsOpen (P '' ((U : Set V) ∩ K e)) :=
    P.isOpenMap hP _ (U.isOpen.inter (M.partition.cell e).isOpen)
  obtain ⟨_, ht, x, hx, rfl⟩ := (dense_compl_singleton (R.lower a)).exists_mem_open hop
    ⟨P y, y, hy, rfl⟩
  have hne : x a ≠ R.lower a := ht
  have hxU := mem_axisBox.1 hx.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply Set.disjoint_left.1 (M.partition.cell_disjoint hi) hx.2
    rw [L.cell_eq]
    apply mem_axisBox.2
    intro k
    have hu := hxU k
    change L.lower k < x k ∧ x k < R.lower k + R.width k at hu
    change L.lower k < x k ∧ x k < L.lower k + L.width k
    refine ⟨hu.1, ?_⟩
    by_cases hk : k = a
    · subst k
      exact hn ▸ hlt
    · rw [hl k hk, hw k hk]
      exact hu.2
  · apply Set.disjoint_left.1 (M.partition.cell_disjoint hj) hx.2
    rw [R.cell_eq]
    apply mem_axisBox.2
    intro k
    have hu := hxU k
    change L.lower k < x k ∧ x k < R.lower k + R.width k at hu
    change R.lower k < x k ∧ x k < R.lower k + R.width k
    refine ⟨?_, hu.2⟩
    by_cases hk : k = a
    · subst k
      exact hgt
    · rw [← hl k hk]
      exact hu.1

/-- Build the interface from two matching Cartesian charts and interiority
of the common center. Actual node agreement, freedom and exclusion of all
other bricks follow from the physical geometry. -/
def ofCartesianFace (T : StokesBrickTaylorHoodTilePartition (A := A) M)
    (low high : A) (hneq : low ≠ high) (s t : Fin 2 × Fin 2) (axis : Fin 3)
    (lower : StokesBrickCartesianCell M ((T.plate low).cell s))
    (upper : StokesBrickCartesianCell M ((T.plate high).cell t))
    (hNormal : lower.lower axis + lower.width axis = upper.lower axis)
    (hLower : ∀ k ≠ axis, lower.lower k = upper.lower k)
    (hWidth : ∀ k ≠ axis, lower.width k = upper.width k)
    (hInterior : lower.faceCenter axis true ∈ (Ω : Set V)) :
    StokesBrickTaylorHoodTileInterface T where
  low := low
  high := high
  low_ne_high := hneq
  lowSlot := s
  highSlot := t
  axis := axis
  lowerCell := lower
  upperCell := upper
  normal_eq := hNormal
  tangent_lower_eq := hLower
  tangent_width_eq := hWidth
  node := ⟨lower.faceCenter axis true,
    ⟨⟨⟨_, stokesBrickFaceQ2Slot axis true⟩, lower.node_face_eq axis true⟩,
      fun h => h.2 (by rwa [Ω.isOpen.interior_eq])⟩⟩
  low_node := lower.node_face_eq axis true
  high_node := (upper.node_face_eq axis false).trans
    (centers_eq lower upper axis hNormal hLower hWidth).symm
  node_off e hi hj b h := by
    change (E₂).node e b = lower.faceCenter axis true at h
    exact center_not_mem_closure lower upper axis hNormal hLower hWidth e hi hj
      (h ▸ (E₂).node_mem e b)

end StokesBrickTaylorHoodTileInterface
end
end ElmanSilvesterWathen.Chapter03
