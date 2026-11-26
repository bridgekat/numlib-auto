/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAveragingEstimates
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorGrid

/-! # Tensor cell patches and boundary anchors for physical brick averaging -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}

local notation "J" => StokesBrickFineTensorIndex nx ny nz

/-- The brick-to-brick averaging stencil uses ordinals within one in each axis. -/
def stokesBrickAveragingNear (i j : J) : Prop :=
  ∀ a, stokesBrickFineTensorCoord i a ≤ stokesBrickFineTensorCoord j a + 1 ∧
    stokesBrickFineTensorCoord j a ≤ stokesBrickFineTensorCoord i a + 1

/-- A fine brick is in its own averaging stencil. -/
theorem stokesBrickAveragingNear_refl (i : J) : stokesBrickAveragingNear i i :=
  fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- Tensor averaging stencils are symmetric. -/
theorem stokesBrickAveragingNear_symm {i j : J} (h : stokesBrickAveragingNear i j) :
    stokesBrickAveragingNear j i :=
  fun a => ⟨(h a).2, (h a).1⟩

/-- The finite rectangular averaging patch. -/
def stokesBrickAveragingPatch (i : J) : Finset J := by
  classical
  exact Finset.univ.filter (stokesBrickAveragingNear i)

/-- Patch membership is coordinatewise ordinal proximity. -/
theorem mem_stokesBrickAveragingPatch (i j : J) :
    j ∈ stokesBrickAveragingPatch i ↔ stokesBrickAveragingNear i j := by
  classical
  simp [stokesBrickAveragingPatch]

set_option maxHeartbeats 1600000 in
-- Encode each patch index by its three offsets in {0, 1, 2}.
/-- A tensor averaging patch contains at most twenty-seven actual fine slots. -/
theorem stokesBrickAveragingPatch_card_le (i : J) : (stokesBrickAveragingPatch i).card ≤ 27 := by
  classical
  let P := stokesBrickAveragingPatch i
  let f (p : ↥P) (k : Fin 3) : Fin 3 :=
    ⟨stokesBrickFineTensorCoord p.val k + 1 - stokesBrickFineTensorCoord i k, by
      have hp := ((mem_stokesBrickAveragingPatch i p.val).1 p.property k).2
      omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have he (k : Fin 3) :
        stokesBrickFineTensorCoord a.val k = stokesBrickFineTensorCoord b.val k := by
      have ha := ((mem_stokesBrickAveragingPatch i a.val).1 a.property k).1
      have hb := ((mem_stokesBrickAveragingPatch i b.val).1 b.property k).1
      have h := congrArg Fin.val (congrFun hab k)
      change stokesBrickFineTensorCoord a.val k + 1 - stokesBrickFineTensorCoord i k =
        stokesBrickFineTensorCoord b.val k + 1 - stokesBrickFineTensorCoord i k at h
      omega
    exact Prod.ext (Fin.ext (he 0)) (Prod.ext (Fin.ext (he 1)) (Fin.ext (he 2)))
  change P.card ≤ (3 : ℕ) ^ 3
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

namespace StokesBrickTaylorHoodTensorGrid

variable (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "C[" i "]" => G.cartesianCell i (e := G.cells i) rfl
local notation "K[" i "]" => (M.partition.cell (G.cells i) : Set V)

private theorem cell_closed_intervals (i : J) {x : V} (hx : x ∈ closure (K[i])) (k : Fin 3) :
    x k ∈ Icc (G.knot k (stokesBrickFineTensorCoord i k))
      (G.knot k (stokesBrickFineTensorCoord i k + 1)) := by
  rw [G.cell_eq] at hx
  have h := closure_axisBox_subset _ _ hx k
  change G.lower i k ≤ x k ∧ x k ≤ G.lower i k + G.width i k at h
  simpa only [StokesBrickTaylorHoodTensorGrid.width, add_sub_cancel,
    StokesBrickTaylorHoodTensorGrid.lower, mem_Icc] using h

/-- Two fine cells containing the same physical point in their closures lie
in the same one-step averaging stencil. In particular this covers any
pair of incidences of an actual nodal point. -/
theorem averagingNear_of_mem_closures {i j : J} {x : V}
    (hi : x ∈ closure (K[i])) (hj : x ∈ closure (K[j])) : stokesBrickAveragingNear i j := by
  intro k
  have hl := G.cell_closed_intervals i hi k
  have hr := G.cell_closed_intervals j hj k
  constructor
  · by_contra hn
    have ht := G.knot_lt k (Nat.lt_of_not_ge hn) (stokesBrickFineTensorCoord_lt i k).le
    exact (not_lt_of_ge (hl.1.trans hr.2)) ht
  · by_contra hn
    have ht := G.knot_lt k (Nat.lt_of_not_ge hn) (stokesBrickFineTensorCoord_lt j k).le
    exact (not_lt_of_ge (hr.1.trans hl.2)) ht

/-- A local face on a global tensor endpoint lies in the exterior frontier. -/
theorem exterior_face_of_endpoint (i : J) (a : Fin 3) (upper : Bool)
    (he : G.lower i a + (if upper then G.width i a else 0) =
      G.knot a (if upper then stokesBrickFineTensorCount nx ny nz a else 0)) :
    ∀ y ∈ C[i].traceParameterBox a, C[i].tracePoint a upper y ∈ frontier (Ω : Set V) := by
  intro y hy
  let x := C[i].tracePoint a upper y
  have hK : x ∈ closure (K[i]) := by
    rw [G.cell_eq]
    exact (mem_closure_axisBox_iff _ _ (fun k => by
      change G.lower i k < G.lower i k + G.width i k
      linarith only [G.width_pos i k])).2 fun k => C[i].tracePoint_mem_intervals a upper hy k
  refine ⟨closure_mono (M.partition.cell_le _) hK, ?_⟩
  rw [Ω.isOpen.interior_eq]
  intro hx
  have heq := congrArg (fun o : Opens V => x ∈ (o : Set V)) G.domain_eq
  have hx' := heq.mp hx
  have hk := (mem_axisBox.1 hx') a
  have hxa : x a = G.lower i a + if upper then G.width i a else 0 :=
    Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) ..
  rw [hxa, he] at hk
  cases upper with
  | false => exact (lt_irrefl _ hk.1)
  | true => exact (lt_irrefl _ hk.2)

/-- A point in a fine brick closure on the global frontier is anchored by
an exterior whole face of that same brick. -/
theorem exists_exterior_face_of_mem_frontier (i : J) {x : V} (hi : x ∈ closure (K[i]))
    (hΩ : x ∈ frontier (Ω : Set V)) :
    ∃ (a : Fin 3) (upper : Bool), ∀ y ∈ C[i].traceParameterBox a,
      C[i].tracePoint a upper y ∈ frontier (Ω : Set V) := by
  have hno := hΩ.2
  rw [Ω.isOpen.interior_eq, G.domain_eq] at hno
  have hn : ¬ ∀ a, G.knot a 0 < x a ∧
      x a < G.knot a (stokesBrickFineTensorCount nx ny nz a) := fun h => hno (mem_axisBox.2 h)
  push Not at hn
  obtain ⟨a, ha⟩ := hn
  have hi' := G.cell_closed_intervals i hi a
  have ht := stokesBrickFineTensorCoord_lt i a
  by_cases h : G.knot a 0 < x a
  · have hu := ha h
    have hcell := G.knot_le a (Nat.succ_le_of_lt ht) le_rfl
    refine ⟨a, true, G.exterior_face_of_endpoint i a true ?_⟩
    change G.lower i a + G.width i a = G.knot a (stokesBrickFineTensorCount nx ny nz a)
    unfold StokesBrickTaylorHoodTensorGrid.width
    rw [add_sub_cancel]
    exact le_antisymm hcell (hu.trans hi'.2)
  · have hl := le_of_not_gt h
    have hcell := G.knot_le a (Nat.zero_le _) ht.le
    refine ⟨a, false, G.exterior_face_of_endpoint i a false ?_⟩
    change G.lower i a + 0 = G.knot a 0
    rw [add_zero]
    exact le_antisymm (hi'.1.trans hl) hcell

private def mixedIndex (i j : J) (a : Fin 3) : J :=
  (if a = 0 then i.1 else j.1, if a = 1 then i.2.1 else j.2.1,
    if a = 2 then i.2.2 else j.2.2)

private theorem mixedIndex_coord (i j : J) (a b : Fin 3) :
    stokesBrickFineTensorCoord (mixedIndex i j a) b =
      if b = a then stokesBrickFineTensorCoord i b else stokesBrickFineTensorCoord j b := by
  fin_cases a <;> fin_cases b <;> simp [mixedIndex, stokesBrickFineTensorCoord]

set_option maxHeartbeats 1700000 in
-- Independent tensor coordinates put widths on different axes in one brick.
/-- A per-brick aspect ratio bound gives a common lower width and a common
upper width on a nonempty tensor mesh. The ratio of these two widths is
at most the square of the per-brick aspect ratio bound. -/
theorem exists_comparable_widths_of_aspect [Nonempty J] {ρ : ℝ} (hρ : 0 < ρ)
    (ha : ∀ (i : J) a b, G.width i a ≤ ρ * G.width i b) :
    ∃ h > 0, ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ ^ 2 * h := by
  have cross (i j : J) (a b : Fin 3) (hb : b ≠ a) : G.width i a ≤ ρ * G.width j b := by
    let p := mixedIndex i j a
    have h₁ : stokesBrickFineTensorCoord p a = stokesBrickFineTensorCoord i a :=
      (mixedIndex_coord i j a a).trans (by rw [ite_eq_left rfl])
    have h₂ : stokesBrickFineTensorCoord p b = stokesBrickFineTensorCoord j b :=
      (mixedIndex_coord i j a b).trans (by rw [ite_eq_right hb])
    rw [(G.tangent_eq h₁).2, (G.tangent_eq h₂).2]
    exact ha p a b
  obtain ⟨p, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (J × Fin 3))
    (fun q => G.width q.1 q.2) Finset.univ_nonempty
  have hone : 1 ≤ ρ := (mul_le_mul_iff_of_pos_right (G.width_pos p.1 p.2)).1
    (by rw [one_mul]; exact ha p.1 p.2 p.2)
  refine ⟨G.width p.1 p.2, G.width_pos _ _, fun i a => ⟨hmin (i, a) (Finset.mem_univ _), ?_⟩⟩
  by_cases hb : p.2 = a
  · let t := a + 1
    have ht (b : Fin 3) : b ≠ b + 1 := by fin_cases b <;> decide
    have hne : p.2 ≠ t := hb ▸ ht a
    exact (ha i a t).trans ((mul_le_mul_of_nonneg_left (cross i p.1 t p.2 hne) hρ.le).trans_eq
      (by ring))
  · refine (cross i p.1 a p.2 hb).trans ?_
    have hρ' : ρ ≤ ρ ^ 2 := by
      calc
        _ = ρ * 1 := (mul_one _).symm
        _ ≤ ρ * ρ := mul_le_mul_of_nonneg_left hone hρ.le
        _ = _ := (pow_two _).symm
    exact mul_le_mul_of_nonneg_right hρ' (G.width_pos _ _).le

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
