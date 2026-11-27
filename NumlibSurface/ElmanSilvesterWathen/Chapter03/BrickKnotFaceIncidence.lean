/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickPhysicalFaceMeasure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorGrid

/-! # Whole-face incidences on physical Cartesian knot grids -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace

/-- A Cartesian face incidence consists of the fine cell, normal axis, and upper-side flag. -/
abbrev StokesBrickFaceIncidence (nx ny nz : ℕ) :=
  StokesBrickFineTensorIndex nx ny nz × (Fin 3 × Bool)

variable {nx ny nz : ℕ}
local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "E" => StokesBrickFaceIncidence nx ny nz
local notation "nc" => stokesBrickFineTensorCount nx ny nz
local notation "ix[" i "," k "]" => stokesBrickFineTensorCoord i k

namespace StokesBrickFaceIncidence

private def cellOfCoordinates (f : ∀ k, Fin (nc k)) : J := (f 0, f 1, f 2)

private theorem cellOfCoordinates_coord (f : ∀ k, Fin (nc k)) (k : Fin 3) :
    ix[cellOfCoordinates f,k] = (f k).val := by
  fin_cases k <;> rfl

private theorem cell_ext {i j : J} (h : ∀ k, ix[i,k] = ix[j,k]) : i = j :=
  Prod.ext (Fin.ext (h 0)) (Prod.ext (Fin.ext (h 1)) (Fin.ext (h 2)))

/-- A knot face is exterior at the first lower knot or the last upper knot of its axis. -/
def IsExterior (s : E) : Prop :=
  if s.2.2 then ix[s.1,s.2.1] + 1 = nc s.2.1 else ix[s.1,s.2.1] = 0

instance (s : E) : Decidable s.IsExterior := by
  unfold IsExterior
  split <;> infer_instance

private def across (s : E) (hs : ¬s.IsExterior) : J :=
  cellOfCoordinates fun k =>
    if hk : k = s.2.1 then
      ⟨if s.2.2 then ix[s.1,k] + 1 else ix[s.1,k] - 1, by
        subst k
        have hi := stokesBrickFineTensorCoord_lt s.1 s.2.1
        cases hb : s.2.2 <;> simp [IsExterior, hb] at hs ⊢ <;> omega⟩
    else
      ⟨ix[s.1,k], stokesBrickFineTensorCoord_lt s.1 k⟩

private theorem across_coord (s : E) (hs : ¬s.IsExterior) (k : Fin 3) :
    ix[s.across hs,k] = if k = s.2.1 then
      (if s.2.2 then ix[s.1,k] + 1 else ix[s.1,k] - 1) else ix[s.1,k] := by
  rw [across, cellOfCoordinates_coord]
  split <;> rfl

/-- Swap the incident cells across an interior face and fix the exterior incidences. -/
def partner (s : E) : E :=
  if h : s.IsExterior then s else (s.across h, s.2.1, !s.2.2)

/-- Exactly the exterior incidences are fixed by the partner map. -/
@[simp]
theorem partner_eq_self_iff (s : E) : s.partner = s ↔ s.IsExterior := by
  rcases s with ⟨i, a, b⟩
  unfold partner
  split
  · simp_all
  · rename_i h
    refine ⟨fun he => ?_, fun he => (h he).elim⟩
    have hb := congrArg (fun r : E => r.2.2) he
    cases b <;> contradiction

/-- The partner preserves the physical normal axis. -/
@[simp]
theorem partner_axis (s : E) : s.partner.2.1 = s.2.1 := by
  unfold partner
  split <;> rfl

/-- Across an interior face the same axis is seen from the opposite side. -/
theorem partner_side (s : E) (hs : ¬s.IsExterior) : s.partner.2.2 = !s.2.2 := by
  rw [partner, dite_eq_right hs]

/-- The partner changes only the normal coordinate, by one interval. -/
theorem partner_coord (s : E) (hs : ¬s.IsExterior) (k : Fin 3) :
    ix[s.partner.1,k] = if k = s.2.1 then
      (if s.2.2 then ix[s.1,k] + 1 else ix[s.1,k] - 1) else ix[s.1,k] := by
  rw [partner, dite_eq_right hs]
  exact s.across_coord hs k

/-- The partner cell of an upper interior incidence starts at the following interval. -/
theorem partner_coord_upper (s : E) (hs : ¬s.IsExterior) (hb : s.2.2 = true) :
    ix[s.partner.1,s.2.1] = ix[s.1,s.2.1] + 1 := by
  simp [s.partner_coord hs, hb]

/-- The partner cell of a lower interior incidence ends at the preceding interval. -/
theorem partner_coord_lower (s : E) (hs : ¬s.IsExterior) (hb : s.2.2 = false) :
    ix[s.partner.1,s.2.1] + 1 = ix[s.1,s.2.1] := by
  have hn : ix[s.1,s.2.1] ≠ 0 := by simpa [IsExterior, hb] using hs
  have hc : ix[s.partner.1,s.2.1] = ix[s.1,s.2.1] - 1 := by
    simp [s.partner_coord hs, hb]
  omega

/-- An interior partner belongs to a different fine cell. -/
theorem partner_cell_ne (s : E) (hs : ¬s.IsExterior) : s.partner.1 ≠ s.1 := by
  intro h
  cases hb : s.2.2
  · have hc := s.partner_coord_lower hs hb
    rw [h] at hc
    omega
  · have hc := s.partner_coord_upper hs hb
    rw [h] at hc
    omega

/-- The other incidence of an interior face is also interior. -/
theorem partner_not_isExterior (s : E) (hs : ¬s.IsExterior) : ¬s.partner.IsExterior := by
  rcases hb : s.2.2 with _ | _
  · have hc := s.partner_coord_lower hs hb
    have hi := stokesBrickFineTensorCoord_lt s.1 s.2.1
    simp only [IsExterior, s.partner_axis, s.partner_side hs, hb, Bool.not_false, ite_true]
    omega
  · have hc := s.partner_coord_upper hs hb
    simp only [IsExterior, s.partner_axis, s.partner_side hs, hb, Bool.not_true,
      Bool.false_eq_true, ite_false]
    omega

/-- The whole-face partner operation is an involution. -/
theorem partner_involutive : Function.Involutive (partner : E → E) := by
  intro s
  by_cases hs : s.IsExterior
  · rw [(partner_eq_self_iff s).2 hs, (partner_eq_self_iff s).2 hs]
  have hp := s.partner_not_isExterior hs
  refine Prod.ext (cell_ext fun k => ?_) (Prod.ext ?_ ?_)
  · by_cases hk : k = s.2.1
    · subst k
      rcases hb : s.2.2 with _ | _
      · have hi := s.partner_coord_lower hs hb
        have hn := s.partner.partner_coord_upper hp (by simp [s.partner_side hs, hb])
        rw [s.partner_axis] at hn
        omega
      · have hi := s.partner_coord_upper hs hb
        have hn := s.partner.partner_coord_lower hp (by simp [s.partner_side hs, hb])
        rw [s.partner_axis] at hn
        omega
    · rw [s.partner.partner_coord hp, s.partner_axis, ite_eq_right hk,
        s.partner_coord hs, ite_eq_right hk]
  · rw [partner_axis, partner_axis]
  · rw [s.partner.partner_side hp, s.partner_side hs, Bool.not_not]

/-- Every interior incidence has an orientation with a lower cell, an upper
cell, and equal tangential knot indices. -/
theorem exists_upper_lower_pair (s : E) (hs : ¬s.IsExterior) :
    ∃ i j : J, ∃ a : Fin 3, ix[j,a] = ix[i,a] + 1 ∧
      (∀ k ≠ a, ix[j,k] = ix[i,k]) ∧
      ((s = (i, a, true) ∧ s.partner = (j, a, false)) ∨
        (s = (j, a, false) ∧ s.partner = (i, a, true))) := by
  have ht (k : Fin 3) (hk : k ≠ s.2.1) : ix[s.partner.1,k] = ix[s.1,k] := by
    rw [s.partner_coord hs, ite_eq_right hk]
  have hp : s.partner = (s.partner.1, s.2.1, !s.2.2) :=
    Prod.ext rfl (Prod.ext s.partner_axis (s.partner_side hs))
  cases hb : s.2.2
  · exact ⟨s.partner.1, s.1, s.2.1, (s.partner_coord_lower hs hb).symm,
      fun k hk => (ht k hk).symm, Or.inr
        ⟨Prod.ext rfl (Prod.ext rfl hb), by simpa only [hb, Bool.not_false] using hp⟩⟩
  · exact ⟨s.1, s.partner.1, s.2.1, s.partner_coord_upper hs hb, ht, Or.inl
      ⟨Prod.ext rfl (Prod.ext rfl hb), by simpa only [hb, Bool.not_true] using hp⟩⟩

end StokesBrickFaceIncidence

namespace StokesBrickTaylorHoodTensorGrid

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)
local notation "K[" i "]" => closure (M.partition.cell (G.cells i) : Set V)
local notation "C[" i "]" => G.cartesianCell i rfl

/-- The whole closed physical facet of the actual brick at this incidence. -/
def incidenceFace (s : E) : Set V :=
  poissonBrickFace (M.linear (G.cells s.1)) (M.origin (G.cells s.1))
    (fun k => if k = s.2.1 then some s.2.2 else none)

/-- Physical area on the actual face of this cell. -/
def incidenceFaceMeasure (s : E) : Measure V := (C[s.1]).faceMeasure s.2

/-- The fixed physical coordinate of the incidence is its lower or upper knot. -/
theorem faceEndpoint_eq_knot (s : E) :
    (C[s.1]).faceEndpoint s.2 =
      G.knot s.2.1 (if s.2.2 then ix[s.1,s.2.1] + 1 else ix[s.1,s.2.1]) := by
  rcases s with ⟨i, a, b⟩
  cases b <;> simp [StokesBrickCartesianCell.faceEndpoint, cartesianCell, width, lower]

private theorem mem_closed_cell_iff (i : J) {x : V} :
    x ∈ K[i] ↔ ∀ k, x k ∈ Icc (G.lower i k) (G.lower i k + G.width i k) := by
  rw [G.cell_eq i]
  exact mem_closure_axisBox_iff _ _ fun k => lt_add_of_pos_right _ (G.width_pos i k)

/-- A whole facet is the closed brick with its normal knot coordinate fixed. -/
theorem mem_incidenceFace_iff (s : E) (x : V) :
    x ∈ G.incidenceFace s ↔ x ∈ K[s.1] ∧ x s.2.1 = (C[s.1]).faceEndpoint s.2 := by
  rcases s with ⟨i, a, b⟩
  change (x ∈ K[i] ∧ ∀ k c, (if k = a then some b else none) = some c →
    poissonBrickCoords (M.linear (G.cells i)) (M.origin (G.cells i)) x k =
      poissonBrickEndpoint c) ↔ x ∈ K[i] ∧ x a = (C[i]).faceEndpoint (a, b)
  have he : poissonBrickCoords (M.linear (G.cells i)) (M.origin (G.cells i)) x a =
      poissonBrickEndpoint b ↔ x a = (C[i]).faceEndpoint (a, b) := by
    rw [G.coords_eq]
    change 2 * ((x a - G.lower i a) / G.width i a) - 1 = poissonBrickEndpoint b ↔
      x a = G.lower i a + if b then G.width i a else 0
    have hw := (G.width_pos i a).ne'
    cases b
    · simp only [poissonBrickEndpoint, Bool.false_eq_true, ite_false, add_zero]
      rw [show (2 * ((x a - G.lower i a) / G.width i a) - 1 = -1) ↔
        (x a - G.lower i a) / G.width i a = 0 by constructor <;> intro h <;> linarith]
      rw [div_eq_iff hw, zero_mul, sub_eq_zero]
    · simp only [poissonBrickEndpoint, ite_true]
      rw [show (2 * ((x a - G.lower i a) / G.width i a) - 1 = 1) ↔
        (x a - G.lower i a) / G.width i a = 1 by constructor <;> intro h <;> linarith]
      rw [div_eq_iff hw, one_mul, sub_eq_iff_eq_add, add_comm]
  refine and_congr_right fun _ => ⟨fun h => he.1 (h a b (by simp)), fun h k c hc => ?_⟩
  by_cases hk : k = a
  · subst k
    have hbc : b = c := Option.some.inj (by simpa using hc)
    subst c
    exact he.2 h
  · simp [hk] at hc

private theorem relativeOpenFace_subset_incidenceFace (s : E) :
    (C[s.1]).relativeOpenFace s.2 ⊆ G.incidenceFace s := by
  intro x hx
  exact (G.mem_incidenceFace_iff s x).2
    ⟨((C[s.1]).relativeOpenFace_subset_frontier s.2 hx).1, hx.1⟩

private theorem relativeOpenFace_nonempty (s : E) : ((C[s.1]).relativeOpenFace s.2).Nonempty := by
  let C := C[s.1]
  refine ⟨WithLp.toLp 2 (fun k =>
    if k = s.2.1 then C.faceEndpoint s.2 else C.lower k + C.width k / 2), ?_, ?_⟩
  · change (if s.2.1 = s.2.1 then C.faceEndpoint s.2 else
      C.lower s.2.1 + C.width s.2.1 / 2) = _
    rw [ite_eq_left rfl]
  · intro k hk
    change (if k = s.2.1 then C.faceEndpoint s.2 else C.lower k + C.width k / 2) ∈
      Ioo (C.lower k) (C.lower k + C.width k)
    rw [ite_eq_right hk]
    exact ⟨by linarith only [C.width_pos k], by linarith only [C.width_pos k]⟩

/-- The relative interior of an interior facet lies in the open physical box. -/
theorem relativeOpenFace_subset_domain (s : E) (hs : ¬s.IsExterior) :
    (C[s.1]).relativeOpenFace s.2 ⊆ (Ω : Set V) := by
  intro x hx
  rw [G.domain_eq]
  apply mem_axisBox.2
  intro k
  by_cases hk : k = s.2.1
  · subst k
    rw [hx.1, G.faceEndpoint_eq_knot]
    have hi := stokesBrickFineTensorCoord_lt s.1 s.2.1
    have hb : 0 < (if s.2.2 then ix[s.1,s.2.1] + 1 else ix[s.1,s.2.1]) ∧
        (if s.2.2 then ix[s.1,s.2.1] + 1 else ix[s.1,s.2.1]) < nc s.2.1 := by
      rcases h : s.2.2 with _ | _ <;> simp [StokesBrickFaceIncidence.IsExterior, h] at hs ⊢ <;>
        omega
    exact ⟨G.knot_lt _ hb.1 hb.2.le, G.knot_lt _ hb.2 le_rfl⟩
  · have hi := stokesBrickFineTensorCoord_lt s.1 k
    have hxk := hx.2 k hk
    change G.lower s.1 k < x k ∧ x k < G.lower s.1 k + G.width s.1 k at hxk
    exact ⟨(G.knot_le k (Nat.zero_le _) hi.le).trans_lt hxk.1,
      hxk.2.trans_le (by simpa [width] using G.knot_le k hi le_rfl)⟩

/-- A whole closed facet is exterior precisely when it lies in the frontier of the physical box. -/
theorem isExterior_iff_incidenceFace_subset_frontier (s : E) :
    s.IsExterior ↔ G.incidenceFace s ⊆ frontier (Ω : Set V) := by
  constructor
  · intro hs x hx
    obtain ⟨hxK, hxN⟩ := (G.mem_incidenceFace_iff s x).1 hx
    rw [frontier, Ω.isOpen.interior_eq]
    refine ⟨closure_mono (M.partition.cell_le (G.cells s.1)) hxK, fun h => ?_⟩
    rw [G.domain_eq] at h
    have hN := mem_axisBox.1 h s.2.1
    rw [hxN, G.faceEndpoint_eq_knot] at hN
    rcases hb : s.2.2 with _ | _
    · have hi : ix[s.1,s.2.1] = 0 := by simpa [StokesBrickFaceIncidence.IsExterior, hb] using hs
      simp [hb, hi] at hN
    · have hi : ix[s.1,s.2.1] + 1 = nc s.2.1 := by
        simpa [StokesBrickFaceIncidence.IsExterior, hb] using hs
      simp [hb, hi] at hN
  · intro h
    by_contra hs
    obtain ⟨x, hx⟩ := G.relativeOpenFace_nonempty s
    have hxΩ := G.relativeOpenFace_subset_domain s hs hx
    have hxF := h (G.relativeOpenFace_subset_incidenceFace s hx)
    exact hxF.2 (Ω.isOpen.interior_eq.symm ▸ hxΩ)

/-- Fixed partner incidences are exactly the whole exterior physical facets. -/
theorem partner_eq_self_iff_incidenceFace_subset_frontier (s : E) :
    s.partner = s ↔ G.incidenceFace s ⊆ frontier (Ω : Set V) :=
  (s.partner_eq_self_iff).trans (G.isExterior_iff_incidenceFace_subset_frontier s)

private theorem incidenceFaceMeasure_upper_eq_lower {i j : J} {a : Fin 3}
    (hn : ix[j,a] = ix[i,a] + 1) (ht : ∀ k ≠ a, ix[j,k] = ix[i,k]) :
    G.incidenceFaceMeasure (i, a, true) = G.incidenceFaceMeasure (j, a, false) :=
  (C[i]).faceMeasure_eq_of_matching (C[j]) a (G.normal_eq hn)
    (fun k hk => (G.tangent_eq (ht k hk)).1) (fun k hk => (G.tangent_eq (ht k hk)).2)

/-- The two incidences of each physical face have the same area measure. -/
theorem incidenceFaceMeasure_partner (s : E) :
    G.incidenceFaceMeasure s.partner = G.incidenceFaceMeasure s := by
  by_cases hs : s.IsExterior
  · rw [(s.partner_eq_self_iff).2 hs]
  obtain ⟨i, j, a, hn, ht, ⟨he, hp⟩ | ⟨he, hp⟩⟩ := s.exists_upper_lower_pair hs
  · rw [hp, he]
    exact (G.incidenceFaceMeasure_upper_eq_lower hn ht).symm
  · rw [hp, he]
    exact G.incidenceFaceMeasure_upper_eq_lower hn ht

private theorem incidenceFaces_of_adjacent {i j : J} {a : Fin 3}
    (hn : ix[j,a] = ix[i,a] + 1) (ht : ∀ k ≠ a, ix[j,k] = ix[i,k]) :
    G.incidenceFace (i, a, true) = K[i] ∩ K[j] ∧
      G.incidenceFace (j, a, false) = K[i] ∩ K[j] := by
  have he := G.normal_eq hn
  have hU : (C[i]).faceEndpoint (a, true) = G.lower i a + G.width i a := by
    simp [StokesBrickCartesianCell.faceEndpoint, cartesianCell]
  have hL : (C[j]).faceEndpoint (a, false) = G.lower j a := by
    simp [StokesBrickCartesianCell.faceEndpoint, cartesianCell]
  have hc (x : V) (hx : x a = G.lower j a) : x ∈ K[i] ↔ x ∈ K[j] := by
    rw [G.mem_closed_cell_iff, G.mem_closed_cell_iff]
    refine forall_congr' fun k => ?_
    by_cases hk : k = a
    · subst k
      rw [hx, ← he]
      have hi : G.lower i a + G.width i a ∈
          Icc (G.lower i a) (G.lower i a + G.width i a) :=
        ⟨le_add_of_nonneg_right (G.width_pos i a).le, le_rfl⟩
      have hj : G.lower j a ∈ Icc (G.lower j a) (G.lower j a + G.width j a) :=
        ⟨le_rfl, le_add_of_nonneg_right (G.width_pos j a).le⟩
      exact iff_of_true hi (he.symm ▸ hj)
    · have h := G.tangent_eq (ht k hk)
      rw [h.1, h.2]
  have hnorm (x : V) (hi : x ∈ K[i]) (hj : x ∈ K[j]) : x a = G.lower j a :=
    le_antisymm ((G.mem_closed_cell_iff i).1 hi a |>.2.trans_eq he)
      ((G.mem_closed_cell_iff j).1 hj a |>.1)
  constructor
  · ext x
    rw [G.mem_incidenceFace_iff, mem_inter_iff]
    change (x ∈ K[i] ∧ x a = (C[i]).faceEndpoint (a, true)) ↔ _
    rw [hU, he]
    exact ⟨fun ⟨hi, hx⟩ => ⟨hi, (hc x hx).1 hi⟩, fun ⟨hi, hj⟩ => ⟨hi, hnorm x hi hj⟩⟩
  · ext x
    rw [G.mem_incidenceFace_iff, mem_inter_iff]
    change (x ∈ K[j] ∧ x a = (C[j]).faceEndpoint (a, false)) ↔ _
    rw [hL]
    exact ⟨fun ⟨hj, hx⟩ => ⟨(hc x hx).2 hj, hj⟩, fun ⟨hi, hj⟩ => ⟨hj, hnorm x hi hj⟩⟩

/-- The paired cells meet in the whole closed physical face. -/
theorem incidenceFace_eq_closed_inter_partner (s : E) (hs : ¬s.IsExterior) :
    G.incidenceFace s = K[s.1] ∩ K[s.partner.1] := by
  obtain ⟨i, j, a, hn, ht, ⟨he, hp⟩ | ⟨he, hp⟩⟩ := s.exists_upper_lower_pair hs
  · rw [hp, he]
    exact (G.incidenceFaces_of_adjacent hn ht).1
  · rw [hp, he, inter_comm]
    exact (G.incidenceFaces_of_adjacent hn ht).2

/-- The partner realizes exactly the same whole closed physical facet. -/
theorem incidenceFace_partner (s : E) : G.incidenceFace s.partner = G.incidenceFace s := by
  by_cases hs : s.IsExterior
  · rw [(s.partner_eq_self_iff).2 hs]
  rw [G.incidenceFace_eq_closed_inter_partner s.partner (s.partner_not_isExterior hs),
    G.incidenceFace_eq_closed_inter_partner s hs, StokesBrickFaceIncidence.partner_involutive,
    inter_comm]

/-- Almost every point of an interior face lies in the open physical box. -/
theorem ae_incidenceFaceMeasure_mem_domain (s : E) (hs : ¬s.IsExterior) :
    ∀ᵐ x ∂G.incidenceFaceMeasure s, x ∈ (Ω : Set V) :=
  ((C[s.1]).ae_mem_relativeOpenFace s.2).mono fun _ hx => G.relativeOpenFace_subset_domain s hs hx

/-- Almost every point of an exterior face lies in the frontier of the physical box. -/
theorem ae_incidenceFaceMeasure_mem_frontier (s : E) (hs : s.IsExterior) :
    ∀ᵐ x ∂G.incidenceFaceMeasure s, x ∈ frontier (Ω : Set V) :=
  ((C[s.1]).ae_mem_relativeOpenFace s.2).mono fun _ hx =>
    (G.isExterior_iff_incidenceFace_subset_frontier s).1 hs
      (G.relativeOpenFace_subset_incidenceFace s hx)

/-- The physical outward normals of the two paired cells are opposite almost everywhere. -/
theorem ae_outwardNormal_partner (s : E) (hs : ¬s.IsExterior) :
    ∀ᵐ x ∂G.incidenceFaceMeasure s,
      (C[s.partner.1]).outwardNormal x = -(C[s.1]).outwardNormal x := by
  have hm : ∀ᵐ x ∂G.incidenceFaceMeasure s,
      x ∈ (C[s.partner.1]).relativeOpenFace s.partner.2 := by
    rw [← G.incidenceFaceMeasure_partner s]
    exact (C[s.partner.1]).ae_mem_relativeOpenFace s.partner.2
  filter_upwards [hm, (C[s.1]).ae_mem_relativeOpenFace s.2] with x hp hx
  rw [(C[s.partner.1]).outwardNormal_eq_faceNormal hp, (C[s.1]).outwardNormal_eq_faceNormal hx]
  have he : s.partner.2 = (s.2.1, !s.2.2) :=
    Prod.ext s.partner_axis (s.partner_side hs)
  rw [he]
  change StokesBrickCartesianCell.faceNormal (s.2.1, !s.2.2) =
    -StokesBrickCartesianCell.faceNormal (s.2.1, s.2.2)
  cases s.2.2
  · exact StokesBrickCartesianCell.faceNormal_upper_eq_neg_lower s.2.1
  · rw [Bool.not_true, StokesBrickCartesianCell.faceNormal_upper_eq_neg_lower, neg_neg]

end
end StokesBrickTaylorHoodTensorGrid
end ElmanSilvesterWathen.Chapter03
