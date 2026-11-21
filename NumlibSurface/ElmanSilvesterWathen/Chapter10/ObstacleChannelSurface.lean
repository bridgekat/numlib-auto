/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-! # Physical boundary geometry of the perforated channel -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter10

open Chapter03

noncomputable section

local notation "V" => FlowSpace 2

private def channelBox (a b c d : ℝ) : Set V :=
  {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d}

private theorem channelBox_convex (a b c d : ℝ) : Convex ℝ (channelBox a b c d) :=
  ((convex_Ioo a b).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo c d).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

private theorem channelBox_closure {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure (channelBox a b c d) = {x : V | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  let I (i : Fin 2) : Set ℝ := if i = 0 then Ioo a b else Ioo c d
  have he : e ⁻¹' (univ.pi I) = channelBox a b c d := by
    ext x
    simp [e, I, channelBox, Set.mem_pi, Fin.forall_fin_two]
    rfl
  rw [← he, ← e.preimage_closure, closure_pi_set]
  ext x
  simp [e, I, Set.mem_pi, Fin.forall_fin_two, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  rfl

private def channelLeft := channelBox 0 (7 / 4) (-1) 1
private def channelBottom := channelBox 0 8 (-1) (-1 / 4)
private def channelRight := channelBox (9 / 4) 8 (-1) 1
private def channelTop := channelBox 0 8 (1 / 4) 1

private theorem obstacleChannel_eq_boxes :
    obstacleChannelDomain = channelLeft ∪ channelBottom ∪ channelRight ∪ channelTop := by
  ext x
  simp only [obstacleChannelDomain, channelLeft, channelBottom, channelRight, channelTop,
    channelBox, mem_sdiff, mem_union, mem_ofPred_eq, mem_Ioo, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, h⟩
    push Not at h
    by_cases ha : x 0 < 7 / 4
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hx₀, ha⟩, hy₀, hy₁⟩))
    by_cases hb : 9 / 4 < x 0
    · exact Or.inl (Or.inr ⟨⟨hb, hx₁⟩, hy₀, hy₁⟩)
    have hy := h ⟨not_lt.mp ha, not_lt.mp hb⟩
    by_cases hc : x 1 < -1 / 4
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hx₀, hx₁⟩, hy₀, hc⟩))
    have hd := hy (not_lt.mp hc)
    exact Or.inr ⟨⟨hx₀, hx₁⟩, hd, hy₁⟩
  · rintro (((⟨⟨ha, hb⟩, hc, hd⟩ | ⟨⟨ha, hb⟩, hc, hd⟩) |
      ⟨⟨ha, hb⟩, hc, hd⟩) | ⟨⟨ha, hb⟩, hc, hd⟩)
    · exact ⟨⟨⟨ha, by linarith⟩, hc, hd⟩, fun hx => (not_le_of_gt hb) hx.1.1⟩
    · exact ⟨⟨⟨ha, hb⟩, hc, by linarith⟩, fun hx => (not_le_of_gt hd) hx.2.1⟩
    · exact ⟨⟨⟨by linarith, hb⟩, hc, hd⟩, fun hx => (not_le_of_gt ha) hx.1.2⟩
    · exact ⟨⟨⟨ha, hb⟩, by linarith, hd⟩, fun hx => (not_le_of_gt hc) hx.2.2⟩

/-- The four connected strips around the square obstacle overlap in the
open channel. Thus the physical fluid domain is connected. -/
theorem obstacleChannel_isConnected : IsConnected obstacleChannelDomain := by
  have hLB : (channelLeft ∩ channelBottom).Nonempty := by
    refine ⟨planeVector 1 (-1 / 2), ?_⟩
    norm_num [channelLeft, channelBottom, channelBox, mem_Ioo, planeVector_zero_coord,
      planeVector_one_coord]
  have hBR : (channelBottom ∩ channelRight).Nonempty := by
    refine ⟨planeVector 3 (-1 / 2), ?_⟩
    norm_num [channelBottom, channelRight, channelBox, mem_Ioo, planeVector_zero_coord,
      planeVector_one_coord]
  have hLT : (channelLeft ∩ channelTop).Nonempty := by
    refine ⟨planeVector 1 (1 / 2), ?_⟩
    norm_num [channelLeft, channelTop, channelBox, mem_Ioo, planeVector_zero_coord,
      planeVector_one_coord]
  rw [obstacleChannel_eq_boxes]
  exact (((channelBox_convex _ _ _ _).isConnected (hLB.mono inter_subset_left)).union hLB
    ((channelBox_convex _ _ _ _).isConnected (hLB.mono inter_subset_right))).union
    (hBR.mono (inter_subset_inter_left _ subset_union_right))
    ((channelBox_convex _ _ _ _).isConnected (hBR.mono inter_subset_right)) |>.union
    (hLT.mono (inter_subset_inter_left _ (subset_union_left.trans subset_union_left)))
    ((channelBox_convex _ _ _ _).isConnected (hLT.mono inter_subset_right))

/-- The physical open fluid region of Example 10.1.4. -/
def obstacleChannel : Opens V := ⟨obstacleChannelDomain, isOpen_obstacleChannelDomain⟩

private theorem channelLeft_subset_closure :
    {x : V | x 0 ∈ Icc (0 : ℝ) (7 / 4) ∧ x 1 ∈ Icc (-1 : ℝ) 1} ⊆
      closure obstacleChannelDomain := by
  rw [← channelBox_closure (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (-1 : ℝ) < 1),
    obstacleChannel_eq_boxes]
  exact closure_mono (subset_union_left.trans (subset_union_left.trans subset_union_left))

private theorem channelRight_subset_closure :
    {x : V | x 0 ∈ Icc (9 / 4 : ℝ) 8 ∧ x 1 ∈ Icc (-1 : ℝ) 1} ⊆
      closure obstacleChannelDomain := by
  rw [← channelBox_closure (by norm_num : (9 / 4 : ℝ) < 8) (by norm_num : (-1 : ℝ) < 1),
    obstacleChannel_eq_boxes]
  exact closure_mono (subset_union_right.trans subset_union_left)

private theorem channelBottom_subset_closure :
    {x : V | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (-1 : ℝ) (-1 / 4)} ⊆
      closure obstacleChannelDomain := by
  rw [← channelBox_closure (by norm_num : (0 : ℝ) < 8) (by norm_num : (-1 : ℝ) < -1 / 4),
    obstacleChannel_eq_boxes]
  exact closure_mono (subset_union_right.trans (subset_union_left.trans subset_union_left))

private theorem channelTop_subset_closure :
    {x : V | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (1 / 4 : ℝ) 1} ⊆
      closure obstacleChannelDomain := by
  rw [← channelBox_closure (by norm_num : (0 : ℝ) < 8) (by norm_num : (1 / 4 : ℝ) < 1),
    obstacleChannel_eq_boxes]
  exact closure_mono subset_union_right

/-- The left, right, bottom and top faces of the outer channel or its
interior square obstacle, parametrized at unit speed. -/
def obstacleChannelFacePoint (inner : Bool) (side : Fin 4) (t : ℝ) : V :=
  let a : ℝ := if inner then 7 / 4 else 0
  let b : ℝ := if inner then 9 / 4 else 8
  let c : ℝ := if inner then -1 / 4 else -1
  let d : ℝ := if inner then 1 / 4 else 1
  ![planeVector a t, planeVector b t, planeVector t c, planeVector t d] side

/-- The parameter interval of a physical open face. -/
def obstacleChannelFaceInterval (inner : Bool) (side : Fin 4) : Set ℝ :=
  if side.val < 2 then
    if inner then Ioo (-1 / 4) (1 / 4) else Ioo (-1) 1
  else if inner then Ioo (7 / 4) (9 / 4) else Ioo 0 8

private theorem obstacleChannelFacePoint_continuous (inner : Bool) (side : Fin 4) :
    Continuous (obstacleChannelFacePoint inner side) := by
  have hv (a : ℝ) : Continuous (planeVector a) := by unfold planeVector; fun_prop
  have hh (b : ℝ) : Continuous (fun t => planeVector t b) := by unfold planeVector; fun_prop
  fin_cases side
  · exact hv _
  · exact hv _
  · exact hh _
  · exact hh _

private theorem planeVector_mem_closedBox {a b c d x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    planeVector x y ∈ {z : V | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d} := by
  change (planeVector x y) 0 ∈ Icc a b ∧ (planeVector x y) 1 ∈ Icc c d
  rw [planeVector_zero_coord, planeVector_one_coord]
  exact ⟨hx, hy⟩

set_option maxHeartbeats 900000 in
-- Each face is handled using the closure of its incident fluid strip.
/-- Every point on an open channel or obstacle face belongs to the
physical frontier of the fluid. -/
theorem obstacleChannelFacePoint_mem_frontier (inner : Bool) (side : Fin 4) {t : ℝ}
    (ht : t ∈ obstacleChannelFaceInterval inner side) :
    obstacleChannelFacePoint inner side t ∈ frontier obstacleChannelDomain := by
  rw [frontier, isOpen_obstacleChannelDomain.interior_eq]
  cases inner <;> fin_cases side <;>
    norm_num [obstacleChannelFaceInterval, mem_Ioo] at ht
  · refine ⟨channelLeft_subset_closure (planeVector_mem_closedBox (x := 0)
      (by norm_num [mem_Icc]) ⟨ht.1.le, ht.2.le⟩), ?_⟩
    simp [obstacleChannelFacePoint, obstacleChannelDomain, planeVector_zero_coord, mem_Ioo]
  · refine ⟨channelRight_subset_closure (planeVector_mem_closedBox (x := 8)
      (by norm_num [mem_Icc]) ⟨ht.1.le, ht.2.le⟩), ?_⟩
    simp [obstacleChannelFacePoint, obstacleChannelDomain, planeVector_zero_coord, mem_Ioo]
  · refine ⟨channelBottom_subset_closure (planeVector_mem_closedBox (y := -1)
      ⟨ht.1.le, ht.2.le⟩ (by norm_num [mem_Icc])), ?_⟩
    simp [obstacleChannelFacePoint, obstacleChannelDomain, planeVector_one_coord, mem_Ioo]
  · refine ⟨channelTop_subset_closure (planeVector_mem_closedBox (y := 1)
      ⟨ht.1.le, ht.2.le⟩ (by norm_num [mem_Icc])), ?_⟩
    simp [obstacleChannelFacePoint, obstacleChannelDomain, planeVector_one_coord, mem_Ioo]
  · refine ⟨channelLeft_subset_closure (planeVector_mem_closedBox (x := 7 / 4)
      (by norm_num [mem_Icc]) ⟨by linarith [ht.1], by linarith [ht.2]⟩), fun h => h.2 ?_⟩
    exact planeVector_mem_closedBox (x := 7 / 4) (by norm_num [mem_Icc])
      ⟨by linarith [ht.1], ht.2.le⟩
  · refine ⟨channelRight_subset_closure (planeVector_mem_closedBox (x := 9 / 4)
      (by norm_num [mem_Icc]) ⟨by linarith [ht.1], by linarith [ht.2]⟩), fun h => h.2 ?_⟩
    exact planeVector_mem_closedBox (x := 9 / 4) (by norm_num [mem_Icc])
      ⟨by linarith [ht.1], ht.2.le⟩
  · refine ⟨channelBottom_subset_closure (planeVector_mem_closedBox (y := -1 / 4)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by norm_num [mem_Icc])), fun h => h.2 ?_⟩
    exact planeVector_mem_closedBox (y := -1 / 4) ⟨ht.1.le, ht.2.le⟩ (by norm_num [mem_Icc])
  · refine ⟨channelTop_subset_closure (planeVector_mem_closedBox (y := 1 / 4)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by norm_num [mem_Icc])), fun h => h.2 ?_⟩
    exact planeVector_mem_closedBox (y := 1 / 4) ⟨ht.1.le, ht.2.le⟩ (by norm_num [mem_Icc])

/-- Physical arclength on the eight open faces of the perforated channel. -/
def obstacleChannelArclength : Measure V :=
  ∑ inner : Bool, ∑ side : Fin 4,
    (volume.restrict (obstacleChannelFaceInterval inner side)).map
      (obstacleChannelFacePoint inner side)

/-- The outward normals of the four channel faces and the four obstacle
faces. The fluid normal on a hole points into the solid. -/
def obstacleChannelFaceNormal (inner : Bool) (side : Fin 4) : V :=
  if inner then
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1),
      EuclideanSpace.single 1 1, EuclideanSpace.single 1 (-1)] side
  else
    ![EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 (-1), EuclideanSpace.single 1 1] side

/-- The surface normal, defined on all the open faces. -/
def obstacleChannelNormal (x : V) : V :=
  if x 0 = 0 then EuclideanSpace.single 0 (-1)
  else if x 0 = 8 then EuclideanSpace.single 0 1
  else if x 1 = -1 then EuclideanSpace.single 1 (-1)
  else if x 1 = 1 then EuclideanSpace.single 1 1
  else if x 0 = 7 / 4 then EuclideanSpace.single 0 1
  else if x 0 = 9 / 4 then EuclideanSpace.single 0 (-1)
  else if x 1 = -1 / 4 then EuclideanSpace.single 1 1
  else EuclideanSpace.single 1 (-1)

private theorem obstacleChannelNormal_measurable :
    Measurable obstacleChannelNormal := by
  have hm (i : Fin 2) (a : ℝ) : MeasurableSet {x : V | x i = a} :=
    measurableSet_eq_fun (EuclideanSpace.proj i).continuous.measurable measurable_const
  unfold obstacleChannelNormal
  repeat first | apply Measurable.ite | exact hm _ _ | exact measurable_const

private theorem obstacleChannelNormal_norm (x : V) : ‖obstacleChannelNormal x‖ = 1 := by
  unfold obstacleChannelNormal
  split_ifs <;> norm_num [PiLp.norm_single]

set_option maxHeartbeats 1700000 in
-- In each case the remaining coordinate ranges rule out the other faces.
/-- Every open face has its physical incident fluid normal. -/
theorem obstacleChannelNormal_eq_face (inner : Bool) (side : Fin 4) {t : ℝ}
    (ht : t ∈ obstacleChannelFaceInterval inner side) :
    obstacleChannelNormal (obstacleChannelFacePoint inner side t) =
      obstacleChannelFaceNormal inner side := by
  cases inner <;> fin_cases side <;>
    norm_num [obstacleChannelFaceInterval, mem_Ioo] at ht
  all_goals
    norm_num [obstacleChannelFacePoint, obstacleChannelNormal, obstacleChannelFaceNormal,
      planeVector_zero_coord, planeVector_one_coord]
  all_goals
    split_ifs <;> first | rfl | exfalso; linarith [ht.1, ht.2]

private theorem obstacleChannelFaceInterval_measurable (inner : Bool) (side : Fin 4) :
    MeasurableSet (obstacleChannelFaceInterval inner side) := by
  unfold obstacleChannelFaceInterval
  split_ifs <;> exact measurableSet_Ioo

private theorem obstacleChannelArclength_finite : IsFiniteMeasure obstacleChannelArclength := by
  have (inner : Bool) (side : Fin 4) :
      IsFiniteMeasure (volume.restrict (obstacleChannelFaceInterval inner side)) := by
    unfold obstacleChannelFaceInterval
    split_ifs <;> infer_instance
  have (inner : Bool) (side : Fin 4) :
      IsFiniteMeasure ((volume.restrict (obstacleChannelFaceInterval inner side)).map
        (obstacleChannelFacePoint inner side)) :=
    Measure.isFiniteMeasure_map _ _
  unfold obstacleChannelArclength
  infer_instance

private theorem obstacleChannelArclength_ae_frontier :
    ∀ᵐ x ∂obstacleChannelArclength, x ∈ frontier obstacleChannelDomain := by
  simp only [obstacleChannelArclength, ae_finsetSum_measure_iff]
  intro inner _ side _
  apply (ae_map_iff (obstacleChannelFacePoint_continuous inner side).measurable.aemeasurable
    isClosed_frontier.measurableSet).mpr
  filter_upwards [ae_restrict_mem (obstacleChannelFaceInterval_measurable inner side)] with t ht
  exact obstacleChannelFacePoint_mem_frontier inner side ht

/-- The physical Stokes surface of the perforated channel, including
the reversed normal on the square obstacle. -/
def obstacleChannelSurface : StokesSurface obstacleChannel where
  σ := obstacleChannelArclength
  ν := obstacleChannelNormal
  finite := obstacleChannelArclength_finite
  ae_frontier := obstacleChannelArclength_ae_frontier
  normal_measurable := obstacleChannelNormal_measurable.aestronglyMeasurable
  ae_unit_normal := Filter.Eventually.of_forall obstacleChannelNormal_norm

private theorem obstacleChannelFacePoint_injective (inner : Bool) (side : Fin 4) :
    Function.Injective (obstacleChannelFacePoint inner side) := by
  intro a b h
  fin_cases side
  · exact let h' := congrArg (fun x : V => x 1) h
          (planeVector_one_coord ..).symm.trans (h'.trans (planeVector_one_coord ..))
  · exact let h' := congrArg (fun x : V => x 1) h
          (planeVector_one_coord ..).symm.trans (h'.trans (planeVector_one_coord ..))
  · exact let h' := congrArg (fun x : V => x 0) h
          (planeVector_zero_coord ..).symm.trans (h'.trans (planeVector_zero_coord ..))
  · exact let h' := congrArg (fun x : V => x 0) h
          (planeVector_zero_coord ..).symm.trans (h'.trans (planeVector_zero_coord ..))

/-- In particular, every exterior or obstacle corner has zero arclength. -/
theorem obstacleChannelArclength_singleton (x : V) :
    obstacleChannelArclength {x} = 0 := by
  simp only [obstacleChannelArclength, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun inner _ => Finset.sum_eq_zero fun side _ => ?_
  rw [Measure.map_apply (obstacleChannelFacePoint_continuous inner side).measurable
    (measurableSet_singleton x)]
  apply Set.Subsingleton.measure_zero
  intro a ha b hb
  have ha' : obstacleChannelFacePoint inner side a = x := ha
  have hb' : obstacleChannelFacePoint inner side b = x := hb
  exact obstacleChannelFacePoint_injective inner side (ha'.trans hb'.symm)

set_option maxHeartbeats 1000000 in
-- The outlet comparison is an equality of physical edge coordinates.
/-- The natural outlet is exactly the open right exterior face. -/
theorem obstacleChannelFacePoint_mem_outlet (inner : Bool) (side : Fin 4) {t : ℝ}
    (ht : t ∈ obstacleChannelFaceInterval inner side) :
    obstacleChannelFacePoint inner side t ∈ obstacleChannelOutlet ↔
      inner = false ∧ side = 1 := by
  cases inner <;> fin_cases side <;>
    norm_num [obstacleChannelFaceInterval, mem_Ioo] at ht
  all_goals
    norm_num [obstacleChannelOutlet, obstacleChannelFacePoint, planeVector_zero_coord,
      planeVector_one_coord, mem_Ioo, ht.1, ht.2]
  all_goals
    intro h
    linarith [ht.2]

/-- The essential and outlet sets are disjoint and exhaust the fluid frontier. -/
theorem obstacleChannel_boundary_partition (peak : ℝ) :
    (obstacleChannelData peak).essentialBoundary ∪ (obstacleChannelData peak).naturalBoundary =
      frontier obstacleChannelDomain ∧
    Disjoint (obstacleChannelData peak).essentialBoundary
      (obstacleChannelData peak).naturalBoundary := by
  have hsub : obstacleChannelOutlet ⊆ frontier obstacleChannelDomain := by
    intro x hx
    have ht : x 1 ∈ obstacleChannelFaceInterval false 1 := hx.2
    have hq := obstacleChannelFacePoint_mem_frontier false 1 ht
    have he : obstacleChannelFacePoint false 1 (x 1) = x := by
      apply PiLp.ext
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simpa [obstacleChannelFacePoint] using hx.1.symm
      · simp [obstacleChannelFacePoint]
    rwa [he] at hq
  exact ⟨sdiff_union_of_subset hsub, disjoint_sdiff_left⟩

/-- The outlet carries the length of its exterior edge. -/
theorem obstacleChannelArclength_outlet :
    obstacleChannelArclength obstacleChannelOutlet = 2 := by
  have hm : MeasurableSet obstacleChannelOutlet :=
    (measurableSet_eq_fun (EuclideanSpace.proj 0).continuous.measurable measurable_const).inter
      ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioo)
  have hf (inner : Bool) (side : Fin 4) :
      ((volume.restrict (obstacleChannelFaceInterval inner side)).map
        (obstacleChannelFacePoint inner side)) obstacleChannelOutlet =
          if inner = false ∧ side = 1 then 2 else 0 := by
    let f := obstacleChannelFacePoint inner side
    let I := obstacleChannelFaceInterval inner side
    rw [Measure.map_apply (obstacleChannelFacePoint_continuous inner side).measurable hm,
      Measure.restrict_apply ((obstacleChannelFacePoint_continuous inner side).measurable hm)]
    change volume ((f ⁻¹' obstacleChannelOutlet) ∩ I) = _
    by_cases h : inner = false ∧ side = 1
    · have he : (f ⁻¹' obstacleChannelOutlet) ∩ I = I := by
        ext t
        exact ⟨And.right, fun ht => ⟨(obstacleChannelFacePoint_mem_outlet inner side ht).2 h, ht⟩⟩
      rw [he, ite_eq_left h]
      obtain ⟨rfl, rfl⟩ := h
      norm_num [I, obstacleChannelFaceInterval, Real.volume_Ioo]
    · have he : (f ⁻¹' obstacleChannelOutlet) ∩ I = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro t ht
        exact h ((obstacleChannelFacePoint_mem_outlet inner side ht.2).1 ht.1)
      simp [he, h]
  simp [obstacleChannelArclength, hf, Fin.sum_univ_four]

end
end ElmanSilvesterWathen.Chapter10
