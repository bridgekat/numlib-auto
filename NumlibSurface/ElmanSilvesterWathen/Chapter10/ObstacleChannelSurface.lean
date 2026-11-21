/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-! # Physical boundary geometry and Gauss–Green on the perforated channel -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval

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

private def channelClosedBox (a b c d : ℝ) : Set V :=
  {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d}

private def channelPlaneEquiv : (ℝ × ℝ) ≃L[ℝ] V :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

private theorem channelPlaneEquiv_eq (z : ℝ × ℝ) :
    channelPlaneEquiv z = planeVector z.1 z.2 := by
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [channelPlaneEquiv]

private theorem channelPlaneEquiv_first :
    channelPlaneEquiv (1, 0) = EuclideanSpace.single 0 1 := by
  rw [channelPlaneEquiv_eq]
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp

private theorem channelPlaneEquiv_second :
    channelPlaneEquiv (0, 1) = EuclideanSpace.single 1 1 := by
  rw [channelPlaneEquiv_eq]
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp

private theorem channelPlaneEquiv_measurePreserving : MeasurePreserving channelPlaneEquiv :=
  (EuclideanSpace.measurePreserving_planeMeasurableEquiv).symm

private theorem channelPlaneEquiv_preimage_box (a b c d : ℝ) :
    channelPlaneEquiv ⁻¹' channelBox a b c d = Ioo a b ×ˢ Ioo c d := by
  ext z
  simp [channelBox, channelPlaneEquiv_eq, planeVector_zero_coord, planeVector_one_coord]

private theorem channelPlaneEquiv_mapsTo_closedBox (a b c d : ℝ) :
    MapsTo channelPlaneEquiv (Icc (a, c) (b, d)) (channelClosedBox a b c d) := by
  intro z hz
  rw [Icc_prod_eq] at hz
  change z.1 ∈ Icc a b ∧ z.2 ∈ Icc c d at hz
  change channelPlaneEquiv z 0 ∈ Icc a b ∧ channelPlaneEquiv z 1 ∈ Icc c d
  rw [channelPlaneEquiv_eq, planeVector_zero_coord, planeVector_one_coord]
  exact hz

private def channelBoxFlux (F : V → V) (a b c d : ℝ) : ℝ :=
  (((∫ x in a..b, F (planeVector x d) 1) - ∫ x in a..b, F (planeVector x c) 1) +
    ∫ y in c..d, F (planeVector b y) 0) - ∫ y in c..d, F (planeVector a y) 0

set_option maxHeartbeats 1600000 in
-- The derivative components are transferred between Euclidean and product coordinates.
private theorem channelBox_integral_div_eq {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (F : V → V) (A : V → V →L[ℝ] V)
    (hf : ContinuousOn F (channelClosedBox a b c d))
    (ha : ContinuousOn A (channelClosedBox a b c d))
    (hD : ∀ x ∈ channelBox a b c d, HasFDerivAt F (A x) x) :
    (∫ x in channelBox a b c d, EuclideanSpace.div F x) = channelBoxFlux F a b c d := by
  let f (i : Fin 2) (z : ℝ × ℝ) : ℝ := F (channelPlaneEquiv z) i
  let D (i : Fin 2) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp ((A (channelPlaneEquiv z)).comp
      channelPlaneEquiv.toContinuousLinearMap)
  have hm (z : ℝ × ℝ) (hz : z ∈ Ioo a b ×ˢ Ioo c d) :
      channelPlaneEquiv z ∈ channelBox a b c d := by
    change z ∈ channelPlaneEquiv ⁻¹' channelBox a b c d
    rwa [channelPlaneEquiv_preimage_box]
  have hcf (i : Fin 2) : ContinuousOn (f i) (Icc (a, c) (b, d)) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn
      (hf.comp channelPlaneEquiv.continuous.continuousOn
        (channelPlaneEquiv_mapsTo_closedBox a b c d))
  have hdf (i : Fin 2) (z : ℝ × ℝ) (hz : z ∈ Ioo a b ×ˢ Ioo c d) :
      HasFDerivAt (f i) (D i z) z := by
    have he := (hD _ (hm z hz)).comp z channelPlaneEquiv.toContinuousLinearMap.hasFDerivAt
    exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp z he
  have hc (i : Fin 2) (e : ℝ × ℝ) : ContinuousOn (fun z => D i z e) (Icc (a, c) (b, d)) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn
      ((ha.comp channelPlaneEquiv.continuous.continuousOn
        (channelPlaneEquiv_mapsTo_closedBox a b c d)).clm_apply continuousOn_const)
  have hI : IntegrableOn (fun z => D 0 z (1, 0) + D 1 z (0, 1)) (Icc (a, c) (b, d)) :=
    ((hc 0 (1, 0)).add (hc 1 (0, 1))).integrableOn_compact isCompact_Icc
  have hbox := MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (f 0) (f 1) (D 0) (D 1) (a, c) (b, d) ⟨hab.le, hcd.le⟩
    (hcf 0) (hcf 1) (hdf 0) (hdf 1) hI
  have hvolume : (Ioo a b ×ˢ Ioo c d) =ᵐ[(volume : Measure (ℝ × ℝ))] Icc (a, c) (b, d) := by
    rw [Icc_prod_eq]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [← channelPlaneEquiv_measurePreserving.setIntegral_preimage_emb
    channelPlaneEquiv.toHomeomorph.measurableEmbedding, channelPlaneEquiv_preimage_box]
  calc
    _ = ∫ z in Ioo a b ×ˢ Ioo c d, D 0 z (1, 0) + D 1 z (0, 1) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro z hz
      simp only [EuclideanSpace.div, Fin.sum_univ_two, D, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, channelPlaneEquiv_first, channelPlaneEquiv_second,
        (hD _ (hm z hz)).fderiv]
      rfl
    _ = _ := by
      rw [setIntegral_congr_set hvolume]
      simpa only [channelBoxFlux, f, channelPlaneEquiv_eq] using hbox

private def channelIntegrationCells (i : Fin 4) : Set V :=
  ![channelBox 0 (7 / 4) (-1) 1, channelBox (7 / 4) (9 / 4) (-1) (-1 / 4),
    channelBox (7 / 4) (9 / 4) (1 / 4) 1, channelBox (9 / 4) 8 (-1) 1] i

private theorem channelBox_measurable (a b c d : ℝ) :
    MeasurableSet (channelBox a b c d) :=
  ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Ioo).inter
    ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioo)

private theorem channelIntegrationCells_measurable (i : Fin 4) :
    MeasurableSet (channelIntegrationCells i) := by
  fin_cases i <;> exact channelBox_measurable _ _ _ _

private theorem channelIntegrationCells_sub (i : Fin 4) :
    channelIntegrationCells i ⊆ obstacleChannelDomain := by
  rw [obstacleChannel_eq_boxes]
  fin_cases i
  · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  · apply Set.Subset.trans (b := channelBottom) _
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
    rintro x ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
  · apply Set.Subset.trans (b := channelTop) _ subset_union_right
    rintro x ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
  · exact subset_union_right.trans subset_union_left

private theorem channelIntegrationCells_disjoint :
    Pairwise (fun i j => Disjoint (channelIntegrationCells i) (channelIntegrationCells j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  fin_cases i <;> fin_cases j <;>
    norm_num [channelIntegrationCells, channelBox, mem_Ioo] at hi hj hij
  all_goals
    obtain ⟨⟨hi₁, hi₂⟩, ⟨hi₃, hi₄⟩⟩ := hi
    obtain ⟨⟨hj₁, hj₂⟩, ⟨hj₃, hj₄⟩⟩ := hj
    linarith

private theorem ae_channelCoord_ne (i : Fin 2) (t : ℝ) :
    ∀ᵐ z : V ∂volume, z i ≠ t := by
  have h : ∀ᵐ w : Fin 2 → ℝ ∂volume, w i ≠ t := by
    rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => volume) from rfl]
    exact Measure.ae_eval_ne (α := fun _ : Fin 2 => ℝ) (fun _ => volume) i t
  exact QuasiMeasurePreserving.ae
    (MeasurePreserving.quasiMeasurePreserving (PiLp.volume_preserving_ofLp (ι := Fin 2))) h

private theorem channelIntegrationCells_ae_union :
    (⋃ i : Fin 4, channelIntegrationCells i) =ᵐ[volume] obstacleChannelDomain := by
  filter_upwards [ae_channelCoord_ne 0 (7 / 4), ae_channelCoord_ne 0 (9 / 4)] with x hl hr
  apply propext
  rw [Set.mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ => channelIntegrationCells_sub i hi, ?_⟩
  rintro ⟨⟨hx, hy⟩, hobs⟩
  by_cases hleft : x 0 < 7 / 4
  · exact ⟨0, ⟨⟨hx.1, hleft⟩, hy⟩⟩
  by_cases hright : 9 / 4 < x 0
  · exact ⟨3, ⟨⟨hright, hx.2⟩, hy⟩⟩
  have hmid : x 0 ∈ Ioo (7 / 4) (9 / 4) :=
    ⟨(le_of_not_gt hleft).lt_of_ne hl.symm, (le_of_not_gt hright).lt_of_ne hr⟩
  by_cases hbot : x 1 < -1 / 4
  · exact ⟨1, ⟨hmid, ⟨hy.1, hbot⟩⟩⟩
  have htop : 1 / 4 < x 1 := by
    by_contra! hh
    exact hobs ⟨⟨hmid.1.le, hmid.2.le⟩, ⟨le_of_not_gt hbot, hh⟩⟩
  exact ⟨2, ⟨hmid, ⟨htop, hy.2⟩⟩⟩

private theorem obstacleChannel_bounded : Bornology.IsBounded obstacleChannelDomain := by
  refine (Metric.isBounded_closedBall.subset
    (EuclideanSpace.rect_subset_closedBall 0 8 (-1) 1)).subset ?_
  intro x hx
  rw [EuclideanSpace.mem_rect]
  exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2.1, hx.1.2.2⟩

private theorem integral_obstacleChannel_eq_sum {g : V → ℝ}
    (hg : IntegrableOn g obstacleChannelDomain volume) :
    (∫ z in obstacleChannelDomain, g z) =
      ∑ i : Fin 4, ∫ z in channelIntegrationCells i, g z := by
  rw [setIntegral_congr_set channelIntegrationCells_ae_union.symm]
  exact integral_iUnion_fintype channelIntegrationCells_measurable
    channelIntegrationCells_disjoint
    (fun i => hg.mono_set (channelIntegrationCells_sub i))

private def channelFaceMeasure (inner : Bool) (side : Fin 4) : Measure V :=
  (volume.restrict (obstacleChannelFaceInterval inner side)).map
    (obstacleChannelFacePoint inner side)

private def channelFaceLimits (inner : Bool) (side : Fin 4) : ℝ × ℝ :=
  if side.val < 2 then
    if inner then (-1 / 4, 1 / 4) else (-1, 1)
  else if inner then (7 / 4, 9 / 4) else (0, 8)

private theorem channelFaceInterval_eq (inner : Bool) (side : Fin 4) :
    obstacleChannelFaceInterval inner side =
      Ioo (channelFaceLimits inner side).1 (channelFaceLimits inner side).2 := by
  unfold obstacleChannelFaceInterval channelFaceLimits
  split_ifs <;> rfl

private theorem channelFaceLimits_le (inner : Bool) (side : Fin 4) :
    (channelFaceLimits inner side).1 ≤ (channelFaceLimits inner side).2 := by
  unfold channelFaceLimits
  split_ifs <;> norm_num

set_option maxHeartbeats 1600000 in
-- Use the same measure support for the continuous trace and the face orientation.
private theorem channelFaceFlux_integral {F : V → V}
    (hF : ContinuousOn F (closure obstacleChannelDomain)) (inner : Bool) (side : Fin 4) :
    Integrable (fun x => ⟪F x, obstacleChannelNormal x⟫_ℝ) (channelFaceMeasure inner side) ∧
    (∫ x, ⟪F x, obstacleChannelNormal x⟫_ℝ ∂channelFaceMeasure inner side) =
      ∫ t in (channelFaceLimits inner side).1..(channelFaceLimits inner side).2,
        ⟪F (obstacleChannelFacePoint inner side t), obstacleChannelFaceNormal inner side⟫_ℝ := by
  let n := obstacleChannelFaceNormal inner side
  let μ := channelFaceMeasure inner side
  let φ := obstacleChannelFacePoint inner side
  have hφ := (obstacleChannelFacePoint_continuous inner side).measurable
  have hsupp : ∀ᵐ x ∂μ, x ∈ closure obstacleChannelDomain ∧ obstacleChannelNormal x = n := by
    change ∀ᵐ x ∂(volume.restrict (obstacleChannelFaceInterval inner side)).map φ,
      x ∈ closure obstacleChannelDomain ∧ obstacleChannelNormal x = n
    apply (ae_map_iff hφ.aemeasurable
      (isClosed_closure.measurableSet.inter
        (measurableSet_eq_fun obstacleChannelNormal_measurable measurable_const))).mpr
    filter_upwards [ae_restrict_mem (obstacleChannelFaceInterval_measurable inner side)] with t ht
    exact ⟨(obstacleChannelFacePoint_mem_frontier inner side ht).1,
      obstacleChannelNormal_eq_face inner side ht⟩
  have hfinite : IsFiniteMeasure (volume.restrict (obstacleChannelFaceInterval inner side)) := by
    rw [channelFaceInterval_eq]
    infer_instance
  have hfμ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hJ : Integrable (fun x => ⟪F x, n⟫_ℝ) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem (hsupp.mono fun _ hx => hx.1)]
    exact (hF.inner continuousOn_const).integrableOn_compact
      obstacleChannel_bounded.isCompact_closure
  have he : (fun x => ⟪F x, obstacleChannelNormal x⟫_ℝ) =ᵐ[μ] fun x => ⟪F x, n⟫_ℝ :=
    hsupp.mono fun x hx => congrArg (fun v => ⟪F x, v⟫_ℝ) hx.2
  refine ⟨hJ.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  change (∫ x, ⟪F x, n⟫_ℝ ∂(volume.restrict (obstacleChannelFaceInterval inner side)).map φ) = _
  rw [integral_map hφ.aemeasurable hJ.aestronglyMeasurable,
    intervalIntegral.integral_of_le (channelFaceLimits_le inner side), channelFaceInterval_eq,
    setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]

set_option maxHeartbeats 1600000 in
-- The finite sum is split into the two boxes with opposite orientations.
private theorem obstacleChannel_boundary_flux_eq {F : V → V}
    (hF : ContinuousOn F (closure obstacleChannelDomain)) :
    (∫ x, ⟪F x, obstacleChannelNormal x⟫_ℝ ∂obstacleChannelArclength) =
      channelBoxFlux F 0 8 (-1) 1 - channelBoxFlux F (7 / 4) (9 / 4) (-1 / 4) (1 / 4) := by
  have hi (inner : Bool) : Integrable (fun x => ⟪F x, obstacleChannelNormal x⟫_ℝ)
      (∑ side : Fin 4, channelFaceMeasure inner side) :=
    integrable_finsetSum_measure.mpr fun side _ => (channelFaceFlux_integral hF inner side).1
  have hs (inner : Bool) :
      (∫ x, ⟪F x, obstacleChannelNormal x⟫_ℝ ∂∑ side : Fin 4, channelFaceMeasure inner side) =
        ∑ side : Fin 4,
          ∫ t in (channelFaceLimits inner side).1..(channelFaceLimits inner side).2,
            ⟪F (obstacleChannelFacePoint inner side t),
              obstacleChannelFaceNormal inner side⟫_ℝ := by
    rw [integral_finsetSum_measure (fun side _ => (channelFaceFlux_integral hF inner side).1)]
    exact Finset.sum_congr rfl fun side _ => (channelFaceFlux_integral hF inner side).2
  change (∫ x, ⟪F x, obstacleChannelNormal x⟫_ℝ
    ∂∑ inner : Bool, ∑ side : Fin 4, channelFaceMeasure inner side) = _
  rw [integral_finsetSum_measure (fun inner _ => hi inner)]
  simp_rw [hs]
  simp [channelBoxFlux, Fin.sum_univ_four, channelFaceLimits, obstacleChannelFacePoint,
    obstacleChannelFaceNormal, EuclideanSpace.inner_single_right, intervalIntegral.integral_neg]
  abel

private theorem channel_split_interval {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a d)) :
    (∫ x in a..d, f x) =
      (∫ x in a..b, f x) + (∫ x in b..c, f x) + (∫ x in c..d, f x) := by
  have h₁ : IntervalIntegrable f volume a b :=
    (hf.mono (Icc_subset_Icc_right (hbc.trans hcd))).intervalIntegrable_of_Icc hab
  have h₂ : IntervalIntegrable f volume b c :=
    (hf.mono (Icc_subset_Icc hab hcd)).intervalIntegrable_of_Icc hbc
  have h₃ : IntervalIntegrable f volume c d :=
    (hf.mono (Icc_subset_Icc_left (hab.trans hbc))).intervalIntegrable_of_Icc hcd
  rw [intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃]

set_option maxHeartbeats 1500000 in
-- Adjacent rectangular subdomains contribute opposite fluxes along their common edges.
private theorem channel_boxFlux_sum {F : V → V}
    (hF : ContinuousOn F (closure obstacleChannelDomain)) :
    channelBoxFlux F 0 (7 / 4) (-1) 1 +
      channelBoxFlux F (7 / 4) (9 / 4) (-1) (-1 / 4) +
      channelBoxFlux F (7 / 4) (9 / 4) (1 / 4) 1 +
      channelBoxFlux F (9 / 4) 8 (-1) 1 =
    channelBoxFlux F 0 8 (-1) 1 - channelBoxFlux F (7 / 4) (9 / 4) (-1 / 4) (1 / 4) := by
  have hcont (f : ℝ → V) (hf : Continuous f) {a b : ℝ}
      (hm : MapsTo f (Icc a b) (closure obstacleChannelDomain)) (i : Fin 2) :
      ContinuousOn (fun t => F (f t) i) (Icc a b) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hF.comp hf.continuousOn hm)
  have hX (v : ℝ) : Continuous (fun t => planeVector t v) := by unfold planeVector; fun_prop
  have hY (u : ℝ) : Continuous (planeVector u) := by unfold planeVector; fun_prop
  have hbottom := hcont _ (hX (-1)) (a := 0) (b := 8)
    (fun _ ht => channelBottom_subset_closure
      (planeVector_mem_closedBox ht (by norm_num [mem_Icc]))) 1
  have htop := hcont _ (hX 1) (a := 0) (b := 8)
    (fun _ ht => channelTop_subset_closure
      (planeVector_mem_closedBox ht (by norm_num [mem_Icc]))) 1
  have hleft := hcont _ (hY (7 / 4)) (a := -1) (b := 1)
    (fun _ ht => channelLeft_subset_closure
      (planeVector_mem_closedBox (by norm_num [mem_Icc]) ht)) 0
  have hright := hcont _ (hY (9 / 4)) (a := -1) (b := 1)
    (fun _ ht => channelRight_subset_closure
      (planeVector_mem_closedBox (by norm_num [mem_Icc]) ht)) 0
  have hB := channel_split_interval (b := (7 / 4 : ℝ)) (c := (9 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hbottom
  have hT := channel_split_interval (b := (7 / 4 : ℝ)) (c := (9 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) htop
  have hL := channel_split_interval (b := (-1 / 4 : ℝ)) (c := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hleft
  have hR := channel_split_interval (b := (-1 / 4 : ℝ)) (c := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hright
  unfold channelBoxFlux
  rw [hB, hT, hL, hR]
  abel

set_option maxHeartbeats 2300000 in
-- The volume formula uses only differentiability inside the fluid rectangles.
/-- Gauss–Green on the perforated channel, with the outward fluid normal
on both boundary components. Fields need regularity only on the fluid region. -/
theorem obstacleChannel_integral_div_eq (F : V → V)
    (hf : ContinuousOn F (closure obstacleChannelDomain))
    (hD : ContDiffOnClosure ℝ 1 F obstacleChannelDomain) :
    (∫ x in obstacleChannelDomain, EuclideanSpace.div F x) =
      ∫ x, ⟪F x, obstacleChannelNormal x⟫_ℝ ∂obstacleChannelArclength := by
  obtain ⟨hC, _, A, hAc, hAe⟩ := contDiffOnClosure_one_iff.mp hD
  have hD' (x : V) (hx : x ∈ obstacleChannelDomain) : HasFDerivAt F (A x) x := by
    rw [hAe hx]
    exact ((hC.differentiableOn one_ne_zero).differentiableAt
      (isOpen_obstacleChannelDomain.mem_nhds hx)).hasFDerivAt
  have hI : IntegrableOn (EuclideanSpace.div F) obstacleChannelDomain := by
    let g (x : V) : ℝ := ∑ j : Fin 2, A x (EuclideanSpace.single j 1) j
    have hg : ContinuousOn g (closure obstacleChannelDomain) := by
      apply continuousOn_finsetSum
      intro j _
      exact (EuclideanSpace.proj j).continuous.comp_continuousOn
        (hAc.clm_apply continuousOn_const)
    have he : EqOn g (EuclideanSpace.div F) obstacleChannelDomain := by
      intro x hx
      simp [g, EuclideanSpace.div, hAe hx]
    exact ((hg.integrableOn_compact obstacleChannel_bounded.isCompact_closure).mono_set
      subset_closure).congr_fun he isOpen_obstacleChannelDomain.measurableSet
  have hbox {a b c d : ℝ} (hab : a < b) (hcd : c < d)
      (hsub : channelBox a b c d ⊆ obstacleChannelDomain) :
      (∫ x in channelBox a b c d, EuclideanSpace.div F x) = channelBoxFlux F a b c d := by
    have hcl : channelClosedBox a b c d ⊆ closure obstacleChannelDomain := by
      change {x : V | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} ⊆ _
      rw [← channelBox_closure hab hcd]
      exact closure_mono hsub
    exact channelBox_integral_div_eq hab hcd F A (hf.mono hcl) (hAc.mono hcl)
      (fun x hx => hD' x (hsub hx))
  have h₀ := hbox (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (-1 : ℝ) < 1)
    (channelIntegrationCells_sub 0)
  have h₁ := hbox (by norm_num : (7 / 4 : ℝ) < 9 / 4) (by norm_num : (-1 : ℝ) < -1 / 4)
    (channelIntegrationCells_sub 1)
  have h₂ := hbox (by norm_num : (7 / 4 : ℝ) < 9 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (channelIntegrationCells_sub 2)
  have h₃ := hbox (by norm_num : (9 / 4 : ℝ) < 8) (by norm_num : (-1 : ℝ) < 1)
    (channelIntegrationCells_sub 3)
  rw [integral_obstacleChannel_eq_sum hI, Fin.sum_univ_four]
  change (∫ x in channelBox 0 (7 / 4) (-1) 1, EuclideanSpace.div F x) +
      (∫ x in channelBox (7 / 4) (9 / 4) (-1) (-1 / 4), EuclideanSpace.div F x) +
      (∫ x in channelBox (7 / 4) (9 / 4) (1 / 4) 1, EuclideanSpace.div F x) +
      (∫ x in channelBox (9 / 4) 8 (-1) 1, EuclideanSpace.div F x) = _
  rw [h₀, h₁, h₂, h₃, channel_boxFlux_sum hf, obstacleChannel_boundary_flux_eq hf]

/-- **Example 10.1.4** of [elman2014finite]. The perforated channel
is a Sobolev boundary domain with the two oriented boundary components. -/
def obstacleChannelBoundaryData : BoundaryData obstacleChannel where
  σ := obstacleChannelArclength
  ν := obstacleChannelNormal
  isBounded := obstacleChannel_bounded
  isFiniteMeasure := obstacleChannelArclength_finite
  measure_compl_frontier := ae_iff.mp obstacleChannelArclength_ae_frontier
  aestronglyMeasurable_ν := obstacleChannelNormal_measurable.aestronglyMeasurable
  ae_norm_ν := Filter.Eventually.of_forall obstacleChannelNormal_norm
  integral_div_eq := obstacleChannel_integral_div_eq

/-- The Sobolev boundary construction preserves the physical arclength
and exterior and obstacle normals. -/
theorem obstacleChannelBoundaryData_surface :
    StokesSurface.ofBoundaryData obstacleChannelBoundaryData = obstacleChannelSurface := rfl

end
end ElmanSilvesterWathen.Chapter10
