/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-!
# Elman, Silvester and Wathen, Chapter 10: Physical boundary geometry and Gauss–Green on the perforated channel

This module accompanies Chapter 10 of [elman2014finite]. The four connected strips around the square
obstacle overlap in the open channel. Thus the physical fluid domain is connected.
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology ContDiff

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

private def channelOuter : Set V := channelBox 0 8 (-1) 1

private def channelHole : Set V := channelClosedBox (7 / 4) (9 / 4) (-1 / 4) (1 / 4)

private theorem channelOuter_open : IsOpen channelOuter :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

private theorem channelHole_closed : IsClosed channelHole :=
  (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)

private theorem channelHole_subset_outer : channelHole ⊆ channelOuter := by
  rintro x ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem channelOuter_segment : HasSegmentProperty channelOuter :=
  (channelBox_convex 0 8 (-1) 1).hasSegmentProperty channelOuter_open
    ⟨planeVector 4 0, by norm_num [channelOuter, channelBox, mem_Ioo,
      planeVector_zero_coord, planeVector_one_coord]⟩

private theorem channel_closure_not_openHole :
    closure obstacleChannelDomain ⊆ (channelBox (7 / 4) (9 / 4) (-1 / 4) (1 / 4))ᶜ := by
  apply closure_minimal _ (((isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)).isClosed_compl)
  rintro x hx ⟨h₀, h₁⟩
  exact hx.2 ⟨Ioo_subset_Icc_self h₀, Ioo_subset_Icc_self h₁⟩

set_option maxHeartbeats 1700000 in
-- The open shift must move away from the hole while staying inside the outer box.
private theorem channel_segment_at_outer (x : V) (hx : x ∈ frontier channelOuter) :
    ∃ U ∈ 𝓝 x, ∃ v : V,
      ∀ z ∈ closure obstacleChannelDomain ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1,
        z + t • v ∈ obstacleChannelDomain := by
  have hxo : x ∉ channelOuter := by
    rw [frontier, channelOuter_open.interior_eq] at hx
    exact hx.2
  have hnh : x ∈ channelHoleᶜ := fun h => hxo (channelHole_subset_outer h)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (channelHole_closed.isOpen_compl.mem_nhds hnh)
  obtain ⟨U, hU, v, hv⟩ := channelOuter_segment x hx
  let s := min 1 (r / (2 * (‖v‖ + 1)))
  have hs : 0 < s := lt_min zero_lt_one (by positivity)
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hs₂ : s * ‖v‖ ≤ r / 2 := by
    have hle : s ≤ r / (2 * (‖v‖ + 1)) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 2 * (‖v‖ + 1) by positivity)).mp hle
    nlinarith [hs.le]
  refine ⟨U ∩ Metric.ball x (r / 2), Filter.inter_mem hU (Metric.ball_mem_nhds _ (half_pos hr)),
    s • v, ?_⟩
  rintro z ⟨hz, hzU, hzB⟩ t ⟨ht, ht₁⟩
  have hsubset : obstacleChannelDomain ⊆ channelOuter := fun _ hy => hy.1
  have hclose : z ∈ closure channelOuter := closure_mono hsubset hz
  have hts : t * s ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos ht hs, (mul_le_of_le_one_right ht.le hs₁).trans_lt ht₁⟩
  refine ⟨?_, ?_⟩
  · rw [smul_smul]
    exact hv z ⟨hclose, hzU⟩ (t * s) hts
  · apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
    calc
      _ ≤ ‖z - x‖ + ‖t • s • v‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := by
        have hzdist : ‖z - x‖ < r / 2 := by rwa [← dist_eq_norm]
        have hvnorm : ‖t • s • v‖ ≤ r / 2 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hs.le]
          exact (mul_le_of_le_one_left (by positivity) ht₁.le).trans hs₂
        exact add_lt_add_of_lt_of_le hzdist hvnorm
      _ = r := by ring

set_option maxHeartbeats 2400000 in
-- Each nearby fluid point can use an active side of the closed obstacle.
private theorem channel_segment_at_hole (x : V) (hx : x ∈ channelHole) :
    ∃ U ∈ 𝓝 x, ∃ v : V,
      ∀ z ∈ closure obstacleChannelDomain ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1,
        z + t • v ∈ obstacleChannelDomain := by
  obtain ⟨⟨hxL, hxR⟩, ⟨hxB, hxT⟩⟩ := hx
  have himp (p : Prop) (W : Set V) (h : p → W ∈ 𝓝 x) :
      {z | p → z ∈ W} ∈ 𝓝 x := by
    by_cases hp : p
    · exact Filter.mem_of_superset (h hp) fun _ hz _ => hz
    · simp [hp]
  let U : Set V := channelBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2) ∩
    {z | 7 / 4 < x 0 → 7 / 4 < z 0} ∩ {z | x 0 < 9 / 4 → z 0 < 9 / 4} ∩
    {z | -1 / 4 < x 1 → -1 / 4 < z 1} ∩ {z | x 1 < 1 / 4 → z 1 < 1 / 4}
  have hU : U ∈ 𝓝 x := by
    have hOpen : IsOpen (channelBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2)) :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
    have hb := hOpen.mem_nhds (show x ∈ channelBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2) from
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hL := himp (7 / 4 < x 0) {z | 7 / 4 < z 0}
      (fun h => (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).mem_nhds h)
    have hR := himp (x 0 < 9 / 4) {z | z 0 < 9 / 4}
      (fun h => (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).mem_nhds h)
    have hB := himp (-1 / 4 < x 1) {z | -1 / 4 < z 1}
      (fun h => (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).mem_nhds h)
    have hT := himp (x 1 < 1 / 4) {z | z 1 < 1 / 4}
      (fun h => (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const).mem_nhds h)
    exact Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hb hL) hR) hB) hT
  let v := x - planeVector 2 0
  refine ⟨U, hU, v, ?_⟩
  rintro z ⟨hz, ⟨⟨⟨⟨⟨hz₀, hz₁⟩, hzL⟩, hzR⟩, hzB⟩, hzT⟩⟩ t ⟨ht, ht₁⟩
  let z' := z + t • v
  have h0 : z' 0 = z 0 + t * (x 0 - 2) := by
    simp [z', v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : z' 1 = z 1 + t * x 1 := by
    simp [z', v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hb0 : (-1 / 4 : ℝ) ≤ t * (x 0 - 2) ∧ t * (x 0 - 2) ≤ 1 / 4 := by
    exact ⟨(show (-1 / 4 : ℝ) ≤ t * (-1 / 4) by linarith).trans
      (mul_le_mul_of_nonneg_left (by linarith) ht.le),
      (mul_le_mul_of_nonneg_left (show x 0 - 2 ≤ 1 / 4 by linarith) ht.le).trans
        (by linarith)⟩
  have hb1 : (-1 / 4 : ℝ) ≤ t * x 1 ∧ t * x 1 ≤ 1 / 4 := by
    exact ⟨(show (-1 / 4 : ℝ) ≤ t * (-1 / 4) by linarith).trans
      (mul_le_mul_of_nonneg_left hxB ht.le),
      (mul_le_mul_of_nonneg_left hxT ht.le).trans (by linarith)⟩
  have hzext := channel_closure_not_openHole hz
  refine ⟨⟨⟨by linarith [h0, hz₀.1, hb0.1], by linarith [h0, hz₀.2, hb0.2]⟩,
    ⟨by linarith [h1, hz₁.1, hb1.1], by linarith [h1, hz₁.2, hb1.2]⟩⟩, ?_⟩
  intro hhole
  by_cases hleft : z 0 ≤ 7 / 4
  · have hxa : x 0 = 7 / 4 := le_antisymm
      (le_of_not_gt fun h => (not_lt_of_ge hleft) (hzL h)) hxL
    rw [hxa] at h0
    linarith [hhole.1.1]
  by_cases hright : 9 / 4 ≤ z 0
  · have hxa : x 0 = 9 / 4 := le_antisymm hxR
      (le_of_not_gt fun h => (not_lt_of_ge hright) (hzR h))
    rw [hxa] at h0
    linarith [hhole.1.2]
  by_cases hbottom : z 1 ≤ -1 / 4
  · have hxa : x 1 = -1 / 4 := le_antisymm
      (le_of_not_gt fun h => (not_lt_of_ge hbottom) (hzB h)) hxB
    rw [hxa] at h1
    linarith [hhole.2.1]
  have htop : 1 / 4 ≤ z 1 := by
    by_contra! h
    exact hzext ⟨⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩, lt_of_not_ge hbottom, h⟩
  have hxa : x 1 = 1 / 4 := le_antisymm hxT
    (le_of_not_gt fun h => (not_lt_of_ge htop) (hzT h))
  rw [hxa] at h1
  linarith [hhole.2.2]

/-- The open channel with a square obstacle has the segment property,
including at the four reentrant corners. -/
theorem obstacleChannel_hasSegmentProperty : HasSegmentProperty obstacleChannelDomain := by
  intro x hx
  rw [frontier, isOpen_obstacleChannelDomain.interior_eq] at hx
  by_cases houter : x ∈ channelOuter
  · exact channel_segment_at_hole x (by_contra fun h => hx.2 ⟨houter, h⟩)
  · have hsubset : obstacleChannelDomain ⊆ channelOuter := fun _ hy => hy.1
    exact channel_segment_at_outer x
      ⟨closure_mono hsubset hx.1, fun h => houter (interior_subset h)⟩

private theorem channelHole_compact : IsCompact channelHole := by
  have he : channelHole = closure (channelBox (7 / 4) (9 / 4) (-1 / 4) (1 / 4)) :=
    (channelBox_closure (by norm_num) (by norm_num)).symm
  have hb : Bornology.IsBounded (channelBox (7 / 4) (9 / 4) (-1 / 4) (1 / 4)) := by
    refine (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall (7 / 4) (9 / 4) (-1 / 4) (1 / 4))).subset ?_
    intro x hx
    rw [EuclideanSpace.mem_rect]
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  rw [he]
  exact hb.isCompact_closure

private theorem obstacleFacePoint_mem_hole (side : Fin 4) {t : ℝ}
    (ht : t ∈ obstacleChannelFaceInterval true side) :
    obstacleChannelFacePoint true side t ∈ channelHole := by
  fin_cases side <;> norm_num [obstacleChannelFaceInterval, mem_Ioo] at ht
  · exact planeVector_mem_closedBox (x := 7 / 4) (by norm_num [mem_Icc])
      ⟨by linarith [ht.1], ht.2.le⟩
  · exact planeVector_mem_closedBox (x := 9 / 4) (by norm_num [mem_Icc])
      ⟨by linarith [ht.1], ht.2.le⟩
  · exact planeVector_mem_closedBox (y := -1 / 4) ⟨ht.1.le, ht.2.le⟩ (by norm_num [mem_Icc])
  · exact planeVector_mem_closedBox (y := 1 / 4) ⟨ht.1.le, ht.2.le⟩ (by norm_num [mem_Icc])

private theorem obstacleFacePoint_notMem_outer (side : Fin 4) (t : ℝ) :
    obstacleChannelFacePoint false side t ∉ channelOuter := by
  fin_cases side <;> norm_num [obstacleChannelFacePoint, channelOuter, channelBox, mem_Ioo,
    planeVector_zero_coord, planeVector_one_coord]

set_option maxHeartbeats 2200000 in
-- Two separated smooth cutoffs give the distinct normals on the two boundary components.
private theorem obstacleChannel_transversal : obstacleChannelBoundaryData.HasTransversalField := by
  obtain ⟨χ, hχ, hχ₁, hχs, _⟩ :=
    channelHole_compact.exists_contDiff_eqOn_one channelOuter_open channelHole_subset_outer
  obtain ⟨r, hr⟩ := obstacleChannel_bounded.closure.subset_closedBall (0 : V)
  let χout : ContDiffBump (0 : V) :=
    ⟨max r 0 + 1, max r 0 + 2, by positivity, by linarith⟩
  let out (x : V) := x - planeVector 4 0
  let inn (x : V) := (4 : ℝ) • (planeVector 2 0 - x)
  let X (x : V) := χout x • ((1 - χ x) • out x + χ x • inn x)
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have ho : ContDiff ℝ 1 out := contDiff_id.sub contDiff_const
  have hbase : ContDiff ℝ 1 (fun x : V => planeVector 2 0 - x) := contDiff_const.sub contDiff_id
  have hi : ContDiff ℝ 1 inn := (contDiff_const (c := (4 : ℝ))).smul hbase
  have hx : ContDiff ℝ 1 X :=
    χout.contDiff.smul (((contDiff_const.sub hχ').smul ho).add (hχ'.smul hi))
  refine ⟨X, hx, χout.hasCompactSupport.smul_right, ?_⟩
  change ∀ᵐ x ∂obstacleChannelArclength, 1 ≤ ⟪X x, obstacleChannelNormal x⟫_ℝ
  simp only [obstacleChannelArclength, ae_finsetSum_measure_iff]
  intro inner _ side _
  apply (ae_map_iff (obstacleChannelFacePoint_continuous inner side).measurable.aemeasurable
    (measurableSet_le measurable_const
      (hx.continuous.measurable.inner obstacleChannelNormal_measurable))).mpr
  filter_upwards [ae_restrict_mem (obstacleChannelFaceInterval_measurable inner side)] with t ht
  let z := obstacleChannelFacePoint inner side t
  have hzcl : z ∈ closure obstacleChannelDomain :=
    (obstacleChannelFacePoint_mem_frontier inner side ht).1
  have ho₁ : χout z = 1 := χout.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by linarith [le_max_left r 0]) (hr hzcl))
  have hχz : χ z = if inner then 1 else 0 := by
    cases inner
    · change χ z = 0
      by_contra hz
      exact obstacleFacePoint_notMem_outer side t (hχs ((subset_tsupport χ) hz))
    · exact hχ₁ (obstacleFacePoint_mem_hole side ht)
  change 1 ≤ ⟪χout z • ((1 - χ z) • out z + χ z • inn z), obstacleChannelNormal z⟫_ℝ
  rw [ho₁, one_smul, hχz, obstacleChannelNormal_eq_face inner side ht]
  cases inner <;> fin_cases side <;>
    norm_num [z, out, inn, obstacleChannelFacePoint, obstacleChannelFaceNormal,
      EuclideanSpace.inner_single_right, real_inner_smul_left, PiLp.smul_apply, PiLp.sub_apply,
      planeVector_zero_coord, planeVector_one_coord]

/-- The physical perforated channel has the Sobolev trace family for
the mixed inflow, wall and natural outlet problem. -/
def obstacleChannelTraceFamily : obstacleChannelBoundaryData.TraceFamily :=
  obstacleChannelBoundaryData.traceFamily obstacleChannel_transversal
    (fun _ _ hp => obstacleChannel_hasSegmentProperty.hasSmoothDensity obstacleChannel_bounded hp)
    (fun _ _ hp =>
      obstacleChannel_hasSegmentProperty.hasUniformSmoothDensity obstacleChannel_bounded hp)

section InletLift

open Filter

/-- The planar velocity obtained by differentiating a scalar stream function. -/
private def streamVelocity (ψ : V → ℝ) (x : V) : V :=
  planeVector (planarPartial 1 ψ x) (-planarPartial 0 ψ x)

private theorem streamVelocity_contDiff {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (streamVelocity ψ) := by
  have hD := hψ.fderiv_right (m := ∞) (by simp)
  have hcomp (i : Fin 2) : ContDiff ℝ ∞ (planarPartial i ψ) :=
    hD.clm_apply contDiff_const
  exact ((hcomp 1).smul contDiff_const).add ((hcomp 0).neg.smul contDiff_const)

private theorem streamVelocity_div {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : V) :
    EuclideanSpace.div (streamVelocity ψ) x = 0 := by
  have hD := (hψ.fderiv_right (m := 1) (by simp)).differentiable (by decide) x
  have hmixed (i j : Fin 2) :
      planarPartial i (planarPartial j ψ) x =
        fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    unfold planarPartial
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  have hh := (hψ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp)
  rw [planarDivergence_eq ((streamVelocity_contDiff hψ).differentiable (by simp) x)]
  simp only [streamVelocity, planeVector_zero_coord, planeVector_one_coord]
  have hneg :
      planarPartial 1 (fun y => -planarPartial 0 ψ y) x =
        -planarPartial 1 (planarPartial 0 ψ) x := by
    change (fderiv ℝ (fun y => -planarPartial 0 ψ y) x) (EuclideanSpace.single 1 1) = _
    rw [fderiv_fun_neg]
    rfl
  rw [hneg, ← sub_eq_add_neg, hmixed, hmixed]
  exact sub_eq_zero.mpr (hh.eq _ _)

private theorem streamVelocity_eventuallyEq {ψ φ : V → ℝ} {x : V}
    (h : ψ =ᶠ[𝓝 x] φ) : streamVelocity ψ =ᶠ[𝓝 x] streamVelocity φ := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [streamVelocity, planarPartial, hy]

private theorem streamVelocity_poiseuille (A : ℝ) :
    streamVelocity (fun x => A * poiseuilleStream x) = fun x => A • poiseuilleVelocity x := by
  have hs : ContDiff ℝ ∞ poiseuilleStream := by unfold poiseuilleStream; fun_prop
  funext x
  have h := (poiseuilleStream_properties univ).1 x (mem_univ x)
  have hpartial (i : Fin 2) : planarPartial i (fun y => A * poiseuilleStream y) x =
      A * planarPartial i poiseuilleStream x := by
    simp [planarPartial, fderiv_const_mul (hs.differentiable (by simp) x) A]
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [streamVelocity, planeVector_zero_coord, hpartial, PiLp.smul_apply, smul_eq_mul]
    rw [h.1]
  · simp only [streamVelocity, planeVector_one_coord, hpartial, PiLp.smul_apply, smul_eq_mul]
    rw [h.2.1, mul_neg]

private theorem closedLiftBox_compact :
    IsCompact (channelClosedBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2)) := by
  have he : channelClosedBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2) =
      closure (channelBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2)) :=
    (channelBox_closure (by norm_num) (by norm_num)).symm
  have hb : Bornology.IsBounded (channelBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2)) :=
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall (3 / 2) (5 / 2) (-1 / 2) (1 / 2))).subset
      (fun x hx => EuclideanSpace.mem_rect.mpr ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩)
  rw [he]
  exact hb.isCompact_closure

set_option maxHeartbeats 1200000 in
-- The two field identities hold locally at the corresponding closed boundary components.
/-- **Example 10.1.4** of [elman2014finite]. A smooth solenoidal lift of
the prescribed inlet and no-slip walls. It vanishes near the obstacle and
equals the channel Poiseuille field near the whole outer boundary. -/
theorem obstacleChannel_smoothInletLift (A : ℝ) :
    ∃ U : V → V, ContDiff ℝ ∞ U ∧ (∀ x, EuclideanSpace.div U x = 0) ∧
      (∀ x ∈ {x : V | x 0 ∈ Icc (7 / 4 : ℝ) (9 / 4) ∧ x 1 ∈ Icc (-1 / 4 : ℝ) (1 / 4)},
        U =ᶠ[𝓝 x] (fun _ => 0)) ∧
      (∀ x ∉ {x : V | x 0 ∈ Ioo (0 : ℝ) 8 ∧ x 1 ∈ Ioo (-1 : ℝ) 1},
        U =ᶠ[𝓝 x] (fun y => A • poiseuilleVelocity y)) ∧
      (∀ x ∈ (obstacleChannelData A).essentialBoundary,
        U x = (obstacleChannelData A).wallVelocity x) := by
  have hsubset : channelClosedBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2) ⊆ channelOuter := by
    rintro x ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨χ, hχ, hχ₁, hχs, _⟩ :=
    closedLiftBox_compact.exists_contDiff_eqOn_one channelOuter_open hsubset
  let ψ (x : V) := A * ((1 - χ x) * poiseuilleStream x)
  let U := streamVelocity ψ
  have hs : ContDiff ℝ ∞ poiseuilleStream := by unfold poiseuilleStream; fun_prop
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul ((contDiff_const.sub hχ).mul hs)
  have hzero (x : V) (hx : x ∈ channelHole) : U =ᶠ[𝓝 x] (fun _ => 0) := by
    have hb : IsOpen (channelBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2)) :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
    have hm : x ∈ channelBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2) :=
      ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
        ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    have he : ψ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hb.mem_nhds hm] with y hy
      have hy' : y ∈ channelClosedBox (3 / 2) (5 / 2) (-1 / 2) (1 / 2) :=
        ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
      simp [ψ, hχ₁ hy']
    have hz : streamVelocity (fun _ : V => (0 : ℝ)) = (fun _ => 0) := by
      funext y
      apply PiLp.ext
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [streamVelocity, planarPartial]
    simpa only [U, hz] using streamVelocity_eventuallyEq he
  have hOut (x : V) (hx : x ∉ channelOuter) :
      U =ᶠ[𝓝 x] (fun y => A • poiseuilleVelocity y) := by
    have hx' : x ∈ (tsupport χ)ᶜ := fun h => hx (hχs h)
    have he : ψ =ᶠ[𝓝 x] (fun y => A * poiseuilleStream y) := by
      filter_upwards [(isClosed_tsupport (f := χ)).isOpen_compl.mem_nhds hx'] with y hy
      have hy₀ : χ y = 0 := by
        by_contra h
        exact hy ((subset_tsupport χ) h)
      simp [ψ, hy₀]
    simpa only [U, streamVelocity_poiseuille] using streamVelocity_eventuallyEq he
  refine ⟨U, streamVelocity_contDiff hψ, streamVelocity_div hψ, hzero, hOut, ?_⟩
  rintro x ⟨hfront, houtlet⟩
  rw [frontier, isOpen_obstacleChannelDomain.interior_eq] at hfront
  have hwall : (obstacleChannelData A).wallVelocity x =
      if x 0 = 0 ∧ x 1 ∈ Icc (-1 : ℝ) 1 then planeVector (A * (1 - x 1 ^ 2)) 0
      else 0 := rfl
  rw [hwall]
  by_cases hout : x ∈ channelOuter
  · have hh : x ∈ channelHole := by_contra fun h => hfront.2 ⟨hout, h⟩
    rw [(hzero x hh).eq_of_nhds]
    simp [ne_of_gt hout.1.1]
  · have hsub : obstacleChannelDomain ⊆ channelOuter := fun _ hy => hy.1
    have hbox : x ∈ closure channelOuter := closure_mono hsub hfront.1
    change x ∈ closure (channelBox 0 8 (-1) 1) at hbox
    rw [channelBox_closure (by norm_num) (by norm_num)] at hbox
    have hbox' : x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (-1 : ℝ) 1 := hbox
    rw [(hOut x hout).eq_of_nhds]
    by_cases hin : x 0 = 0
    · rw [ite_eq_left ⟨hin, hbox'.2⟩]
      ext i
      fin_cases i <;> simp [poiseuilleVelocity, PiLp.smul_apply]
    · rw [ite_eq_right fun h => hin h.1]
      have hy : x 1 = -1 ∨ x 1 = 1 := by
        by_contra h
        push Not at h
        have hy : x 1 ∈ Ioo (-1 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hbox'.2.1 (Ne.symm h.1), lt_of_le_of_ne hbox'.2.2 h.2⟩
        have hx₁ : x 0 ≠ 8 := fun hx => houtlet ⟨hx, hy⟩
        exact hout ⟨⟨lt_of_le_of_ne hbox'.1.1 (Ne.symm hin), lt_of_le_of_ne hbox'.1.2 hx₁⟩, hy⟩
      rcases hy with hy | hy <;> ext i <;> fin_cases i <;>
        norm_num [poiseuilleVelocity, PiLp.smul_apply, hy]

/-- The normal of the natural outlet is the outward horizontal unit vector. -/
theorem obstacleChannelNormal_outlet {x : V} (hx : x ∈ obstacleChannelOutlet) :
    obstacleChannelNormal x = EuclideanSpace.single 0 1 := by
  have ht : x 1 ∈ obstacleChannelFaceInterval false 1 := hx.2
  have he : obstacleChannelFacePoint false 1 (x 1) = x := by
    apply PiLp.ext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa [obstacleChannelFacePoint] using hx.1.symm
    · simp [obstacleChannelFacePoint]
  rw [← he, obstacleChannelNormal_eq_face false 1 ht]
  rfl

/-- The divergence-free inlet extension has zero viscous derivative at the
natural outlet and the exact outward parabolic normal velocity. -/
theorem obstacleChannel_smoothInletLift_outlet (A : ℝ) :
    ∃ U : V → V, ContDiff ℝ ∞ U ∧ (∀ x, EuclideanSpace.div U x = 0) ∧
      (∀ x ∈ (obstacleChannelData A).essentialBoundary,
        U x = (obstacleChannelData A).wallVelocity x) ∧
      ∀ x ∈ obstacleChannelOutlet,
        fderiv ℝ U x (obstacleChannelNormal x) = 0 ∧
          ⟪U x, obstacleChannelNormal x⟫_ℝ = A * (1 - x 1 ^ 2) := by
  obtain ⟨U, hU, hd, _, houter, hw⟩ := obstacleChannel_smoothInletLift A
  refine ⟨U, hU, hd, hw, fun x hx => ?_⟩
  have hOut : x ∉ channelOuter := fun h => h.1.2.ne hx.1
  have he := houter x hOut
  rw [obstacleChannelNormal_outlet hx]
  constructor
  · rw [he.fderiv_eq (𝕜 := ℝ)]
    let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
    let F (t : ℝ) : V := (A * (1 - t ^ 2)) • EuclideanSpace.single 0 1
    have hF : Differentiable ℝ F := by
      dsimp only [F]
      fun_prop
    have hEq : (fun y => A • poiseuilleVelocity y) = F ∘ q := by
      funext y
      apply PiLp.ext
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp [F, q, poiseuilleVelocity, PiLp.smul_apply]
    rw [hEq, fderiv_comp x (hF (q x)) q.differentiableAt, q.fderiv]
    change (fderiv ℝ F (q x)) (q (EuclideanSpace.single 0 1)) = 0
    have hq : q (EuclideanSpace.single 0 1) = 0 := by
      simp [q]
    rw [hq, map_zero]
  · rw [he.eq_of_nhds]
    simp [poiseuilleVelocity, PiLp.smul_apply, EuclideanSpace.inner_single_right]

/-- The inlet lift has physical Sobolev representatives with vanishing weak
divergence and the prescribed mixed-boundary trace. -/
theorem obstacleChannel_sobolevInletLift (A : ℝ) :
    ∃ U : Fin 2 → SobolevEuclidean 2 2 2 obstacleChannel,
      let u := stokesVelocityOfH2 obstacleChannel U
      stokesDivergence obstacleChannel u = 0 ∧
        ∀ i : Fin 2,
          (stokesBoundaryTrace obstacleChannel obstacleChannelTraceFamily
            (obstacleChannelData A).essentialBoundary u i : V → ℝ)
          =ᵐ[obstacleChannelArclength.restrict (obstacleChannelData A).essentialBoundary]
            fun x => (obstacleChannelData A).wallVelocity x i := by
  obtain ⟨F, hF, hdiv, _, _, hwall⟩ := obstacleChannel_smoothInletLift A
  have hFi (i : Fin 2) : ContDiff ℝ ∞ (fun x => F x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  have hU (i : Fin 2) := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 2) (p := 2)
    obstacleChannelBoundaryData.isBounded (hFi i)
  choose U hU using hU
  let u := stokesVelocityOfH2 obstacleChannel U
  have hu (i : Fin 2) : fn (u i) =ᵐ[volume.restrict (obstacleChannel : Set V)] fun x => F x i :=
    hU i
  refine ⟨U, stokesClassicalDivergence obstacleChannel
    (hF.of_le (by simp)).contDiffOn (fun x _ => hdiv x) hu, ?_⟩
  intro i
  rw [stokesBoundaryTrace_apply]
  apply (Chapter01.poissonBoundaryTrace_ae_eq obstacleChannelTraceFamily _ (u i)).trans
  apply Filter.EventuallyEq.trans (ae_restrict_of_ae
    (obstacleChannelTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top
      (u i) _ (hu i) (hFi i).continuous.continuousOn))
  have hm : MeasurableSet (obstacleChannelData A).essentialBoundary := by
    exact isClosed_frontier.measurableSet.diff
      ((isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const).measurableSet.inter
        (measurableSet_Ioo.preimage (EuclideanSpace.proj 1).continuous.measurable))
  filter_upwards [ae_restrict_mem hm] with x hx
  exact congrArg (fun z : V => z i) (hwall x hx)

/-- **Equation (10.7)** of [elman2014finite] on the obstacle channel.
The physical Sobolev lift starts at zero, remains solenoidal, and has
the prescribed ramped trace and actual Sobolev time derivative. -/
theorem obstacleChannel_rampedSobolevInletLift (A : ℝ) :
    ∃ v : StokesVelocity obstacleChannel,
      let u (t : ℝ) := boundaryRamp 5 t • v
      let Γ := (obstacleChannelData A).essentialBoundary
      let tr := stokesBoundaryTrace obstacleChannel obstacleChannelTraceFamily Γ
      u 0 = 0 ∧ ∀ t : ℝ,
        stokesDivergence obstacleChannel (u t) = 0 ∧
        HasDerivAt u ((5 * Real.exp (-5 * t)) • v) t ∧
        ∀ i : Fin 2, (tr (u t) i : V → ℝ) =ᵐ[obstacleChannelArclength.restrict Γ]
          fun x => equation_10_7 (obstacleChannelData A).wallVelocity t x i := by
  obtain ⟨U, hdiv, htr⟩ := obstacleChannel_sobolevInletLift A
  let v := stokesVelocityOfH2 obstacleChannel U
  refine ⟨v, by simp, fun t => ⟨?_, hasDerivAt_rampedLifting v 5 t, ?_⟩⟩
  · rw [map_smul, show stokesDivergence obstacleChannel v = 0 from hdiv, smul_zero]
  · intro i
    rw [map_smul]
    simp only [PiLp.smul_apply]
    apply Filter.EventuallyEq.trans (Lp.coeFn_smul _ _)
    exact (htr i).mono fun x hx => by
      change boundaryRamp 5 t * _ = boundaryRamp 5 t *
        ((obstacleChannelData A).wallVelocity x) i
      exact congrArg (fun a : ℝ => boundaryRamp 5 t * a) hx

end InletLift

section OutletFluxTest

open Filter

private def outletTestProfile (x : V) : ℝ :=
  Real.smoothTransition (x 0 - 7) * (1 - x 1 ^ 2)

private theorem outletTestProfile_contDiff : ContDiff ℝ ∞ outletTestProfile := by
  have h₀ : ContDiff ℝ ∞ (fun x : V => x 0 - 7) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const
  have h₁ : ContDiff ℝ ∞ (fun x : V => 1 - x 1 ^ 2) :=
    contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact (Real.smoothTransition.contDiff.comp h₀).mul h₁

private theorem outletTestProfile_zero_essential {x : V}
    (hx : x ∈ (obstacleChannelData 1).essentialBoundary) : outletTestProfile x = 0 := by
  obtain ⟨hfront, hN⟩ := hx
  rw [frontier, isOpen_obstacleChannelDomain.interior_eq] at hfront
  have hsub : obstacleChannelDomain ⊆ channelOuter := fun _ hy => hy.1
  have hcl := closure_mono hsub hfront.1
  change x ∈ closure (channelBox 0 8 (-1) 1) at hcl
  rw [channelBox_closure (by norm_num) (by norm_num)] at hcl
  have hr (h : x 0 ≤ 7) : outletTestProfile x = 0 := by
    simp [outletTestProfile, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
  by_cases h : x ∈ channelOuter
  · have hh : x ∈ channelHole := by_contra fun hh => hfront.2 ⟨h, hh⟩
    exact hr (hh.1.2.trans (by norm_num))
  · by_cases h₀ : x 0 = 0
    · exact hr (by simp [h₀])
    · have h₁ : x 1 = -1 ∨ x 1 = 1 := by
        by_contra hn
        push Not at hn
        have hy : x 1 ∈ Ioo (-1 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hcl.2.1 (Ne.symm hn.1), lt_of_le_of_ne hcl.2.2 hn.2⟩
        have hr : x 0 ≠ 8 := fun he => hN ⟨he, hy⟩
        exact h ⟨⟨lt_of_le_of_ne hcl.1.1 (Ne.symm h₀), lt_of_le_of_ne hcl.1.2 hr⟩, hy⟩
      rcases h₁ with h₁ | h₁ <;> norm_num [outletTestProfile, h₁]

private def outletTestField (x : V) : V := planeVector (outletTestProfile x) 0

private theorem outletTestField_boundary_integral :
    (∫ x, ⟪outletTestField x, obstacleChannelNormal x⟫_ℝ ∂obstacleChannelArclength) = 4 / 3 := by
  have hc : Continuous outletTestField :=
    (outletTestProfile_contDiff.continuous.smul continuous_const).add
      (continuous_const : Continuous (fun _ : V =>
        (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [obstacleChannel_boundary_flux_eq hc.continuousOn]
  have hz (a : ℝ) (ha : a ≤ 7) (y : ℝ) : outletTestProfile (planeVector a y) = 0 := by
    simp [outletTestProfile, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ha)]
  have ho (y : ℝ) : outletTestProfile (planeVector 8 y) = 1 - y ^ 2 := by
    norm_num [outletTestProfile, Real.smoothTransition.one_of_one_le]
  simp only [channelBoxFlux, outletTestField, planeVector_zero_coord, planeVector_one_coord,
    intervalIntegral.integral_zero, sub_self, zero_add, ho, hz 0 (by norm_num),
    hz (7 / 4) (by norm_num), hz (9 / 4) (by norm_num), sub_zero]
  have hpow : IntervalIntegrable (fun y : ℝ => y ^ 2) volume (-1) 1 :=
    ((continuous_id : Continuous (fun y : ℝ => y)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hpow,
    intervalIntegral.integral_const, integral_pow]
  norm_num

set_option maxHeartbeats 1200000 in
-- The two component traces use separate restricted and full arclength measures.
/-- The homogeneous essential velocity space of the perforated channel
contains a test whose physical outward flux is exactly $4/3$. -/
theorem obstacleChannel_exists_nonzeroOutletFlux :
    ∃ v : (stokesBoundaryTrace obstacleChannel obstacleChannelTraceFamily
      (obstacleChannelData 1).essentialBoundary).ker,
      (∫ x in (obstacleChannel : Set V), stokesDivergence obstacleChannel v x) = 4 / 3 := by
  have hF : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x => outletTestField x i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa only [outletTestField, planeVector_zero_coord] using outletTestProfile_contDiff
    · simpa only [outletTestField, planeVector_one_coord] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : V => (0 : ℝ)))
  have hU (i : Fin 2) := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    obstacleChannelBoundaryData.isBounded (hF i)
  choose u hu using hU
  let v : StokesVelocity obstacleChannel := WithLp.toLp 2 u
  have htr (i : Fin 2) :
      (obstacleChannelTraceFamily.traceL 2 ENNReal.ofNat_ne_top (v i) : V → ℝ)
        =ᵐ[obstacleChannelArclength] fun x => outletTestField x i :=
    obstacleChannelTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top (v i) _
      (hu i) (hF i).continuous.continuousOn
  have hzero :
      stokesBoundaryTrace obstacleChannel obstacleChannelTraceFamily
        (obstacleChannelData 1).essentialBoundary v = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    change stokesBoundaryTrace obstacleChannel obstacleChannelTraceFamily
      (obstacleChannelData 1).essentialBoundary v i = 0
    rw [stokesBoundaryTrace_apply]
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    apply Filter.EventuallyEq.trans
      (Chapter01.poissonBoundaryTrace_ae_eq obstacleChannelTraceFamily _ (v i))
    apply Filter.EventuallyEq.trans (ae_restrict_of_ae (htr i))
    have hm : MeasurableSet (obstacleChannelData 1).essentialBoundary :=
      isClosed_frontier.measurableSet.diff
        ((isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const).measurableSet.inter
          ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioo))
    filter_upwards [ae_restrict_mem hm] with x hx
    simp [outletTestField, outletTestProfile_zero_essential hx, planeVector]
  refine ⟨⟨v, hzero⟩, ?_⟩
  rw [stokesDivergence_integral_eq_flux obstacleChannel obstacleChannelTraceFamily]
  change (∑ i : Fin 2, ∫ x, obstacleChannelNormal x i *
    obstacleChannelTraceFamily.traceL 2 ENNReal.ofNat_ne_top (v i) x ∂obstacleChannelArclength)
    = 4 / 3
  have he (i : Fin 2) :
      (∫ x, obstacleChannelNormal x i *
        obstacleChannelTraceFamily.traceL 2 ENNReal.ofNat_ne_top (v i) x
        ∂obstacleChannelArclength) =
      ∫ x, obstacleChannelNormal x i * outletTestField x i ∂obstacleChannelArclength :=
    integral_congr_ae ((htr i).mono fun x hx => congrArg (obstacleChannelNormal x i * ·) hx)
  simp only [he, Fin.sum_univ_two, outletTestField, planeVector_zero_coord,
    planeVector_one_coord, mul_zero, integral_zero, add_zero]
  rw [← outletTestField_boundary_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [outletTestField, planeVector, real_inner_smul_left,
    EuclideanSpace.inner_single_left, mul_comm]

set_option maxHeartbeats 1200000 in
-- The full boundary flux and weak divergence both use the same mass normalization.
/-- A constant pressure mode cannot annihilate every test with the
physical essential conditions and a natural outlet. -/
theorem obstacleChannel_constantPressure_eq_zero {c : ℝ} :
    letI := obstacleChannelBoundaryData.isFiniteMeasure_volume_restrict
    (∀ v : (stokesBoundaryTrace obstacleChannel obstacleChannelTraceFamily
      (obstacleChannelData 1).essentialBoundary).ker,
      stokesPressureForm obstacleChannel (c • stokesConstantPressure obstacleChannel) v = 0) →
    c = 0 := by
  let _ := obstacleChannelBoundaryData.isFiniteMeasure_volume_restrict
  intro hc
  obtain ⟨v, hv⟩ := obstacleChannel_exists_nonzeroOutletFlux
  apply stokesMixed_constant_pressure_eq_zero obstacleChannel obstacleChannelTraceFamily _ v _ hc
  rw [← stokesDivergence_integral_eq_flux obstacleChannel obstacleChannelTraceFamily, hv]
  norm_num

end OutletFluxTest

end
end ElmanSilvesterWathen.Chapter10
