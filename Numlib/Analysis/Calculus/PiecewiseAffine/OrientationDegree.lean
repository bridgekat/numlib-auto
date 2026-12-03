/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Homeomorphism
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Numlib.Topology.Degree.Derivative

/-!
# Coherent orientation of an injective piecewise linear map
-/

open Filter Metric Set Topology

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A proper injection has constant local index along its singleton fibers.
A large ball contains the compact preimage of the target segment. -/
theorem BrouwerDegree.index_eq_of_isProperMap_of_injective (d : BrouwerDegree E)
    {f : E → E} (hProper : IsProperMap f) (hInj : Function.Injective f)
    (a b : E) : d.index f a = d.index f b := by
  let p (t : ℝ) := AffineMap.lineMap (f a) (f b) t
  let K := segment ℝ (f a) (f b)
  have hK : IsCompact K := by
    change IsCompact (segment ℝ (f a) (f b))
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hpre := hProper.isCompact_preimage hK
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hpre.isBounded
  let U := ball (0 : E) (R + 1)
  have hO : IsOpen U := isOpen_ball
  have hU : f ⁻¹' K ⊆ U := fun x hx => mem_ball_zero_iff.mpr ((hR x hx).trans_lt (by linarith))
  have ha : a ∈ U := hU (left_mem_segment ℝ (f a) (f b))
  have hb : b ∈ U := hU (right_mem_segment ℝ (f a) (f b))
  have hp : Continuous p := AffineMap.lineMap_continuous
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) :
      f x ≠ p t := by
    intro he
    have hm : x ∈ f ⁻¹' K := by
      change f x ∈ K
      rw [he]
      exact lineMap_mem_segment ℝ (f a) (f b) ht
    exact hx.2 (hO.interior_eq.symm ▸ hU hm)
  have hadm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : BrouwerDegree.Admissible f U (p t) := by
    refine ⟨hO, isBounded_ball, hProper.continuous.continuousOn, ?_⟩
    rintro ⟨x, hx, he⟩
    exact havoid t ht x hx he
  have hIsoA : BrouwerDegree.IsIsolatingNeighborhood f a U :=
    ⟨by simpa only [p, AffineMap.lineMap_apply_zero] using hadm 0 (by simp), ha,
      fun _ _ he => hInj he⟩
  have hIsoB : BrouwerDegree.IsIsolatingNeighborhood f b U :=
    ⟨by simpa only [p, AffineMap.lineMap_apply_one] using hadm 1 (by simp), hb,
      fun _ _ he => hInj he⟩
  have hEq := d.homotopy_invariance (H := fun v : ℝ × E => f v.2)
    hO isBounded_ball (hProper.continuous.comp continuous_snd).continuousOn hp.continuousOn havoid
    0 (by simp) 1 (by simp)
  rw [d.index_eq_value hIsoA, d.index_eq_value hIsoB]
  simpa only [p, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hEq

/-- All open linear selections of an injective piecewise linear map have
determinants of one nonzero sign, by their common local degree. -/
theorem IsPiecewiseLinear.isCoherentlyOriented_of_injective_of_degree
    {f : E → E} (hf : IsPiecewiseLinear f) (hi : Function.Injective f)
    (d : BrouwerDegree E) : IsCoherentlyOriented f := by
  classical
  obtain ⟨S, hS, hsel⟩ := hf.exists_invertible_pieces hi
  let V (A : S) := {x : E | f x = A.val x}
  have hcl (A : S) : IsClosed (V A) := isClosed_eq hf.1 A.val.continuous
  have hcover : (⋃ A : S, V A) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨A, hA, hx⟩ := hsel x
    exact mem_iUnion.mpr ⟨⟨A, hA⟩, hx⟩
  have hdense := dense_iUnion_interior_of_closed hcl hcover
  let T := S.attach.filter (fun A : S => (interior (V A)).Nonempty)
  let T' := T.image (fun A => A.val.toContinuousAffineMap)
  have hT (x : E) : ∃ A ∈ T, f x = A.val x := by
    have hx := hdense x
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨A, hxA⟩ := mem_iUnion.mp hx
    have hN : (interior (V A)).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, closure_empty] at hxA
      exact hxA
    have hx' := closure_mono (interior_subset : interior (V A) ⊆ V A) hxA
    rw [(hcl A).closure_eq] at hx'
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hN⟩, hx'⟩
  have hSign (A : S) (hA : A ∈ T) :
      d.index f 0 = if 0 < A.val.toLinearMap.det then 1 else -1 := by
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hA).2
    have hder : HasFDerivAt f A.val a := by
      apply A.val.hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [isOpen_interior.mem_nhds ha] with x hx
      exact (interior_subset hx : x ∈ V A)
    have hAinj : Function.Injective (A.val : E → E) :=
      ((ContinuousLinearMap.isUnit_iff_bijective).mp (hS A.val A.property)).1
    rw [d.index_eq_of_isProperMap_of_injective (hf.isProperMap_of_injective hi) hi 0 a]
    exact d.index_eq_det_sign_of_hasFDerivAt isOpen_univ (mem_univ a)
      hf.1.continuousOn hder hAinj
  refine ⟨hf.1, T', fun x => ?_, ?_⟩
  · obtain ⟨A, hA, hh⟩ := hT x
    exact ⟨A.val.toContinuousAffineMap, Finset.mem_image_of_mem _ hA, hh⟩
  · by_cases hpos : d.index f 0 = 1
    · left
      intro p hp
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp
      change 0 < A.val.toLinearMap.det
      by_contra hn
      have h := hSign A hA
      rw [ite_eq_right hn, hpos] at h
      norm_num at h
    · right
      intro p hp
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp
      change A.val.toLinearMap.det < 0
      have h := hSign A hA
      have hn : ¬ 0 < A.val.toLinearMap.det := fun hp =>
        hpos (by simpa only [ite_eq_left hp] using h)
      have hAinj : Function.Injective A.val.toLinearMap :=
        ((ContinuousLinearMap.isUnit_iff_bijective).mp (hS A.val A.property)).1
      have hdet : A.val.toLinearMap.det ≠ 0 := fun hz =>
        (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hAinj)
      exact lt_of_le_of_ne (le_of_not_gt hn) hdet
