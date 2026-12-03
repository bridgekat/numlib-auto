/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Homeomorphism
import Numlib.Topology.Degree.Derivative

/-!
# Surjectivity of an injective piecewise linear map
-/

open Bornology Filter Metric Set Topology

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- An injective piecewise linear self-map of a finite-dimensional Euclidean
space is surjective. With a Brouwer degree assignment, the degree at an
invertible piece propagates to all targets because the map is proper. -/
theorem IsPiecewiseLinear.surjective_of_injective_of_degree
    {f : E → E} (hf : IsPiecewiseLinear f) (hi : Function.Injective f)
    (d : BrouwerDegree E) : Function.Surjective f := by
  obtain ⟨S, hS, hsel⟩ := hf.exists_invertible_pieces hi
  let V (A : S) := {x : E | f x = A.val x}
  have hcl (A : S) : IsClosed (V A) := isClosed_eq hf.1 A.val.continuous
  have hcover : (⋃ A : S, V A) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨A, hA, hx⟩ := hsel x
    exact mem_iUnion.mpr ⟨⟨A, hA⟩, hx⟩
  have hdense := dense_iUnion_interior_of_closed hcl hcover
  obtain ⟨a, ha⟩ := hdense.nonempty
  obtain ⟨A, haV⟩ := mem_iUnion.mp ha
  have hA : Function.Injective (A.val : E → E) :=
    ((ContinuousLinearMap.isUnit_iff_bijective).mp (hS A.val A.property)).1
  have hder : HasFDerivAt f A.val a := by
    apply A.val.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds haV] with x hx
    exact (interior_subset hx : x ∈ V A)
  have hIdx : d.index f a ≠ 0 := by
    rw [d.index_eq_det_sign_of_hasFDerivAt isOpen_univ (mem_univ a) hf.1.continuousOn hder hA]
    split <;> norm_num
  intro b
  let p (t : ℝ) := AffineMap.lineMap (f a) b t
  let K := segment ℝ (f a) b
  have hK : IsCompact K := by
    change IsCompact (segment ℝ (f a) b)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hcomp := (isProperMap_iff_isCompact_preimage.mp (hf.isProperMap_of_injective hi)).2 hK
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  let U := ball (0 : E) (R + 1)
  have hO : IsOpen U := isOpen_ball
  have hU : f ⁻¹' K ⊆ U := fun x hx => mem_ball_zero_iff.mpr ((hR x hx).trans_lt (by linarith))
  have haU : a ∈ U := hU (left_mem_segment ℝ (f a) b)
  have hp : Continuous p := by
    change Continuous (fun t : ℝ => AffineMap.lineMap (f a) b t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) :
      f x ≠ p t := by
    intro he
    have hm : x ∈ f ⁻¹' K := by
      change f x ∈ K
      rw [he]
      exact lineMap_mem_segment ℝ (f a) b ht
    exact hx.2 (hO.interior_eq.symm ▸ hU hm)
  have hadm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : BrouwerDegree.Admissible f U (p t) := by
    refine ⟨hO, isBounded_ball, hf.1.continuousOn, ?_⟩
    rintro ⟨x, hx, he⟩
    exact havoid t ht x hx he
  have hIso : BrouwerDegree.IsIsolatingNeighborhood f a U :=
    ⟨by simpa only [p, AffineMap.lineMap_apply_zero] using hadm 0 (by simp), haU,
      fun _ _ he => hi he⟩
  have hEq := d.homotopy_invariance (H := fun v : ℝ × E => f v.2)
    hO isBounded_ball (hf.1.comp continuous_snd).continuousOn hp.continuousOn havoid
    0 (by simp) 1 (by simp)
  have hn : d.value f U (p 1) ≠ 0 := by
    rw [← hEq, show p 0 = f a by simp [p], ← d.index_eq_value hIso]
    exact hIdx
  obtain ⟨x, _, hx⟩ := d.exists_preimage_of_value_ne_zero (hadm 1 (by simp)) hn
  exact ⟨x, by simpa only [p, AffineMap.lineMap_apply_one] using hx⟩
