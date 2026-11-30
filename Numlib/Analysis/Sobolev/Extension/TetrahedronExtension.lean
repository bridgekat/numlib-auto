/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Extension.AxisBoxExtension

/-!
# Sobolev extension on the reference tetrahedron

In cumulative coordinates the tetrahedron is the ordered part of the unit
box. Three coordinate reflections, with a restriction between the last two,
extend its first-order Sobolev functions to the box.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace EuclideanSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "U" => (axisBox (d := 3) (fun _ => 0) (fun _ => 1))

private theorem coord_cont (i : Fin 3) : Continuous (fun x : V => x i) :=
  (EuclideanSpace.proj i).continuous

private def orderedUnitTetrahedron : Opens V :=
  ⟨{x | x ∈ (U : Set V) ∧ x 0 < x 1 ∧ x 1 < x 2},
    (show Opens V from U).isOpen.inter ((isOpen_lt (coord_cont 0) (coord_cont 1)).inter
      (isOpen_lt (coord_cont 1) (coord_cont 2)))⟩

private def thirdCoordinateLargest : Opens V :=
  ⟨{x | x ∈ (U : Set V) ∧ x 0 < x 2 ∧ x 1 < x 2},
    (show Opens V from U).isOpen.inter ((isOpen_lt (coord_cont 0) (coord_cont 2)).inter
      (isOpen_lt (coord_cont 1) (coord_cont 2)))⟩

private def firstCoordinateBelowMaximum : Opens V :=
  ⟨{x | x ∈ (U : Set V) ∧ x 0 < max (x 1) (x 2)},
    (show Opens V from U).isOpen.inter
      (isOpen_lt (coord_cont 0) ((coord_cont 1).max (coord_cont 2)))⟩

private def firstCoordinateBelowSecond : Opens V :=
  ⟨{x | x ∈ (U : Set V) ∧ x 0 < x 1},
    (show Opens V from U).isOpen.inter (isOpen_lt (coord_cont 0) (coord_cont 1))⟩

private def swapNormal (i j : Fin 3) : V :=
  (Real.sqrt 2)⁻¹ • (EuclideanSpace.single j 1 - EuclideanSpace.single i 1)

private theorem inner_swapNormal (i j : Fin 3) (x : V) :
    inner ℝ x (swapNormal i j) = (Real.sqrt 2)⁻¹ * (x j - x i) := by
  rw [swapNormal, real_inner_smul_right, inner_sub_right, inner_single_right, inner_single_right]
  simp

private theorem norm_swapNormal {i j : Fin 3} (h : i ≠ j) : ‖swapNormal i j‖ = 1 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [norm_eq_sqrt_real_inner, inner_swapNormal, swapNormal]
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, smul_eq_mul, h, Ne.symm h,
    ite_true, ite_false, sub_zero, zero_sub, mul_one, mul_neg, sub_neg_eq_add]
  have he : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) = 1 := by
    field_simp
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [he, Real.sqrt_one]

private theorem reflect_swap_apply {i j : Fin 3} (h : i ≠ j) (x : V) (k : Fin 3) :
    hyperplaneReflection (swapNormal i j) x k =
      if k = i then x j else if k = j then x i else x k := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hc : 2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    field_simp
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hyperplaneReflection_apply_of_norm_eq_one (norm_swapNormal h), inner_swapNormal,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, swapNormal, PiLp.smul_apply,
    PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hi : k = i
  · subst k
    simp only [h, ite_false, ite_true]
    linear_combination (x j - x i) * hc
  · by_cases hj : k = j
    · subst k
      simp only [Ne.symm h, ite_false, ite_true]
      linear_combination -(x j - x i) * hc
    · simp [hi, hj]

private theorem reflect_swap_mem_unit {i j : Fin 3} (h : i ≠ j) (x : V) :
    hyperplaneReflection (swapNormal i j) x ∈ U ↔ x ∈ U := by
  simp only [mem_axisBox, reflect_swap_apply h]
  constructor <;> intro hx k
  · by_cases hi : k = i
    · subst k; simpa [Ne.symm h] using hx j
    · by_cases hj : k = j
      · subst k; simpa using hx i
      · simpa [hi, hj] using hx k
  · by_cases hi : k = i
    · subst k; simpa using hx j
    · by_cases hj : k = j
      · subst k; simpa [Ne.symm h] using hx i
      · simpa [hi, hj] using hx k

private theorem reflect_thirdCoordinateLargest :
    hyperplaneReflection (swapNormal 0 1) '' (thirdCoordinateLargest : Set V) =
      thirdCoordinateLargest := by
  refine (show Function.Involutive (hyperplaneReflection (swapNormal 0 1)) from
    fun x => hyperplaneReflection_hyperplaneReflection _ x).image_eq_of_forall_mem_iff ?_
  intro x
  change (_ ∈ U ∧ _ < _ ∧ _ < _) ↔ (x ∈ U ∧ x 0 < x 2 ∧ x 1 < x 2)
  simp only [reflect_swap_mem_unit (by decide : (0 : Fin 3) ≠ 1),
    reflect_swap_apply (by decide : (0 : Fin 3) ≠ 1)]
  norm_num
  tauto

private theorem reflect_firstCoordinateBelowMaximum :
    hyperplaneReflection (swapNormal 1 2) '' (firstCoordinateBelowMaximum : Set V) =
      firstCoordinateBelowMaximum := by
  refine (show Function.Involutive (hyperplaneReflection (swapNormal 1 2)) from
    fun x => hyperplaneReflection_hyperplaneReflection _ x).image_eq_of_forall_mem_iff ?_
  intro x
  change (_ ∈ U ∧ _ < max _ _) ↔ (x ∈ U ∧ x 0 < max (x 1) (x 2))
  simp only [reflect_swap_mem_unit (by decide : (1 : Fin 3) ≠ 2),
    reflect_swap_apply (by decide : (1 : Fin 3) ≠ 2)]
  norm_num [max_comm]

private theorem reflect_unitBox :
    hyperplaneReflection (swapNormal 0 1) '' (U : Set V) = U :=
  (show Function.Involutive (hyperplaneReflection (swapNormal 0 1)) from
    fun x => hyperplaneReflection_hyperplaneReflection _ x).image_eq_of_forall_mem_iff
      (reflect_swap_mem_unit (by decide : (0 : Fin 3) ≠ 1))

private theorem mem_posHalf_swap (i j : Fin 3) (D : Opens V) (x : V) :
    x ∈ (posHalf (swapNormal i j) D : Set V) ↔ x ∈ D ∧ x i < x j := by
  rw [coe_posHalf, Set.mem_inter_iff]
  change (x ∈ D ∧ 0 < inner ℝ x (swapNormal i j)) ↔ _
  rw [inner_swapNormal]
  have hp : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  rw [mul_pos_iff_of_pos_left hp, sub_pos]

private theorem orderedUnitTetrahedron_extension : IsSobolevExtensionDomainAll 3
    orderedUnitTetrahedron := by
  intro p _
  let A := orderedUnitTetrahedron
  let B := thirdCoordinateLargest
  let C := firstCoordinateBelowMaximum
  let D := firstCoordinateBelowSecond
  have h₁ : (posHalf (swapNormal 0 1) B : Set V) = (fun x : V => x + 0) ⁻¹' (A : Set V) := by
    ext x
    rw [mem_posHalf_swap]
    change ((x ∈ U ∧ x 0 < x 2 ∧ x 1 < x 2) ∧ x 0 < x 1) ↔
      ((x + 0) ∈ U ∧ (x + 0) 0 < (x + 0) 1 ∧ (x + 0) 1 < (x + 0) 2)
    simp only [add_zero]
    exact ⟨fun ⟨⟨hx, _, h₁₂⟩, h₀₁⟩ => ⟨hx, h₀₁, h₁₂⟩,
      fun ⟨hx, h₀₁, h₁₂⟩ => ⟨⟨hx, h₀₁.trans h₁₂, h₁₂⟩, h₀₁⟩⟩
  have h₂ : (posHalf (swapNormal 1 2) C : Set V) = (fun x : V => x + 0) ⁻¹' (B : Set V) := by
    ext x
    rw [mem_posHalf_swap]
    change ((x ∈ U ∧ x 0 < max (x 1) (x 2)) ∧ x 1 < x 2) ↔
      ((x + 0) ∈ U ∧ (x + 0) 0 < (x + 0) 2 ∧ (x + 0) 1 < (x + 0) 2)
    simp only [add_zero]
    exact ⟨fun ⟨⟨hx, h⟩, h₁₂⟩ => by
        rw [max_eq_right h₁₂.le] at h
        exact ⟨hx, h, h₁₂⟩,
      fun ⟨hx, h₀₂, h₁₂⟩ => ⟨⟨hx, h₀₂.trans_le (le_max_right _ _)⟩, h₁₂⟩⟩
  have h₃ : (posHalf (swapNormal 0 1) U : Set V) = (fun x : V => x + 0) ⁻¹' (D : Set V) := by
    ext x
    rw [mem_posHalf_swap]
    change (x ∈ U ∧ x 0 < x 1) ↔ ((x + 0) ∈ U ∧ (x + 0) 0 < (x + 0) 1)
    rw [add_zero]
  obtain ⟨S₁, _, _, hS₁⟩ := SobolevEuclidean.exists_reflectionStep (p := p)
    (norm_swapNormal (by decide : (0 : Fin 3) ≠ 1)) reflect_thirdCoordinateLargest h₁
    (Ω₁ := B) (by simp [B])
  obtain ⟨S₂, _, _, hS₂⟩ := SobolevEuclidean.exists_reflectionStep (p := p)
    (norm_swapNormal (by decide : (1 : Fin 3) ≠ 2)) reflect_firstCoordinateBelowMaximum h₂
    (Ω₁ := C) (by simp [C])
  obtain ⟨S₃, _, _, hS₃⟩ := SobolevEuclidean.exists_reflectionStep (p := p)
    (norm_swapNormal (by decide : (0 : Fin 3) ≠ 1)) reflect_unitBox h₃
    (Ω₁ := U) (by simp)
  have hAB : A ≤ B := by
    rintro x ⟨hx, h₀₁, h₁₂⟩
    exact ⟨hx, h₀₁.trans h₁₂, h₁₂⟩
  have hAD : A ≤ D := by
    rintro x ⟨hx, h₀₁, _⟩
    exact ⟨hx, h₀₁⟩
  have hDC : D ≤ C := by
    rintro x ⟨hx, h⟩
    exact ⟨hx, h.trans_le (le_max_left _ _)⟩
  have hDU : D ≤ U := fun _ hx => hx.1
  let R : SobolevEuclidean 3 1 p C →L[ℝ] SobolevEuclidean 3 1 p D :=
    SobolevMultiIndex.restrictL ℝ _ 1 p volume hDC
  obtain ⟨P, hP⟩ := (isSobolevExtensionDomainAll_axisUnitBox 3 p)
  let S := S₃.comp (R.comp (S₂.comp S₁))
  refine ⟨(P.comp (S.codRestrict ⊤ fun _ => Submodule.mem_top)).comp
    (Submodule.subtypeL ⊤), fun u => ?_⟩
  let w := S₂ (S₁ u.val)
  have hrestrict (X : Opens V) (hle : A ≤ X) :
      volume.restrict (A : Set V) ≤ volume.restrict (X : Set V) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.2 hle) le_rfl
  have hp := (hP ⟨S u.val, Submodule.mem_top⟩).filter_mono
    (ae_mono (hrestrict U (hAD.trans hDU)))
  have h₃' := ((hS₃ (R w)).1).filter_mono (ae_mono (hrestrict D hAD))
  have hr := (SobolevMultiIndex.fn_restrictL hDC w).filter_mono
    (ae_mono (hrestrict D hAD))
  have h₂' := ((hS₂ (S₁ u.val)).1).filter_mono (ae_mono (hrestrict B hAB))
  exact hp.trans (h₃'.trans (hr.trans (h₂'.trans (hS₁ u.val).1)))

/-- The open reference tetrahedron with vertices at the origin and the
three Euclidean coordinate vectors. -/
def referenceTetrahedron : Opens V :=
  ⟨{x | (∀ i, 0 < x i) ∧ x 0 + x 1 + x 2 < 1}, by
    have he : {x : V | (∀ i, 0 < x i) ∧ x 0 + x 1 + x 2 < 1} =
        (⋂ i, {x | 0 < x i}) ∩ {x | x 0 + x 1 + x 2 < 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [he]
    exact (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (coord_cont i))).inter
      (isOpen_lt (((coord_cont 0).add (coord_cont 1)).add (coord_cont 2)) continuous_const)⟩

/-- A point lies in the open reference tetrahedron exactly when every coordinate is positive and the
coordinate sum is less than one. -/
@[simp] theorem mem_referenceTetrahedron {x : V} :
    x ∈ referenceTetrahedron ↔ (∀ i, 0 < x i) ∧ x 0 + x 1 + x 2 < 1 := Iff.rfl

private def tetraDifferencesLinear : V ≃ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 ![x 0, x 1 - x 0, x 2 - x 1]
  invFun y := WithLp.toLp 2 ![y 0, y 0 + y 1, y 0 + y 1 + y 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  map_add' x y := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private def tetraDifferences : V ≃L[ℝ] V := tetraDifferencesLinear.toContinuousLinearEquiv

/-- The reference tetrahedron admits bounded first-order Sobolev extension
for every exponent, by sorting the three cumulative coordinates. -/
theorem isSobolevExtensionDomainAll_referenceTetrahedron :
    IsSobolevExtensionDomainAll 3 referenceTetrahedron := by
  apply orderedUnitTetrahedron_extension.of_preimage_affine tetraDifferences.symm 0
  ext x
  simp only [Set.mem_preimage, add_zero]
  symm
  let y : V := WithLp.toLp 2 ![x 0, x 0 + x 1, x 0 + x 1 + x 2]
  change (y ∈ U ∧ y 0 < y 1 ∧ y 1 < y 2) ↔ (∀ i, 0 < x i) ∧ x 0 + x 1 + x 2 < 1
  rw [mem_axisBox]
  constructor
  · rintro ⟨hy, h₀₁, h₁₂⟩
    change x 0 < x 0 + x 1 at h₀₁
    change x 0 + x 1 < x 0 + x 1 + x 2 at h₁₂
    refine ⟨fun i => ?_, (hy 2).2⟩
    fin_cases i
    · exact (hy 0).1
    · change 0 < x 1
      linarith only [h₀₁]
    · change 0 < x 2
      linarith only [h₁₂]
  · rintro ⟨hx, hsum⟩
    have h₀ := hx 0
    have h₁ := hx 1
    have h₂ := hx 2
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · change 0 < x 0 ∧ x 0 < 1
        constructor <;> linarith only [h₀, h₁, h₂, hsum]
      · change 0 < x 0 + x 1 ∧ x 0 + x 1 < 1
        constructor <;> linarith only [h₀, h₁, h₂, hsum]
      · change 0 < x 0 + x 1 + x 2 ∧ x 0 + x 1 + x 2 < 1
        constructor <;> linarith only [h₀, h₁, h₂, hsum]
    · change x 0 < x 0 + x 1
      linarith only [h₁]
    · change x 0 + x 1 < x 0 + x 1 + x 2
      linarith only [h₂]

/-- The reference tetrahedron is contained in the open unit box. -/
theorem referenceTetrahedron_subset_unitBox :
    (referenceTetrahedron : Set V) ⊆ U := by
  intro x hx
  obtain ⟨h, hsum⟩ := mem_referenceTetrahedron.1 hx
  refine mem_axisBox.2 (fun i => ⟨h i, ?_⟩)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  fin_cases i
  · change x 0 < 1
    linarith only [h₀, h₁, h₂, hsum]
  · change x 1 < 1
    linarith only [h₀, h₁, h₂, hsum]
  · change x 2 < 1
    linarith only [h₀, h₁, h₂, hsum]

/-- The reference tetrahedron is bounded. -/
theorem isBounded_referenceTetrahedron : Bornology.IsBounded (referenceTetrahedron : Set V) :=
  (axisBox_isBounded (d := 3) (fun _ => 0) (fun _ => 1)).subset referenceTetrahedron_subset_unitBox

/-- The reference tetrahedron is convex. -/
theorem convex_referenceTetrahedron : Convex ℝ (referenceTetrahedron : Set V) := by
  intro x hx y hy s t hs ht hst
  rw [show ((s • x + t • y) ∈ (referenceTetrahedron : Set V)) ↔ _ from mem_referenceTetrahedron]
  obtain ⟨hx, hxsum⟩ := mem_referenceTetrahedron.1 hx
  obtain ⟨hy, hysum⟩ := mem_referenceTetrahedron.1 hy
  have hleft : s * (x 0 + x 1 + x 2) + t * (y 0 + y 1 + y 2) < 1 := by
    by_cases h : 0 < s
    · linarith only [hst, mul_lt_mul_of_pos_left hxsum h, mul_le_mul_of_nonneg_left hysum.le ht]
    · have h' : 0 < t := by linarith only [hst, le_of_not_gt h]
      linarith only [hst, mul_le_mul_of_nonneg_left hxsum.le hs, mul_lt_mul_of_pos_left hysum h']
  refine ⟨fun i => ?_, ?_⟩
  · change 0 < s * x i + t * y i
    by_cases h : 0 < s
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg ht (hy i).le)
    · have h' : 0 < t := by linarith only [hst, le_of_not_gt h]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hs (hx i).le) (mul_pos h' (hy i))
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (show (s * x 0 + t * y 0) + (s * x 1 + t * y 1) + (s * x 2 + t * y 2) < 1 by
        linarith only [hleft])

private def tetraBarycenter : V := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ))

/-- The closed tetrahedron is given by the weak barycentric inequalities. -/
theorem mem_closure_referenceTetrahedron_iff {x : V} :
    x ∈ closure (referenceTetrahedron : Set V) ↔ (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ 1 := by
  have hcoord (i : Fin 3) : IsClosed {y : V | 0 ≤ y i} :=
    isClosed_le continuous_const (coord_cont i)
  have hsum : IsClosed {y : V | y 0 + y 1 + y 2 ≤ 1} :=
    isClosed_le (((coord_cont 0).add (coord_cont 1)).add (coord_cont 2)) continuous_const
  constructor
  · intro hx
    refine ⟨fun i => ?_, ?_⟩
    · exact closure_minimal (fun y hy => ((mem_referenceTetrahedron.1 hy).1 i).le) (hcoord i) hx
    · exact closure_minimal (fun y hy => (mem_referenceTetrahedron.1 hy).2.le) hsum hx
  · rintro ⟨hx, hxsum⟩
    let f (t : ℝ) : V := t • x + (1 - t) • tetraBarycenter
    have hf : Continuous f := (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
    have hsub : f '' Ioo (0 : ℝ) 1 ⊆ (referenceTetrahedron : Set V) := by
      rintro y ⟨t, ht, rfl⟩
      refine mem_referenceTetrahedron.2 ⟨fun i => ?_, ?_⟩
      · change 0 < t * x i + (1 - t) * (1 / 4)
        exact add_pos_of_nonneg_of_pos (mul_nonneg ht.1.le (hx i))
          (mul_pos (sub_pos.mpr ht.2) (by norm_num))
      · change (t * x 0 + (1 - t) * (1 / 4)) + (t * x 1 + (1 - t) * (1 / 4)) +
          (t * x 2 + (1 - t) * (1 / 4)) < 1
        nlinarith only [mul_le_mul_of_nonneg_left hxsum ht.1.le, ht.2]
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
    have h := closure_mono hsub (image_closure_subset_closure_image hf (mem_image_of_mem f h1))
    simpa [f] using h

/-- A fixed inscribed closed ball of the reference tetrahedron. -/
theorem closedBall_subset_referenceTetrahedron :
    Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ)) : V) (1 / 16) ⊆
      (referenceTetrahedron : Set V) := by
  intro x hx
  change dist x tetraBarycenter ≤ 1 / 16 at hx
  rw [dist_eq_norm] at hx
  have hi (i : Fin 3) : |x i - 1 / 4| ≤ 1 / 16 := by
    change |(x - tetraBarycenter) i| ≤ _
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p := 2) (x - tetraBarycenter) i).trans hx
  refine mem_referenceTetrahedron.2 ⟨fun i => ?_, ?_⟩
  · linarith only [(abs_le.mp (hi i)).1]
  · linarith only [(abs_le.mp (hi 0)).2, (abs_le.mp (hi 1)).2, (abs_le.mp (hi 2)).2]

end EuclideanSpace
