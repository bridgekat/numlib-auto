/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.Integral.CompactParametricIntegral
import Numlib.Analysis.Fourier.Transform.AffineDilation
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Fourier representation of the radial average

The near-identity half of the Bogovskiĭ construction splits coordinatewise into scalar averages.
Fourier transformation turns each average into a product of two transforms at complementary
dilations of the frequency.
-/

open MeasureTheory Set Function
open scoped ContDiff FourierTransform RealInnerProductSpace

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 2))
local notation "P" => ℝ × V
local notation "I" => Set.Icc (1 : ℝ) 2
private abbrev radialMeasure : Measure P := (volume : Measure ℝ).prod (volume : Measure V)

private def radialPoint (r : ℝ) (x y : V) : V :=
  y + r • (x - y)

private def averageKernel {A : Type*} [RCLike A] (f g : V → A) (x : V) (p : P) : A :=
  p.1 ^ d • (g p.2 * f (radialPoint p.1 x p.2))

/-- Scalar dilation average for the near-identity half of the lift.
In dimension `d + 2` the scalar coefficient is `r ^ d` after the displacement
has been absorbed into the scalar inputs. -/
def bogovskiiRadialAverage {A : Type*} [RCLike A] (f g : V → A) (x : V) : A :=
  ∫ p in I ×ˢ tsupport g, averageKernel f g x p ∂radialMeasure

private theorem continuous_averageKernel {A : Type*} [RCLike A] {f g : V → A}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (uncurry (averageKernel f g)) := by
  unfold uncurry averageKernel radialPoint
  fun_prop

private theorem norm_le_of_radialPoint_mem_closedBall {r : ℝ} {x y : V} {R : ℝ}
    (hr : r ∈ I) (hy : ‖y‖ ≤ R) (hz : ‖radialPoint r x y‖ ≤ R) : ‖x‖ ≤ R := by
  have h0 : 0 < r := zero_lt_one.trans_le hr.1
  have h1 : 0 ≤ r⁻¹ := inv_nonneg.mpr h0.le
  have h2 : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.1)
  have hx : x = (1 - r⁻¹) • y + r⁻¹ • radialPoint r x y := by
    rw [radialPoint, smul_add, smul_smul, inv_mul_cancel₀ h0.ne', one_smul, sub_smul]
    simp only [one_smul]
    abel
  calc
    ‖x‖ = ‖(1 - r⁻¹) • y + r⁻¹ • radialPoint r x y‖ := congrArg norm hx
    _ ≤ (1 - r⁻¹) * ‖y‖ + r⁻¹ * ‖radialPoint r x y‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] using
        norm_add_le ((1 - r⁻¹) • y) (r⁻¹ • radialPoint r x y)
    _ ≤ (1 - r⁻¹) * R + r⁻¹ * R :=
      add_le_add (mul_le_mul_of_nonneg_left hy h2) (mul_le_mul_of_nonneg_left hz h1)
    _ = R := by ring

private theorem averageKernel_eq_zero_outside {A : Type*} [RCLike A] {f g : V → A}
    {R : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall 0 R) (hg : tsupport g ⊆ Metric.closedBall 0 R)
    {x : V} (hx : x ∉ Metric.closedBall 0 R) {p : P} (hp : p.1 ∈ I) :
    averageKernel f g x p = 0 := by
  unfold averageKernel
  by_cases hy : p.2 ∈ tsupport g
  · have harg : radialPoint p.1 x p.2 ∉ tsupport f := by
      intro hz
      apply hx
      exact mem_closedBall_zero_iff.mpr (norm_le_of_radialPoint_mem_closedBall hp
        (mem_closedBall_zero_iff.mp (hg hy)) (mem_closedBall_zero_iff.mp (hf hz)))
    rw [image_eq_zero_of_notMem_tsupport harg, mul_zero, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, smul_zero]

/-- Smooth scalar averages agree with zero outside any common centered closed ball
containing the two supports. -/
theorem bogovskiiRadialAverage_eq_zero_outside {A : Type*} [RCLike A] {f g : V → A}
    {R : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall 0 R) (hg : tsupport g ⊆ Metric.closedBall 0 R)
    {x : V} (hx : x ∉ Metric.closedBall 0 R) :
    bogovskiiRadialAverage f g x = 0 := by
  unfold bogovskiiRadialAverage
  have hm : MeasurableSet (I ×ˢ tsupport g) :=
    measurableSet_Icc.prod (isClosed_tsupport _).measurableSet
  rw [setIntegral_congr_fun hm (g := 0) (fun p hp ↦ averageKernel_eq_zero_outside hf hg hx hp.1)]
  exact integral_zero _ _

/-- Compactly supported inputs give a compactly supported radial average. -/
theorem hasCompactSupport_bogovskiiRadialAverage {A : Type*} [RCLike A] {f g : V → A}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (bogovskiiRadialAverage f g) := by
  obtain ⟨R, hR⟩ := (hf.isBounded.union hg.isBounded).subset_closedBall (0 : V)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
  intro x hx
  by_contra hx'
  exact hx (bogovskiiRadialAverage_eq_zero_outside
    (subset_union_left.trans hR) (subset_union_right.trans hR) hx')

private def averageKernelDerivative {A : Type*} [RCLike A] (f g : V → A)
    (x : V) (p : P) : V →L[ℝ] A :=
  p.1 ^ d • (g p.2 • ((fderiv ℝ f (radialPoint p.1 x p.2)) ∘L (p.1 • ContinuousLinearMap.id ℝ V)))

/-- The scalar dilation average preserves one continuous derivative. -/
theorem contDiff_bogovskiiRadialAverage {A : Type*} [RCLike A] {f g : V → A}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    ContDiff ℝ 1 (bogovskiiRadialAverage f g) := by
  refine contDiff_one_setIntegral_of_isCompact (D := averageKernelDerivative f g)
    (isCompact_Icc.prod hgc)
    (measurableSet_Icc.prod (isClosed_tsupport _).measurableSet)
    (continuous_averageKernel hf.continuous hg) ?_ ?_
  · have hf' := (contDiff_one_iff_fderiv.1 hf).2
    unfold uncurry averageKernelDerivative radialPoint
    fun_prop
  · intro x p _
    have harg : HasFDerivAt (fun z ↦ radialPoint p.1 z p.2)
        (p.1 • ContinuousLinearMap.id ℝ V) x :=
      (((hasFDerivAt_id x).sub_const p.2).const_smul p.1).const_add p.2
    exact (((hf.differentiable one_ne_zero _).hasFDerivAt.comp x harg).const_smul
      (g p.2)).const_smul (p.1 ^ d)

private def fourierKernel (f g : V → ℂ) (ξ : V) (p : V × P) : ℂ :=
  𝐞 (-⟪p.1, ξ⟫) • averageKernel f g p.1 p.2

private theorem integrable_fourierKernel {f g : V → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (ξ : V) :
    Integrable (fourierKernel f g ξ) (volume.prod (radialMeasure.restrict (I ×ˢ tsupport g))) := by
  obtain ⟨R, hR⟩ := (hfc.isBounded.union hgc.isBounded).subset_closedBall (0 : V)
  let B := Metric.closedBall (0 : V) R
  let S := I ×ˢ tsupport g
  let ν := radialMeasure.restrict S
  have hS : MeasurableSet S := measurableSet_Icc.prod (isClosed_tsupport _).measurableSet
  have hcont : Continuous (fourierKernel f g ξ) :=
    (Real.continuous_fourierChar.comp (continuous_inner.comp (continuous_fst.prodMk
      continuous_const)).neg).smul (continuous_averageKernel hf hg)
  have hb : IntegrableOn (fourierKernel f g ξ) (B ×ˢ S) (volume.prod radialMeasure) :=
    hcont.continuousOn.integrableOn_compact
      ((isCompact_closedBall 0 R).prod (isCompact_Icc.prod hgc))
  have hInt : IntegrableOn (fourierKernel f g ξ) (B ×ˢ S) (volume.prod ν) := by
    exact hb.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have ha : ∀ᵐ p ∂volume.prod ν, p ∈ (univ : Set V) ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod hS)).2
      (Filter.Eventually.of_forall fun _ ↦ (ae_restrict_mem hS).mono fun _ hp ↦ ⟨mem_univ _, hp⟩)
  refine hInt.integrable_of_ae_notMem_eq_zero (ha.mono fun p hp hn ↦ ?_)
  have hx : p.1 ∉ B := fun hx ↦ hn ⟨hx, hp.2⟩
  rw [fourierKernel, averageKernel_eq_zero_outside
    (subset_union_left.trans hR) (subset_union_right.trans hR) hx hp.2.1, smul_zero]


/-- Fourier representation of the scalar radial average, with the complementary
frequency of the weight. The radial coefficient cancels all but two of the
Jacobian powers of the scale. -/
theorem fourier_bogovskiiRadialAverage {f g : V → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (ξ : V) :
    𝓕 (bogovskiiRadialAverage f g) ξ =
      ∫ r in I, (r ^ 2)⁻¹ •
        (𝓕 g ((1 - r⁻¹) • ξ) * 𝓕 f (r⁻¹ • ξ)) := by
  let S := I ×ˢ tsupport g
  let ν := radialMeasure.restrict S
  have hInt : Integrable (fourierKernel f g ξ) (volume.prod ν) :=
    integrable_fourierKernel hf hg hfc hgc ξ
  have hProd : ((volume : Measure ℝ).restrict I).prod
      ((volume : Measure V).restrict (tsupport g)) = ν := Measure.prod_restrict _ _
  calc
    _ = ∫ x : V, ∫ p, fourierKernel f g ξ (x, p) ∂ν := by
      rw [Real.fourier_eq]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by
        simp only [bogovskiiRadialAverage, fourierKernel, ν, S, Circle.smul_def, smul_eq_mul,
          integral_const_mul]
    _ = ∫ p, (∫ x : V, fourierKernel f g ξ (x, p)) ∂ν :=
      integral_integral_swap (f := fun x p ↦ fourierKernel f g ξ (x, p)) hInt
    _ = ∫ r in I, ∫ y in tsupport g, ∫ x : V, fourierKernel f g ξ (x, (r, y)) := by
      rw [← hProd, integral_prod _ (hProd.symm ▸ hInt.integral_prod_right)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hpos : 0 < r := zero_lt_one.trans_le hr.1
      have hSlice (y : V) : (∫ x : V, fourierKernel f g ξ (x, (r, y))) =
          (r ^ 2)⁻¹ • ((𝐞 (-⟪y, (1 - r⁻¹) • ξ⟫) • g y) * 𝓕 f (r⁻¹ • ξ)) := by
        calc
          _ = r ^ d • (g y * 𝓕 (fun x ↦ f (y + r • (x - y))) ξ) := by
            rw [Real.fourier_eq, ← integral_const_mul, ← integral_smul]
            apply integral_congr_ae
            exact .of_forall fun x ↦ by
              simp only [fourierKernel, averageKernel, radialPoint, Circle.smul_def, smul_eq_mul,
                mul_left_comm, mul_comm, mul_assoc, Algebra.smul_def]
          _ = _ := by
            rw [Real.fourierIntegral_comp_affine_dilation hpos]
            simp only [finrank_euclideanSpace, Fintype.card_fin]
            rw [mul_smul_comm, ← mul_smul]
            rw [show r ^ d * (r ^ (d + 2))⁻¹ = (r ^ 2)⁻¹ by
              rw [pow_add, mul_inv_rev]
              calc
                _ = (r ^ d * (r ^ d)⁻¹) * (r ^ 2)⁻¹ := by ring
                _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]]
            simp only [Circle.smul_def, Algebra.smul_def]
            ring
      simp_rw [hSlice, integral_smul, integral_mul_const]
      congr 2
      rw [Real.fourier_eq]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]


/-- Complexification commutes with the real scalar radial average. -/
theorem bogovskiiRadialAverage_ofReal (f g : V → ℝ) (x : V) :
    bogovskiiRadialAverage (fun z ↦ (f z : ℂ)) (fun z ↦ (g z : ℂ)) x =
      ((bogovskiiRadialAverage f g x : ℝ) : ℂ) := by
  have hs : tsupport (fun z ↦ (g z : ℂ)) = tsupport g := by
    apply congrArg closure
    ext y
    simp [Function.mem_support]
  simp only [bogovskiiRadialAverage, hs, averageKernel, Complex.real_smul, smul_eq_mul,
    ← Complex.ofReal_mul, integral_complex_ofReal]

end EuclideanSpace
