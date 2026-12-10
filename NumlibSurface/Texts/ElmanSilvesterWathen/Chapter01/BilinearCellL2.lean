/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Inequality.SmoothSeminorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.MappedQuadrilateralStiffness

/-!
# Elman, Silvester and Wathen, Chapter 1: Weak seminorms and change of variables on a bilinear cell

This module accompanies Chapter 1 of [elman2014finite]. The open square used for the reference
Sobolev estimates is the interior of the closed quadrilateral reference cell.
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace Filter Matrix MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient

noncomputable section

local notation "V" => FlowSpace 2

/-- The open square used for the reference Sobolev estimates is the interior
of the closed quadrilateral reference cell. -/
theorem poissonReferenceSquare_eq_quadInterior :
    (poissonReferenceSquare : Set V) = interior quadrilateralReferenceCell := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have hs : quadrilateralReferenceSquare = univ.pi (fun _ : Fin 2 => Icc (-1 : ℝ) 1) := by
    ext x
    simp only [Set.mem_pi, mem_univ, true_implies]
    rfl
  change _ = interior (e ⁻¹' quadrilateralReferenceSquare)
  rw [← e.preimage_interior, hs, interior_pi_set (finite_univ : (univ : Set (Fin 2)).Finite)]
  ext x
  simp only [poissonReferenceSquare, mem_rect, mem_preimage, Set.mem_pi, mem_univ, true_implies,
    interior_Icc]
  constructor
  · intro h i
    fin_cases i
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.2.1, h.2.2.2⟩
  · intro h
    exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩

/-- The two descriptions of the reference interior give the same volume measure. -/
theorem volume_restrict_poissonReferenceSquare :
    volume.restrict (poissonReferenceSquare : Set V) = volume.restrict quadrilateralReferenceCell :=
  poissonReferenceSquare_eq_quadInterior ▸ volume_restrict_quadrilateralReferenceInterior

/-- Change of variables for the Lebesgue integral on an actual bilinear quadrilateral. -/
theorem quadrilateralElement_lintegral {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (g : V → ℝ≥0∞) :
    (∫⁻ y in (quadrilateralOpenCell v : Set V), g y) =
      ∫⁻ x in (poissonReferenceSquare : Set V),
        ENNReal.ofReal |(quadrilateralJacobian v x).det| * g (quadrilateralElementMap v x) := by
  rw [volume_restrict_quadrilateralOpenCell hv, volume_restrict_poissonReferenceSquare,
    quadrilateralCell]
  have hd (x : V) (_ : x ∈ quadrilateralReferenceCell) :
      HasFDerivWithinAt (quadrilateralElementMap v)
        (quadrilateralJacobian v x)ᵀ.toEuclideanLin.toContinuousLinearMap
        quadrilateralReferenceCell x :=
    (quadrilateralElementJacobian v x).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    isCompact_quadrilateralReferenceCell.isClosed.measurableSet hd
    (quadrilateralMap_injOn_of_convex_vertices hv)]
  simp only [LinearMap.det_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin, Matrix.det_transpose]

private theorem eLpNorm_two_le_of_lintegral_sq_le {E H : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup H]
    {μ ν : Measure V} {f : V → E} {g : V → H}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    {A : ℝ} (hA : 0 ≤ A)
    (h : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal A * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂ν) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm g 2 ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat]
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hA (by norm_num),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

private theorem ae_mem_poissonReferenceSquare :
    ∀ᵐ x ∂volume.restrict (poissonReferenceSquare : Set V), x ∈ quadrilateralReferenceCell := by
  rw [volume_restrict_poissonReferenceSquare]
  exact ae_restrict_mem isCompact_quadrilateralReferenceCell.isClosed.measurableSet

/-- A uniform lower determinant bound controls the L² norm of the pullback. -/
theorem bilinearCell_eLpNorm_pullback_le {E : Type*} [NormedAddCommGroup E]
    {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
    {g : V → E} (hg : Continuous g) (hF : Continuous (quadrilateralElementMap v))
    {a : ℝ} (ha : 0 < a)
    (hlower : ∀ x ∈ quadrilateralReferenceCell, a ≤ |(quadrilateralJacobian v x).det|) :
    eLpNorm (g ∘ quadrilateralElementMap v) 2
      (volume.restrict (poissonReferenceSquare : Set V)) ≤
      ENNReal.ofReal (Real.sqrt a)⁻¹ * eLpNorm g 2
        (volume.restrict (quadrilateralOpenCell v : Set V)) := by
  rw [← Real.sqrt_inv]
  apply eLpNorm_two_le_of_lintegral_sq_le (hg.comp hF).aestronglyMeasurable
    hg.aestronglyMeasurable (inv_nonneg.mpr ha.le)
  rw [quadrilateralElement_lintegral hv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_poissonReferenceSquare] with x hx
  have hd : (1 : ℝ≥0∞) ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal |(quadrilateralJacobian v x).det| := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_inv_mul₀ ha).2 (hlower x hx))
  change ‖g (quadrilateralElementMap v x)‖ₑ ^ (2 : ℝ) ≤ _
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (zero_le : (0 : ℝ≥0∞) ≤ _) hd

/-- An upper determinant bound controls the physical L² norm by its pullback. -/
theorem bilinearCell_eLpNorm_le_pullback {E : Type*} [NormedAddCommGroup E]
    {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
    {g : V → E} (hg : Continuous g) (hF : Continuous (quadrilateralElementMap v))
    {b : ℝ} (hb : 0 ≤ b)
    (hupper : ∀ x ∈ quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| ≤ b) :
    eLpNorm g 2 (volume.restrict (quadrilateralOpenCell v : Set V)) ≤
      ENNReal.ofReal (Real.sqrt b) * eLpNorm (g ∘ quadrilateralElementMap v) 2
        (volume.restrict (poissonReferenceSquare : Set V)) := by
  apply eLpNorm_two_le_of_lintegral_sq_le hg.aestronglyMeasurable
    (hg.comp hF).aestronglyMeasurable hb
  rw [quadrilateralElement_lintegral hv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_poissonReferenceSquare] with x hx
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hupper x hx)) le_rfl

private theorem eLpNorm_gradient_eq_fderiv {u : V → ℝ}
    (hu : ContDiff ℝ 1 u) (μ : Measure V) :
    eLpNorm (gradient u) 2 μ = eLpNorm (fderiv ℝ u) 2 μ :=
  eLpNorm_congr_norm_ae (continuous_gradient hu).aestronglyMeasurable
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
    (.of_forall fun x => EuclideanSpace.norm_gradient_eq x)

/-- The physical first-order seminorm is controlled by the reference seminorm,
with the square root of an upper determinant bound and the inverse Jacobian bound. -/
theorem bilinearCell_sobolevSeminorm_one_le_pullback {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v)
    {u : V → ℝ} (hu : ContDiff ℝ 1 u) (hF : ContDiff ℝ 1 (quadrilateralElementMap v))
    {b c : ℝ} (hb : 0 ≤ b)
    (hupper : ∀ x ∈ quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| ≤ b)
    (hInv : ∀ x ∈ quadrilateralReferenceCell,
      ‖(quadrilateralJacobian v x)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ c) :
    sobolevSeminorm u 1 2 (quadrilateralOpenCell v) volume ≤
      ENNReal.ofReal (Real.sqrt b) * ENNReal.ofReal c *
        sobolevSeminorm (u ∘ quadrilateralElementMap v) 1 2 poissonReferenceSquare volume := by
  let F := quadrilateralElementMap v
  have hU : ContDiff ℝ 1 (u ∘ F) := hu.comp hF
  have he : eLpNorm (gradient u ∘ F) 2 (volume.restrict (poissonReferenceSquare : Set V)) ≤
      ENNReal.ofReal c *
        eLpNorm (gradient (u ∘ F)) 2 (volume.restrict (poissonReferenceSquare : Set V)) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((continuous_gradient hu).comp hF.continuous).aestronglyMeasurable ?_ 2
    filter_upwards [ae_mem_poissonReferenceSquare] with x hx
    have hi := quadrilateralElement_gradient_inverse v x
      (quadrilateralJacobian_det_ne_zero_of_convex_vertices hv x hx)
      (hu.differentiable one_ne_zero (F x))
    rw [Function.comp_apply, hi]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hInv x hx) (norm_nonneg _))
  rw [ContDiff.sobolevSeminorm_one_eq_eLpNorm_fderiv hu,
    ContDiff.sobolevSeminorm_one_eq_eLpNorm_fderiv hU,
    ← eLpNorm_gradient_eq_fderiv hu, ← eLpNorm_gradient_eq_fderiv hU, mul_assoc]
  exact (bilinearCell_eLpNorm_le_pullback hv (continuous_gradient hu) hF.continuous hb hupper).trans
    (mul_le_mul' le_rfl he)

end

end ElmanSilvesterWathen.Chapter01
