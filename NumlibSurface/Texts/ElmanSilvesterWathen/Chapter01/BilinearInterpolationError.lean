/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.SecondOrderChainRule
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearCellCalculus
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearCentering

/-!
# Elman, Silvester and Wathen, Chapter 1: Smooth local Q₁ approximation on bilinear quadrilaterals

After subtracting an exactly reproduced affine function, the map-Hessian term in the second-order
chain rule is bounded by the physical Hessian through reference-square Poincaré. The physical
estimate is first order in cell size. This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open ContinuousLinearMap EuclideanSpace Filter Matrix MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => poissonReferenceSquare
local notation "μS" => volume.restrict (S : Set V)

private theorem ae_mem_refCell :
    ∀ᵐ x ∂μS, x ∈ quadrilateralReferenceCell := by
  rw [volume_restrict_poissonReferenceSquare]
  exact ae_restrict_mem isCompact_quadrilateralReferenceCell.isClosed.measurableSet

private theorem eLpNorm_le_two_terms {E G H : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup G] [NormedAddCommGroup H]
    {μ : Measure V} {f : V → E} {g : V → G} {k : V → H}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * ‖g x‖ + b * ‖k x‖) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal a * eLpNorm g 2 μ + ENNReal.ofReal b * eLpNorm k 2 μ := by
  refine (eLpNorm_mono_ae_real hf.aestronglyMeasurable h).trans ?_
  let g₀ : V → ℝ := a • fun x => ‖g x‖
  let k₀ : V → ℝ := b • fun x => ‖k x‖
  have hsum := eLpNorm_add_le (f := g₀) (g := k₀) (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change eLpNorm (g₀ + k₀) 2 μ ≤ _
  dsimp only [g₀, k₀] at hsum
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_of_nonneg ha,
    Real.enorm_of_nonneg hb, eLpNorm_norm _ hg.aestronglyMeasurable,
    eLpNorm_norm _ hk.aestronglyMeasurable] at hsum
  exact hsum

/-- Centering the physical derivative controls the reference Hessian seminorm by
the L² norm of the pulled-back physical Hessian. -/
theorem bilinearCell_centered_hessian_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Fin 4 → V) {u : V → ℝ}, ContDiff ℝ 2 u →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
        (∀ x ∈ quadrilateralReferenceCell, ‖fderiv ℝ (quadrilateralElementMap v) x‖ ≤ A) →
        (∀ x ∈ quadrilateralReferenceCell,
          ‖iteratedFDeriv ℝ 2 (quadrilateralElementMap v) x‖ ≤ B) →
        ∃ L : V →L[ℝ] ℝ,
          sobolevSeminorm ((u - (L : V → ℝ)) ∘ quadrilateralElementMap v) 2 2 S volume ≤
            ENNReal.ofReal (A ^ 2 + B * C * A) *
              eLpNorm (iteratedFDeriv ℝ 2 u ∘ quadrilateralElementMap v) 2 μS := by
  obtain ⟨C, hC, hP⟩ := referenceSquare_eLpNorm_sub_const_le
  refine ⟨C, hC, fun v {u} hu {A B} hA hB hd hdd => ?_⟩
  let F := quadrilateralElementMap v
  let G := fderiv ℝ u ∘ F
  let H := iteratedFDeriv ℝ 2 u ∘ F
  have hF : ContDiff ℝ 2 F := quadrilateralElementMap_contDiff_order v 2
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by decide)
  have hG : ContDiff ℝ 1 G := hDu.comp (hF.of_le (by decide))
  have hH : Continuous H := (hu.continuous_iteratedFDeriv le_rfl).comp hF.continuous
  have hD : eLpNorm (fderiv ℝ G) 2 μS ≤ ENNReal.ofReal A * eLpNorm H 2 μS := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hG.continuous_fderiv one_ne_zero).aestronglyMeasurable ?_ 2
    filter_upwards [ae_mem_refCell] with x hx
    change ‖fderiv ℝ (fderiv ℝ u ∘ F) x‖ ≤ A * ‖iteratedFDeriv ℝ 2 u (F x)‖
    rw [fderiv_comp x (hDu.differentiable one_ne_zero (F x))
      (hF.differentiable (by decide) x)]
    have hnorm : ‖fderiv ℝ (fderiv ℝ u) (F x)‖ = ‖iteratedFDeriv ℝ 2 u (F x)‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [hnorm, mul_comm A]
      exact mul_le_mul_of_nonneg_left (hd x hx) (norm_nonneg _))
  obtain ⟨L, hL⟩ := hP hG
  refine ⟨L, ?_⟩
  let w := u - (L : V → ℝ)
  have hw : ContDiff ℝ 2 w := hu.sub L.contDiff
  have hfirst : fderiv ℝ w = fun y => fderiv ℝ u y - L := by
    funext y
    exact ((hu.differentiable (by decide) y).hasFDerivAt.sub L.hasFDerivAt).fderiv
  have hsecond : iteratedFDeriv ℝ 2 w = iteratedFDeriv ℝ 2 u := by
    funext x
    ext z
    simp only [iteratedFDeriv_two_apply, hfirst, fderiv_sub_const]
  have hP' : eLpNorm (fun x => G x - L) 2 μS ≤
      ENNReal.ofReal (C * A) * eLpNorm H 2 μS := by
    rw [ENNReal.ofReal_mul hC.le, mul_assoc]
    exact hL.trans (mul_le_mul' le_rfl hD)
  have hpoint : ∀ᵐ x ∂μS, ‖iteratedFDeriv ℝ 2 (w ∘ F) x‖ ≤
      A ^ 2 * ‖H x‖ + B * ‖G x - L‖ := by
    filter_upwards [ae_mem_refCell] with x hx
    refine (norm_iteratedFDeriv_two_comp_le hw hF x).trans ?_
    rw [hsecond, hfirst]
    have hleft := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hd x hx) 2) (norm_nonneg (H x))
    have hright := mul_le_mul_of_nonneg_left (hdd x hx) (norm_nonneg (G x - L))
    simpa only [mul_comm, H, G, Function.comp_apply] using add_le_add hleft hright
  rw [ContDiff.sobolevSeminorm_eq_eLpNorm_iteratedFDeriv (hw.comp hF)]
  refine (eLpNorm_le_two_terms ((hw.comp hF).continuous_iteratedFDeriv le_rfl)
    hH (hG.continuous.sub continuous_const) (sq_nonneg A) hB hpoint).trans ?_
  calc
    _ ≤ ENNReal.ofReal (A ^ 2) * eLpNorm H 2 μS +
        ENNReal.ofReal B * (ENNReal.ofReal (C * A) * eLpNorm H 2 μS) :=
      add_le_add le_rfl (mul_le_mul' le_rfl hP')
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hB, ← add_mul,
        ← ENNReal.ofReal_add (sq_nonneg A) (by positivity), ← mul_assoc B C A]

/-- Uniform bounds for the bilinear chart at a physical scale $h$. They control
the determinant, the first derivative and its inverse, and the second derivative.
An (O(h)) bound for the second derivative suffices for Q₁ interpolation. -/
structure BilinearCellScaling (v : Fin 4 → V) (h α β γ A B : ℝ) : Prop where
  det_lower : ∀ x ∈ quadrilateralReferenceCell, α * h ^ 2 ≤ |(quadrilateralJacobian v x).det|
  det_upper : ∀ x ∈ quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| ≤ β * h ^ 2
  inv_le : ∀ x ∈ quadrilateralReferenceCell,
    ‖(quadrilateralJacobian v x)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ γ / h
  deriv_le : ∀ x ∈ quadrilateralReferenceCell, ‖fderiv ℝ (quadrilateralElementMap v) x‖ ≤ A * h
  second_le : ∀ x ∈ quadrilateralReferenceCell,
    ‖iteratedFDeriv ℝ 2 (quadrilateralElementMap v) x‖ ≤ B * h

private theorem referenceQ1_error_sub_affine (v : Fin 4 → V) (u : V → ℝ) (L : V →L[ℝ] ℝ) :
    let F := quadrilateralElementMap v
    u ∘ F - poissonReferenceTensor q1Axis (u ∘ F) =
      (u - (L : V → ℝ)) ∘ F - poissonReferenceTensor q1Axis ((u - (L : V → ℝ)) ∘ F) := by
  intro F
  have he : (u - (L : V → ℝ)) ∘ F = u ∘ F - L ∘ F := rfl
  have hi : poissonReferenceTensor q1Axis (L ∘ F) = L ∘ F := by
    simpa only [add_zero] using referenceQ1_reproduces_bilinear_affine v L 0
  rw [he, referenceQ1_sub, hi]
  abel

/-- **Remark 1.20** of [elman2014finite], smooth local bilinear branch.
For fixed chart bounds the gradient error is at most a cell-independent
constant times the scale and the physical Hessian seminorm. -/
theorem poissonBilinearQ1_interpolation_gradient_le {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
      {h : ℝ}, 0 < h → BilinearCellScaling v h α β γ A B →
      ∀ {u : V → ℝ}, ContDiff ℝ 2 u →
        sobolevSeminorm (u - bilinearQ1Interpolate hv u) 1 2 (quadrilateralOpenCell v) volume ≤
          ENNReal.ofReal (C * h) * sobolevSeminorm u 2 2 (quadrilateralOpenCell v) volume := by
  have haxis (i : Fin 2) : q1Axis i ∈ Icc (-1 : ℝ) 1 := by
    fin_cases i <;> norm_num [q1Axis]
  obtain ⟨C₁, hC₁, href⟩ :=
    referenceTensorInterpolation (k := 1) le_rfl q1Axis q1Axis_injective haxis
  obtain ⟨C₂, hC₂, hcenter⟩ := bilinearCell_centered_hessian_le
  let C := Real.sqrt β * γ * C₁ * (A ^ 2 + B * C₂ * A) / Real.sqrt α
  refine ⟨C, by dsimp [C]; positivity, fun {v} hv {h} hh hs {u} hu => ?_⟩
  let F := quadrilateralElementMap v
  let K := quadrilateralOpenCell v
  let uhat := u ∘ F
  let Ihat := poissonReferenceTensor q1Axis uhat
  have hF : ContDiff ℝ 2 F := quadrilateralElementMap_contDiff_order v 2
  obtain ⟨L, hL⟩ := hcenter v hu (mul_nonneg hA hh.le) (mul_nonneg hB hh.le)
    hs.deriv_le hs.second_le
  let w := (u - (L : V → ℝ)) ∘ F
  have hw : ContDiff ℝ 2 w := (hu.sub L.contDiff).comp hF
  have hS : Bornology.IsBounded (S : Set V) := by
    rw [poissonReferenceSquare_eq_quadInterior]
    exact isCompact_quadrilateralReferenceCell.isBounded.subset interior_subset
  have hI := href w (hw.memSobolev_of_isBounded hS 2) hw.continuous.continuousOn
  have hRef : sobolevSeminorm (uhat - Ihat) 1 2 S volume ≤
      ENNReal.ofReal C₁ * sobolevSeminorm w 2 2 S volume := by
    change sobolevSeminorm (uhat - poissonReferenceTensor q1Axis uhat) 1 2 S volume ≤ _
    rw [show uhat - poissonReferenceTensor q1Axis uhat =
      w - poissonReferenceTensor q1Axis w from referenceQ1_error_sub_affine v u L]
    exact hI
  obtain ⟨G, hG, hG_eq⟩ := exists_contDiff_quadrilateralReferenceCoords hv
  let E := u - Ihat ∘ G
  have hE : ContDiff ℝ 1 E :=
    (hu.of_le (by decide)).sub ((referenceQ1_contDiff uhat 1).comp hG)
  have hEeq : E =ᵐ[volume.restrict (K : Set V)] u - bilinearQ1Interpolate hv u := by
    filter_upwards [ae_restrict_mem K.isOpen.measurableSet] with y hy
    change u y - Ihat (G y) = u y - Ihat (quadrilateralReferenceCoords hv y)
    rw [hG_eq (interior_subset hy)]
  have hEref : E ∘ F =ᵐ[μS] uhat - Ihat := by
    filter_upwards [ae_mem_refCell] with x hx
    change u (F x) - Ihat (G (F x)) = u (F x) - Ihat x
    rw [hG_eq ⟨x, hx, rfl⟩, quadrilateralReferenceCoords_leftInvOn hv hx]
  have hPush := bilinearCell_sobolevSeminorm_one_le_pullback hv hE (hF.of_le (by decide))
    (mul_nonneg hβ (sq_nonneg h)) hs.det_upper hs.inv_le
  rw [sobolevSeminorm_congr_ae hEeq, sobolevSeminorm_congr_ae hEref] at hPush
  have hPushCoeff : ENNReal.ofReal (Real.sqrt (β * h ^ 2)) * ENNReal.ofReal (γ / h) =
      ENNReal.ofReal (Real.sqrt β * γ) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_mul hβ, Real.sqrt_sq hh.le]
    congr 1
    field_simp [hh.ne']
  rw [hPushCoeff] at hPush
  have hPull := bilinearCell_eLpNorm_pullback_le hv (hu.continuous_iteratedFDeriv le_rfl)
    hF.continuous (mul_pos hα (sq_pos_of_pos hh)) hs.det_lower
  rw [← ContDiff.sobolevSeminorm_eq_eLpNorm_iteratedFDeriv hu] at hPull
  let Q := (A * h) ^ 2 + (B * h) * C₂ * (A * h)
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt β * γ) * sobolevSeminorm (uhat - Ihat) 1 2 S volume := hPush
    _ ≤ ENNReal.ofReal (Real.sqrt β * γ) * (ENNReal.ofReal C₁ * sobolevSeminorm w 2 2 S volume) :=
      mul_le_mul' le_rfl hRef
    _ ≤ ENNReal.ofReal (Real.sqrt β * γ) * (ENNReal.ofReal C₁ *
          (ENNReal.ofReal Q * (ENNReal.ofReal (Real.sqrt (α * h ^ 2))⁻¹ *
            sobolevSeminorm u 2 2 K volume))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (hL.trans (mul_le_mul' le_rfl hPull)))
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.sqrt_mul hα.le, Real.sqrt_sq hh.le]
      congr 2
      dsimp [C, Q]
      field_simp [hh.ne', (Real.sqrt_pos.2 hα).ne']

/-- The physical local gradient estimate for the restriction of the existing
mapped Q₁ assembly to a bilinear mesh cell. -/
theorem poissonBilinearQ1_assembled_cell_gradient_le {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) (i : I) {h : ℝ},
      0 < h → BilinearCellScaling (M.vertex i) h α β γ A B →
        ∀ {u : V → ℝ}, ContDiff ℝ 2 u →
          sobolevSeminorm (u - M.q1Assembly.interpolate u) 1 2
              (quadrilateralOpenCell (M.vertex i)) volume ≤
            ENNReal.ofReal (C * h) *
              sobolevSeminorm u 2 2 (quadrilateralOpenCell (M.vertex i)) volume := by
  obtain ⟨C, hC, hlocal⟩ := poissonBilinearQ1_interpolation_gradient_le hα hβ hγ hA hB
  refine ⟨C, hC, fun {Ω I} _ M i {h} hh hs {u} hu => ?_⟩
  let K := quadrilateralOpenCell (M.vertex i)
  have he : u - M.q1Assembly.interpolate u =ᵐ[volume.restrict (K : Set V)]
      u - bilinearQ1Interpolate (M.strictConvex i) u := by
    filter_upwards [ae_restrict_mem K.isOpen.measurableSet] with x hx
    have hx' := M.q1Interpolate_eqOn_bilinear i u (interior_subset hx)
    exact congrArg (fun t : ℝ => u x - t) hx'
  rw [sobolevSeminorm_congr_ae he]
  exact hlocal (M.strictConvex i) hh hs hu

end

end ElmanSilvesterWathen.Chapter01
