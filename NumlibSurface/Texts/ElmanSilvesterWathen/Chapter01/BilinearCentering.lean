/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearCellL2
import Numlib.Analysis.Sobolev.Inequality.FirstOrderSeminorm
import Mathlib.MeasureTheory.Integral.Average

/-!
# Elman, Silvester and Wathen, Chapter 1: Mean-zero derivative fields on the reference square

This module accompanies Chapter 1 of [elman2014finite]. Subtracting a constant linear functional
from a smooth field of linear functionals bounds its reference L² norm by the L² norm of its spatial
derivative.
-/

namespace ElmanSilvesterWathen.Chapter01

open ContinuousLinearMap EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => poissonReferenceSquare
local notation "μS" => volume.restrict (S : Set V)

private theorem referenceSquare_bounded_for_bilinear : Bornology.IsBounded (S : Set V) := by
  rw [poissonReferenceSquare_eq_quadInterior]
  exact isCompact_quadrilateralReferenceCell.isBounded.subset interior_subset

private theorem referenceSquare_smooth_mean_zero_l2_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : V → ℝ}, ContDiff ℝ 1 g →
      (∫ x, g x ∂μS) = 0 →
      eLpNorm g 2 μS ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ g) 2 μS := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
  let T : PoissonRectangle := ⟨0, 2, 2, by norm_num, by norm_num⟩
  have hT : T.cell = S := by
    simp [T, PoissonRectangle.cell, poissonReferenceSquare, PiLp.zero_apply]
  have hsize : T.size = 2 := by simp [T, PoissonRectangle.size]
  specialize hP T
  rw [hsize, hT] at hP
  refine ⟨C * 2, by positivity, fun {g} hg hmean => ?_⟩
  have hgmem : MemSobolev g 1 2 S volume :=
    hg.memSobolev_of_isBounded referenceSquare_bounded_for_bilinear 2
  obtain ⟨w, hw⟩ :=
    (hgmem.memSobolevMultiIndex (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  have hw₀ : (∫ x, fn w x ∂μS) = 0 := (integral_congr_ae hw).trans hmean
  have h0 : eLpNorm g 2 μS = ENNReal.ofReal ‖weakDeriv w 0‖ := by
    rw [← eLpNorm_congr_ae hw, ← weakDeriv_zero, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have h1 : ENNReal.ofReal (gradNorm w) = eLpNorm (fderiv ℝ g) 2 μS := by
    rw [← SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm w,
      ENNReal.ofReal_toReal (memSobolev_fn w).sobolevSeminorm_ne_top, sobolevSeminorm_congr_ae hw,
      ContDiff.sobolevSeminorm_one_eq_eLpNorm_fderiv hg]
  rw [h0, ← h1, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hP w hw₀)

/-- Subtracting a constant linear functional from a smooth field of linear functionals
bounds its reference L² norm by the L² norm of its spatial derivative. -/
theorem referenceSquare_eLpNorm_sub_const_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : V → (V →L[ℝ] ℝ)}, ContDiff ℝ 1 g →
      ∃ L : V →L[ℝ] ℝ,
        eLpNorm (fun x => g x - L) 2 μS ≤
          ENNReal.ofReal C * eLpNorm (fderiv ℝ g) 2 μS := by
  obtain ⟨C, hC, hP⟩ := referenceSquare_smooth_mean_zero_l2_le
  let : IsFiniteMeasure μS :=
    isFiniteMeasure_restrict.mpr referenceSquare_bounded_for_bilinear.measure_lt_top.ne
  refine ⟨C * 2, by positivity, fun {g} hg => ?_⟩
  let e (i : Fin 2) : V := EuclideanSpace.single i 1
  let A (i : Fin 2) : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i)
  let g₀ (i : Fin 2) : V → ℝ := A i ∘ g
  let a (i : Fin 2) : ℝ := average μS (g₀ i)
  let r (i : Fin 2) : V → ℝ := fun x => g₀ i x - a i
  let L : V →L[ℝ] ℝ := ∑ i, a i • EuclideanSpace.proj i
  have hL (i : Fin 2) : L (e i) = a i := by
    fin_cases i <;> simp [L, e, Fin.sum_univ_two]
  have hr (i : Fin 2) : ContDiff ℝ 1 (r i) := ((A i).contDiff.comp hg).sub contDiff_const
  have hD (i : Fin 2) :
      eLpNorm (fderiv ℝ (r i)) 2 μS ≤ eLpNorm (fderiv ℝ g) 2 μS := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fderiv ℝ g) (c := 1)
      ((hr i).continuous_fderiv one_ne_zero).aestronglyMeasurable ?_ 2).trans_eq ?_
    · filter_upwards with x
      have hder : fderiv ℝ (r i) x = (A i).comp (fderiv ℝ g x) := by
        change fderiv ℝ (fun y => g₀ i y - a i) x = _
        rw [fderiv_sub_const]
        exact ((A i).hasFDerivAt.comp x (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
      have hA : ‖A i‖ ≤ 1 := by
        apply (A i).opNorm_le_bound zero_le_one
        intro M
        have he : ‖e i‖ = 1 := by simp [e]
        change ‖M (e i)‖ ≤ _
        simpa only [he, mul_one, one_mul] using M.le_opNorm (e i)
      rw [hder, one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    · rw [ENNReal.ofReal_one, one_mul]
  have hf (i : Fin 2) : eLpNorm (r i) 2 μS ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ g) 2 μS :=
    (hP (hr i) (integral_sub_average μS (g₀ i))).trans (mul_le_mul' le_rfl (hD i))
  have hNorm : eLpNorm (fun x => g x - L) 2 μS ≤
      eLpNorm (fun x => ‖r 0 x‖ + ‖r 1 x‖) 2 μS := by
    refine eLpNorm_mono_ae_real (hg.continuous.sub continuous_const).aestronglyMeasurable ?_
    filter_upwards with x
    have he := (g x - L).norm_le_sum_norm_apply_single
    rw [Fin.sum_univ_two] at he
    change ‖g x - L‖ ≤ ‖(g x - L) (e 0)‖ + ‖(g x - L) (e 1)‖ at he
    simpa only [sub_apply, hL, r, g₀, A, Function.comp_apply,
      ContinuousLinearMap.apply_apply] using he
  refine ⟨L, hNorm.trans ?_⟩
  have hadd := eLpNorm_add_le (f := fun x => ‖r 0 x‖) (g := fun x => ‖r 1 x‖)
    (μ := μS) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change eLpNorm (fun x => ‖r 0 x‖ + ‖r 1 x‖) 2 μS ≤ _ at hadd
  rw [eLpNorm_norm _ (hr 0).continuous.aestronglyMeasurable,
    eLpNorm_norm _ (hr 1).continuous.aestronglyMeasurable] at hadd
  refine hadd.trans ((add_le_add (hf 0) (hf 1)).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add hC.le hC.le, ← mul_two]

end

end ElmanSilvesterWathen.Chapter01
