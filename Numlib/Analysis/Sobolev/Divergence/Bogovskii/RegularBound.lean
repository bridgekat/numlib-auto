/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Divergence.Bogovskii.Smooth
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# L² estimate for the regular radial half of the Bogovskiĭ lift
-/

open MeasureTheory Set Function
open scoped ContDiff ENNReal

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 2))

/-- The regular radial half has a uniform L² derivative bound on a bounded
measurable domain. Hölder's inequality supplies the L¹ norm in the
pointwise estimate. -/
theorem exists_bogovskiiRadial_regular_fderiv_apply_eLpNorm_le {g : V → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) {s : Set V} (hs : MeasurableSet s)
    {R : ℝ} (hR : 0 ≤ R) (hbounded : s ⊆ Metric.closedBall 0 R) (a : V) (j : Fin (d + 2)) :
    ∃ C ≥ 0, ∀ {f : V → ℝ}, Continuous f → HasCompactSupport f → tsupport f ⊆ s →
      eLpNorm (fun x ↦ fderiv ℝ (bogovskiiRadial g f) x a j) 2 (volume.restrict s) ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict s) := by
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨L, hL⟩ :=
    (contDiff_one_iff_fderiv.1 hg).2.bounded_above_of_compact_support (hgc.fderiv ℝ)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let N := (2 ^ (d + 1) * M + 2 ^ (d + 2) * (2 * R) * L) * ‖a‖
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let ν := (volume : Measure V).restrict s
  let m := ν univ
  have hm : m ≠ ⊤ := by
    dsimp only [m, ν]
    rw [Measure.restrict_apply_univ]
    exact ((measure_mono hbounded).trans_lt (isCompact_closedBall 0 R).measure_lt_top).ne
  refine ⟨N * m.toReal, by positivity, fun {f} hf hfc hfs ↦ ?_⟩
  let derivative (x : V) := fderiv ℝ (bogovskiiRadial g f) x a j
  let A := ∫ y : V, ‖f y‖
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  have hd : Continuous derivative := by
    unfold derivative
    have h := (contDiff_one_iff_fderiv.1 (contDiff_bogovskiiRadial hg hf hfc)).2
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (h.clm_apply continuous_const)
  have hr (x : V) (hx : x ∈ s) : ‖derivative x‖ ≤ N * A := by
    have hD (y : V) (hy : y ∈ tsupport f) : ‖x - y‖ ≤ 2 * R := by
      exact (norm_sub_le x y).trans (by
        have h₁ := mem_closedBall_zero_iff.mp (hbounded hx)
        have h₂ := mem_closedBall_zero_iff.mp (hbounded (hfs hy))
        linarith only [h₁, h₂])
    calc
      _ ≤ ‖(fderiv ℝ (bogovskiiRadial g f) x) a‖ := PiLp.norm_apply_le _ j
      _ ≤ ‖fderiv ℝ (bogovskiiRadial g f) x‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((2 ^ (d + 1) * M + 2 ^ (d + 2) * (2 * R) * L) * A) * ‖a‖ :=
        mul_le_mul_of_nonneg_right
          (norm_fderiv_bogovskiiRadial_le hg hf hfc hM hL x hD) (norm_nonneg _)
      _ = _ := by dsimp only [N]; ring
  have hIA : A = ∫ y, ‖f y‖ ∂ν := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hy' ↦ hy (hfs hy')), norm_zero]
  have hA₁ : ENNReal.ofReal A = eLpNorm f 1 ν := by
    rw [hIA, ofReal_integral_norm_eq_lintegral_enorm
      (hf.integrable_of_hasCompactSupport hfc).integrableOn,
      eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  have hCS : eLpNorm f 1 ν ≤ eLpNorm f 2 ν * m ^ (1 / (2 : ℝ)) := by
    simpa only [m, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := ν) (f := f) (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hf.aestronglyMeasurable
  have hm₁ : m ^ (1 / (2 : ℝ)) * m ^ (1 / (2 : ℝ)) = m := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  calc
    _ ≤ eLpNorm (fun _ : V ↦ N * A) 2 ν :=
      eLpNorm_mono_ae hd.aestronglyMeasurable
        ((ae_restrict_mem hs).mono fun x hx ↦ (hr x hx).trans
          (le_of_eq (Real.norm_of_nonneg (mul_nonneg hN hA)).symm))
    _ = ENNReal.ofReal N * eLpNorm f 1 ν * m ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_const' _ (by norm_num) (by norm_num), ← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg hN hA), ENNReal.ofReal_mul hN, hA₁]
      rfl
    _ ≤ ENNReal.ofReal N * (eLpNorm f 2 ν * m ^ (1 / (2 : ℝ))) * m ^ (1 / (2 : ℝ)) :=
      mul_le_mul_left (mul_le_mul_right hCS _) _
    _ = ENNReal.ofReal N * (m ^ (1 / (2 : ℝ)) * m ^ (1 / (2 : ℝ))) * eLpNorm f 2 ν := by
      ac_rfl
    _ = _ := by rw [hm₁, ENNReal.ofReal_mul hN, ENNReal.ofReal_toReal hm]

section Planar

local notation "V₂" => EuclideanSpace ℝ (Fin 2)

/-- For a smooth compactly supported radial weight, the derivative component of the radial lift is
bounded in restricted $L^2$ by the input's restricted $L^2$ norm, with a constant depending on
the bounded measurable support and direction. -/
@[inherit_doc exists_bogovskiiRadial_regular_fderiv_apply_eLpNorm_le]
theorem exists_bogovskiiPlanarRadial_regular_fderiv_apply_eLpNorm_le {g : V₂ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) {s : Set V₂} (hs : MeasurableSet s)
    {R : ℝ} (hR : 0 ≤ R) (hbounded : s ⊆ Metric.closedBall 0 R) (a : V₂) (j : Fin 2) :
    ∃ C ≥ 0, ∀ {f : V₂ → ℝ}, Continuous f → HasCompactSupport f → tsupport f ⊆ s →
      eLpNorm (fun x ↦ fderiv ℝ (bogovskiiPlanarRadial g f) x a j) 2 (volume.restrict s) ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict s) :=
  exists_bogovskiiRadial_regular_fderiv_apply_eLpNorm_le hg hgc hs hR hbounded a j

end Planar

end EuclideanSpace
