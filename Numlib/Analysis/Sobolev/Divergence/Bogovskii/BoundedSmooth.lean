/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Divergence.Bogovskii.GradientBound
import Numlib.Analysis.Sobolev.Divergence.Bogovskii.RegularBound

/-!
# L² partial derivative bounds for the compactly supported lift
-/

open MeasureTheory Set Function
open scoped ContDiff ENNReal

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 2))

/-- Every scalar derivative of the lift is uniformly controlled by
the L² datum on a bounded domain. The bound uses the fixed bump and the
domain radius. -/
theorem exists_bogovskii_fderiv_apply_eLpNorm_le {η : V → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {s : Set V} (hs : MeasurableSet s)
    {R : ℝ} (hR : 0 ≤ R) (hbounded : s ⊆ Metric.closedBall 0 R) (a : V) (j : Fin (d + 2)) :
    ∃ C ≥ 0, ∀ {f : V → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ s →
      eLpNorm (fun x ↦ fderiv ℝ (bogovskii η f) x a j) 2 (volume.restrict s) ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict s) := by
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by simp)
  obtain ⟨C₀, hC₀, h₀⟩ :=
    exists_bogovskiiRadial_regular_fderiv_apply_eLpNorm_le hη₁ hηc hs hR hbounded a j
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bogovskiiRadial_fderiv_apply_eLpNorm_le hη hηc hR a j
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, fun {f} hf hfc hfs ↦ ?_⟩
  let ν := (volume : Measure V).restrict s
  let d₀ (x : V) := fderiv ℝ (bogovskiiRadial η f) x a j
  let d₁ (x : V) := fderiv ℝ (bogovskiiRadial f η) x a j
  have he : (fun x ↦ fderiv ℝ (bogovskii η f) x a j) = d₀ - d₁ := by
    funext x
    have hA := (contDiff_bogovskiiRadial hη₁ hf.continuous hfc).differentiable one_ne_zero x
    have hB := (contDiff_bogovskiiRadial hf hη.continuous hηc).differentiable one_ne_zero x
    rw [bogovskii, fderiv_sub hA hB]
    rfl
  have hl : eLpNorm f 2 ν = eLpNorm f 2 volume :=
    eLpNorm_restrict_eq_of_support_subset hf.continuous.aestronglyMeasurable
      (subset_closure.trans hfs)
  have hd₁ : eLpNorm d₁ 2 ν ≤ ENNReal.ofReal C₁ * eLpNorm f 2 ν := by
    rw [hl]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h₁ hf hfc (hfs.trans hbounded))
  rw [he]
  calc
    _ ≤ eLpNorm d₀ 2 ν + eLpNorm d₁ 2 ν := eLpNorm_sub_le (by norm_num)
    _ ≤ ENNReal.ofReal C₀ * eLpNorm f 2 ν + ENNReal.ofReal C₁ * eLpNorm f 2 ν :=
      add_le_add (h₀ hf.continuous hfc hfs) hd₁
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add hC₀ hC₁]

section Planar

local notation "V₂" => EuclideanSpace ℝ (Fin 2)

/-- For a smooth compactly supported bump in a measurable bounded set, each derivative component of
the planar Bogovskiĭ lift has an $L^2$ bound controlled by the $L^2$ norm of the input. -/
@[inherit_doc exists_bogovskii_fderiv_apply_eLpNorm_le]
theorem exists_bogovskiiPlanar_fderiv_apply_eLpNorm_le {η : V₂ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {s : Set V₂} (hs : MeasurableSet s)
    {R : ℝ} (hR : 0 ≤ R) (hbounded : s ⊆ Metric.closedBall 0 R) (a : V₂) (j : Fin 2) :
    ∃ C ≥ 0, ∀ {f : V₂ → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ s →
      eLpNorm (fun x ↦ fderiv ℝ (bogovskiiPlanar η f) x a j) 2 (volume.restrict s) ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict s) :=
  exists_bogovskii_fderiv_apply_eLpNorm_le hη hηc hs hR hbounded a j

end Planar

end EuclideanSpace
