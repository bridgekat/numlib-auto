/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Divergence.Bogovskii.Smooth
import Numlib.Analysis.Sobolev.Divergence.Bogovskii.RadialL2
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Uniform derivative bounds for the Bogovskiĭ lift
-/

open MeasureTheory Set Function
open scoped ContDiff ENNReal

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 2))
local notation "I" => Set.Icc (1 : ℝ) 2
private abbrev radialMeasure : Measure (ℝ × V) := (volume : Measure ℝ).prod (volume : Measure V)

private theorem hasCompactSupport_ofReal {f : V → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ (f x : ℂ)) :=
  hf.comp_left Complex.ofReal_zero

private theorem lintegral_enorm_ofReal_sq (f : V → ℝ) :
    (∫⁻ x, ‖(f x : ℂ)‖ₑ ^ (2 : ℕ)) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) := by
  simp only [← ofReal_norm, Complex.norm_real]

private theorem exists_bogovskiiRadialAverage_real_fderiv_eLpNorm_le {g : V → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (a : V) :
    ∃ C ≥ 0, ∀ {f : V → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
      eLpNorm (fun x ↦ fderiv ℝ (bogovskiiRadialAverage f g) x a) 2 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  let gc (x : V) := (g x : ℂ)
  have hgc' : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hg
  obtain ⟨B, hB, hb⟩ :=
    exists_bogovskiiRadialAverage_fderiv_lintegral_le hgc' (hasCompactSupport_ofReal hgc) a
  refine ⟨√B, Real.sqrt_nonneg B, fun {f} hf hfc ↦ ?_⟩
  let fc (x : V) := (f x : ℂ)
  have hfc' : ContDiff ℝ 1 fc := Complex.ofRealCLM.contDiff.comp hf
  let A := bogovskiiRadialAverage f g
  let derivative (x : V) := fderiv ℝ A x a
  have hA : ContDiff ℝ 1 A := contDiff_bogovskiiRadialAverage hf hg.continuous hgc
  have hd : Continuous derivative := ((contDiff_one_iff_fderiv.1 hA).2.clm_apply continuous_const)
  have hcomp :
      bogovskiiRadialAverage fc gc = Complex.ofRealCLM ∘ A :=
    funext (bogovskiiRadialAverage_ofReal f g)
  have he (x : V) :
      fderiv ℝ (bogovskiiRadialAverage fc gc) x a = (derivative x : ℂ) := by
    rw [hcomp, ((Complex.ofRealCLM.hasFDerivAt).comp x
      (hA.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    rfl
  have h := hb hfc' (hasCompactSupport_ofReal hfc)
  have h' : (∫⁻ x, ‖derivative x‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) := by
    simpa only [he, fc, lintegral_enorm_ofReal_sq] using h
  rw [← eLpNorm_two_sq_eq_lintegral hd.aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral hf.continuous.aestronglyMeasurable,
    ← Real.sq_sqrt hB, ENNReal.ofReal_pow (Real.sqrt_nonneg B), ← mul_pow] at h'
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
    (by simpa only [ENNReal.rpow_two] using h')

private theorem tsupport_coord_mul_subset (j : Fin (d + 2)) (f : V → ℝ) :
    tsupport (fun x ↦ x j * f x) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  by_contra hn
  exact hx (by change x j * f x = 0; rw [show f x = 0 from not_not.mp hn, mul_zero])

private theorem hasCompactSupport_coord_mul (j : Fin (d + 2)) {f : V → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ x j * f x) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_coord_mul_subset j f)

private theorem contDiff_coord_mul {k : WithTop ℕ∞} (j : Fin (d + 2)) {f : V → ℝ}
    (hf : ContDiff ℝ k f) : ContDiff ℝ k (fun x ↦ x j * f x) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.mul hf

/-- A component of the datum-differentiated radial half is the difference of
two scalar averages. Its coordinate factor is the physical displacement
between the dilated input and the center. -/
theorem bogovskiiRadial_apply_eq_sub_averages {f g : V → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hgc : HasCompactSupport g) (j : Fin (d + 2)) (x : V) :
    bogovskiiRadial f g x j =
      bogovskiiRadialAverage (fun z ↦ z j * f z) g x -
        bogovskiiRadialAverage f (fun y ↦ y j * g y) x := by
  let S := I ×ˢ tsupport g
  let z (p : ℝ × V) : V := p.2 + p.1 • (x - p.2)
  let K (p : ℝ × V) : V := (g p.2 * p.1 ^ (d + 1) * f (z p)) • (x - p.2)
  let A (p : ℝ × V) : ℝ := p.1 ^ d * (g p.2 * (z p j * f (z p)))
  let B (p : ℝ × V) : ℝ := p.1 ^ d * ((p.2 j * g p.2) * f (z p))
  have hS : MeasurableSet S := measurableSet_Icc.prod (isClosed_tsupport _).measurableSet
  have hSc : IsCompact S := isCompact_Icc.prod hgc
  have hK : Continuous K := by unfold K z; fun_prop
  have hA : Continuous A := by unfold A z; fun_prop
  have hB : Continuous B := by unfold B z; fun_prop
  let L := EuclideanSpace.proj (𝕜 := ℝ) j
  change L (∫ p in S, K p ∂radialMeasure) =
    (∫ p in S, A p ∂radialMeasure) -
      (∫ p in I ×ˢ tsupport (fun y ↦ y j * g y), B p ∂radialMeasure)
  rw [← L.integral_comp_comm (hK.continuousOn.integrableOn_compact hSc)]
  have hB' : (∫ p in S, B p ∂radialMeasure) =
      ∫ p in I ×ˢ tsupport (fun y ↦ y j * g y), B p ∂radialMeasure := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
      (prod_mono_right (tsupport_coord_mul_subset j g)) ?_
    intro p hp
    have h : p.2 ∉ tsupport (fun y ↦ y j * g y) := fun hy ↦ hp.2 ⟨hp.1.1, hy⟩
    change p.1 ^ d * ((p.2 j * g p.2) * f (z p)) = 0
    rw [image_eq_zero_of_notMem_tsupport h, zero_mul, mul_zero]
  rw [← hB', ← integral_sub (hA.continuousOn.integrableOn_compact hSc)
    (hB.continuousOn.integrableOn_compact hSc)]
  apply setIntegral_congr_fun hS
  intro p _
  change (g p.2 * p.1 ^ (d + 1) * f (z p)) * (x j - p.2 j) = _
  have he : z p j = p.2 j + p.1 * (x j - p.2 j) := rfl
  dsimp only [A, B]
  rw [he, pow_succ]
  ring

private theorem coord_mul_eLpNorm_le {f : V → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : 0 ≤ R) (hfs : tsupport f ⊆ Metric.closedBall 0 R) (j : Fin (d + 2)) :
    eLpNorm (fun x ↦ x j * f x) 2 volume ≤ ENNReal.ofReal R * eLpNorm f 2 volume := by
  rw [show ENNReal.ofReal R = ‖R‖ₑ from by rw [← ofReal_norm, Real.norm_of_nonneg hR],
    ← eLpNorm_const_smul]
  apply eLpNorm_mono ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul hf).aestronglyMeasurable
  intro x
  change ‖x j * f x‖ ≤ ‖(R • f) x‖
  by_cases hx : x ∈ tsupport f
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hR, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((PiLp.norm_apply_le x j).trans (mem_closedBall_zero_iff.mp (hfs hx))) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
    exact norm_nonneg _

/-- Uniform L² bound for each physical component of a directional derivative
of the datum-differentiated radial half. The constant depends on the fixed
weight, the direction and a radius for the datum support. -/
theorem exists_bogovskiiRadial_fderiv_apply_eLpNorm_le {g : V → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {R : ℝ} (hR : 0 ≤ R)
    (a : V) (j : Fin (d + 2)) :
    ∃ C ≥ 0, ∀ {f : V → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
      tsupport f ⊆ Metric.closedBall 0 R →
      eLpNorm (fun x ↦ fderiv ℝ (bogovskiiRadial f g) x a j) 2 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  let g₁ (x : V) := x j * g x
  have hg₁ : ContDiff ℝ ∞ g₁ := contDiff_coord_mul j hg
  have hg₁c : HasCompactSupport g₁ := hasCompactSupport_coord_mul j hgc
  obtain ⟨C₀, hC₀, h₀⟩ := exists_bogovskiiRadialAverage_real_fderiv_eLpNorm_le hg hgc a
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bogovskiiRadialAverage_real_fderiv_eLpNorm_le hg₁ hg₁c a
  refine ⟨C₀ * R + C₁, by positivity, fun {f} hf hfc hfs ↦ ?_⟩
  let f₁ (x : V) := x j * f x
  have hf₁ : ContDiff ℝ 1 f₁ := contDiff_coord_mul j hf
  let A := bogovskiiRadialAverage f₁ g
  let B := bogovskiiRadialAverage f g₁
  let dA (x : V) := fderiv ℝ A x a
  let dB (x : V) := fderiv ℝ B x a
  have hA : ContDiff ℝ 1 A := contDiff_bogovskiiRadialAverage hf₁ hg.continuous hgc
  have hB : ContDiff ℝ 1 B := contDiff_bogovskiiRadialAverage hf hg₁.continuous hg₁c
  have hRad := contDiff_bogovskiiRadial hf hg.continuous hgc
  let L := EuclideanSpace.proj (𝕜 := ℝ) j
  have heq : (fun x ↦ L (bogovskiiRadial f g x)) = A - B :=
    funext (bogovskiiRadial_apply_eq_sub_averages hf.continuous hg.continuous hgc j)
  have hd (x : V) : fderiv ℝ (bogovskiiRadial f g) x a j = (dA - dB) x := by
    have he := (L.hasFDerivAt.comp x (hRad.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [show (L ∘ bogovskiiRadial f g) = (fun x ↦ L (bogovskiiRadial f g x)) from rfl,
      heq, ((hA.differentiable one_ne_zero x).hasFDerivAt.sub
        (hB.differentiable one_ne_zero x).hasFDerivAt).fderiv] at he
    exact congrArg (fun F : V →L[ℝ] ℝ ↦ F a) he.symm
  rw [funext hd]
  calc
    _ ≤ eLpNorm dA 2 volume + eLpNorm dB 2 volume :=
      eLpNorm_sub_le (by norm_num)
    _ ≤ ENNReal.ofReal C₀ * eLpNorm f₁ 2 volume + ENNReal.ofReal C₁ * eLpNorm f 2 volume :=
      add_le_add (h₀ hf₁ (hasCompactSupport_coord_mul j hfc)) (h₁ hf hfc)
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal R * eLpNorm f 2 volume) +
        ENNReal.ofReal C₁ * eLpNorm f 2 volume :=
      add_le_add_left (mul_le_mul_right (coord_mul_eLpNorm_le hf.continuous hR hfs j) _) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀, ← add_mul,
        ← ENNReal.ofReal_add (mul_nonneg hC₀ hR) hC₁]

section Planar

local notation "V₂" => EuclideanSpace ℝ (Fin 2)

/-- The planar radial Bogovskiĭ lift in coordinate $j$ is the difference of two radial averages,
with coordinate multiplication assigned to opposite factors. -/
@[inherit_doc bogovskiiRadial_apply_eq_sub_averages]
theorem bogovskiiPlanarRadial_apply_eq_sub_averages {f g : V₂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hgc : HasCompactSupport g) (j : Fin 2) (x : V₂) :
    bogovskiiPlanarRadial f g x j =
      bogovskiiRadialAverage (fun z ↦ z j * f z) g x -
        bogovskiiRadialAverage f (fun y ↦ y j * g y) x :=
  bogovskiiRadial_apply_eq_sub_averages hf hg hgc j x

/-- For a smooth compactly supported radial weight inside a ball of radius $R$, the derivative of
each planar radial lift component has an $L^2$ bound by the $L^2$ norm of the input, with a
constant depending on the fixed weight and radius. -/
@[inherit_doc exists_bogovskiiRadial_fderiv_apply_eLpNorm_le]
theorem exists_bogovskiiPlanarRadial_fderiv_apply_eLpNorm_le {g : V₂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {R : ℝ} (hR : 0 ≤ R)
    (a : V₂) (j : Fin 2) :
    ∃ C ≥ 0, ∀ {f : V₂ → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
      tsupport f ⊆ Metric.closedBall 0 R →
      eLpNorm (fun x ↦ fderiv ℝ (bogovskiiPlanarRadial f g) x a j) 2 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 volume :=
  exists_bogovskiiRadial_fderiv_apply_eLpNorm_le hg hgc hR a j

end Planar

end EuclideanSpace
