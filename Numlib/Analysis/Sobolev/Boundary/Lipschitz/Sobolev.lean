/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Divergence.Lipschitz
import Numlib.Analysis.Sobolev.WeakDeriv.Operators

/-!
# First weak derivatives of compactly supported Lipschitz functions
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal

noncomputable section

namespace LipschitzWith

variable {N : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin N) ℝ)

/-- The product of two bounded real Lipschitz functions is Lipschitz. -/
theorem exists_lipschitzWith_mul_of_bound {f g : V → ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g) {A B : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖g x‖ ≤ B) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x ↦ f x * g x) := by
  refine ⟨K * B.toNNReal + L * A.toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hA₀ := (norm_nonneg _).trans (hA 0)
  have hB₀ := (norm_nonneg _).trans (hB 0)
  simp only [dist_eq_norm]
  calc
    ‖f x * g x - f y * g y‖ = ‖(f x - f y) * g x + f y * (g x - g y)‖ := by
      congr 1
      ring
    _ ≤ ‖(f x - f y) * g x‖ + ‖f y * (g x - g y)‖ := norm_add_le _ _
    _ ≤ (K * ‖x - y‖) * B + A * (L * ‖x - y‖) := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul (hf.norm_sub_le x y) (hB x) (norm_nonneg _) (by positivity))
        (mul_le_mul (hA y) (hg.norm_sub_le x y) (norm_nonneg _) hA₀)
    _ = _ := by
      push_cast
      rw [Real.coe_toNNReal _ hA₀, Real.coe_toNNReal _ hB₀]
      ring

private theorem memLp_fderiv_apply_of_hasCompactSupport {f : V → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hfc : HasCompactSupport f) (y : V) :
    MemLp (fun x ↦ fderiv ℝ f x y) 2 volume := by
  let S := tsupport f
  have hSm : MeasurableSet S := isClosed_tsupport f |>.measurableSet
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hfc.measure_lt_top.ne
  have hfm := measurable_fderiv_apply_const ℝ f y
  have hbd (x : V) : ‖fderiv ℝ f x y‖ ≤ (K : ℝ) * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have hm : MemLp (fun x ↦ fderiv ℝ f x y) 2 (volume.restrict S) :=
    MemLp.of_bound hfm.aestronglyMeasurable _ (Eventually.of_forall hbd)
  refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_)
    ((memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 hm)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    change 0 = fderiv ℝ f x y
    rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]

set_option maxHeartbeats 800000 in
-- The test-function product, Hölder pairing, and weak derivative use the whole-space measure.
/-- The directional Fréchet derivative of a compactly supported Lipschitz
function represents its whole-space weak derivative. -/
theorem hasWeakIteratedLineDerivOn_fderiv_apply_of_hasCompactSupport {f : V → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hfc : HasCompactSupport f) (y : V) :
    HasWeakIteratedLineDerivOn ![y] f (fun x ↦ fderiv ℝ f x y) ⊤ volume := by
  have hm : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hdm := hf.memLp_fderiv_apply_of_hasCompactSupport hfc y
  refine ⟨(hm.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    (hdm.locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ : ContDiff ℝ 1 (φ : V → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport one_ne_zero
  obtain ⟨A, hA⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨C, hC⟩ := hf.exists_lipschitzWith_mul_of_bound hL hA hB
  have hz := hC.integral_fderiv_apply_eq_zero_of_hasCompactSupport hfc.mul_right y (μ := volume)
  have hprod : (fun x ↦ fderiv ℝ (fun z ↦ f z * φ z) x y) =ᵐ[volume]
      fun x ↦ fderiv ℝ f x y * φ x + fderiv ℝ φ x y * f x := by
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
    have h := hx.hasFDerivAt.mul (hφ.differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (f * (φ : V → ℝ)) x y = _
    rw [h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hφm : MemLp (φ : V → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hφdm : MemLp (fun x ↦ fderiv ℝ φ x y) 2 volume :=
    hL.memLp_fderiv_apply_of_hasCompactSupport φ.hasCompactSupport y
  have h₁ : Integrable (fun x ↦ fderiv ℝ f x y * φ x) (volume : Measure V) :=
    hdm.integrable_mul hφm
  have h₂ : Integrable (fun x ↦ fderiv ℝ φ x y * f x) (volume : Measure V) :=
    hφdm.integrable_mul hm
  rw [integral_congr_ae hprod, integral_add h₁ h₂] at hz
  simp only [Opens.coe_top, Measure.restrict_univ, iteratedFDeriv_one_apply,
    Matrix.cons_val_zero, smul_eq_mul, pow_one]
  rw [show (fun x ↦ φ x * fderiv ℝ f x y) = fun x ↦ fderiv ℝ f x y * φ x from
    funext fun _ ↦ mul_comm _ _]
  linarith only [hz]

/-- A compactly supported Lipschitz function has finite H¹ norm on
Euclidean space, with weak derivatives given by its almost-everywhere
classical derivatives. -/
theorem memSobolevEuclidean_one_of_hasCompactSupport {f : V → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hfc : HasCompactSupport f) :
    MemSobolevMultiIndex b f 1 2 ⊤ volume := by
  refine SobolevEuclidean.memSobolevMultiIndex_one_of_forall (Ω := ⊤)
    (G := fun i x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) ?_ ?_ ?_
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      hf.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hfc
  · intro i
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      hf.memLp_fderiv_apply_of_hasCompactSupport hfc (EuclideanSpace.single i 1)
  · exact fun i ↦ hf.hasWeakIteratedLineDerivOn_fderiv_apply_of_hasCompactSupport
      hfc (EuclideanSpace.single i 1)

end LipschitzWith
