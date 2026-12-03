/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Numlib.Topology.Degree.IndexApproximation
import Numlib.Topology.Degree.Linear

/-!
# Local degree at a differentiable point
-/

open Filter Set Topology
open scoped Asymptotics

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- At a Fréchet differentiable point with invertible derivative, the local
index is the sign of its derivative's determinant. -/
theorem index_eq_det_sign_of_hasFDerivAt (d : BrouwerDegree E)
    {f : E → E} {A : E →L[ℝ] E} {a : E} {U : Set E}
    (hU : IsOpen U) (haU : a ∈ U) (hf : ContinuousOn f (closure U))
    (hA : HasFDerivAt f A a) (hInj : Function.Injective A) :
    d.index f a = if 0 < A.toLinearMap.det then 1 else -1 := by
  classical
  let g (x : E) := f a + A (x - a)
  have hga : g a = f a := by simp [g]
  have hg : Continuous g :=
    continuous_const.add (A.continuous.comp (continuous_id.sub continuous_const))
  have hsmall : (fun x ↦ f x - g x) =o[𝓝 a] (fun x ↦ x - a) := by
    have he : (fun x ↦ f x - g x) = (fun x ↦ f x - f a - A (x - a)) := by
      funext x
      simp only [g, sub_sub]
    rw [he]
    exact hA.isLittleO
  let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap hInj).toContinuousLinearEquiv
  let c : ℝ := (‖(e.symm : E →L[ℝ] E)‖ + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hlarge : ∀ᶠ x in 𝓝 a, c * ‖x - a‖ ≤ ‖g x - g a‖ := by
    refine Eventually.of_forall fun x ↦ ?_
    have hlarge' : ‖x - a‖ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖A (x - a)‖ := by
      have hl := (e.symm : E →L[ℝ] E).le_opNorm (e (x - a))
      change ‖e.symm (e (x - a))‖ ≤ _ at hl
      rw [e.symm_apply_apply] at hl
      exact hl
    dsimp only [c]
    rw [hga, show g x - f a = A (x - a) by simp [g], ← div_eq_inv_mul,
      div_le_iff₀ (by positivity : 0 < ‖(e.symm : E →L[ℝ] E)‖ + 1), mul_comm ‖A (x - a)‖]
    exact hlarge'.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨_, ⟨V, _, hV⟩, hind⟩ :=
    d.index_eq_of_firstOrderApproximation hU haU hf hg.continuousOn hsmall hc hlarge
  let W := (fun x : E ↦ x + a) ⁻¹' V
  have hAdm := hV.1.translate_domain a
  have hW : (0 : E) ∈ W := by simpa only [W, mem_preimage, zero_add] using hV.2.1
  have hshift : (fun x ↦ g (x + a) - g a) = A := by
    funext x
    simp [g]
  let M : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm A.toLinearMap
  have hM : M.toEuclideanLin = A.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hMd : M.det = A.toLinearMap.det := by
    rw [← hM, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hMne : M.det ≠ 0 := by
    rw [hMd]
    exact fun hz ↦ (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hInj)
  calc
    d.index f a = d.index g a := hind
    _ = d.value g V (g a) := d.index_eq_value hV
    _ = d.value (fun x ↦ g (x + a)) W (g a) := (d.value_translate_domain hV.1 a).symm
    _ = d.value A W 0 := by rw [d.value_sub_target hAdm, hshift]
    _ = if 0 < A.toLinearMap.det then 1 else -1 := by
      rw [← hMd, ← d.value_matrix_eq_det_sign hMne hAdm.1 hAdm.2.1 hW, hM]
      rfl

end BrouwerDegree
