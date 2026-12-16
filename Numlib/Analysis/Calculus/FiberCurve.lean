/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Integrating a tangent direction into a regular level set
-/

open ContinuousLinearMap Filter
open scoped Topology

namespace ContDiffAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F} {x d : E}

/-- A vector in the kernel of a surjective derivative is the velocity of a
local C¹ curve in the reference level set. -/
theorem exists_fiber_curve_of_surjective_fderiv (hf : ContDiffAt ℝ 1 f x)
    (hD : Function.Surjective (fderiv ℝ f x)) (hd : fderiv ℝ f x d = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧ HasDerivAt γ d 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f x := by
  let _ := FiniteDimensional.completeSpace ℝ F
  let D := fderiv ℝ f x
  obtain ⟨R₀, hR₀⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hD)
  let R := R₀.toContinuousLinearMap
  have hR (y : F) : D (R y) = y := LinearMap.congr_fun hR₀ y
  let L := (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ F) d) +
    R.comp (ContinuousLinearMap.snd ℝ ℝ F)
  let T (q : ℝ × F) := x + L q
  let G := f ∘ T
  have hT₀ : T (0, 0) = x := by
    change x + L (0 : ℝ × F) = x
    rw [map_zero, add_zero]
  have hTd : HasFDerivAt T L (0, 0) := L.hasFDerivAt.const_add x
  have hTc : ContDiff ℝ 1 T := contDiff_const.add L.contDiff
  have hGc : ContDiffAt ℝ 1 G (0, 0) := by
    have hh : ContDiffAt ℝ 1 f (T (0, 0)) := hT₀.symm ▸ hf
    exact hh.comp (0, 0) hTc.contDiffAt
  have hGd : HasFDerivAt G (D.comp L) (0, 0) := by
    have hF' : HasFDerivAt f D (T (0, 0)) :=
      hT₀.symm ▸ (hf.differentiableAt one_ne_zero).hasFDerivAt
    exact hF'.comp (0, 0) hTd
  have hinr : (fderiv ℝ G (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F) =
      ContinuousLinearMap.id ℝ F := by
    rw [hGd.fderiv]
    ext y
    simpa [L, comp_apply, smulRight_apply] using hR y
  have hinl : (fderiv ℝ G (0, 0)).comp (ContinuousLinearMap.inl ℝ ℝ F) = 0 := by
    rw [hGd.fderiv]
    apply ContinuousLinearMap.ext
    intro y
    simp [L, comp_apply, smulRight_apply, hd, D]
  have hInv : ((fderiv ℝ G (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)).IsInvertible := by
    rw [hinr]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ F)
  let z := hGc.implicitFunction one_ne_zero hInv
  have hz₀ : z 0 = 0 := hGc.implicitFunction_apply_self one_ne_zero hInv
  have hzC : ContDiffAt ℝ 1 z 0 := hGc.contDiffAt_implicitFunction one_ne_zero hInv
  have hzD : HasFDerivAt z (0 : ℝ →L[ℝ] F) 0 := by
    simpa only [z, hinl, comp_zero, neg_zero] using
      (hGc.hasStrictFDerivAt_implicitFunction one_ne_zero hInv).hasFDerivAt
  let γ (t : ℝ) := T (t, z t)
  refine ⟨γ, by simp only [γ, hz₀, hT₀], ?_, ?_, ?_⟩
  · exact hTc.contDiffAt.comp 0 (contDiffAt_id.prodMk hzC)
  · have hd₀ : HasDerivAt (fun t : ℝ => (t, z t)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (by simpa using hzD.hasDerivAt)
    have hd₁ := hTd.comp_hasDerivAt_of_eq 0 hd₀ (by rw [hz₀])
    change HasDerivAt (T ∘ fun t : ℝ => (t, z t)) d 0
    simpa [L, smulRight_apply] using hd₁
  · simpa only [γ, G, Function.comp_apply, hT₀] using
      hGc.eventually_apply_implicitFunction one_ne_zero hInv

end ContDiffAt
