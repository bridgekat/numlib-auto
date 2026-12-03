/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Differentiability in the Mangasarian complementarity family

Source: [facchinei2003finite], Volume II, Exercise 9.5.1(a).
-/

open Asymptotics Complementarity Filter Set Topology

namespace FacchineiPang.Chapter09

private theorem contDiff_comp_abs_of_deriv_zero {ζ : ℝ → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (h0 : deriv ζ 0 = 0) :
    ContDiff ℝ 1 (fun t : ℝ ↦ ζ |t|) := by
  have hD0 := (hζ.differentiable one_ne_zero (0 : ℝ)).hasDerivAt
  rw [h0] at hD0
  have hDabs0 : HasDerivAt (fun t : ℝ ↦ ζ |t|) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have ho := hD0.isLittleO
    simp only [sub_zero, smul_zero] at ho ⊢
    have he : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
    have hc := ho.comp_tendsto he
    rw [abs_zero]
    apply hc.trans_isBigO
    exact Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
      simp [Real.norm_eq_abs])
  have hd (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ ζ |s|) (if 0 ≤ t then deriv ζ |t| else -(deriv ζ |t|)) t := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have h := (hζ.differentiable one_ne_zero |t|).hasDerivAt.comp t (hasDerivAt_abs_neg ht)
      simpa [ite_eq_right (not_le.mpr ht), mul_neg_one, Function.comp_def] using h
    · subst t
      simpa [h0] using hDabs0
    · have h := (hζ.differentiable one_ne_zero |t|).hasDerivAt.comp t (hasDerivAt_abs_pos ht)
      simpa [ite_eq_left ht.le, Function.comp_def] using h
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ ζ |s|) =
    fun t ↦ if 0 ≤ t then deriv ζ |t| else -(deriv ζ |t|) from funext fun t ↦ (hd t).deriv]
  have hContinuous : Continuous (fun t : ℝ ↦ deriv ζ |t|) :=
    ((contDiff_one_iff_deriv.mp hζ).2).comp continuous_abs
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | ht | ht
  · apply hContinuous.continuousAt.neg.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp [not_le.mpr hs]
  · subst t
    have hz : (if 0 ≤ (0 : ℝ) then deriv ζ |(0 : ℝ)| else -(deriv ζ |(0 : ℝ)|)) = 0 := by
      simp [h0]
    rw [ContinuousAt, hz, tendsto_zero_iff_norm_tendsto_zero]
    have he : (fun t : ℝ ↦ ‖if 0 ≤ t then deriv ζ |t| else -(deriv ζ |t|)‖) =
        fun t ↦ ‖deriv ζ |t|‖ := by
      funext t
      split <;> simp
    rw [he]
    simpa [h0] using (hContinuous.norm.continuousAt (x := (0 : ℝ))).tendsto
  · apply hContinuous.continuousAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [hs.le]

/-- If the increasing generator has derivative zero at the origin, the
Mangasarian equation residual has a continuous derivative. -/
theorem exercise_9_5_1_a {n : ℕ} {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (h0 : deriv ζ 0 = 0)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun x ↦ euclideanResidual (mangasarian ζ) F x) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  apply L.contDiff.comp (f := fun x i ↦ mangasarian ζ (x i, F x i))
  apply contDiff_pi.mpr
  intro i
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (((contDiff_comp_abs_of_deriv_zero hζ h0).comp
    (P.contDiff.sub (P.contDiff.comp hF))).sub (hζ.comp (P.contDiff.comp hF))).sub
    (hζ.comp P.contDiff)

end FacchineiPang.Chapter09
