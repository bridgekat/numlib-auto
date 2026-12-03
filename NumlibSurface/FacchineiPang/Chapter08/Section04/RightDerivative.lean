/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 8.4. Strict decrease from a right derivative
-/

open Filter Set Topology

namespace FacchineiPang.Chapter08

/-- **Lemma 8.4.5** of [facchinei2003finite]. A continuous function with
strictly negative right derivative below the final endpoint is strictly
decreasing on the closed interval. -/
theorem lemma_8_4_5 {h dh : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn h (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt h (dh t) (Ici t) t)
    (hn : ∀ t ∈ Ico a b, dh t < 0) : StrictAntiOn h (Icc a b) := by
  have hanti : AntitoneOn h (Icc a b) := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hsub' : Ico x y ⊆ Ico a b := Ico_subset_Ico hx.1 hy.2
    exact image_le_of_deriv_right_le_deriv_boundary (hc.mono hsub)
      (fun t ht ↦ hd t (hsub' ht)) (B := fun _ ↦ h x) (B' := fun _ ↦ 0)
      le_rfl continuousOn_const (fun t _ ↦ (hasDerivAt_const t (h x)).hasDerivWithinAt)
      (fun t ht ↦ (hn t (hsub' ht)).le) (right_mem_Icc.mpr hxy)
  intro x hx y hy hxy
  have hxi : x ∈ Ico a b := ⟨hx.1, hxy.trans_le hy.2⟩
  have hfreq := (hd x hxi).liminf_right_slope_le (hn x hxi)
  obtain ⟨z, hz, hzxy⟩ := (hfreq.and_eventually (Ioc_mem_nhdsGT hxy)).exists
  have hzx : h z < h x := by
    rwa [slope_def_field, div_lt_iff₀ (sub_pos.mpr hzxy.1), zero_mul, sub_neg] at hz
  exact (hanti ⟨hx.1.trans hzxy.1.le, hzxy.2.trans hy.2⟩ hy hzxy.2).trans_lt hzx

end FacchineiPang.Chapter08
