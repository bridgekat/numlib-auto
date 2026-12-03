/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.SetStability

/-!
# A strongly stable point and a solution set without semistability
-/

open Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter05

/-- **Example 5.5.2** of [facchinei2003finite]. The scalar equation
$min(t,e^{-t})=0$ has a unique, strongly stable zero. Its solution set
fails the uniform semistability condition because small shifts have
solutions with arbitrarily large displacement. -/
theorem example_5_5_2 :
    let F (t : ℝ) := min t (Real.exp (-t))
    {t | IsVariationalInequalitySolution F 0 0 univ t} = {0} ∧
      IsVIStronglyStableSolution univ F 0 ∧ ¬IsVariationalInequalitySemistable univ F := by
  dsimp only
  let F (t : ℝ) := min t (Real.exp (-t))
  have hF : Continuous F := continuous_id.min (Real.continuous_exp.comp continuous_neg)
  have hzero : F 0 = 0 := by simp [F]
  have hS : {t | IsVariationalInequalitySolution F 0 0 univ t} = {0} := by
    ext t
    rw [mem_ofPred_eq, isVariationalInequalitySolution_zero_zero_univ_iff, mem_singleton_iff]
    constructor
    · intro ht
      change min t (Real.exp (-t)) = 0 at ht
      rcases le_total t (Real.exp (-t)) with h | h
      · rwa [min_eq_left h] at ht
      · rw [min_eq_right h] at ht
        exact ((Real.exp_pos _).ne' ht).elim
    · rintro rfl
      exact hzero
  have hFid {t : ℝ} (ht : t ∈ ball (0 : ℝ) (1 / 2)) : F t = t := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have h1 := (abs_lt.mp ht).2
    have hexp := Real.add_one_le_exp (-t)
    exact min_eq_left (by linarith only [h1, hexp])
  have hreg : IsVIStronglyRegularSolution univ F (0 : ℝ) := by
    refine ⟨isVariationalInequalitySolution_zero_zero_univ_iff.mpr hzero, 1, zero_lt_one,
      1 / 2, by norm_num, 1 / 2, by norm_num, ?_, ?_⟩
    · intro q hq
      have hball : -q ∈ ball (0 : ℝ) (1 / 2) := by
        simpa only [mem_ball, dist_zero_right, norm_neg] using hq
      refine ⟨-q, hball, isVariationalInequalitySolution_zero_zero_univ_iff.mpr ?_⟩
      simp only [hFid hball, add_neg_cancel]
    · intro q _ q' _ x hx y hy hxs hys
      have hxs' := isVariationalInequalitySolution_zero_zero_univ_iff.mp hxs
      have hys' := isVariationalInequalitySolution_zero_zero_univ_iff.mp hys
      rw [hFid hx] at hxs'
      rw [hFid hy] at hys'
      have he : x - y = -(q - q') := by linarith only [hxs', hys']
      rw [he, norm_neg, one_mul]
  refine ⟨hS, hreg.isVIStronglyStableSolution hF, ?_⟩
  intro h
  obtain ⟨c, hc, ε, hε, hshift⟩ :=
    ((variationalInequalitySemistable_tfae univ_nonempty isClosed_univ
      (convex_univ : Convex ℝ (univ : Set ℝ)) hF).out 1 2).mp h
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hsmall : ∀ᶠ t : ℝ in atTop, Real.exp (-t) < min ε 1 :=
    hdecay.eventually (Iio_mem_nhds (lt_min hε zero_lt_one))
  have hlarge : ∀ᶠ t : ℝ in atTop, max c 1 < t := eventually_gt_atTop _
  obtain ⟨t, he, ht⟩ := (hsmall.and hlarge).exists
  have heε := he.trans_le (min_le_left _ _)
  have he1 := he.trans_le (min_le_right _ _)
  have ht1 := (le_max_right c 1).trans_lt ht
  have hFexp : F t = Real.exp (-t) := min_eq_right (he1.trans ht1).le
  let q := -Real.exp (-t)
  have hq : ‖q‖ = Real.exp (-t) := by
    simp only [q, norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hs : IsVariationalInequalitySolution (fun x => q + F x) 0 0 univ t :=
    isVariationalInequalitySolution_zero_zero_univ_iff.mpr (by simp [q, hFexp])
  have hdist := hshift q (by rwa [hq]) t hs
  rw [hS, infDist_singleton, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans ht1), hq] at hdist
  exact ((le_max_left c 1).trans_lt ht).not_ge
    (hdist.trans (mul_le_of_le_one_right hc.le he1.le))

end FacchineiPang.Chapter05
