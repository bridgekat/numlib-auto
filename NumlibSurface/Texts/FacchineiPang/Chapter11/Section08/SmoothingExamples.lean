/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Basic

/-!
# Scalar examples of smoothing and parameter error
-/

open Filter Set
open scoped Topology

namespace FacchineiPang.Chapter11

private theorem exists_pos_parameter_sequence :
    ∃ p : ℕ → ℝ,
      (∀ k, p k ∈ Ici (0 : ℝ) ∧ p k ≠ 0) ∧ Tendsto p atTop (𝓝 0) := by
  refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun k ↦ ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hk : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  exact ⟨hk.le, hk.ne'⟩

/-- The square-root regularization is a smoothing of the absolute value. -/
theorem isSmoothingOn_absoluteValue :
    IsSmoothingOn (fun p x : ℝ ↦ Real.sqrt (x ^ 2 + p ^ 2))
      (abs : ℝ → ℝ) (Ici 0) univ := by
  refine ⟨mem_Ici.mpr le_rfl, exists_pos_parameter_sequence, ?_, ?_, ?_⟩
  · intro p _ hp
    exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x ↦ by
      exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hp))) |>.contDiffOn
  · exact (Real.continuous_sqrt.comp
      ((continuous_snd.pow 2).add (continuous_fst.pow 2))).continuousOn
  · intro x _
    simp [Real.sqrt_sq_eq_abs]

/-- Requiring the zero-parameter slice of a smoothing to be continuously
differentiable excludes the absolute value in Definition 11.8.1. -/
theorem definition_11_8_1_zero_slice_counterexample :
    ¬ ∃ S : ℝ → ℝ → ℝ,
      EqOn (S 0) (abs : ℝ → ℝ) univ ∧ ContDiffOn ℝ 1 (S 0) univ := by
  rintro ⟨S, hS, hdiff⟩
  have he : S 0 = abs := funext fun x ↦ hS (mem_univ x)
  rw [he, contDiffOn_univ] at hdiff
  exact not_differentiableAt_abs_zero ((ContDiff.differentiable hdiff (by norm_num)) 0)

/-- Joint continuity of the smoothing does not imply the linear parameter
bound preceding (11.8.6), even for the zero function. -/
theorem equation_11_8_6_linear_parameter_bound_counterexample :
    ∃ S : ℝ → ℝ → ℝ, IsSmoothingOn S (0 : ℝ → ℝ) (Ici 0) univ ∧
      ∀ L δ : ℝ, 0 < L → 0 < δ → ∃ p ∈ Ioc 0 δ, L * p < |S p 0| := by
  refine ⟨fun p _ ↦ Real.sqrt p,
    ⟨mem_Ici.mpr le_rfl, exists_pos_parameter_sequence,
      fun {_} _ _ ↦ contDiffOn_const, ?_, ?_⟩, ?_⟩
  · exact (Real.continuous_sqrt.comp continuous_fst).continuousOn
  · simp [EqOn]
  · intro L δ hL hδ
    let t := min δ (1 / (2 * (L + 1)))
    have ht : 0 < t := lt_min hδ (by positivity)
    have htδ : t ≤ δ := min_le_left _ _
    have hmul : t * (2 * (L + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have ht₁ : t ≤ 1 := by nlinarith only [hmul, mul_nonneg hL.le ht.le]
    have hpδ : t ^ 2 ≤ δ := (by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)] :
      t ^ 2 ≤ t).trans htδ
    refine ⟨t ^ 2, ⟨sq_pos_of_pos ht, hpδ⟩, ?_⟩
    change L * t ^ 2 < |Real.sqrt (t ^ 2)|
    rw [Real.sqrt_sq_eq_abs, abs_of_pos ht, abs_of_pos ht]
    have hLt : L * t < 1 := by nlinarith only [hmul, ht]
    have hlt := mul_lt_mul_of_pos_right hLt ht
    nlinarith only [hlt]

end FacchineiPang.Chapter11
