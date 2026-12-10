/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.VerticalQ1Jacobi

/-!
# Elman, Silvester and Wathen, Chapter 7: The vertical line-Jacobi radicand bounds

This module accompanies Chapter 7 of [elman2014finite]. A bound for the absolute normalized radicand
in the vertical Q1 Jacobi spectrum. The change of variable is regular on the entire cosine interval.
-/

namespace ElmanSilvesterWathen.Chapter07

/-- A bound for the absolute normalized radicand in the vertical Q1
Jacobi spectrum. The change of variable is regular on the entire
cosine interval. -/
theorem verticalQ1JacobiRadicand_bound {p c : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) :
    |verticalJacobiRadicand p c| / (4 - c) ^ 2 ≤ max (1 - p ^ 2) (1 / 5) := by
  let x := (2 + c) / (4 - c)
  have hd : 0 < 4 - c := by linarith
  have hx₀ : 1 / 5 ≤ x := (le_div_iff₀ hd).mpr (by linarith)
  have hx₁ : x ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hp₂ : p ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (add_nonneg hp zero_le_one)]
  let f := (9 / 4 - p ^ 2) * x ^ 2 - (3 / 2) * x + 1 / 4
  have hEq : verticalJacobiRadicand p c / (4 - c) ^ 2 = f := by
    dsimp only [verticalJacobiRadicand, f, x]
    field_simp [hd.ne']
    ring
  have hlow : -(1 / 5) ≤ f := by
    have ht : 0 ≤ (1 - p ^ 2) * x ^ 2 := mul_nonneg (sub_nonneg.mpr hp₂) (sq_nonneg _)
    dsimp only [f]
    nlinarith only [ht, sq_nonneg (x - 3 / 5)]
  have hchord : f ≤ (1 - p ^ 2) * ((6 / 5) * x - 1 / 5) := by
    have ht : 0 ≤ (9 / 4 - p ^ 2) * (x - 1 / 5) * (1 - x) :=
      mul_nonneg (mul_nonneg (by linarith only [hp₂]) (sub_nonneg.mpr hx₀)) (sub_nonneg.mpr hx₁)
    dsimp only [f]
    nlinarith only [ht]
  have hhigh : f ≤ 1 - p ^ 2 := by
    refine hchord.trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (6 / 5 : ℝ) * x - 1 / 5 ≤ 1 by linarith) (sub_nonneg.mpr hp₂)
  rw [show |verticalJacobiRadicand p c| / (4 - c) ^ 2 =
    |verticalJacobiRadicand p c / (4 - c) ^ 2| by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hd)], hEq]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans hlow, hhigh.trans (le_max_left _ _)⟩

/-- The vertical Q1 Jacobi radicand is bounded below by the stated quantity. -/
theorem verticalQ1JacobiRadicand_bound_low {p : ℝ} (hp : 0 ≤ p) (h : p ≤ Real.sqrt (78 / 101)) :
    max (1 - p ^ 2) (1 / 5) ≤ 1 - p ^ 2 := by
  have hs : p ^ 2 ≤ 78 / 101 := by
    have hp' := (sq_le_sq₀ hp (Real.sqrt_nonneg _)).mpr h
    rwa [Real.sq_sqrt (by norm_num)] at hp'
  exact max_le le_rfl (by linarith only [hs])

/-- The vertical Q1 Jacobi radicand is bounded above by the stated quantity. -/
theorem verticalQ1JacobiRadicand_bound_high {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (h : Real.sqrt (78 / 101) ≤ p) :
    max (1 - p ^ 2) (1 / 5) ≤ 23 * (3 - p ^ 2) / 225 := by
  have hs : 78 / 101 ≤ p ^ 2 := by
    have hp' := (sq_le_sq₀ (Real.sqrt_nonneg _) hp).mpr h
    rwa [Real.sq_sqrt (by norm_num)] at hp'
  have hp₂ : p ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (add_nonneg hp zero_le_one)]
  exact max_le (by linarith only [hs]) (by linarith only [hp₂])

end ElmanSilvesterWathen.Chapter07
