/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LevelPathSearch

/-!
# A sublevel with two zeros for the path Newton method
-/

open Bornology Filter Metric Newton Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter08

set_option maxHeartbeats 650000 in
-- The sign cases verify both the exact local model and the global quadratic bound.
/-- The bounded-sublevel assumptions of **Theorem 8.1.11(b)** of
[facchinei2003finite] permit multiple zeros even with exact uniform model
consistency near each base and a common quadratic remainder on the sublevel. -/
theorem counterexample_8_1_11_multiple_zeros :
    ∃ (G : ℝ → ℝ) (A : ℝ → Set (ℝ → ℝ)),
      let S := {x | ‖G x‖ ≤ ‖G (3 / 2)‖}
      LipschitzWith 1 G ∧ IsBounded S ∧
        (∀ a ∈ S, ApproximationAt G A a) ∧
        DampedChartRemainderOn G A S 1 1 (1 / 2) (1 / 4) ∧
        UniformNonsingularStrongApproximationOn G A S ∧ ¬ ∃! a : ℝ, G a = 0 := by
  classical
  let G (x : ℝ) := |x| - 1
  let M (x d : ℝ) := if 0 ≤ x then d else -d
  let A (x : ℝ) : Set (ℝ → ℝ) := {M x}
  let S := {x | ‖G x‖ ≤ ‖G (3 / 2)‖}
  have hg : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    simpa only [G, sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub x y
  have hS (x : ℝ) (hx : x ∈ S) : (1 / 2 : ℝ) ≤ |x| ∧ |x| ≤ 3 / 2 := by
    have he : ‖G x‖ ≤ (1 / 2 : ℝ) := by
      change ‖G x‖ ≤ ‖G (3 / 2)‖ at hx
      norm_num [G, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num)] at hx
      exact hx
    rw [Real.norm_eq_abs] at he
    exact ⟨by linarith [(abs_le.mp he).1], by linarith [(abs_le.mp he).2]⟩
  have hnear (x y : ℝ) (hx : x ∈ S) (hxy : ‖y - x‖ ≤ 1 / 4) : 0 ≤ x ↔ 0 ≤ y := by
    have ha := (hS x hx).1
    rw [Real.norm_eq_abs, abs_le] at hxy
    by_cases hp : 0 ≤ x
    · rw [abs_of_nonneg hp] at ha
      exact ⟨fun _ ↦ by linarith only [ha, hxy.1], fun _ ↦ hp⟩
    · rw [abs_of_nonpos (le_of_not_ge hp)] at ha
      exact ⟨fun h ↦ (hp h).elim, fun h ↦ by linarith only [ha, hxy.2, h]⟩
  have hex (x y : ℝ) (hxy : 0 ≤ x ↔ 0 ≤ y) : G x + M x (y - x) - G y = 0 := by
    by_cases hx : 0 ≤ x
    · simp only [G, M, ite_eq_left hx, abs_of_nonneg hx, abs_of_nonneg (hxy.mp hx)]
      ring
    · have hy := mt hxy.mpr hx
      simp only [G, M, ite_eq_right hx, abs_of_nonpos (le_of_not_ge hx),
        abs_of_nonpos (le_of_not_ge hy)]
      ring
  have hchart (x : ℝ) : HasModelChart (M x) 1 1 := by
    have hi : Function.Involutive (M x) := by
      intro d
      by_cases hx : 0 ≤ x <;> simp [M, hx]
    have hd : Isometry (M x) := Isometry.of_dist_eq fun d e ↦ by
      by_cases hx : 0 ≤ x <;> simp [M, hx]
    refine ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
      ⟨mapsTo_univ _ _, hi.injective.injOn, hi.surjective.surjOn⟩,
      ⟨1, hd.lipschitzWith.lipschitzOnWith⟩, ?_⟩
    exact AntilipschitzWith.of_le_mul_dist fun d e ↦ by
      rw [Subtype.dist_eq, hd.dist_eq, NNReal.coe_one, one_mul]
  have hzero (x : ℝ) : M x 0 = 0 := by
    simp [M]
  refine ⟨G, A, hg, isBounded_iff_forall_norm_le.mpr ⟨3 / 2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact fun x hx ↦ (hS x hx).2
  · intro a ha
    refine ⟨fun _ ↦ 0, continuousAt_const, rfl, fun _ ↦ le_rfl, ?_⟩
    filter_upwards [ball_mem_nhds a (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    refine ⟨singleton_nonempty _, fun N hN ↦ ?_⟩
    obtain rfl : N = M x := hN
    have hx' : ‖x - a‖ ≤ (1 / 4 : ℝ) := (mem_ball_iff_norm.mp hx).le
    simp only [hzero, true_and, zero_mul, hex x a (hnear a x ha hx').symm, norm_zero, le_rfl]
  · intro x hx
    refine ⟨singleton_nonempty _, fun N hN ↦ ?_⟩
    obtain rfl : N = M x := hN
    refine ⟨hzero x, hchart x, fun d hd ↦ ?_⟩
    have hxd : x + d - x = d := by ring
    have hE := hex x (x + d) (hnear x (x + d) hx (hxd.symm ▸ hd))
    rw [hxd] at hE
    rw [hE, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  · refine ⟨1, one_pos, 1, one_pos, 2, by norm_num, fun x hx ↦ ?_⟩
    refine ⟨singleton_nonempty _, fun N hN ↦ ?_⟩
    obtain rfl : N = M x := hN
    refine ⟨hzero x, hchart x, fun y hy ↦ ?_⟩
    by_cases hxy : 0 ≤ x ↔ 0 ≤ y
    · rw [hex x y hxy, norm_zero]
      positivity
    have hdist : 1 ≤ ‖y - x‖ := by
      have hx' := (hS x hx).1
      have hy' := (hS y hy).1
      rw [Real.norm_eq_abs]
      by_cases hxpos : 0 ≤ x
      · have hyneg : y < 0 := lt_of_not_ge (fun hypos ↦ hxy (iff_of_true hxpos hypos))
        rw [abs_of_nonneg hxpos] at hx'
        rw [abs_of_neg hyneg] at hy'
        rw [abs_of_nonpos (by linarith : y - x ≤ 0)]
        linarith
      · have hypos : 0 ≤ y := by by_contra hn; exact hxy (iff_of_false hxpos hn)
        rw [abs_of_nonpos (le_of_not_ge hxpos)] at hx'
        rw [abs_of_nonneg hypos] at hy'
        rw [abs_of_nonneg (by linarith : 0 ≤ y - x)]
        linarith
    have hG := hg.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_sub_rev x y] at hG
    have hM : ‖M x (y - x)‖ = ‖y - x‖ := by
      by_cases hx : 0 ≤ x
      · simp only [M, ite_eq_left hx]
      · simp only [M, ite_eq_right hx, norm_neg]
    rw [show G x + M x (y - x) - G y = (G x - G y) + M x (y - x) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [hM]
    have h := mul_nonneg (sub_nonneg.mpr hdist) (norm_nonneg (y - x))
    nlinarith only [hG, h]
  · rintro ⟨a, _, ha⟩
    have h₁ := ha (-1) (by norm_num [G])
    have h₂ := ha 1 (by norm_num [G])
    linarith

end FacchineiPang.Chapter08
