/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianPressureDecay

/-! # Discrete variance on a square array of pressure coefficients -/

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Finset

private theorem row_pair_sq_le (g : ℕ → ℝ) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (g i - g j) ^ 2 ≤ (n : ℝ) * ∑ k ∈ range (n - 1), (g k - g (k + 1)) ^ 2 := by
  wlog hij : i ≤ j generalizing i j
  · rw [show (g i - g j) ^ 2 = (g j - g i) ^ 2 by ring]
    exact this hj hi (Nat.le_of_not_ge hij)
  have htel : ∑ k ∈ Ico i j, (g k - g (k + 1)) = g i - g j := by
    rw [sum_Ico_eq_sub _ hij, sum_range_sub', sum_range_sub']
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq (R := ℝ) (Ico i j) (fun _ => 1)
    (fun k => g k - g (k + 1))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [htel, Nat.card_Ico] at hcs
  refine hcs.trans (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  · exact_mod_cast (Nat.sub_le j i).trans hj.le
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro k hk
    obtain ⟨_, hkj⟩ := mem_Ico.mp hk
    exact mem_range.mpr (by omega)

/-- A square array's variance is bounded by the sums of squared horizontal
and vertical nearest-neighbor differences, with quadratic side-length scaling. -/
theorem squareGrid_variance_le_neighborDifferences {m : ℕ} (hm : 0 < m) (u : ℕ × ℕ → ℝ) :
    let cells := range m ×ˢ range m
    let μ := (∑ z ∈ cells, u z) / (m : ℝ) ^ 2
    (∑ z ∈ cells, (u z - μ) ^ 2) ≤ 2 * (m : ℝ) ^ 2 *
      ((∑ j ∈ range m, ∑ i ∈ range (m - 1), (u (i, j) - u (i + 1, j)) ^ 2) +
       (∑ i ∈ range m, ∑ j ∈ range (m - 1), (u (i, j) - u (i, j + 1)) ^ 2)) := by
  intro cells μ
  let H (j : ℕ) := ∑ i ∈ range (m - 1), (u (i, j) - u (i + 1, j)) ^ 2
  let V (i : ℕ) := ∑ j ∈ range (m - 1), (u (i, j) - u (i, j + 1)) ^ 2
  let b := (m : ℝ)
  have hb : 0 < b := Nat.cast_pos.mpr hm
  have hC : (cells.card : ℝ) = b ^ 2 := by
    simp only [cells, card_product, card_range, Nat.cast_mul, b, pow_two]
  have hp (z : ℕ × ℕ) :
      b ^ 2 * (u z - μ) ^ 2 ≤ ∑ w ∈ cells, (u z - u w) ^ 2 := by
    have hmean : (∑ w ∈ cells, (u z - u w)) = b ^ 2 * (u z - μ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hC, mul_sub]
      change b ^ 2 * u z - (∑ w ∈ cells, u w) =
        b ^ 2 * u z - b ^ 2 * ((∑ w ∈ cells, u w) / b ^ 2)
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')]
    have hcs := sum_mul_sq_le_sq_mul_sq (R := ℝ) cells
      (fun _ => 1) (fun w => u z - u w)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hmean, hC] at hcs
    apply le_of_mul_le_mul_left _ (pow_pos hb 2)
    convert hcs using 1
    ring
  have hpair {z w : ℕ × ℕ} (hz : z ∈ cells) (hw : w ∈ cells) :
      (u z - u w) ^ 2 ≤ (2 * b) * (H z.2 + V w.1) := by
    obtain ⟨hzi, hzj⟩ := mem_product.mp hz
    obtain ⟨hwi, hwj⟩ := mem_product.mp hw
    have hx : (u z - u (w.1, z.2)) ^ 2 ≤ b * H z.2 :=
      row_pair_sq_le (fun i => u (i, z.2)) (mem_range.mp hzi) (mem_range.mp hwi)
    have hy : (u (w.1, z.2) - u w) ^ 2 ≤ b * V w.1 :=
      row_pair_sq_le (fun j => u (w.1, j)) (mem_range.mp hzj) (mem_range.mp hwj)
    nlinarith only [hx, hy, sq_nonneg (u z - 2 * u (w.1, z.2) + u w)]
  have hH : ∑ z ∈ cells, H z.2 = b * ∑ j ∈ range m, H j := by
    simp only [cells, sum_product, sum_const, card_range, nsmul_eq_mul, b]
  have hV : ∑ z ∈ cells, V z.1 = b * ∑ i ∈ range m, V i := by
    simp only [cells, sum_product, sum_const, card_range, nsmul_eq_mul, b, ← mul_sum]
  have hsum :
      (∑ z ∈ cells, ∑ w ∈ cells, (2 * b) * (H z.2 + V w.1)) =
        2 * b ^ 4 * ((∑ j ∈ range m, H j) + ∑ i ∈ range m, V i) := by
    simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hC, hH, hV]
    ring
  change (∑ z ∈ cells, (u z - μ) ^ 2) ≤
    2 * b ^ 2 * ((∑ j ∈ range m, H j) + ∑ i ∈ range m, V i)
  apply le_of_mul_le_mul_left _ (pow_pos hb 2)
  calc
    _ = ∑ z ∈ cells, b ^ 2 * (u z - μ) ^ 2 := mul_sum _ _ _
    _ ≤ ∑ z ∈ cells, ∑ w ∈ cells, (u z - u w) ^ 2 := sum_le_sum fun z _ => hp z
    _ ≤ ∑ z ∈ cells, ∑ w ∈ cells, (2 * b) * (H z.2 + V w.1) :=
      sum_le_sum fun z hz => sum_le_sum fun w hw => hpair hz hw
    _ = _ := hsum.trans (by ring)

end

end ElmanSilvesterWathen.Chapter03
