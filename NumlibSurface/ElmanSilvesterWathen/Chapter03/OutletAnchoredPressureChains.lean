/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Alternating pressure chains anchored at the open outlet -/

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

private theorem chain_sq_le (u : ℕ → ℝ) {L N : ℕ} (hu : u N = 0) :
    (∑ i ∈ Finset.Ico L N, u i ^ 2) ≤
      (N : ℝ) ^ 2 * ∑ i ∈ Finset.Ico L N, (u i - u (i + 1)) ^ 2 := by
  let E := ∑ i ∈ Finset.Ico L N, (u i - u (i + 1)) ^ 2
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htel (i : ℕ) (hi : i ≤ N) : (∑ j ∈ Finset.Ico i N, (u j - u (j + 1))) = u i := by
    rw [Finset.sum_Ico_eq_sub _ hi, Finset.sum_range_sub', Finset.sum_range_sub', hu]
    ring
  have hpoint (i : ℕ) (hi : i ∈ Finset.Ico L N) : u i ^ 2 ≤ (N : ℝ) * E := by
    obtain ⟨hil, hin⟩ := Finset.mem_Ico.mp hi
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.Ico i N)
      (fun _ => 1) (fun j => u j - u (j + 1))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [htel i hin.le, Nat.card_Ico] at hcs
    have hsub : (∑ j ∈ Finset.Ico i N, (u j - u (j + 1)) ^ 2) ≤ E :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_Ico.mpr ⟨hil.trans (Finset.mem_Ico.mp hj).1,
          (Finset.mem_Ico.mp hj).2⟩) (fun _ _ _ => sq_nonneg _)
    exact hcs.trans (mul_le_mul (by exact_mod_cast Nat.sub_le N i) hsub
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN)
  calc
    _ ≤ ∑ _ ∈ Finset.Ico L N, (N : ℝ) * E := Finset.sum_le_sum fun i hi => hpoint i hi
    _ = ((N - L : ℕ) : ℝ) * ((N : ℝ) * E) := by simp [nsmul_eq_mul, Nat.card_Ico]
    _ ≤ (N : ℝ) * ((N : ℝ) * E) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N L) (mul_nonneg hN hE)
    _ = _ := by rw [pow_two, mul_assoc]

private theorem interlaced_sq_le (u v : ℕ → ℝ) {L N : ℕ} (hu : u N = 0) (hv : v N = 0) :
    (∑ i ∈ Finset.Ico L N, (u i ^ 2 + v i ^ 2)) ≤
      (N : ℝ) ^ 2 * ∑ i ∈ Finset.Ico L N,
        ((u i - v (i + 1)) ^ 2 + (v i - u (i + 1)) ^ 2) := by
  let a (i : ℕ) := if i % 2 = 0 then u i else v i
  let b (i : ℕ) := if i % 2 = 0 then v i else u i
  have ha : a N = 0 := by simp [a, hu, hv]
  have hb : b N = 0 := by simp [b, hu, hv]
  have h₀ (i : ℕ) : a i ^ 2 + b i ^ 2 = u i ^ 2 + v i ^ 2 := by
    by_cases h : i % 2 = 0 <;> simp [a, b, h, add_comm]
  have h₁ (i : ℕ) :
      (a i - a (i + 1)) ^ 2 + (b i - b (i + 1)) ^ 2 =
        (u i - v (i + 1)) ^ 2 + (v i - u (i + 1)) ^ 2 := by
    by_cases hi : i % 2 = 0
    · have hn : (i + 1) % 2 ≠ 0 := by omega
      simp [a, b, hi, hn]
    · have hn : (i + 1) % 2 = 0 := by omega
      simp [a, b, hi, hn, add_comm]
  have h := add_le_add (chain_sq_le a (L := L) ha) (chain_sq_le b (L := L) hb)
  rw [← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib] at h
  simpa only [h₀, h₁] using h

private theorem pair_cover (f : ℕ → ℝ) {L H : ℕ} (hLH : L + 2 ≤ H) :
    (∑ j ∈ Finset.Ico L H, f j ^ 2) ≤
      ∑ j ∈ Finset.Ico L (H - 1), (f j ^ 2 + f (j + 1) ^ 2) := by
  have htop : H - 1 + 1 = H := by omega
  have h12 : H - 2 + 1 = H - 1 := by omega
  have hsum := Finset.sum_Ico_add_eq_sum_Ico_add_one (show L ≤ H - 1 by omega)
    (fun j => f j ^ 2)
  rw [htop] at hsum
  have hlast := Finset.single_le_sum (s := Finset.Ico L (H - 1))
    (f := fun j => f (j + 1) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_Ico.mpr (show L ≤ H - 2 ∧ H - 2 < H - 1 by omega))
  rw [h12] at hlast
  rw [← hsum, Finset.sum_add_distrib]
  exact add_le_add_right hlast _

/-- Extending the pressure by zero at the outlet controls its squared
coefficients by the two families of diagonal grid differences. Adjacent
row pairs cover every row of a band with at least two rows. -/
theorem outletAnchoredPressureGrid_sq_le (u : ℕ → ℕ → ℝ) {L N J H : ℕ}
    (hJH : J + 2 ≤ H) (hzero : ∀ j, u N j = 0) :
    (∑ j ∈ Finset.Ico J H, ∑ i ∈ Finset.Ico L N, u i j ^ 2) ≤
      (N : ℝ) ^ 2 * ∑ j ∈ Finset.Ico J (H - 1), ∑ i ∈ Finset.Ico L N,
        ((u i j - u (i + 1) (j + 1)) ^ 2 + (u i (j + 1) - u (i + 1) j) ^ 2) := by
  have hrow :
      (∑ j ∈ Finset.Ico J H, ∑ i ∈ Finset.Ico L N, u i j ^ 2) ≤
        ∑ j ∈ Finset.Ico J (H - 1), ∑ i ∈ Finset.Ico L N,
          (u i j ^ 2 + u i (j + 1) ^ 2) := by
    rw [Finset.sum_comm, Finset.sum_comm
      (s := Finset.Ico J (H - 1)) (t := Finset.Ico L N)]
    exact Finset.sum_le_sum fun i _ => pair_cover (u i) hJH
  refine hrow.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact interlaced_sq_le (fun i => u i j)
    (fun i => u i (j + 1))
    (hzero j) (hzero (j + 1))

end

end ElmanSilvesterWathen.Chapter03
