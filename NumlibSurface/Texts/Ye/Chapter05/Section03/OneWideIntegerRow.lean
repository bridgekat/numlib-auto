/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.SparseIntegerMargin
import Numlib.Analysis.Normed.Lp.PiLp

/-!
# Ye, Section 5.3.2: Determinant bounds with one separately bounded row

A minor of an integer matrix with one row replaced by a row of bounded real entries is bounded by a
power of two in which that row's exponent counts once and the other rows contribute their binary
widths. This handles the cap row in the integer-data part of Theorem 5.10 of [ye1997interior].

## Main results

* `Ye.abs_det_replacedRow_minor_le_pow`: the bound on the minors.
-/

open Matrix WithLp
open scoped BigOperators Matrix

namespace Ye

private theorem one_add_abs_le_pow (z : ℤ) :
    1 + |(z : ℝ)| ≤ 2 ^ sparseIntegerWidth z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sparseIntegerWidth, ite_eq_right hz, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast, Nat.log2_eq_log_two]
  have h : 1 + z.natAbs ≤ 2 ^ (Nat.log 2 z.natAbs + 1) := by
    simpa only [Nat.succ_eq_add_one, Nat.add_comm] using
      (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two z.natAbs))
  exact_mod_cast h

private theorem sum_abs_le_pow_sum_sparseWidth {k : Type*} [Fintype k] (v : k → ℤ) :
    (∑ j, |(v j : ℝ)|) ≤ 2 ^ (∑ j, sparseIntegerWidth (v j)) := by
  classical
  have hp (s : Finset k) : 1 + (∑ j ∈ s, |(v j : ℝ)|) ≤ ∏ j ∈ s, (1 + |(v j : ℝ)|) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
      have hs : 0 ≤ ∑ i ∈ s, |(v i : ℝ)| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      nlinarith only [mul_nonneg (abs_nonneg (v j : ℝ)) hs]
  refine (le_add_of_nonneg_left zero_le_one).trans ((hp Finset.univ).trans ?_)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ one_add_abs_le_pow (v j))

/-- A separately bounded row contributes its exponent at most once to
every minor. The other rows are charged by the integer coefficient widths.
This applies even when the replacement row has rational or real entries. -/
theorem abs_det_replacedRow_minor_le_pow
    {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m n ℤ) (i₀ : m) (v : n → ℝ) {T : ℕ}
    (hv : ∑ j, |v j| ≤ 2 ^ T) (r : k ↪ m) (c : k ↪ n) :
    |(((A.map (Int.castRingHom ℝ)).updateRow i₀ v).submatrix r c).det| ≤
      2 ^ ((∑ i, ∑ j, sparseIntegerWidth (A i j)) + T) := by
  classical
  let : LinearOrder k := LinearOrder.lift' (Fintype.equivFin k) (Fintype.equivFin k).injective
  let M := ((A.map (Int.castRingHom ℝ)).updateRow i₀ v).submatrix r c
  let W (i : m) := (∑ j, sparseIntegerWidth (A i j)) + if i = i₀ then T else 0
  change |M.det| ≤ _
  rw [← det_transpose M, ← Real.norm_eq_abs]
  refine (norm_det_le_prod_sqrt_sum_norm_sq Mᵀ).trans ?_
  have hr (i : k) : Real.sqrt (∑ j, ‖Mᵀ j i‖ ^ 2) ≤ (2 : ℝ) ^ W (r i) := by
    have hnorm := PiLp.norm_toLp_two_le_norm_toLp_one (M i)
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L1] at hnorm
    simp only [Real.norm_eq_abs] at hnorm
    change Real.sqrt (∑ j, |M i j| ^ 2) ≤ _
    refine hnorm.trans ?_
    by_cases h : r i = i₀
    · have he (j : k) : M i j = v (c j) := by
        change ((A.map (Int.castRingHom ℝ)).updateRow i₀ v) (r i) (c j) = _
        rw [h, updateRow_self]
      simp only [he, W, h, ite_true]
      calc
        _ ≤ ∑ j, |v j| := by
          rw [← Finset.sum_map (f := fun j ↦ |v j|)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ abs_nonneg _)
        _ ≤ _ := hv.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
    · have he (j : k) : M i j = (A (r i) (c j) : ℝ) := by
        change ((A.map (Int.castRingHom ℝ)).updateRow i₀ v) (r i) (c j) = _
        rw [updateRow_ne h]
        rfl
      simp only [he, W, h, ite_false, add_zero]
      refine (sum_abs_le_pow_sum_sparseWidth (fun j ↦ A (r i) (c j))).trans ?_
      apply pow_le_pow_right₀ (by norm_num)
      rw [← Finset.sum_map (f := fun j ↦ sparseIntegerWidth (A (r i) j))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hr i)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply pow_le_pow_right₀ (by norm_num)
  calc
    _ ≤ ∑ i, W i := by
      rw [← Finset.sum_map (f := W)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by simp [W, Finset.sum_add_distrib]

end Ye
