/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicChart
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapRadius

/-!
# Ye, Section 5.3.2: Magnitudes of the homogeneous iterates

For integer data with independent rows, every coordinate of a normalized interior point of (HSDP),
including the free multipliers, is bounded by a power of two linear in the input width. This bounds
the rounding in the bit-complexity version of the algorithm of Section 5.3.2 of [ye1997interior].

## Main results

* `Ye.homogeneousAffineCoordinates_abs_le_binary`: the bound on the coordinates.
-/

open Matrix Set
open scoped Matrix Matrix.Norms.L2Operator

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- For full-row-rank integer data, all packed coordinates of a normalized interior
iterate, including the free multipliers, have magnitudes bounded by a power of two
whose exponent is linear in the input bit length. -/
theorem homogeneousAffineCoordinates_abs_le_binary (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A) {q : HomogeneousSelfDualPoint m n}
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1 / 2)
    (hq : q ∈ homogeneousCentralNeighborhood I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) η) (hθ : q.theta ≤ 1)
    (j : HomogeneousSupportColumn m n) :
    |homogeneousAffineCoordinates q j| ≤ (2 : ℝ) ^ (5 * I.bitSize + 4) := by
  classical
  let P := I.toLinearProgram
  let L := I.bitSize
  let D := (2 : ℝ) ^ L
  let N : ℝ := Fintype.card (n ⊕ Unit)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hdim := integerLinearProgram_card_sum_le_bitSize I
  have hN : N ≤ D := by
    have hh : Fintype.card (n ⊕ Unit) ≤ 2 ^ L := by
      simp only [Fintype.card_sum, Fintype.card_unit]
      exact (show Fintype.card n + 1 ≤ L + 1 by dsimp only [L]; omega).trans
        (Nat.succ_le_of_lt L.lt_two_pow_self)
    dsimp only [N, D]
    exact_mod_cast hh
  have hn : (Fintype.card n : ℝ) ≤ D := by
    refine le_trans ?_ hN
    simp [N, Fintype.card_sum]
  have hm : (Fintype.card m : ℝ) ≤ D := by
    have hh : Fintype.card m ≤ 2 ^ L :=
      (show Fintype.card m ≤ L by dsimp only [L]; omega).trans L.lt_two_pow_self.le
    dsimp only [D]
    exact_mod_cast hh
  have hc (i : n) : |P.c i| ≤ D := by
    have he : (I.c i).natAbs.log2 + 1 ≤ L := by
      have hh := Finset.single_le_sum (s := Finset.univ)
        (f := fun j ↦ (I.c j).natAbs.log2 + 1) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
        (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
      omega
    change |(I.c i : ℝ)| ≤ D
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
    rw [Nat.log2_eq_log_two]
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two (I.c i).natAbs).le
  have hw : (∑ i, ∑ j, sparseIntegerWidth (I.Aᵀ i j)) ≤ L := by
    calc
      _ ≤ ∑ i, ∑ j, ((I.A j i).natAbs.log2 + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        by_cases h : I.A j i = 0 <;> simp [sparseIntegerWidth, h]
      _ ≤ _ := by
        change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
          (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
        omega
  have hb := homogeneousCentralNeighborhood_augmentedCoordinateBounds hη hη₁ hq hθ
  have hτ : 0 < q.tau := hq.1.2.2.1
  have hτHi : q.tau ≤ 2 * D := (hb (.inr ())).1.2.trans
    (mul_le_mul_of_nonneg_left hN zero_le_two)
  have hsHi (i : n) : q.s i ≤ 2 * D := (hb (.inl i)).2.2.trans
    (mul_le_mul_of_nonneg_left hN zero_le_two)
  have hθ₀ : 0 ≤ q.theta := by
    have hf : q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1) :=
      ⟨hq.1.1, fun i ↦ (hq.1.2.1 i).le, hτ.le,
        fun i ↦ (hq.1.2.2.2.1 i).le, hq.1.2.2.2.2.le⟩
    rw [← homogeneousSelfDualMean_eq_theta_of_unitStart hf, homogeneousSelfDualMean]
    exact div_nonneg (add_nonneg (dotProduct_nonneg_of_nonneg hf.2.1 hf.2.2.2.1)
      (mul_nonneg hf.2.2.1 hf.2.2.2.2)) (by positivity)
  let b (i : n) := (q.tau - q.theta) * P.c i + q.theta - q.s i
  have hEq : P.Aᵀ *ᵥ q.y = b := by
    have he := hq.1.1.2.1
    rw [homogeneousSelfDualOffsets_unitStart] at he
    funext i
    have hi := congrFun he i
    change -(P.Aᵀ *ᵥ q.y) i + q.tau * P.c i - q.theta * (P.c i - 1) = q.s i at hi
    change (P.Aᵀ *ᵥ q.y) i = (q.tau - q.theta) * P.c i + q.theta - q.s i
    linarith only [hi]
  have hbNorm : ‖b‖ ≤ 8 * D ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have ha : |q.tau - q.theta| ≤ 2 * D + 1 := by
      exact (abs_sub _ _).trans (by
        rw [abs_of_pos hτ, abs_of_nonneg hθ₀]
        linarith only [hτHi, hθ])
    have hmul := mul_le_mul ha (hc i) (abs_nonneg _) (by positivity)
    have hs := hq.1.2.2.2.1 i
    change |(q.tau - q.theta) * P.c i + q.theta - q.s i| ≤ _
    calc
      _ ≤ |(q.tau - q.theta) * P.c i + q.theta| + |q.s i| := abs_sub ..
      _ ≤ |(q.tau - q.theta) * P.c i| + |q.theta| + |q.s i| :=
        add_le_add (abs_add_le ..) le_rfl
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hθ₀, abs_of_pos hs]
        nlinarith only [hmul, hθ, hsHi i, hD, mul_nonneg hD₀ (sub_nonneg.mpr hD)]
  have hPinv : ‖P.Aᵀ.pinv‖ ≤ 2 * D ^ 2 := by
    have he := pinv_integer_norm_le_sparseWidth I.Aᵀ
    change ‖P.Aᵀ.pinv‖ ≤ (P.Aᵀ.rank : ℝ) * 2 ^ (_ + 1) at he
    have hrank : (P.Aᵀ.rank : ℝ) ≤ Fintype.card m := by exact_mod_cast rank_le_card_width P.Aᵀ
    calc
      _ ≤ D * (2 : ℝ) ^ (L + 1) := he.trans
        (mul_le_mul (hrank.trans hm) (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hw 1))
          (by positivity) hD₀)
      _ = _ := by rw [pow_succ]; change D * (D * 2) = _; ring
  have hY : ‖q.y‖ ≤ 16 * D ^ 5 := by
    have hy : P.Aᵀ.pinv *ᵥ b = q.y := by
      rw [← hEq, mulVec_mulVec, pinv_mul_self_of_linearIndependent (by simpa using hA), one_mulVec]
    have hroot : Real.sqrt (Fintype.card n) ≤ D := by
      apply (Real.sqrt_le_left hD₀).2
      exact hn.trans (by nlinarith only [mul_nonneg hD₀ (sub_nonneg.mpr hD)])
    calc
      _ ≤ ‖P.Aᵀ.pinv‖ * Real.sqrt (Fintype.card n) * ‖b‖ := hy ▸ P.Aᵀ.pinv_mulVec_supNorm_le b
      _ ≤ 2 * D ^ 2 * D * (8 * D ^ 2) :=
        mul_le_mul (mul_le_mul hPinv hroot (Real.sqrt_nonneg _) (by positivity)) hbNorm
          (by positivity) (by positivity)
      _ = _ := by ring
  have hOut : (2 : ℝ) ^ (5 * I.bitSize + 4) = 16 * D ^ 5 := by
    rw [pow_add, mul_comm 5 I.bitSize, pow_mul]
    norm_num [D, L]
    ring
  have hsmall : 2 * D ≤ 16 * D ^ 5 := by
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hD (n := 4)) hD₀
    nlinarith only [h, hD]
  rw [hOut]
  rcases j with (((i | i) | i) | i)
  · have hnorm := norm_le_pi_norm q.y i
    exact (by simpa [homogeneousAffineCoordinates, homogeneousSelfDualSkewPrimal, Real.norm_eq_abs]
      using hnorm : |homogeneousAffineCoordinates q (.inl (.inl (.inl i)))| ≤ ‖q.y‖).trans hY
  · change |q.theta| ≤ _
    rw [abs_of_nonneg hθ₀]
    exact hθ.trans ((show 1 ≤ 2 * D by linarith only [hD]).trans hsmall)
  · have hi : homogeneousAffineCoordinates q (.inl (.inr i)) = hsdAugmentedPrimal q i := rfl
    rw [hi, abs_of_pos (hsdAugmentedPrimal_pos hq.1 i)]
    exact (hb i).1.2.trans ((mul_le_mul_of_nonneg_left hN zero_le_two).trans hsmall)
  · change |homogeneousSelfDualSkewSlack q i| ≤ _
    rw [abs_of_pos (hsdAugmentedSlack_pos hq.1 i)]
    exact (hb i).2.2.trans ((mul_le_mul_of_nonneg_left hN zero_le_two).trans hsmall)

end Ye
