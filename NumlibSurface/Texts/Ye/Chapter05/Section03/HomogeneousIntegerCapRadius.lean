/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Conditioning.LeastSquares
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousCentralCap
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCondition

/-!
# Ye, Section 5.3.2: A dyadic cap radius for integer data

For integer data, the multipliers of every strictly self-complementary solution of (HSDP) are
bounded by a power of two linear in the input width, so the cap of the central-cap method for
Theorem 5.10 of [ye1997interior] can use this dyadic radius.

## Main results

* `Ye.homogeneousSplitCapRadius_binary_bounds`: every strictly self-complementary solution fits the
  dyadic cap radius.
-/

open Matrix
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem sparseWidth_le_denseWidth (z : ℤ) :
    sparseIntegerWidth z ≤ z.natAbs.log2 + 1 := by
  by_cases h : z = 0 <;> simp [sparseIntegerWidth, h]

/-- Every original row and column contributes at least one magnitude bit. -/
theorem integerLinearProgram_card_sum_le_bitSize (I : IntegerLinearProgram m n) :
    Fintype.card m + Fintype.card n ≤ I.bitSize := by
  change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
    (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
  have hb : Fintype.card m ≤ ∑ i, ((I.b i).natAbs.log2 + 1) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Nat.le_add_left 1 (I.b i).natAbs.log2)
  have hc : Fintype.card n ≤ ∑ j, ((I.c j).natAbs.log2 + 1) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      Nat.le_add_left 1 (I.c j).natAbs.log2)
  omega

private theorem abs_cast_le_pow_magnitudeWidth (z : ℤ) :
    |(z : ℝ)| ≤ 2 ^ (z.natAbs.log2 + 1) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.log2_eq_log_two]
  exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two z.natAbs).le

open scoped Classical in
/-- The integer HSD cap may use a dyadic radius whose exponent is linear
in the dense original integer input length. -/
theorem homogeneousSplitCapRadius_pinv_le_binary
    (I : IntegerLinearProgram m n) :
    homogeneousSplitCapRadius I.toLinearProgram I.toLinearProgram.A.pinv ≤
      (2 : ℝ) ^ (6 * I.bitSize + 3) := by
  classical
  let P := I.toLinearProgram
  let L := I.bitSize
  let D := (2 : ℝ) ^ L
  let M := (Fintype.card m : ℝ)
  let N := (Fintype.card n : ℝ) + 1
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hp : 0 ≤ D := zero_le_one.trans hD
  have hDim := integerLinearProgram_card_sum_le_bitSize I
  have hM : M ≤ D := by
    have hh : Fintype.card m ≤ 2 ^ L := by
      exact (show Fintype.card m ≤ L by omega).trans L.lt_two_pow_self.le
    dsimp only [M, D]
    exact_mod_cast hh
  have hN : N ≤ D := by
    have hh : Fintype.card n + 1 ≤ 2 ^ L :=
      (show Fintype.card n + 1 ≤ L + 1 by omega).trans (Nat.succ_le_of_lt L.lt_two_pow_self)
    dsimp only [N, D]
    exact_mod_cast hh
  have hn : (Fintype.card n : ℝ) ≤ D := by linarith only [hN]
  have hc (j : n) : |P.c j| ≤ D := by
    have he : (I.c j).natAbs.log2 + 1 ≤ L := by
      have hh := Finset.single_le_sum (s := Finset.univ)
        (f := fun k ↦ (I.c k).natAbs.log2 + 1) (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
        (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
      omega
    exact (abs_cast_le_pow_magnitudeWidth (I.c j)).trans (pow_le_pow_right₀ (by norm_num) he)
  have hwidth : (∑ i, ∑ j, sparseIntegerWidth (I.A i j)) ≤ L := by
    calc
      _ ≤ ∑ i, ∑ j, ((I.A i j).natAbs.log2 + 1) := by
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ sparseWidth_le_denseWidth _
      _ ≤ _ := by
        rw [Finset.sum_comm]
        change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
          (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
        omega
  have hrank : (P.A.rank : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast (rank_le_card_height P.A)
  have hJ (j : n) (i : m) : |P.A.pinv j i| ≤ 2 * D ^ 2 := by
    have he := norm_entry_le_l2_opNorm P.A.pinv j i
    rw [Real.norm_eq_abs] at he
    refine he.trans ((pinv_integer_norm_le_sparseWidth I.A).trans ?_)
    calc
      _ ≤ D * (2 : ℝ) ^ (L + 1) :=
        mul_le_mul (hrank.trans hM) (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity) hp
      _ = _ := by rw [pow_succ]; change D * (D * 2) = _; ring
  have hs :
      (∑ i : m, ∑ j : n, |P.A.pinv j i| * (|P.c j| + 1)) ≤
        M * (Fintype.card n : ℝ) * (4 * D ^ 3) := by
    calc
      _ ≤ ∑ _i : m, ∑ _j : n, 4 * D ^ 3 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hc' : |P.c j| + 1 ≤ 2 * D := by linarith only [hc j, hD]
        refine (mul_le_mul (hJ j i) hc' (by positivity) (by positivity)).trans_eq ?_
        ring
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hMN : M * (Fintype.card n : ℝ) ≤ D ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hM hn (by positivity) hp
  have hS : (∑ i : m, ∑ j : n, |P.A.pinv j i| * (|P.c j| + 1)) ≤ 4 * D ^ 5 := by
    exact (hs.trans (mul_le_mul_of_nonneg_right hMN (by positivity))).trans_eq (by ring)
  have hFinal :
      N * (∑ i : m, ∑ j : n, |P.A.pinv j i| * (|P.c j| + 1)) ≤ 4 * D ^ 6 := by
    exact (mul_le_mul hN hS (by positivity) hp).trans_eq (by ring)
  have hD6 : 1 ≤ D ^ 6 := one_le_pow₀ hD
  change 1 + N * (∑ i : m, ∑ j : n, |P.A.pinv j i| * (|P.c j| + 1)) ≤ _
  calc
    _ ≤ 8 * D ^ 6 := by linarith only [hFinal, hD6]
    _ = _ := by
      rw [pow_add, mul_comm 6 L, pow_mul]
      norm_num [D]
      ring

open scoped Classical in
/-- Every strictly self-complementary HSD point fits the explicit dyadic
cap radius for integer data. -/
theorem homogeneousSplitCapRadius_binary_bounds
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    {q : HomogeneousSelfDualPoint m n} (hq : IsHomogeneousTerminationSolution I.toLinearProgram q) :
    (∑ i, |q.y i|) ≤ (2 : ℝ) ^ (6 * I.bitSize + 3) :=
  (homogeneousSplitCapRadius_bounds I.toLinearProgram I.toLinearProgram.A.pinv
    (mul_pinv_of_linearIndependent hA) hq).trans (homogeneousSplitCapRadius_pinv_le_binary I)

end Ye
