/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicRun
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerRun

/-!
# Ye, Section 5.3.2: Exact termination after the dyadic run

For integer data with independent rows, a dyadic target for $\theta$ computed from the input bit
length suffices for the termination test of Section 5.3.2 of [ye1997interior], so the bounded-width
run followed by the exact face projection returns a strictly self-complementary solution.

## Main results

* `Ye.exists_homogeneousDyadicRun_exact`: the dyadic run reaches a point where the exact test
  succeeds.
-/

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A dyadic stopping exponent computed from the original data bit length. -/
def homogeneousDyadicTerminationExponent (I : IntegerLinearProgram m n) : ℕ :=
  30 * I.bitSize + 25

/-- The data-only dyadic target is sufficient for the exact support correction
of a strictly self-complementary homogeneous solution. -/
theorem exists_homogeneousDyadicTolerance_le_supportTolerance (I : IntegerLinearProgram m n) :
    ∃ z, IsHomogeneousTerminationSolution I.toLinearProgram z ∧
      ((2 : ℝ) ^ homogeneousDyadicTerminationExponent I)⁻¹ ≤
        homogeneousSupportCorrectionTolerance I.toLinearProgram z (1 / 4) := by
  let L := I.bitSize
  let N : ℝ := Fintype.card n + 1
  let P := I.toLinearProgram
  obtain ⟨z, hz, hc⟩ := exists_homogeneousAffineCorrectionCondition_le_integer I
  let C := homogeneousAffineCorrectionCondition P z
  have hC : 0 < C := zero_lt_two.trans_le (homogeneousAffineCorrectionCondition_ge_two hz)
  have hC' : C ≤ (2 : ℝ) ^ (28 * L + 24) := hc
  have hN : 0 < N := by dsimp only [N]; positivity
  have hN' : N ≤ (2 : ℝ) ^ L := by
    have hdim := integerBitSize_card_add_le I
    have hn : Fintype.card n + 1 ≤ 2 ^ L :=
      (show Fintype.card n + 1 ≤ L + 1 by dsimp only [L]; omega).trans
        (Nat.succ_le_of_lt L.lt_two_pow_self)
    dsimp only [N]
    exact_mod_cast hn
  have htol : homogeneousSupportCorrectionTolerance P z (1 / 4) = (3 / 4) / (N ^ 2 * C) := by
    let s := homogeneousTerminationSize z
    let c := homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j}
    have hs : 0 < s := hz.size_bounds.1
    have hpos : 0 < 1 + c := by
      have h := homogeneousSupportCorrectionNorm_nonneg P {j | 0 < homogeneousTerminationPrimal z j}
      linarith only [show 0 ≤ c from h]
    change (1 - (1 / 4 : ℝ)) * s ^ 2 / (N ^ 2 * (2 * (1 + c))) =
      (3 / 4) / (N ^ 2 * (2 * (1 + c) / s ^ 2))
    field_simp [hs.ne', hpos.ne', hN.ne']
    ring
  have hden : N ^ 2 * C ≤ (2 : ℝ) ^ (30 * L + 24) := by
    calc
      _ ≤ ((2 : ℝ) ^ L) ^ 2 * (2 : ℝ) ^ (28 * L + 24) :=
        mul_le_mul (pow_le_pow_left₀ hN.le hN' 2) hC' hC.le (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  refine ⟨z, hz, ?_⟩
  change ((2 : ℝ) ^ (30 * L + 25))⁻¹ ≤ homogeneousSupportCorrectionTolerance P z (1 / 4)
  rw [htol]
  calc
    _ = (1 / 2 : ℝ) / (2 : ℝ) ^ (30 * L + 24) := by
      rw [show 30 * L + 25 = 30 * L + 24 + 1 by omega, pow_succ, mul_inv]
      ring
    _ ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ (30 * L + 24) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

/-- A bounded-width dyadic homogeneous trace on full-row-rank integer data reaches
an interior point at which the dense exact face probe returns a verified solution. -/
theorem exists_homogeneousDyadicRun_exact [Nonempty n] (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A) :
    let P := I.toLinearProgram
    let T := homogeneousDyadicTerminationExponent I
    let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
    ∃ (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
      (run : ℕ → HomogeneousSupportColumn m n → BinaryRational)
      (sol : HomogeneousSelfDualPoint m n),
      homogeneousDecodeBinaryPoint (run 0) = homogeneousSelfDualUnitStart m n ∧
      (∀ k, homogeneousDecodeBinaryPoint (run k) ∈
        homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4)) ∧
      (∀ k i, (run k i).bitSize ≤ homogeneousDyadicWidth I T) ∧
      (∀ k, IsHomogeneousDyadicTransition I C T (run k) (run (k + 1))) ∧
      (homogeneousDenseExactProbe P (homogeneousDecodeBinaryPoint (run K))).1 = some sol ∧
      IsHomogeneousTerminationSolution P sol := by
  classical
  intro P T K
  obtain ⟨C, hC⟩ := exists_homogeneousIntegerAffineChart I
  obtain ⟨run, hstart, hmem, hw, hstep, hθ⟩ := exists_homogeneousDyadicRun I hA C hC T
  obtain ⟨z, hz, hlim⟩ := exists_homogeneousDyadicTolerance_le_supportTolerance I
  obtain ⟨sol, hcorr, hsol⟩ := homogeneousSupportCorrection_of_tolerance (by norm_num)
    (by norm_num) (hmem K) hz (hθ.trans hlim)
  refine ⟨C, run, sol, hstart, hmem, hw, hstep, ?_, hsol⟩
  simp only [homogeneousDenseExactProbe, homogeneousDenseSupportCorrection_eq,
    Option.filter_eq_some_iff, decide_eq_true_eq]
  exact ⟨hcorr, hsol⟩

end Ye
