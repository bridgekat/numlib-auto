/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedCondition

/-!
# Ye, Section 5.2.2: Exact termination for encoded rational data

The integer-data part of Theorem 5.4 of [ye1997interior]: an exact solution is generated in
$O(\sqrt n L)$ iterations. This module bounds the exponents of Exercise 5.4 linearly in the dense
entry width $B$ of the data, bounds the initial gap by the width $S$ of the starting point, and
proves the iteration bound of order $\sqrt n(B + S)$ for the predictor–corrector algorithm.

## Main results

* Theorem 5.4, `Ye.EncodedLinearProgram.theorem_5_4_encoded_predictorCorrector`: the iteration bound
  for encoded data.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem one_le_entryWidth (x : BinaryRational) : 1 ≤ x.bitSize := by
  unfold BinaryRational.bitSize
  omega

private theorem card_le_entryWidth_sum {ι : Type*} [Fintype ι] (x : ι → BinaryRational) :
    Fintype.card ι ≤ ∑ i, (x i).bitSize := by
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_one] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ ↦ one_le_entryWidth (x i))

/-- The dense binary width includes at least one bit for each primal coordinate. -/
theorem card_variables_le_bitSize (D : EncodedLinearProgram m n) :
    Fintype.card n ≤ D.bitSize := (card_le_entryWidth_sum D.c).trans (by
      unfold bitSize
      omega)

private theorem card_rows_le_bitSize (D : EncodedLinearProgram m n) :
    Fintype.card m ≤ D.bitSize := (card_le_entryWidth_sum D.b).trans (by
      unfold bitSize
      omega)

private theorem sq_card_rows_le_bitSize (D : EncodedLinearProgram m n)
    (hA : LinearIndependent ℝ D.toLinearProgram.A) :
    Fintype.card m ^ 2 ≤ D.bitSize := by
  have hdim := hA.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hsize : (Fintype.card m) * (Fintype.card n) ≤ ∑ i, ∑ j, (D.A i j).bitSize := by
    simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset m)) fun i _ ↦ card_le_entryWidth_sum (D.A i))
  rw [pow_two]
  exact (Nat.mul_le_mul_left _ hdim).trans (hsize.trans (by unfold bitSize; omega))

/-- With independent constraint rows, the condition exponent is linear in the
dense input width. -/
theorem conditionExponent_le_bitSize (D : EncodedLinearProgram m n)
    (hA : LinearIndependent ℝ D.toLinearProgram.A) :
    D.conditionExponent ≤ 9 * D.bitSize := by
  have hm := D.card_rows_le_bitSize
  have hn := D.card_variables_le_bitSize
  have hsq := D.sq_card_rows_le_bitSize hA
  unfold conditionExponent
  omega

/-- With independent constraint rows, the complementarity exponent is linear in
the dense input width. -/
theorem complementarityExponent_le_bitSize (D : EncodedLinearProgram m n)
    (hA : LinearIndependent ℝ D.toLinearProgram.A) :
    D.complementarityExponent ≤ 3 * D.bitSize := by
  have hsq := D.sq_card_rows_le_bitSize hA
  unfold complementarityExponent
  omega

/-- The total length of the given starting primal vector and dual slack. -/
def startBitSize (u s : n → BinaryRational) : ℕ :=
  (∑ i, (u i).bitSize) + ∑ i, (s i).bitSize

/-- The objective gap at a strictly feasible starting pair is controlled by the
explicitly encoded primal and slack components of that pair. -/
theorem gap_le_of_encodedStart (D : EncodedLinearProgram m n)
    (q : PrimalDualPotentialState D.toLinearProgram) (u s : n → BinaryRational)
    (hu : ∀ i, q.x i = (u i).value) (hs : ∀ i, q.ys.2 i = (s i).value) :
    q.gap ≤ (2 : ℝ) ^ (Fintype.card n + startBitSize u s) := by
  have hB (i : n) : q.x i * q.ys.2 i ≤ 2 ^ startBitSize u s := by
    have hfu : (u i).bitSize ≤ ∑ j, (u j).bitSize :=
      Finset.single_le_sum (f := fun j ↦ (u j).bitSize)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hfs : (s i).bitSize ≤ ∑ j, (s j).bitSize :=
      Finset.single_le_sum (f := fun j ↦ (s j).bitSize)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hux := (le_abs_self _).trans (u i).abs_value_le_pow
    have hsx := (le_abs_self _).trans (s i).abs_value_le_pow
    have hb : q.x i * q.ys.2 i ≤ (2 : ℝ) ^ (u i).bitSize * 2 ^ (s i).bitSize :=
      mul_le_mul (hu i ▸ hux) (hs i ▸ hsx) (q.dualInterior.2 i).le (by positivity)
    rw [← pow_add] at hb
    exact hb.trans (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add hfu hfs))
  rw [q.gap_eq_dotProduct, dotProduct, pow_add]
  calc
    _ ≤ ∑ _ : n, (2 : ℝ) ^ startBitSize u s := Finset.sum_le_sum fun i _ ↦ hB i
    _ = (Fintype.card n : ℝ) * 2 ^ startBitSize u s := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
      have hN : (Fintype.card n : ℝ) ≤ 2 ^ Fintype.card n := by
        exact_mod_cast (Fintype.card n).lt_two_pow_self.le
      exact mul_le_mul_of_nonneg_right hN (by positivity)

/-- **Theorem 5.4** of [ye1997interior]. The rational predictor–corrector
termination count is bounded by an explicit quantity of order
$\sqrt n\,(B+S)$, where $B$ is the dense LP entry width and $S$ is the
width of the supplied starting primal and slack vectors. -/
theorem theorem_5_4_encoded_predictorCorrector [Nonempty n] [DecidableEq m] [DecidableEq n]
    (D : EncodedLinearProgram m n) (hA : LinearIndependent ℝ D.toLinearProgram.A)
    (q₀ : PrimalDualPotentialState D.toLinearProgram)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo D.toLinearProgram (1 / 4))
    (u s : n → BinaryRational)
    (hu : ∀ i, q₀.x i = (u i).value) (hs : ∀ i, q₀.ys.2 i = (s i).value) :
    let L := 10 * D.bitSize + startBitSize u s
    ∃ (ε : ℝ) (hε : 0 < ε),
      ∃ k ≤ ⌈2 * Real.sqrt (Fintype.card n : ℝ) *
        ((11 / 2) * (L : ℝ) * Real.log 2 + Real.log (8 / 3))⌉₊,
        ∃ p, lpTryExactTermination (predictorCorrectorRun D.toLinearProgram hA hε q₀ hq₀ k) =
          some p ∧ D.toLinearProgram.strictlyComplementary p.1 p.2 := by
  classical
  intro L
  let P := D.toLinearProgram
  obtain ⟨x, ys, hcomp⟩ := (P.strict_complementarity_theorem_1_14
    ⟨q₀.x, q₀.primalInterior.1⟩ ⟨q₀.ys, q₀.dualInterior.1⟩).1
  let F : Set n := {j | 0 < x j}
  let I := F.toFinite.toFinset
  have hI : (↑I : Set n) = {j | 0 < x j} := F.toFinite.coe_toFinset
  have hn := D.card_variables_le_bitSize
  have hL : Fintype.card n ≤ L := by dsimp only [L]; omega
  have hN : (Fintype.card n : ℝ) ≤ 2 ^ L := by
    have h : (Fintype.card n : ℝ) ≤ 2 ^ Fintype.card n := by
      exact_mod_cast (Fintype.card n).lt_two_pow_self.le
    exact h.trans (pow_le_pow_right₀ (by norm_num) hL)
  have hg : q₀.gap ≤ (2 : ℝ) ^ L := (D.gap_le_of_encodedStart q₀ u s hu hs).trans
    (pow_le_pow_right₀ (by norm_num) (by dsimp only [L]; omega))
  have hζ : projectionConditionBound P.A I ≤ (2 : ℝ) ^ L :=
    (D.projectionConditionBound_le_binary I).trans
      (pow_le_pow_right₀ (by norm_num) ((D.conditionExponent_le_bitSize hA).trans (by
        dsimp only [L]
        omega)))
  have hξ : ((2 : ℝ) ^ L)⁻¹ ≤ strictComplementaritySize P :=
    (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) ((D.complementarityExponent_le_bitSize hA).trans (by
        dsimp only [L]
        omega)))).trans (D.strictComplementaritySize_ge_binary q₀ hA)
  obtain ⟨hε, k, hk, p, hp, hpopt, _⟩ :=
    theorem_5_4_predictorCorrector_of_pow_bounds P hA q₀ hq₀ hcomp I hI L hg hζ hξ hN
  exact ⟨_, hε, k, hk, p, hp, hpopt⟩

end EncodedLinearProgram

end Ye
