/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.PseudoinverseBounds
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedSize
import NumlibSurface.Texts.Ye.Chapter05.Section02.Formulas

/-!
# Ye, Section 5.2.2: A binary bound on the projection condition number

Exercise 5.4 of [ye1997interior] asks to prove $\zeta(A, b, c) \le 2^L$ for integral data of size
$L$. This module bounds the condition number `Ye.projectionConditionBound` by a power of two
computed from the encoding, through the maximal nonsingular minors of $A_P$, so that $A_P$ may have
any rank.

## Main results

* Exercise 5.4, `Ye.EncodedLinearProgram.projectionConditionBound_le_binary`: $\zeta$ is at most a
  power of two given by the encoding.

## Deviations from the source

* **Exercise 5.4, the bound on $\zeta$** (reading). The exponent is computed from the given encoding
  in place of $L$. See `Ye.EncodedLinearProgram.projectionConditionBound_le_binary`.
-/

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Ye

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A binary exponent covering the inverse maximal minor and the complementary
column block in the projection condition bound. -/
def conditionExponent (D : EncodedLinearProgram m n) : ℕ :=
  Fintype.card m ^ 2 + 5 * Fintype.card m + Fintype.card n + 2 * D.bitSize

private theorem sum_embedding_le' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℕ) : ∑ i, f (e i) ≤ ∑ i, f i := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private def unitEntry {k : Type*} [DecidableEq k] (i j : k) : BinaryRational :=
  if i = j then ⟨1, 1, Nat.zero_lt_one⟩ else ⟨0, 1, Nat.zero_lt_one⟩

private theorem unitEntry_bitSize {k : Type*} [DecidableEq k] (i j : k) :
    (unitEntry i j).bitSize = 3 := by
  unfold unitEntry
  split <;> decide

private theorem unitEntry_value {k : Type*} [DecidableEq k] (i j : k) :
    (unitEntry i j).value = if i = j then 1 else 0 := by
  unfold unitEntry
  split <;> norm_num [BinaryRational.value]

/-- Each entry of the inverse of a nonsingular encoded minor is bounded
by its binary determinant exponent. -/
theorem inverseEntry_le (D : EncodedLinearProgram m n)
    {k : Type*} [Fintype k] [DecidableEq k] (r : k ↪ m) (c : k ↪ n)
    (hn : (D.toLinearProgram.A.submatrix r c).det ≠ 0) (i j : k) :
    |(D.toLinearProgram.A.submatrix r c)⁻¹ i j| ≤
      (2 : ℝ) ^ (Fintype.card k ^ 2 + 3 * Fintype.card k + D.bitSize) := by
  let a : EncodedSquareSystem k := fun l t ↦
    t.elim (unitEntry l j) (fun s ↦ D.A (r l) (c s))
  let M := D.toLinearProgram.A.submatrix r c
  have hM : a.coefficients = M := rfl
  have hs : a.coefficients *ᵥ M⁻¹.col j = a.rhs := by
    rw [hM, ← col_mul_eq_mulVec_col, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)]
    funext l
    change (1 : Matrix k k ℝ) l j = (unitEntry l j).value
    rw [unitEntry_value, Matrix.one_apply]
  obtain ⟨K, hK, _, hrep⟩ := a.exists_cramerRepresentation (hM ▸ hn) hs
  obtain ⟨N, hN, he⟩ := hrep i
  have hsum : (∑ l, ∑ s, (D.A (r l) (c s)).bitSize) ≤ D.bitSize := by
    calc
      _ ≤ ∑ l : k, ∑ s, (D.A (r l) s).bitSize := by
        exact Finset.sum_le_sum (fun l _ ↦ sum_embedding_le' c (fun j ↦ (D.A (r l) j).bitSize))
      _ ≤ ∑ l, ∑ s, (D.A l s).bitSize := sum_embedding_le' r (fun i ↦ ∑ s, (D.A i s).bitSize)
      _ ≤ _ := by unfold bitSize; omega
  have hExp : a.determinantExponent ≤ Fintype.card k ^ 2 + 3 * Fintype.card k + D.bitSize := by
    unfold EncodedSquareSystem.determinantExponent
    simp only [a, Fintype.sum_option, Option.elim_none, Option.elim_some,
      unitEntry_bitSize, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Nat.nsmul_eq_mul]
    omega
  have hKabs : (1 : ℝ) ≤ |(K : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hK)
  change |M⁻¹.col j i| ≤ _
  rw [he, abs_div]
  exact (div_le_self (abs_nonneg _) hKabs).trans
    (hN.trans (pow_le_pow_right₀ (by norm_num) hExp))

/-- **Exercise 5.4** of [ye1997interior]. The projection condition is bounded
by the given binary exponent of the encoded LP data. The maximal-minor proof
allows the proposed primal block to have arbitrary rank.

**Reading.** The source asks for $\zeta(A, b, c) \le 2^L$ with $L$ the size of the binary LP
data. The exponent here is `Ye.EncodedLinearProgram.conditionExponent` of the given encoding,
which is linear in its dense entry width when the constraint rows are independent
(`Ye.EncodedLinearProgram.conditionExponent_le_bitSize`). -/
theorem projectionConditionBound_le_binary [DecidableEq n] (D : EncodedLinearProgram m n)
    (I : Finset n) :
    projectionConditionBound D.toLinearProgram.A I ≤ (2 : ℝ) ^ D.conditionExponent := by
  classical
  let A := D.toLinearProgram.A
  let B := lpColumnBlock A I
  let C := lpColumnBlock A Iᶜ
  let R := B.rank
  let J := Fintype.card m
  let N := Fintype.card n
  obtain ⟨r, c, hdet⟩ := B.exists_det_submatrix_ne_zero
  have hr := B.injective_of_det_submatrix_ne_zero_left hdet
  have hc := B.injective_of_det_submatrix_ne_zero_right hdet
  let ri : Fin R ↪ m := ⟨r, hr⟩
  let ci : Fin R ↪ n := ⟨fun i ↦ (c i).val, Subtype.val_injective.comp hc⟩
  let M := B.submatrix r c
  have hM : A.submatrix ri ci = M := rfl
  have hR : R ≤ J := B.rank_le_card_height
  have hJpow : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast J.lt_two_pow_self.le
  have hNpow : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
  have hR' : (R : ℝ) ≤ 2 ^ J := (by exact_mod_cast hR : (R : ℝ) ≤ J).trans hJpow
  have hMentry (i j : Fin R) : ‖M⁻¹ i j‖ ≤ (2 : ℝ) ^ (R ^ 2 + 3 * R + D.bitSize) := by
    rw [Real.norm_eq_abs, ← hM]
    simpa only [Fintype.card_fin] using D.inverseEntry_le ri ci (hM ▸ hdet) i j
  have hMnorm : ‖M⁻¹‖ ≤ (2 : ℝ) ^ (J ^ 2 + 4 * J + D.bitSize) := by
    have hb := l2_opNorm_le_sqrt_card_mul_of_forall_norm_le M⁻¹ (by positivity) hMentry
    rw [lpOpNorm_two, Fintype.card_fin, ← pow_two,
      Real.sqrt_sq (by positivity : 0 ≤ (R : ℝ))] at hb
    refine hb.trans ?_
    have hE : R ^ 2 + 3 * R + D.bitSize ≤ J ^ 2 + 3 * J + D.bitSize := by gcongr
    calc
      _ ≤ (2 : ℝ) ^ J * (2 : ℝ) ^ (J ^ 2 + 3 * J + D.bitSize) :=
        mul_le_mul hR' (pow_le_pow_right₀ (by norm_num) hE) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hCentry (i : m) (j : ↥(Iᶜ)) : ‖C i j‖ ≤ (2 : ℝ) ^ D.bitSize := by
    rw [Real.norm_eq_abs]
    change |(D.A i j).value| ≤ _
    apply (D.A i j).abs_value_le_pow.trans
    apply pow_le_pow_right₀ (by norm_num)
    have hi : (∑ k, (D.A i k).bitSize) ≤ ∑ l, ∑ k, (D.A l k).bitSize :=
      Finset.single_le_sum (f := fun l ↦ ∑ k, (D.A l k).bitSize)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hj : (D.A i j).bitSize ≤ ∑ k, (D.A i k).bitSize :=
      Finset.single_le_sum (f := fun k ↦ (D.A i k).bitSize)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j.val)
    unfold bitSize
    exact (hj.trans hi).trans (by omega)
  have hCnorm : ‖C‖ ≤ (2 : ℝ) ^ (J + N + D.bitSize) := by
    have h := l2_opNorm_le_sqrt_card_mul_of_forall_norm_le C (by positivity) hCentry
    rw [lpOpNorm_two] at h
    apply h.trans
    rw [pow_add]
    gcongr
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [pow_add]
    have hcard : (Fintype.card ↥(Iᶜ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hmul := mul_le_mul hJpow (hcard.trans hNpow) (by positivity) (by positivity)
    exact hmul.trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))) (by norm_num))
  have hBnorm := (B.norm_pinv_le_norm_inv_maximalMinor hdet).trans hMnorm
  refine max_le (one_le_pow₀ (by norm_num)) ((lpOpNorm_two _).symm.le.trans ?_)
  refine (lpOpNorm_mul_le 2 B.pinv C).trans ?_
  rw [lpOpNorm_two, lpOpNorm_two]
  calc
    _ ≤ (2 : ℝ) ^ (J ^ 2 + 4 * J + D.bitSize) *
        (2 : ℝ) ^ (J + N + D.bitSize) :=
      mul_le_mul hBnorm hCnorm (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← pow_add]
      congr 1
      unfold conditionExponent
      dsimp only [J, N]
      omega

end EncodedLinearProgram

end Ye
