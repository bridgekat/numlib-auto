/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.FiniteSelectiveWork
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedTermination
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ye, Section 5.2.2: Binary bounds for finite selective termination

The integer-data part of Theorem 5.4 of [ye1997interior] for the finite selective variant of
Algorithm 5.1: the stopping tolerance is an inverse power of two computed from the encoded data and
the starting point, which gives an iteration count and an arithmetic count linear in the input
width.

## Main results

* Theorem 5.4, `Ye.theorem_5_4_encoded_finite_selective_arithmetic`: the encoded finite selective
  variant with a full-row-rank optimal block.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]

omit [DecidableEq n] in
private theorem barrierExcess_le_of_quarter {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} (h : q ∈ centralNeighborhoodTwo P (1 / 4)) :
    q.barrierExcess ≤ 1 / 24 := by
  have hbar := analyticPrimalDualPotential_le_of_centerProximity q.primalInterior.2 q.dualInterior.2
    (η := (1 / 4 : ℝ)) (by norm_num) (by norm_num) h
  unfold PrimalDualPotentialState.barrierExcess
  norm_num at hbar ⊢
  linarith only [hbar]

omit [DecidableEq n] in
private theorem finiteSelectiveGapCap_le_twice_gap {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} (h : q ∈ centralNeighborhoodTwo P (1 / 4)) :
    finiteSelectiveGapCap q ≤ 2 * q.gap := by
  let N := (Fintype.card n : ℝ)
  let ρ := Real.sqrt N
  have hN : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := n)
  have hρ₁ : 1 ≤ ρ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hE := barrierExcess_le_of_quarter h
  have hratio : q.barrierExcess / ρ ≤ 1 / 24 :=
    (div_le_self q.barrierExcess_nonneg hρ₁).trans hE
  change Real.exp ((q.potential ρ - N * Real.log N) / ρ) ≤ 2 * q.gap
  have he : (q.potential ρ - N * Real.log N) / ρ =
      q.barrierExcess / ρ + Real.log q.gap := by
    rw [q.potential_eq_barrierExcess_add_log_gap]
    change (N * Real.log N + q.barrierExcess + ρ * Real.log q.gap - N * Real.log N) / ρ = _
    field_simp [hρ.ne']
    ring
  rw [he, Real.exp_add, Real.exp_log q.gap_pos]
  have hh := Real.exp_le_exp.mpr (hratio.trans
    (show (1 / 24 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]))
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
  exact mul_le_mul_of_nonneg_right hh q.gap_pos.le

private theorem positive_binary_value_ge_inv_pow (a : BinaryRational) (ha : 0 < a.value) :
    ((2 : ℝ) ^ a.bitSize)⁻¹ ≤ a.value := by
  have hden : 0 < (a.denominator : ℝ) := by exact_mod_cast a.denominator_pos
  have hnum : 0 < a.numerator := by
    have hn := (div_pos_iff_of_pos_right hden).mp
      (show 0 < (a.numerator : ℝ) / a.denominator from ha)
    exact_mod_cast hn
  change _ ≤ (a.numerator : ℝ) / a.denominator
  calc
    _ ≤ (a.denominator : ℝ)⁻¹ := inv_anti₀ hden a.magnitude_le_pow.2
    _ ≤ _ := by
      have hi : (1 : ℤ) ≤ a.numerator := by omega
      have hir : (1 : ℝ) ≤ (a.numerator : ℝ) := by exact_mod_cast hi
      simpa only [one_div] using div_le_div_of_nonneg_right hir hden.le

/-- The binary data bound makes the finite selective stopping tolerance
explicit. The starting slack is bounded below by its supplied binary width. -/
theorem finiteSelectiveProjectionTolerance_ge_binary
    {P : LinearProgram m n} (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) (I : Finset n) (L : ℕ)
    (hN : (Fintype.card n : ℝ) ≤ 2 ^ L) (hg : q₀.gap ≤ 2 ^ L)
    (hζ : projectionConditionBound P.A I ≤ 2 ^ L)
    (hξ : ((2 : ℝ) ^ L)⁻¹ ≤ strictComplementaritySize P) :
    ((2 : ℝ) ^ (9 * L + 5))⁻¹ ≤
      finiteSelectiveProjectionTolerance I q₀ (((2 : ℝ) ^ L)⁻¹) := by
  let D := (2 : ℝ) ^ L
  let N := (Fintype.card n : ℝ)
  let ρ := Real.sqrt N
  let β := selectiveTrialBalance n
  let ξ := strictComplementaritySize P
  let ζ := projectionConditionBound P.A I
  let smin := D⁻¹
  let U := finiteSelectiveCoordinateCap q₀ smin
  have hD : 0 < D := by unfold D; positivity
  have hsmin : 0 < smin := inv_pos.mpr hD
  have hNp : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := n)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hNp
  have hβ : 0 < β := div_pos one_pos (by positivity : 0 < 2 * N)
  have hξp : 0 < ξ := hsmin.trans_le hξ
  have hζp : 0 < ζ := zero_lt_one.trans_le (one_le_projectionConditionBound P.A I)
  have hU : 0 < U := div_pos (add_pos (Real.exp_pos _) q₀.gap_pos) hsmin
  have hρD : ρ ≤ D := (Real.sqrt_le_self_iff.mpr (Or.inr hN₁)).trans hN
  have hβD : 1 / (2 * D) ≤ β := by
    change 1 / (2 * D) ≤ 1 / (2 * N)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hUD : U ≤ 4 * D ^ 2 := by
    change (finiteSelectiveGapCap q₀ + q₀.gap) / D⁻¹ ≤ _
    rw [div_inv_eq_mul]
    have h := add_le_add ((finiteSelectiveGapCap_le_twice_gap hq₀).trans
      (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2))) hg
    have h' := mul_le_mul_of_nonneg_right h hD.le
    nlinarith only [h', sq_nonneg D]
  change _ ≤ β * ξ * (β * ξ ^ 2 / (2 * ζ * ρ)) / U
  calc
    ((2 : ℝ) ^ (9 * L + 5))⁻¹ =
        (1 / (2 * D)) * D⁻¹ * ((1 / (2 * D)) * (D⁻¹) ^ 2 / (2 * D * D)) / (4 * D ^ 2) := by
      have he : (2 : ℝ) ^ (9 * L + 5) = 32 * D ^ 9 := by
        rw [pow_add, mul_comm 9 L, pow_mul]
        norm_num [D]
        ring
      rw [he]
      field_simp [hD.ne']
      norm_num
    _ ≤ _ := by gcongr

variable [DecidableEq m]

/-- **Theorem 5.4** of [ye1997interior], encoded finite selective variant.
The tolerance is an inverse power of two computed from the encoded data
and start. Under the rank premise of the final dense projection, the
total charge is cubic in the dimension and linear in the bit width. -/
theorem theorem_5_4_encoded_finite_selective_arithmetic {M : ℕ}
    (D : EncodedLinearProgram (Fin M) n) (hA : LinearIndependent ℝ D.toLinearProgram.A)
    (hm : M ≤ Fintype.card n) (hb : D.toLinearProgram.b ≠ 0)
    (q₀ : PrimalDualPotentialState D.toLinearProgram)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo D.toLinearProgram (1 / 4))
    (u s : n → BinaryRational) (hu : ∀ i, q₀.x i = (u i).value)
    (hs : ∀ i, q₀.ys.2 i = (s i).value)
    {x : n → ℝ} {ys : (Fin M → ℝ) × (n → ℝ)}
    (h : D.toLinearProgram.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {i | 0 < x i})
    (hBI : LinearIndependent ℝ (lpColumnBlock D.toLinearProgram.A I)) :
    let L := 10 * D.bitSize + EncodedLinearProgram.startBitSize u s
    let N : ℝ := Fintype.card n
    let B := (250 / 9 : ℝ) * ((10 * L + 5) * Real.log 2 + 1 / 24)
    let ε := ((2 : ℝ) ^ (9 * L + 5))⁻¹
    let r := finiteSelectiveRun hA ε q₀
    ∃ k ≤ ⌈Real.sqrt N * B⌉₊,
      (r k).1.point.gap ≤ ε ∧ (∀ j < k, ε < (r j).1.point.gap) ∧
      let updates := ∑ j ∈ Finset.range k, ((selectivePotentialResetIndices
        (r j).1 (r (j + 1)).1.point).card : ℝ)
      rankOnePotentialArithmeticCharge M (Fintype.card n) k updates 0 +
        (lpDenseTryExactTermination (r k).2).2 ≤ 196 * N ^ 3 * (B + 1) ∧
      ∃ p, (lpDenseTryExactTermination (r k).2).1 = some p ∧
        p.1 ∈ D.toLinearProgram.primalOptimal ∧ p.2 ∈ D.toLinearProgram.dualOptimal ∧
        D.toLinearProgram.dualityGap p.1 p.2 = 0 ∧ (↑I : Set n) = {i | 0 < p.1 i} := by
  classical
  intro L N B ε r
  let P := D.toLinearProgram
  let σ := ((2 : ℝ) ^ L)⁻¹
  let ρ := Real.sqrt N
  have hN₁ : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := n)
  have hρ₁ : 1 ≤ ρ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN₁
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hNd := D.card_variables_le_bitSize
  have hL : Fintype.card n ≤ L := by dsimp only [L]; omega
  have hN : N ≤ (2 : ℝ) ^ L := by
    have hh : (Fintype.card n : ℝ) ≤ 2 ^ Fintype.card n := by
      exact_mod_cast (Fintype.card n).lt_two_pow_self.le
    exact hh.trans (pow_le_pow_right₀ (by norm_num) hL)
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
  have hσ : 0 < σ := by unfold σ; positivity
  have hσle (i : n) : σ ≤ q₀.ys.2 i := by
    rw [hs]
    have hS : (s i).bitSize ≤ L := by
      have hi := Finset.single_le_sum (s := Finset.univ)
        (f := fun j ↦ (s j).bitSize) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      unfold L EncodedLinearProgram.startBitSize
      omega
    refine (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hS)).trans ?_
    exact positive_binary_value_ge_inv_pow _ (hs i ▸ q₀.dualInterior.2 i)
  have hprod (i : n) : selectiveTrialBalance n * q₀.gap ≤ q₀.x i * q₀.ys.2 i := by
    have hβ : selectiveTrialBalance n ≤ 3 / (4 * N) := by
      change 1 / (2 * N) ≤ 3 / (4 * N)
      have hpos : 0 < N := zero_lt_one.trans_le hN₁
      field_simp [hpos.ne']
      linarith only [hpos]
    exact (mul_le_mul_of_nonneg_right hβ q₀.gap_pos.le).trans
      (lpSupportBalance_of_centralNeighborhoodTwo hq₀ i)
  have hε : 0 < ε := by unfold ε; positivity
  have hεbound : ε ≤ finiteSelectiveProjectionTolerance I q₀ σ :=
    finiteSelectiveProjectionTolerance_ge_binary q₀ hq₀ I L hN hg hζ hξ
  let T := rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)
  have hlogg := Real.log_le_log q₀.gap_pos hg
  rw [Real.log_pow] at hlogg
  have hlogε : Real.log ε = -(9 * L + 5 : ℕ) * Real.log 2 := by
    unfold ε
    rw [Real.log_inv, Real.log_pow]
    ring
  have hE := barrierExcess_le_of_quarter hq₀
  have hE' : q₀.barrierExcess ≤ ρ * (1 / 24) := by
    have hh := mul_le_mul_of_nonneg_right hρ₁ (by norm_num : (0 : ℝ) ≤ 1 / 24)
    linarith only [hE, hh]
  have hT : T ≤ ρ * B := by
    change (q₀.potential ρ - N * Real.log N - ρ * Real.log ε) / (9 / 250 : ℝ) ≤ ρ * B
    rw [q₀.potential_eq_barrierExcess_add_log_gap, hlogε]
    have hh := mul_le_mul_of_nonneg_left hlogg hρ.le
    change _ ≤ ρ * (250 / 9 * ((10 * (L : ℝ) + 5) * Real.log 2 + 1 / 24))
    push_cast
    linarith only [hh, hE']
  have hBp : 0 ≤ B := by
    unfold B
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by norm_num))
  have hB : max (T / ρ) 0 ≤ B :=
    max_le ((div_le_iff₀ hρ).mpr (by simpa [mul_comm] using hT)) hBp
  obtain ⟨k, hk, hgap, hfirst, hc, p, hp, hpx, hpy, hpg, hpI⟩ :=
    theorem_5_4_finite_selective_arithmetic P hA hm hb q₀ hprod hσ hσle h I hI hBI
      hε hεbound
  refine ⟨k, hk.trans (Nat.ceil_le_ceil hT), hgap, hfirst, ?_, p, hp, hpx, hpy, hpg, hpI⟩
  exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add hB le_rfl) (by positivity))

end Ye
