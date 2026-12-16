/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddTermination
import NumlibSurface.Texts.Ye.Chapter10.Section03.Convergence

/-!
# Ye, Section 6.3.2: Deterministic first exit for Todd's projection test

This module supports the proof of Theorem 6.23 of [ye1997interior]. The fixed-fraction homogeneous
run reduces the gap parameter by the factor $1 - \kappa$ in every iteration, with
$\kappa^{-1} \le 2\sqrt{n+1}$. The run therefore meets the cutoff of Lemma 6.21 within
$\lceil \log(1/\varepsilon)/\kappa \rceil$ iterations, and the exact projection test succeeds at its
first accepting iterate.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace Ye

/-- The deterministic budget after (6.28), with the uniform predictor
step for the $n+1$ complementary coordinates. -/
noncomputable def toddTerminationBudget (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.log (1 / ε) / predictorCorrectorUniformStep (n + 1)⌉₊

/-- The positive predictor fraction used in the contraction after (6.28). -/
theorem toddUniformStep_mem_Ioo (n : ℕ) : predictorCorrectorUniformStep (n + 1) ∈ Ioo 0 1 := by
  unfold predictorCorrectorUniformStep
  have hrad : (1 : ℝ) < 1 + 4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) := by
    exact lt_add_of_pos_right 1 (by positivity)
  have h : 1 < Real.sqrt (1 + 4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hrad
  have hd : 0 < 1 + Real.sqrt (1 + 4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)) := by positivity
  exact ⟨by positivity, (div_lt_one hd).mpr (by linarith only [h])⟩

/-- A radius-independent estimate for the reciprocal uniform step. -/
theorem toddUniformStep_inv_le (n : ℕ) :
    (predictorCorrectorUniformStep (n + 1))⁻¹ ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
  let N := (n : ℝ) + 1
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hsqrtN : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrad : 1 + 4 * Real.sqrt 2 * N ≤ 9 * N := by
    have h := mul_le_mul_of_nonneg_right hsqrt2 hN₀
    linarith only [hN, h]
  have hs := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show Real.sqrt 9 = 3 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
  simp only [predictorCorrectorUniformStep, Nat.cast_add, Nat.cast_one, inv_div]
  linarith only [hs, hsqrtN]

/-- A real-valued upper bound on the budget for a tolerance in $(0,1]$. -/
theorem toddTerminationBudget_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (toddTerminationBudget n ε : ℝ) ≤ 1 + 2 * Real.sqrt ((n : ℝ) + 1) * Real.log (1 / ε) := by
  let κ := predictorCorrectorUniformStep (n + 1)
  have hκ := (toddUniformStep_mem_Ioo n).1
  have hlog := Real.log_nonneg ((one_le_div hε).mpr hε₁)
  have hb : Real.log (1 / ε) / κ ≤ 2 * Real.sqrt ((n : ℝ) + 1) * Real.log (1 / ε) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (toddUniformStep_inv_le n) hlog
  have hceil := Nat.ceil_lt_add_one (div_nonneg hlog hκ.le)
  exact hceil.le.trans (by linarith only [hb])

variable {m p z : Type*} [Fintype m] [Fintype p] [Fintype z] [DecidableEq p]
  [DecidableEq z] [Nonempty (p ⊕ z)]

omit [DecidableEq p] [DecidableEq z] in
/-- Both planted scalar statistics are positive if the planted support
values are nonzero, and the normalized sum is at least one. -/
theorem toddPlantedMinimum_pos_toddPlantedSum_ge_one {u : p → ℝ} {v : z → ℝ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    let x := toddPlantedPrimal (z := z) u
    let s := toddPlantedSlack (p := p) v
    0 < toddPlantedMinimum x s ∧ 1 ≤ toddPlantedSum x s := by
  intro x s
  have hx : 0 ≤ x := fun j ↦ by cases j <;> simp [x, toddPlantedPrimal]
  have hs : 0 ≤ s := fun j ↦ by cases j <;> simp [s, toddPlantedSlack]
  have hsum (j : p ⊕ z) : 0 < x j + s j := by
    cases j with
    | inl i => simpa only [x, s, toddPlantedPrimal, toddPlantedSlack, Sum.elim_inl,
        Pi.zero_apply, add_zero] using abs_pos.mpr (hu i)
    | inr i => simpa only [x, s, toddPlantedPrimal, toddPlantedSlack, Sum.elim_inr,
        Pi.zero_apply, zero_add] using abs_pos.mpr (hv i)
  have hone : 0 ≤ (1 : p ⊕ z → ℝ) := fun _ ↦ zero_le_one
  refine ⟨(Finset.lt_inf'_iff _).mpr (fun j _ ↦ hsum j), ?_⟩
  unfold toddPlantedSum
  linarith only [dotProduct_nonneg_of_nonneg hone hx, dotProduct_nonneg_of_nonneg hone hs]

omit [Nonempty (p ⊕ z)] in
/-- The gap cutoff in Lemma 6.21 is a positive tolerance below one under the
quarter-neighborhood parameters. -/
theorem toddProjectionTolerance_mem_Ioc {I : Finset (p ⊕ z)}
    (P : LinearProgram m (p ⊕ z)) (T : Matrix I m ℝ)
    {η ξhat ρ : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1) (hξ : 0 < ξhat) (hρ : 1 ≤ ρ) :
    toddProjectionTolerance P η ξhat ρ T ∈ Ioc 0 1 := by
  let L := 1 + Real.sqrt (Fintype.card (p ⊕ z) : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖
  have hL : 1 ≤ L := le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hξ₀ : 0 < min 1 ξhat := lt_min zero_lt_one hξ
  have hnum : (1 - η) * (min 1 ξhat) ^ 2 ≤ 1 := by
    calc
      _ ≤ 1 * (min 1 ξhat) ^ 2 :=
        mul_le_mul_of_nonneg_right (sub_le_self _ hη) (sq_nonneg _)
      _ ≤ 1 := by
        simpa only [one_mul, one_pow] using
          pow_le_pow_left₀ hξ₀.le (min_le_left (1 : ℝ) ξhat) 2
  have hden : 1 ≤ ρ ^ 2 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hρ) hL
  change 0 < ((1 - η) * (min 1 ξhat) ^ 2) / (ρ ^ 2 * L) ∧
    ((1 - η) * (min 1 ξhat) ^ 2) / (ρ ^ 2 * L) ≤ 1
  exact ⟨div_pos (mul_pos (sub_pos.mpr hη₁) (sq_pos_of_pos hξ₀))
    (mul_pos (sq_pos_of_pos hρ₀) hL₀),
    (div_le_one (mul_pos (sq_pos_of_pos hρ₀) hL₀)).mpr (hnum.trans hden)⟩

/-- The logarithm of the inverse Todd cutoff, decomposed into the planted
sum, the complementary minimum and the matrix condition factor. -/
theorem log_inv_toddProjectionTolerance {I : Finset (p ⊕ z)}
    (P : LinearProgram m (p ⊕ z)) (T : Matrix I m ℝ)
    {η ξhat ρ : ℝ} (hη₁ : η < 1) (hξ : 0 < ξhat) (hρ : 0 < ρ) :
    let L := 1 + Real.sqrt (Fintype.card (p ⊕ z) : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖
    Real.log (1 / toddProjectionTolerance P η ξhat ρ T) =
      2 * Real.log ρ + Real.log L - Real.log (1 - η) - 2 * Real.log (min 1 ξhat) := by
  intro L
  have hL : 0 < L := zero_lt_one.trans_le
    (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hη₀ := sub_pos.mpr hη₁
  have hξ₀ : 0 < min 1 ξhat := lt_min zero_lt_one hξ
  change Real.log (1 / ((1 - η) * (min 1 ξhat) ^ 2 / (ρ ^ 2 * L))) = _
  rw [one_div, inv_div, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity : ρ ^ 2 ≠ 0) hL.ne',
    Real.log_mul hη₀.ne' (by positivity : (min 1 ξhat) ^ 2 ≠ 0), Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- The exact Todd projection test succeeds at its first accepting iterate
within the stated budget, for neighborhood iterates with the relative
gap contraction used after (6.28). -/
theorem toddExactTermination_first_exit (A : Matrix m (p ⊕ z) ℝ)
    (u : p → ℝ) (v : z → ℝ) (π : m → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (T : Matrix (toddPrimalSupport p z) m ℝ)
    (hT : lpColumnBlock A (toddPrimalSupport p z) * T * lpColumnBlock A (toddPrimalSupport p z) =
      lpColumnBlock A (toddPrimalSupport p z))
    (a : ℕ → HomogeneousSelfDualPoint m (p ⊕ z))
    (hstart : (a 0).theta = 1)
    (ha : ∀ k, a k ∈ homogeneousCentralNeighborhood (toddDegenerateProgram A u v π)
      (homogeneousSelfDualOffsets (toddDegenerateProgram A u v π) 1 0 1) η)
    (hstep : ∀ k, (a (k + 1)).theta ≤
      (1 - predictorCorrectorUniformStep (Fintype.card (p ⊕ z) + 1)) * (a k).theta) :
    let P := toddDegenerateProgram A u v π
    let x := toddPlantedPrimal (z := z) u
    let s := toddPlantedSlack (p := p) v
    let ε := toddProjectionTolerance P η (toddPlantedMinimum x s) (toddPlantedSum x s) T
    ∃ k ≤ toddTerminationBudget (Fintype.card (p ⊕ z)) ε,
      ToddExactTermination P (a k) ∧ ∀ j < k, ¬ToddExactTermination P (a j) := by
  classical
  intro P x s ε
  let N := Fintype.card (p ⊕ z)
  obtain ⟨hξ, hρ⟩ := toddPlantedMinimum_pos_toddPlantedSum_ge_one hu hv
  have hε : 0 < ε := (toddProjectionTolerance_mem_Ioc P T hη hη₁ hξ hρ).1
  obtain ⟨k, hk, hkε⟩ := higherOrder_first_stop_of_gap_contraction (g := fun k ↦ (a k).theta)
    (toddUniformStep_mem_Ioo N) hε (fun k ↦ Or.inr (hstep k))
  rw [hstart] at hk
  let ex : ∃ j, ToddExactTermination P (a j) :=
    ⟨k, lemma_6_21 A u v π hu hv hη hη₁ (ha k) T hT hkε⟩
  have hk' : Nat.find ex ≤ k := Nat.find_min' ex (lemma_6_21 A u v π hu hv hη hη₁ (ha k) T hT hkε)
  exact ⟨Nat.find ex, hk'.trans hk, Nat.find_spec ex, fun j hj ↦ Nat.find_min ex hj⟩

end Ye
