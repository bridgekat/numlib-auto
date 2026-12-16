/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section03.Convergence

/-!
# Ye, Section 10.3.2: A feasible step using scalar arithmetic

This module replaces the exact line search of Algorithm 10.1 of [ye1997interior] by a step
computable with scalar arithmetic. A dyadic bound on the dimension factor, found by comparing
natural powers, gives a parameter within a factor of two of the guaranteed progress, and the trial
point remains on the polynomial curve and in the wide neighborhood.
-/

namespace Ye

open Matrix Set

private theorem higherOrderDyadic_exists {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ∃ k : ℕ, N ^ (r + 1) ≤ (2 ^ k) ^ (2 * r) := by
  refine ⟨N, ?_⟩
  calc
    _ ≤ N ^ (2 * r) := Nat.pow_le_pow_right hN (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (show N < 2 ^ N from Nat.lt_two_pow_self).le _

/-- The least dyadic dimension scale detected by integer power comparisons. -/
noncomputable def higherOrderDyadicScale (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) : ℕ :=
  2 ^ (Nat.find (higherOrderDyadic_exists hN hr))

/-- At most $N$ doublings suffice for the dimension scale scan. -/
theorem higherOrderDyadicScale_scan_bound {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    Nat.find (higherOrderDyadic_exists hN hr) ≤ N :=
  Nat.find_min' _ ((Nat.pow_le_pow_right hN (by omega : r + 1 ≤ 2 * r)).trans
    (Nat.pow_le_pow_left (show N < 2 ^ N from Nat.lt_two_pow_self).le _))

/-- The dyadic scale overestimates the real dimension factor by at most two. -/
theorem higherOrderDyadicScale_bounds {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) ≤ higherOrderDyadicScale N r hN hr ∧
      (higherOrderDyadicScale N r hN hr : ℝ) ≤
        2 * (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  let t := (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r))
  let k := Nat.find (higherOrderDyadic_exists hN hr)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp := zero_lt_one.trans_le hn
  have hrp : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hnp _
  have hpow : t ^ (2 * r) = (N : ℝ) ^ (r + 1) := by
    rw [← Real.rpow_natCast]
    change ((N : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ^ ((2 * r : ℕ) : ℝ) = _
    rw [← Real.rpow_mul hnp.le, Nat.cast_mul, Nat.cast_two, div_mul_cancel₀ _ (by positivity)]
    norm_cast
  have hexp : 2 * r ≠ 0 := by omega
  have hscale : (2 ^ k : ℕ) = higherOrderDyadicScale N r hN hr := rfl
  have hlower : t ≤ ↑(2 ^ k : ℕ) := by
    apply (pow_le_pow_iff_left₀ ht₀.le (Nat.cast_nonneg _) hexp).mp
    rw [hpow]
    exact_mod_cast (Nat.find_spec (higherOrderDyadic_exists hN hr))
  rw [← hscale]
  refine ⟨hlower, ?_⟩
  by_cases hk : k = 0
  · rw [hk, pow_zero, Nat.cast_one]
    have ht : 1 ≤ t := Real.one_le_rpow hn (by positivity)
    linarith only [ht]
  · have hk₁ : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk) zero_lt_one
    have hmin : ¬ N ^ (r + 1) ≤ ((2 : ℕ) ^ (k - 1)) ^ (2 * r) :=
      Nat.find_min (higherOrderDyadic_exists hN hr) hk₁
    have hbefore : (↑((2 : ℕ) ^ (k - 1)) : ℝ) ≤ t := by
      apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) ht₀.le hexp).mp
      rw [hpow]
      exact_mod_cast (le_of_lt (lt_of_not_ge hmin))
    have hdouble : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hdouble, Nat.cast_mul, Nat.cast_two]
    exact mul_le_mul_of_nonneg_left hbefore (by norm_num)

/-- The arithmetic-only expression for the iteration constant. -/
theorem higherOrderIterationConstant_eq_arithmetic {η γ : ℝ} (hη : 0 < η) :
    higherOrderIterationConstant η γ =
      64 * (1 + γ / η) ^ 2 / (η * ((1 - γ) * min 1 (γ * (1 - η) / η))) := by
  simp only [higherOrderIterationConstant, higherOrderCoefficientScale, Nat.cast_one,
    mul_pow, Real.sq_sqrt (div_nonneg zero_le_one hη.le)]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- A feasible parameter computable from scalar arithmetic and the dyadic
scale, with the same dimension dependence as the exact line search. -/
noncomputable def higherOrderArithmeticStep (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r)
    (η γ : ℝ) : ℝ :=
  ((1 - γ) * higherOrderIterationConstant η γ * higherOrderDyadicScale N r hN hr)⁻¹

/-- The arithmetic step is positive and at most the guaranteed endpoint. -/
theorem higherOrderArithmeticStep_pos_le {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {η γ : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1) :
    0 < higherOrderArithmeticStep N r hN hr η γ ∧
      higherOrderArithmeticStep N r hN hr η γ ≤
        higherOrderGuaranteedStep (higherOrderCoefficientScale N η γ) r η γ := by
  let C := higherOrderIterationConstant η γ
  let D : ℝ := higherOrderDyadicScale N r hN hr
  let δ := higherOrderGapReduction N r η γ
  have hM :=
    one_le_higherOrderCoefficientScale (by decide : 1 ≤ (1 : ℕ)) hη.1 hη.2.le hγ.1.le
  have hγ' := sub_pos.mpr hγ.2
  have hc := lt_min zero_lt_one (div_pos (mul_pos hγ.1 (sub_pos.mpr hη.2)) hη.1)
  have hC : 0 < C := div_pos
    (mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hM) _)) (mul_pos hγ' hc)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD : 0 < D := (Real.rpow_pos_of_pos hN' _).trans_le (higherOrderDyadicScale_bounds hN hr).1
  have hδ : 0 < δ := (higherOrderGapReduction_mem_Ioo hN hr hη hγ).1
  have h := (higherOrderGapReduction_inv_le hN hr hη hγ).trans
    (mul_le_mul_of_nonneg_left (higherOrderDyadicScale_bounds hN hr).1 hC.le)
  have hinv : (C * D)⁻¹ ≤ δ := by
    have hl := inv_anti₀ (inv_pos.mpr hδ) h
    rwa [inv_inv] at hl
  refine ⟨inv_pos.mpr (mul_pos (mul_pos hγ' hC) hD), ?_⟩
  change ((1 - γ) * C * D)⁻¹ ≤ _
  apply (mul_le_mul_iff_right₀ hγ').mp
  change (1 - γ) * ((1 - γ) * C * D)⁻¹ ≤ δ
  rw [mul_assoc (1 - γ) C D, _root_.mul_inv_rev, mul_left_comm,
    mul_inv_cancel₀ hγ'.ne', mul_one]
  exact hinv

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]

/-- The arithmetic search parameter retains the whole initial segment in
the wide neighborhood. -/
theorem higherOrderArithmeticStep_mem_admissible {P : LinearProgram m n}
    {q : HigherOrderLPDirection m n} {η γ : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1)
    (hstart : higherOrderWideNeighborhood P η q) {r : ℕ} (hr : 1 ≤ r)
    {d : ℕ → HigherOrderLPDirection m n} (hd : higherOrderCoefficients P q.x q.s r γ d) :
    higherOrderArithmeticStep (Fintype.card n) r Fintype.card_pos hr η γ ∈
      higherOrderAdmissible P η q.x (q.y, q.s) r d := by
  have ⟨ht, hle⟩ := higherOrderArithmeticStep_pos_le (Fintype.card_pos (α := n)) hr hη hγ
  have hs := higherOrderGuaranteedStep_mem_admissible hη hγ hstart hr hd
  exact ⟨ht.le, fun u hu ↦ hs.2 u ⟨hu.1, hu.2.trans hle⟩⟩

/-- The arithmetic trial point has the gap reduction predicted by its dyadic
scale. No polynomial root evaluation enters this step. -/
theorem higherOrderArithmeticStep_gap {P : LinearProgram m n}
    {q : HigherOrderLPDirection m n} {r : ℕ} (hr : 1 ≤ r) {η γ : ℝ}
    (hγ : γ < 1) {d : ℕ → HigherOrderLPDirection m n}
    (hd : higherOrderCoefficients P q.x q.s r γ d) :
    let D : ℝ := higherOrderDyadicScale (Fintype.card n) r Fintype.card_pos hr
    let t := higherOrderArithmeticStep (Fintype.card n) r Fintype.card_pos hr η γ
    let p := higherOrderCurve q.x (q.y, q.s) r d t
    p.x ⬝ᵥ p.s = (1 - (higherOrderIterationConstant η γ * D)⁻¹) * (q.x ⬝ᵥ q.s) := by
  let D : ℝ := higherOrderDyadicScale (Fintype.card n) r Fintype.card_pos hr
  let C := higherOrderIterationConstant η γ
  let t := higherOrderArithmeticStep (Fintype.card n) r Fintype.card_pos hr η γ
  let p := higherOrderCurve q.x (q.y, q.s) r d t
  change p.x ⬝ᵥ p.s = (1 - (C * D)⁻¹) * (q.x ⬝ᵥ q.s)
  have h := higherOrderCurve_gap (ys := (q.y, q.s)) hr hd t
  change p.x ⬝ᵥ p.s = (1 + (γ - 1) * t) * (q.x ⬝ᵥ q.s) at h
  have ht : (1 - γ) * t = (C * D)⁻¹ := by
    change (1 - γ) * ((1 - γ) * C * D)⁻¹ = _
    rw [mul_assoc (1 - γ) C D, _root_.mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (sub_pos.mpr hγ).ne', mul_one]
  rw [h]
  congr 1
  linarith only [ht]

end Ye
