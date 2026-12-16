/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.ApproximateRun

/-!
# Ye, Section 9.4.3: Arithmetic budget from the iteration counts

The outer potential budget and inner bisection width give precise
numerical factors for the arithmetic count. The cost comparison takes
the arithmetic cost of a shifted solve or final correction as a premise.
-/

namespace Ye

variable {n : Type*} [Fintype n]

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith only [h]

/-- **§9.4.3** of [ye1997interior]. The prescribed potential weight
gives the outer iteration factor in Theorem 9.28. -/
theorem indefiniteQpApproximateIterationBound_le (hN : (2 : ℝ) ≤ Fintype.card n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let N : ℝ := Fintype.card n
    (indefiniteQpApproximateIterationBound n (indefiniteQpWeight n ε) ε : ℝ) ≤
      200 * (N ^ 3 / ε * Real.log (1 / ε) + N * Real.log N) := by
  dsimp only
  let N : ℝ := Fintype.card n
  let ν := indefiniteQpWeight n ε
  let L := Real.log (1 / ε)
  have hN₀ : 0 < N := zero_lt_two.trans_le hN
  have hN₁ : 1 ≤ N := one_le_two.trans hN
  have hNpow : N ≤ N ^ 2 := by nlinarith only [mul_nonneg hN₀.le (sub_nonneg.mpr hN₁)]
  have hroot := (Real.sqrt_le_left hN₀.le).mpr hNpow
  have hlog : Real.log (N + 1) ≤ 2 * Real.log N := by
    have hpow : N + 1 ≤ N ^ 2 := by
      nlinarith only [hN, mul_nonneg hN₀.le (sub_nonneg.mpr hN)]
    have hp := Real.log_le_log (by positivity : 0 < N + 1) hpow
    rw [Real.log_pow] at hp
    exact hp
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [hε']))
  have hLeq : L = -Real.log ε := by simp [L, one_div, Real.log_inv]
  have hlogN : 1 / 2 ≤ Real.log N :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hN)
  have hNlog : 1 ≤ N * Real.log N := by
    have h := mul_le_mul hN hlogN (by norm_num : (0 : ℝ) ≤ 1 / 2) hN₀.le
    norm_num at h
    exact h
  have hν : ν ≤ 4 * N ^ 3 / ε := by
    change 2 * N ^ 2 * (N + Real.sqrt N) / ε ≤ _
    exact div_le_div_of_nonneg_right
      (by nlinarith only [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hroot)]) hε.le
  have hνL := mul_le_mul_of_nonneg_right hν hL
  have hNL := mul_le_mul_of_nonneg_left hlog hN₀.le
  have hnum : 0 ≤ ν * L + N * Real.log (N + 1) := by
    have hν₀ : 0 ≤ ν := by dsimp [ν, indefiniteQpWeight]; positivity
    have hl := Real.log_nonneg (show 1 ≤ N + 1 by linarith only [hN])
    positivity
  have hc := Nat.ceil_lt_add_one (div_nonneg hnum (by norm_num : (0 : ℝ) ≤ 2 / 96))
  unfold indefiniteQpApproximateIterationBound
  change (⌈(ν * (-Real.log ε) + N * Real.log (N + 1)) / (2 / 96)⌉₊ : ℝ) ≤
    200 * (N ^ 3 / ε * L + N * Real.log N)
  rw [← hLeq]
  have hP : 0 ≤ N ^ 3 / ε * L := by positivity
  have he : 4 * N ^ 3 / ε * L = 4 * (N ^ 3 / ε * L) := by ring
  rw [he] at hνL
  linarith only [hc, hνL, hNL, hNlog, hP]

/-- **§9.4.3** of [ye1997interior]. The common shift tolerance gives
the inner iteration factor in Theorem 9.28, including an additional
unit for the correction at the final shifted system. -/
theorem indefiniteQpMultiplierBisectionSteps_le (hN : (2 : ℝ) ≤ Fintype.card n)
    {ε Δ R : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hΔ : 0 < Δ) (hR : 0 ≤ R) (hR' : R ≤ 34)
    {r : ℕ} (hr : 0 < r) (hr' : r ≤ Fintype.card n) :
    let N : ℝ := Fintype.card n
    let η := ε * Δ / (52 * N ^ 2 * (N + Real.sqrt N) * Real.sqrt r)
    (indefiniteQpMultiplierBisectionSteps 0 (R * Δ + η) η : ℝ) + 1 ≤
      36 * (Real.log (1 / ε) + Real.log N) := by
  dsimp only
  let N : ℝ := Fintype.card n
  let S := Real.sqrt (r : ℝ)
  let D := 52 * N ^ 2 * (N + Real.sqrt N) * S
  let η := ε * Δ / D
  let B := (R * Δ + η) / η
  let L := Real.log (1 / ε)
  let M := Real.log N
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hN₀ : 0 < N := zero_lt_two.trans_le hN
  have hN₁ : 1 ≤ N := one_le_two.trans hN
  have hNpow : N ≤ N ^ 2 := by nlinarith only [mul_nonneg hN₀.le (sub_nonneg.mpr hN₁)]
  have hroot := (Real.sqrt_le_left hN₀.le).mpr hNpow
  have hrN : (r : ℝ) ≤ N := by
    change (r : ℝ) ≤ Fintype.card n
    exact_mod_cast hr'
  have hS : S ≤ N := (Real.sqrt_le_left hN₀.le).mpr (hrN.trans hNpow)
  have hD : 0 < D := by positivity
  have hDle : D ≤ 104 * N ^ 4 := by
    have hsum : N + Real.sqrt N ≤ 2 * N := by linarith only [hroot]
    have hm := mul_le_mul hsum hS hSpos.le (show 0 ≤ 2 * N by positivity)
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ 52 * N ^ 2 by positivity)
    dsimp only [D]
    nlinarith only [h]
  have hRD : R * D ≤ 3536 * N ^ 4 := by
    have h := mul_le_mul hR' hDle hD.le (by norm_num : (0 : ℝ) ≤ 34)
    linarith only [h]
  have hη : 0 < η := by positivity
  have hB : B = 1 + R * D / ε := by
    change (R * Δ + ε * Δ / D) / (ε * Δ / D) = _
    field_simp [hD.ne', hΔ.ne', hε.ne']
    ring
  have hB₁ : 1 ≤ B := by
    rw [hB]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hR hD.le) hε.le)
  have hN₄ : (1 : ℝ) ≤ N ^ 4 := by
    simpa using pow_le_pow_left₀ zero_le_one hN₁ 4
  have hBudget : B ≤ 4096 * N ^ 4 / ε := by
    rw [hB]
    apply (le_div_iff₀ hε).mpr
    have h := show (1 + R * D / ε) * ε = ε + R * D by field_simp
    rw [h]
    nlinarith only [hε', hRD, hN₄]
  have hlog₁ : Real.log B ≤ 12 * Real.log 2 + 4 * M + L := by
    have h := Real.log_le_log (zero_lt_one.trans_le hB₁) hBudget
    have he : Real.log (4096 * N ^ 4 / ε) = 12 * Real.log 2 + 4 * M + L := by
      rw [div_eq_mul_inv, Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by norm_num : (4096 : ℝ) ≠ 0) (by positivity : N ^ 4 ≠ 0)]
      rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow, Real.log_pow]
      norm_num [M, L, one_div]
    exact h.trans_eq he
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [hε']))
  have hM : 1 / 2 ≤ M := half_le_log_two.trans (Real.log_le_log zero_lt_two hN)
  have hlogratio : Real.log B / Real.log 2 ≤ 12 + 8 * M + 2 * L := by
    refine (div_le_iff₀ hlog2).mpr ?_
    nlinarith only [hlog₁,
      mul_nonneg (show 0 ≤ 8 * M + 2 * L by positivity) (sub_nonneg.mpr half_le_log_two)]
  have hcount := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hB₁) hlog2.le)
  change (indefiniteQpMultiplierBisectionSteps 0 (R * Δ + η) η : ℝ) + 1 ≤ 36 * (L + M)
  unfold indefiniteQpMultiplierBisectionSteps
  rw [sub_zero]
  change (⌈Real.log B / Real.log 2⌉₊ : ℝ) + 1 ≤ _
  linarith only [hcount, hlogratio, hL, hM]

/-- **Theorem 9.28** of [ye1997interior], arithmetic comparison. The
verified iteration and bisection counts imply the displayed order of
growth under a cubic cost bound for a probe and the last correction. -/
theorem indefiniteQpArithmeticBound_of_operationCounts
    (hN : (2 : ℝ) ≤ Fintype.card n) {ε Δ R C work : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hΔ : 0 < Δ) (hR : 0 ≤ R) (hR' : R ≤ 34)
    (hC : 0 ≤ C) {r : ℕ} (hr : 0 < r) (hr' : r ≤ Fintype.card n) :
    let N : ℝ := Fintype.card n
    let η := ε * Δ / (52 * N ^ 2 * (N + Real.sqrt N) * Real.sqrt r)
    let K := (indefiniteQpApproximateIterationBound n (indefiniteQpWeight n ε) ε : ℝ)
    let L := (indefiniteQpMultiplierBisectionSteps 0 (R * Δ + η) η : ℝ)
    work ≤ K * (L + 1) * (C * N ^ 3) →
    work ≤ (7200 * C) * (N ^ 6 / ε * Real.log (1 / ε) + N ^ 4 * Real.log N) *
      (Real.log (1 / ε) + Real.log N) := by
  dsimp only
  intro hw
  have hK := indefiniteQpApproximateIterationBound_le hN hε hε'
  have hL := indefiniteQpMultiplierBisectionSteps_le hN hε hε' hΔ hR hR' hr hr'
  dsimp only at hK hL
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg
    ((le_div_iff₀ hε).mpr (by linarith only [hε']))
  have hlogN : 0 ≤ Real.log (Fintype.card n : ℝ) :=
    Real.log_nonneg (one_le_two.trans hN)
  refine hw.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hK hL (by positivity)
    (by positivity)) (by positivity)).trans_eq ?_)
  ring

end Ye
