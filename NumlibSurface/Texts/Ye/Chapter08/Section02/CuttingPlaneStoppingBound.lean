/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section03
import NumlibSurface.Texts.Ye.Chapter08.Section02.ComparisonRadiusSum

/-!
# Ye, Section 8.2.3: The stopping bound of the cutting-plane algorithm

The initial cube slacks and the subsequent squared cut radii enter the
logarithmic potential estimate in Theorem 8.9 of [ye1997interior].
Strictness of the arithmetic-mean bound is needed for the stopping condition
to include equality.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- **Theorem 8.9** of [ye1997interior]. The stopping threshold for
$\epsilon^2/m$ after `k + 1` cuts in a cube of dimension `m`. -/
noncomputable def cuttingPlaneStoppingBound (m k : ℕ) (δ : ℝ) : ℝ :=
  (1 / 2 + 2 * (m : ℝ) * Real.log (1 + (k + 1 : ℝ) / (8 * (m : ℝ) ^ 2))) /
      (2 * (m : ℝ) + k + 1) *
    Real.exp (-2 * δ * (k + 1 : ℝ) / ((k + 1 : ℝ) + 2 * (m : ℝ)))

omit [DecidableEq m] in
private theorem sum_log_lt_card_mul_log_mean {f : m → ℝ} (hf : ∀ i, 0 < f i)
    (hne : ∃ i j, f i ≠ f j) :
    (∑ i, Real.log (f i)) < Fintype.card m * Real.log ((∑ i, f i) / Fintype.card m) := by
  let N : ℝ := Fintype.card m
  have hN : 0 < N := by positivity
  have hfSum : 0 < ∑ i, f i := Finset.sum_pos (fun i _ ↦ hf i) Finset.univ_nonempty
  have h := analyticPrimalDualPotential_min hf (s := (1 : m → ℝ)) (fun _ ↦ zero_lt_one)
  have hne' : analyticPrimalDualPotential f 1 ≠ N * Real.log N := by
    intro he
    have hall := h.2.mp he
    obtain ⟨i, j, hij⟩ := hne
    exact hij (by simpa only [Pi.one_apply, mul_one] using (hall i).trans (hall j).symm)
  have hs := lt_of_le_of_ne h.1 hne'.symm
  simp only [analyticPrimalDualPotential, dotProduct, Pi.one_apply, mul_one,
    dualAnalyticPotential] at hs
  rw [Real.log_div hfSum.ne' hN.ne', mul_sub]
  change (∑ i, Real.log (f i)) < N * Real.log (∑ i, f i) - N * Real.log N
  linarith only [hs]

/-- In the analysis of Theorem 8.9, a prefix of `k + 1` cuts that leaves
the process unfinished must have its relative squared ball radius strictly
below the stopping threshold. Here `potential` records the analytic-center
potentials and `radiusSq` the squared inverse-Hessian radii in the cut directions. -/
theorem cuttingPlane_unfinished_lt_stoppingBound (a : ℕ → m → ℝ) (k : ℕ)
    (hunit : ∀ j < k + 1, ‖(WithLp.toLp 2 (a j) : EuclideanSpace ℝ m)‖ = 1)
    (potential radiusSq : ℕ → ℝ) {ε δ : ℝ} (hε : 0 < ε)
    (hinit : potential 0 = 2 * (Fintype.card m : ℝ) * Real.log (1 / 2))
    (hball : (2 * (Fintype.card m : ℝ) + k + 1) * Real.log ε ≤ potential (k + 1))
    (hstep : ∀ j < k + 1,
      potential (j + 1) ≤ potential j + (1 / 2) * Real.log (radiusSq j) - δ)
    (hpos : ∀ j < k + 1, 0 < radiusSq j)
    (hcomparison : ∀ j < k + 1, radiusSq j ≤ cutComparisonRadiusSq a j) :
    ε ^ 2 / Fintype.card m < cuttingPlaneStoppingBound (Fintype.card m) k δ := by
  let N : ℝ := Fintype.card m
  let K : ℝ := (k + 1 : ℝ)
  let T := 2 * N + K
  let B := 1 / 2 + 2 * N * Real.log (1 + K / (8 * N ^ 2))
  have hN : 0 < N := by positivity
  have hK : 0 < K := by positivity
  have hT : 0 < T := by positivity
  have hB : 0 < B := by
    have hl : 0 ≤ Real.log (1 + K / (8 * N ^ 2)) :=
      Real.log_nonneg ((le_add_iff_nonneg_right 1).mpr (by positivity))
    dsimp only [B]
    positivity
  let w : (m ⊕ m) ⊕ Fin (k + 1) → ℝ := Sum.elim (fun _ ↦ 1 / 4) (fun j ↦ radiusSq j)
  have hw (i : (m ⊕ m) ⊕ Fin (k + 1)) : 0 < w i := by
    cases i with
    | inl i => norm_num [w]
    | inr j => exact hpos j j.isLt
  have hwne : ∃ i j, w i ≠ w j := by
    let i : m := Classical.choice inferInstance
    refine ⟨.inl (.inl i), .inr 0, ?_⟩
    have h0 : 0 < k + 1 := Nat.succ_pos _
    have h := (hcomparison 0 h0).trans (cutComparisonRadiusSq_le_eighth a 0 (hunit 0 h0))
    change (1 / 4 : ℝ) ≠ radiusSq 0
    linarith only [h]
  have hwlog : ∑ i, Real.log (w i) =
      2 * N * Real.log (1 / 4) + ∑ j ∈ Finset.range (k + 1), Real.log (radiusSq j) := by
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_sum, Nat.cast_add, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Real.log (radiusSq j)) (k + 1)]
    dsimp only [N]
    ring
  have hwsum : ∑ i, w i = N / 2 + ∑ j ∈ Finset.range (k + 1), radiusSq j := by
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_sum, Nat.cast_add, nsmul_eq_mul, Fin.sum_univ_eq_sum_range]
    dsimp only [N]
    ring
  have hcard : (Fintype.card ((m ⊕ m) ⊕ Fin (k + 1)) : ℝ) = T := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one, T, N, K]
    ring
  have hJ := sum_log_lt_card_mul_log_mean hw hwne
  rw [hcard] at hJ
  have hsum : ∑ i, w i ≤ N * B := by
    have hs := (Finset.sum_le_sum (s := Finset.range (k + 1))
      (fun j hj ↦ hcomparison j (Finset.mem_range.mp hj))).trans (lemma_8_8 a k hunit)
    change ∑ j ∈ Finset.range (k + 1), radiusSq j ≤
      2 * N ^ 2 * Real.log (1 + K / (8 * N ^ 2)) at hs
    rw [hwsum]
    unfold B
    linarith only [hs]
  have hlog := Real.log_le_log
    (div_pos (Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty) hT)
    (div_le_div_of_nonneg_right hsum hT.le)
  have hJ' := hJ.trans_le (mul_le_mul_of_nonneg_left hlog hT.le)
  have hstep' (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      potential (j + 1) - potential j ≤ (1 / 2) * Real.log (radiusSq j) - δ := by
    linarith only [hstep j (Finset.mem_range.mp hj)]
  have htel := Finset.sum_le_sum hstep'
  rw [Finset.sum_range_sub potential, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at htel
  change potential (k + 1) - potential 0 ≤
    (1 / 2) * (∑ j ∈ Finset.range (k + 1), Real.log (radiusSq j)) - K * δ at htel
  rw [hinit] at htel
  have hlog4 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hb : T * Real.log ε ≤ potential (k + 1) := by
    simpa only [T, N, K, add_assoc] using hball
  have hlo : T * Real.log (ε ^ 2) + 2 * K * δ ≤ ∑ i, Real.log (w i) := by
    rw [Real.log_pow, hwlog, hlog4]
    push_cast
    linarith only [htel, hb]
  have hh := hlo.trans_lt hJ'
  have hmain : Real.log (ε ^ 2) + (2 * K * δ) / T < Real.log (N * B / T) := by
    have h := (div_lt_iff₀ hT).mpr (show
      (T * Real.log (ε ^ 2) + 2 * K * δ) < Real.log (N * B / T) * T by
      simpa only [mul_comm (Real.log (N * B / T)) T] using hh)
    rw [add_div, mul_comm T, mul_div_cancel_right₀ _ hT.ne'] at h
    exact h
  have hBT : 0 < B / T := by positivity
  have hscale : N * B / T = N * (B / T) := by ring
  rw [hscale, Real.log_mul hN.ne' hBT.ne'] at hmain
  have he : -(2 * K * δ) / T = -2 * δ * K / T := by ring
  have hfinal : Real.log (ε ^ 2 / N) < Real.log (B / T * Real.exp (-2 * δ * K / T)) := by
    rw [Real.log_div (pow_ne_zero _ hε.ne') hN.ne',
      Real.log_mul hBT.ne' (Real.exp_ne_zero _), Real.log_exp, ← he, neg_div]
    linarith only [hmain]
  have h := (Real.log_lt_log_iff (by positivity : 0 < ε ^ 2 / N)
    (by positivity : 0 < B / T * Real.exp (-2 * δ * K / T))).mp hfinal
  simpa only [cuttingPlaneStoppingBound, B, T, K, N, add_comm ((k : ℝ) + 1),
    add_assoc] using h

end Ye
