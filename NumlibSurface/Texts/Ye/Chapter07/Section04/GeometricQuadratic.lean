/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section01
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ye, Section 7.4.2: A quadratic recurrence with a geometric coefficient

The proof of Theorem 7.15 of [ye1997interior] uses the recurrence
$g_{k+1}\le C2^kg_k^2$. The rescaling in (7.32) absorbs the growing coefficient into the gap,
and a doubly exponential bound on the rescaled gaps gives convergence order at least two.

## Main results

* `Ye.exponentially_weighted_quadratic_order`: from a small enough $g_0$ the gaps are bounded
  doubly exponentially and have convergence order at least two.
-/

open Filter
open scoped Topology

namespace Ye

private theorem cast_sq_le_two_pow_of_four_le (k : ℕ) (hk : 4 ≤ k) :
    (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : 4 ≤ k
    · have hR : (4 : ℝ) ≤ k := by exact_mod_cast hk'
      have hstep : ((k : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 * 2 := by
        have hp := mul_nonneg (show 0 ≤ (k : ℝ) - 3 by linarith only [hR])
          (show 0 ≤ (k : ℝ) + 1 by positivity)
        nlinarith only [hp]
      rw [Nat.cast_succ, pow_succ]
      exact hstep.trans (mul_le_mul_of_nonneg_right (ih hk') (by norm_num))
    · have he : k = 3 := by omega
      subst k
      norm_num

private theorem exponentially_weighted_quadratic_step_power {g : ℕ → ℝ} {C A : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hg : ∀ k, 0 ≤ g k)
    (hs : ∀ k, g (k + 1) ≤ C * (2 : ℝ) ^ k * g k ^ 2)
    (hb : ∀ k, g k ≤ A * (1 / 2 : ℝ) ^ ((2 : ℕ) ^ k))
    {p : ℝ} (hp : 0 < p) (hp₂ : p < 2) :
    ∀ᶠ k in atTop, g (k + 1) ≤ g k ^ p := by
  let δ := (2 - p) * Real.log 2
  let H := |Real.log C + (2 - p) * Real.log A| + Real.log 2
  have hl₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hp₂) hl₂
  let J := max 4 ⌈H / δ⌉₊
  filter_upwards [eventually_ge_atTop J] with k hk
  have hk4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkH : H / δ ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 ⌈H / δ⌉₊).trans hk)
  have hHδ : H ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hkH
  have hdom : H * k ≤ δ * (2 : ℝ) ^ k := by
    calc
      _ ≤ ((k : ℝ) * δ) * k := mul_le_mul_of_nonneg_right hHδ (by positivity)
      _ = δ * (k : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cast_sq_le_two_pow_of_four_le k hk4) hδ.le
  by_cases hz : g k = 0
  · simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.zero_rpow hp.ne']
      using hs k
  have hgp : 0 < g k := lt_of_le_of_ne (hg k) (Ne.symm hz)
  have hlog := Real.log_le_log hgp (hb k)
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
  rw [Real.log_mul hA.ne' (by positivity), Real.log_pow, hhalf] at hlog
  push_cast at hlog
  have hcoef : C * (2 : ℝ) ^ k * g k ^ (2 - p) ≤ 1 := by
    have hpos : 0 < C * (2 : ℝ) ^ k * g k ^ (2 - p) :=
      mul_pos (mul_pos hC (by positivity)) (Real.rpow_pos_of_pos hgp _)
    apply (Real.log_le_log_iff hpos zero_lt_one).mp
    rw [Real.log_mul (mul_pos hC (by positivity)).ne' (Real.rpow_pos_of_pos hgp _).ne',
      Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_rpow hgp, Real.log_one]
    have hmul := mul_le_mul_of_nonneg_left hlog (sub_pos.mpr hp₂).le
    have hconst : Real.log C + (2 - p) * Real.log A + (k : ℝ) * Real.log 2 ≤ H * k := by
      have hc := (le_abs_self (Real.log C + (2 - p) * Real.log A)).trans
        (le_mul_of_one_le_right (abs_nonneg _) hkR)
      dsimp only [H]
      linarith only [hc]
    dsimp only [δ] at hdom
    linarith only [hmul, hconst, hdom]
  calc
    g (k + 1) ≤ C * (2 : ℝ) ^ k * g k ^ 2 := hs k
    _ = (C * (2 : ℝ) ^ k * g k ^ (2 - p)) * g k ^ p := by
      rw [mul_assoc (C * (2 : ℝ) ^ k), ← Real.rpow_add hgp, sub_add_cancel, Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (hg k) _)
      |>.trans_eq (one_mul _)

/-- Let $C>0$ and $g_k\ge0$ with $g_{k+1}\le C2^kg_k^2$ for all $k$. If $2Cg_0\le1/2$, then
$g_k\le(2C)^{-1}2^{-2^k}$ and $g_k\le(2C)^{-1}2^{-k}$ for all $k$, $g_k\to0$, and the convergence
order of $(g_k)$ is at least two. Zero gaps, including finite termination, are allowed. -/
theorem exponentially_weighted_quadratic_order {g : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hg : ∀ k, 0 ≤ g k)
    (hs : ∀ k, g (k + 1) ≤ C * (2 : ℝ) ^ k * g k ^ 2)
    (hstart : 2 * C * g 0 ≤ 1 / 2) :
    (∀ k, g k ≤ (2 * C)⁻¹ * (1 / 2 : ℝ) ^ ((2 : ℕ) ^ k)) ∧
      (∀ k, g k ≤ (2 * C)⁻¹ * (1 / 2 : ℝ) ^ k) ∧
      Tendsto g atTop (𝓝 0) ∧ (2 : EReal) ≤ convergenceOrder g := by
  let u (k : ℕ) := (2 * C) * (2 : ℝ) ^ k * g k
  let A := (2 * C)⁻¹
  have hA : 0 < A := inv_pos.mpr (mul_pos two_pos hC)
  have hu (k : ℕ) : 0 ≤ u k := by
    dsimp only [u]
    exact mul_nonneg (by positivity) (hg k)
  have hquad (k : ℕ) : u (k + 1) ≤ u k ^ 2 := by
    dsimp only [u]
    have h := mul_le_mul_of_nonneg_left (hs k)
      (by positivity : 0 ≤ 2 * C * (2 : ℝ) ^ (k + 1))
    rw [pow_succ] at h ⊢
    linarith only [h]
  have huPow (k : ℕ) : u k ≤ (1 / 2 : ℝ) ^ ((2 : ℕ) ^ k) := by
    induction k with
    | zero => simpa only [u, pow_zero, mul_one, pow_one] using hstart
    | succ k ih =>
      rw [pow_succ (2 : ℕ), pow_mul]
      exact (hquad k).trans (pow_le_pow_left₀ (hu k) ih 2)
  have huG (k : ℕ) : g k ≤ A * u k := by
    have hC' : (2 * C) ≠ 0 := (mul_pos two_pos hC).ne'
    have he : A * u k = (2 : ℝ) ^ k * g k := by
      dsimp only [A, u]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hC', one_mul]
    rw [he]
    exact le_mul_of_one_le_left (hg k) (one_le_pow₀ (by norm_num))
  have hdouble (k : ℕ) : g k ≤ A * (1 / 2 : ℝ) ^ ((2 : ℕ) ^ k) :=
    (huG k).trans (mul_le_mul_of_nonneg_left (huPow k) hA.le)
  have hgeom (k : ℕ) : g k ≤ A * (1 / 2 : ℝ) ^ k := by
    have hk : k ≤ 2 ^ k := (show k < 2 ^ k from Nat.lt_two_pow_self).le
    exact (hdouble k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) hA.le)
  refine ⟨hdouble, hgeom, ?_, ?_⟩
  · apply squeeze_zero hg hgeom
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul A
  · by_contra! hlt
    obtain ⟨p, hp₀, hp₂⟩ := EReal.exists_between_coe_real hlt
    let w := max p 1
    have hwp : 0 < w := zero_lt_one.trans_le (le_max_right _ _)
    have hw₂ : w < 2 := max_lt (EReal.coe_lt_coe_iff.mp hp₂) (by norm_num)
    have horder : convergenceOrder g < (w : EReal) :=
      hp₀.trans_le (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    have he := exponentially_weighted_quadratic_step_power hC hA hg hs hdouble hwp hw₂
    have hlim : limsup (convergenceRatio g w) atTop < ⊤ := by
      refine (limsup_convergenceRatio_lt_top_iff g w).mpr ⟨1, zero_lt_one, ?_⟩
      exact he.mono fun k hk => by simpa only [abs_of_nonneg (hg _), one_mul] using hk
    exact horder.not_ge (le_sSup ⟨w, rfl, hwp.le, hlim⟩)

end Ye
