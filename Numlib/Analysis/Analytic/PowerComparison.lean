/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Compact power comparison for real analytic functions on the line
-/

open Bornology Filter Metric Set Topology
open scoped NNReal

private theorem exists_power_comparison_nhdsWithin {S : Set ℝ} {f g : ℝ → ℝ} {a : ℝ}
    (ha : a ∈ S) (hf : AnalyticAt ℝ f a) {K : ℝ≥0} (hg : LipschitzOnWith K g S)
    (hzero : ∀ x ∈ S, f x = 0 → g x = 0) (hgb : ∀ x ∈ S, |g x| ≤ 1) :
    ∃ c > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ᶠ x in 𝓝[S] a, c * |g x| ^ n ≤ |f x| := by
  by_cases hfa : f a = 0
  · by_cases hz : analyticOrderAt f a = ⊤
    · refine ⟨1, zero_lt_one, 1, Nat.one_pos, ?_⟩
      filter_upwards [self_mem_nhdsWithin, (analyticOrderAt_eq_top.mp hz).filter_mono
        nhdsWithin_le_nhds] with x hx he
      rw [he, hzero x hx he, abs_zero, pow_one, mul_zero]
    · let n := analyticOrderNatAt f a
      have hn : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hn₀
        have he := Nat.cast_analyticOrderNatAt hz
        change (n : ℕ∞) = analyticOrderAt f a at he
        rw [hn₀, Nat.cast_zero] at he
        exact (hf.analyticOrderAt_ne_zero.mpr hfa) he.symm
      obtain ⟨C, hC, hO⟩ := (hf.isTheta_pow_sub hz).2.exists_pos
      have hga := hzero a ha hfa
      let B : ℝ := (K : ℝ) + 1
      have hB : 0 < B := by dsimp [B]; positivity
      have hBC : 0 < B ^ n * C := mul_pos (pow_pos hB _) hC
      refine ⟨(B ^ n * C)⁻¹, inv_pos.mpr hBC, n, hn, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hO.bound.filter_mono nhdsWithin_le_nhds]
        with x hx hb
      have hupper : dist (g x) (g a) ≤ (K : ℝ) * dist x a := hg.dist_le_mul x hx a ha
      rw [hga, dist_zero_right, Real.norm_eq_abs, Real.dist_eq] at hupper
      have h' : |g x| ≤ B * |x - a| :=
        hupper.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
      have hb' : |x - a| ^ n ≤ C * |f x| := by
        simpa only [Real.norm_eq_abs, abs_pow] using hb
      have he : |g x| ^ n ≤ (B ^ n * C) * |f x| := by
        calc
          |g x| ^ n ≤ (B * |x - a|) ^ n := pow_le_pow_left₀ (abs_nonneg _) h' _
          _ = B ^ n * |x - a| ^ n := mul_pow _ _ _
          _ ≤ (B ^ n * C) * |f x| := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hb' (pow_nonneg hB.le _)
      exact (inv_mul_le_iff₀ hBC).mpr he
  · have hpos : 0 < |f a| / 2 := half_pos (abs_pos.mpr hfa)
    refine ⟨|f a| / 2, hpos, 1, Nat.one_pos, ?_⟩
    have hb : ∀ᶠ x in 𝓝 a, |f a| / 2 < |f x| :=
      hf.continuousAt.abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hfa)))
    filter_upwards [self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with x hx hb
    rw [pow_one]
    exact (mul_le_of_le_one_right hpos.le (hgb x hx)).trans hb.le

/-- A real analytic function controls a power of a Lipschitz comparator on
a compact subset of the real line whenever its zeros are comparator zeros. -/
theorem exists_compact_power_comparison_of_analyticOnNhd_real_of_lipschitzOnWith
    {S : Set ℝ} {f g : ℝ → ℝ} {K : ℝ≥0}
    (hS : IsCompact S) (hf : AnalyticOnNhd ℝ f S) (hg : LipschitzOnWith K g S)
    (hzero : ∀ x ∈ S, f x = 0 → g x = 0) :
    ∃ ρ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, ρ * |g x| ^ n ≤ |f x| := by
  obtain ⟨B, hB, hBbound⟩ :=
    (hS.image_of_continuousOn hg.continuousOn).isBounded.subset_ball_lt 0 (0 : ℝ)
  let G (x : ℝ) := g x / B
  have hG (x : ℝ) (hx : x ∈ S) : |G x| ≤ 1 := by
    have h := hBbound (mem_image_of_mem g hx)
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at h
    exact (abs_div (g x) B).symm ▸ (div_le_one (by rwa [abs_of_pos hB])).mpr
      (by simpa only [abs_of_pos hB] using h.le)
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight B⁻¹
  have hg' : LipschitzOnWith (‖L‖₊ * K) G S := by
    have hL : (L : ℝ → ℝ) ∘ g = G := by
      funext x
      simp [L, G, div_eq_mul_inv]
    rw [← hL]
    exact L.lipschitzWith.comp_lipschitzOnWith hg
  let P (T : Set ℝ) : Prop :=
    ∃ c > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ T ∩ S, c * |G x| ^ n ≤ |f x|
  have hP : P S := by
    apply hS.induction_on (p := P)
    · exact ⟨1, zero_lt_one, 1, Nat.one_pos, fun _ h ↦ h.1.elim⟩
    · intro A D hAD hD
      obtain ⟨c, hc, n, hn, h⟩ := hD
      exact ⟨c, hc, n, hn, fun x hx ↦ h x ⟨hAD hx.1, hx.2⟩⟩
    · intro A D hA hD
      obtain ⟨c, hc, n, hn, he⟩ := hA
      obtain ⟨d, hd, m, hm, hk⟩ := hD
      refine ⟨min c d, lt_min hc hd, max n m, hn.trans_le (le_max_left _ _), fun x hx ↦ ?_⟩
      rcases hx.1 with hxA | hxD
      · exact (mul_le_mul (min_le_left _ _)
          (pow_le_pow_of_le_one (abs_nonneg _) (hG x hx.2) (le_max_left n m))
          (pow_nonneg (abs_nonneg _) _) hc.le).trans (he x ⟨hxA, hx.2⟩)
      · exact (mul_le_mul (min_le_right _ _)
          (pow_le_pow_of_le_one (abs_nonneg _) (hG x hx.2) (le_max_right n m))
          (pow_nonneg (abs_nonneg _) _) hd.le).trans (hk x ⟨hxD, hx.2⟩)
    · intro a ha
      obtain ⟨c, hc, n, hn, h⟩ := exists_power_comparison_nhdsWithin ha (hf a ha) hg'
        (fun x hx hz ↦ by simp [G, hzero x hx hz]) hG
      exact ⟨{x | c * |G x| ^ n ≤ |f x|}, h, c, hc, n, hn, fun _ hx ↦ hx.1⟩
  obtain ⟨c, hc, n, hn, hh⟩ := hP
  refine ⟨c / B ^ n, div_pos hc (pow_pos hB _), n, hn, fun x hx ↦ ?_⟩
  calc
    c / B ^ n * |g x| ^ n = c * |G x| ^ n := by
      simp only [G, abs_div, abs_of_pos hB, div_pow]
      ring
    _ ≤ |f x| := hh x ⟨hx, hx⟩

/-- Two real analytic functions on neighborhoods of a compact set in the real
line satisfy a uniform power comparison if the lower function vanishes only
where the other function vanishes. -/
theorem exists_compact_power_comparison_of_analyticOnNhd_real {S : Set ℝ} {f g : ℝ → ℝ}
    (hS : IsCompact S) (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (hzero : ∀ x ∈ S, f x = 0 → g x = 0) :
    ∃ ρ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, ρ * |g x| ^ n ≤ |f x| := by
  have hlocal : LocallyLipschitzOn S g := by
    intro x hx
    obtain ⟨K, U, hU, hLip⟩ := ((hg x hx).contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hLip⟩
  obtain ⟨K, hLip⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact exists_compact_power_comparison_of_analyticOnNhd_real_of_lipschitzOnWith hS hf hLip hzero
