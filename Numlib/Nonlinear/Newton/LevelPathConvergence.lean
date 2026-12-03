/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LevelPathSearch
import Numlib.Nonlinear.Newton.UniformModelRemainder

/-!
# Local rates for maximal-path Newton search
-/

open Bornology Filter Metric Set Topology
open scoped NNReal

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E} {A : E → Set (E → E)} {u : ℕ → E}
  {ρ γ r : ℝ} {K : ℝ≥0}

omit [NormedSpace ℝ E] in
private theorem exact_step_error {M : E → E} {x y a d : E}
    (hc : HasModelChart M ρ K) (hd : d ∈ ball 0 ρ) (hda : a - x ∈ ball 0 ρ)
    (hMd : M d = -G x) (hy : y = x + d) (ha : G a = 0) :
    ‖y - a‖ ≤ (K : ℝ) * ‖G x + M (a - x) - G a‖ := by
  have h := hc.norm_sub_le hd hda
  rw [hMd, show -G x - M (a - x) = -(G x + M (a - x)) by abel, norm_neg] at h
  rwa [hy, show x + d - a = d - (a - x) by abel, ha, sub_zero]

omit [NormedSpace ℝ E] in
private theorem eventually_convergesSuperlinearly_of_remainder {a : E}
    (hfix : ∀ k, u k = a → u (k + 1) = a)
    (hrem : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ‖u (k + 1) - a‖ ≤ ε * ‖u k - a‖) :
    ConvergesSuperlinearly u a := by
  let q (k : ℕ) := ‖u (k + 1) - a‖ / ‖u k - a‖
  refine ⟨q, ?_, fun k ↦ ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hrem (ε / 2) (half_pos hε)] with k hk
    by_cases hu : u k = a
    · simp [q, hu, hfix k hu, hε]
    have hp : 0 < ‖u k - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ((div_le_iff₀ hp).mpr hk).trans_lt (half_lt_self hε)
  · by_cases hu : u k = a
    · simp [q, hu, hfix k hu]
    · exact ((div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu))).symm).le

omit [NormedSpace ℝ E] in
private theorem tendsto_of_clusterPt_linear_contraction {a : E} {s q : ℝ}
    (hs : 0 < s) (hq : q ∈ Ico (0 : ℝ) 1)
    (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a))
    (hbound : ∀ᶠ k in atTop, ‖u k - a‖ < s → ‖u (k + 1) - a‖ ≤ q * ‖u k - a‖) :
    Tendsto u atTop (𝓝 a) := by
  obtain ⟨φ, hφ, hsub⟩ := hsub
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hstay : ∀ᶠ k in atTop, N ≤ φ k ∧ u (φ k) ∈ ball a s := by
    filter_upwards [hφ.tendsto_atTop (eventually_ge_atTop N),
      hsub.eventually (ball_mem_nhds a hs)] with k hk hk' using ⟨hk, hk'⟩
  obtain ⟨j, hjN, hj⟩ := hstay.exists
  have hnear (k : ℕ) (hk : φ j ≤ k) : ‖u k - a‖ < s := by
    induction k, hk using Nat.le_induction with
    | base => exact mem_ball_iff_norm.mp hj
    | succ k hk ih =>
        exact ((hN k (hjN.trans hk) ih).trans
          (mul_le_of_le_one_left (norm_nonneg _) hq.2.le)).trans_lt ih
  exact tendsto_of_eventually_norm_sub_succ_le hq.2
    (eventually_atTop.mpr ⟨φ j, fun k hk ↦ hN k (hjN.trans hk) (hnear k hk)⟩)

/-- On a bounded initial sublevel, maximal-path Newton search converges
Q-superlinearly to a zero. A common quadratic model error yields
Q-quadratic convergence. Different initial points can select different
zeros, even when the initial sublevel is bounded. -/
theorem IsLevelPathRun.converges_to_zero [ProperSpace E] (hu : IsLevelPathRun G A γ u)
    (hG : Continuous G) (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : DampedChartRemainderOn G A {y | ‖G y‖ ≤ ‖G (u 0)‖} ρ K γ r)
    (hA : ∀ a, ‖G a‖ ≤ ‖G (u 0)‖ → ApproximationAt G A a)
    (hB : IsBounded {y | ‖G y‖ ≤ ‖G (u 0)‖}) :
    ∃ a, G a = 0 ∧ ConvergesSuperlinearly u a ∧
      (UniformNonsingularStrongApproximationOn G A {y | ‖G y‖ ≤ ‖G (u 0)‖} →
        ConvergesWithOrder u a 2) := by
  let S := {y | ‖G y‖ ≤ ‖G (u 0)‖}
  have hS : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hG.norm continuous_const) hB
  have huS (k : ℕ) : u k ∈ S := hu.mem_initial_sublevel hγ.1.le k
  obtain ⟨a, haS, φ, hφ, hsub⟩ := hS.tendsto_subseq huS
  have hres := hu.residual_tendsto_zero hρ hr hrρ hγ h
  have ha : G a = 0 := tendsto_nhds_unique
    (hG.continuousAt.tendsto.comp hsub) (hres.comp hφ.tendsto_atTop)
  have hfull := hu.eventually_exact hρ hr hrρ hγ h hres
  have herror (k : ℕ) (hk : ‖u k - a‖ < r)
      (hfullk : ∃ M ∈ A (u k), ∃ d ∈ ball 0 ρ, M d = -G (u k) ∧ u (k + 1) = u k + d) :
      ∃ M ∈ A (u k), ‖u (k + 1) - a‖ ≤ (K : ℝ) * ‖G (u k) + M (a - u k) - G a‖ := by
    obtain ⟨M, hM, d, hd, hMd, he⟩ := hfullk
    have ha' : a - u k ∈ ball 0 ρ := mem_ball_zero_iff.mpr
      (by rw [norm_sub_rev]; exact hk.trans_le hrρ)
    exact ⟨M, hM, exact_step_error ((h (u k) (huS k)).2 M hM).2.1 hd ha' hMd he ha⟩
  let L := max 1 (K : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hlin : ∀ᶠ k in atTop, ‖u k - a‖ < r → ‖u (k + 1) - a‖ ≤ (1 - γ) * ‖u k - a‖ := by
    filter_upwards [hfull] with k hfk
    intro hk
    obtain ⟨M, hM, he⟩ := herror k hk hfk
    have hrem := ((h (u k) (huS k)).2 M hM).2.2 (a - u k) (by rw [norm_sub_rev]; exact hk.le)
    have hxa : u k + (a - u k) = a := by abel
    rw [hxa] at hrem
    calc
      _ ≤ (K : ℝ) * ‖G (u k) + M (a - u k) - G a‖ := he
      _ ≤ L * (((1 - γ) / L) * ‖a - u k‖) :=
        mul_le_mul (le_max_right _ _) hrem (norm_nonneg _) hL.le
      _ = (1 - γ) * ‖u k - a‖ := by rw [norm_sub_rev]; field_simp
  have hlim := tendsto_of_clusterPt_linear_contraction hr
    ⟨sub_nonneg.mpr hγ.2.le, sub_lt_self 1 hγ.1⟩ ⟨φ, hφ, hsub⟩ hlin
  have hErr : ∀ᶠ k in atTop, ∃ M ∈ A (u k),
      ‖u (k + 1) - a‖ ≤ (K : ℝ) * ‖G (u k) + M (a - u k) - G a‖ := by
    filter_upwards [hlim.eventually (ball_mem_nhds a hr), hfull] with k hk hf
    exact herror k (mem_ball_iff_norm.mp hk) hf
  refine ⟨a, ha, eventually_convergesSuperlinearly_of_remainder
    (fun k hk ↦ ((hu k).1 (hk.symm ▸ ha)).trans hk) ?_, ?_⟩
  · intro ε hε
    have hsmall := hlim.eventually ((hA a haS).eventually_norm_remainder_le (div_pos hε hL))
    filter_upwards [hErr, hsmall] with k hk hs
    obtain ⟨M, hM, he⟩ := hk
    calc
      _ ≤ (K : ℝ) * ‖G (u k) + M (a - u k) - G a‖ := he
      _ ≤ L * (ε / L * ‖u k - a‖) :=
        mul_le_mul (le_max_right _ _) (hs M hM) (norm_nonneg _) hL.le
      _ = ε * ‖u k - a‖ := by field_simp
  · rintro ⟨_, _, _, _, C, hC, hstrong⟩
    refine ⟨hlim, L * C, mul_pos hL hC, ?_⟩
    filter_upwards [hErr] with k hk
    obtain ⟨M, hM, he⟩ := hk
    have hq := ((hstrong (u k) (huS k)).2 M hM).2.2 a haS
    rw [norm_sub_rev a (u k)] at hq
    rw [Real.rpow_two]
    calc
      _ ≤ (K : ℝ) * ‖G (u k) + M (a - u k) - G a‖ := he
      _ ≤ L * (C * ‖u k - a‖ ^ 2) :=
        mul_le_mul (le_max_right _ _) hq (norm_nonneg _) hL.le
      _ = L * C * ‖u k - a‖ ^ 2 := (mul_assoc _ _ _).symm

end Newton
