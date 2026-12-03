/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DampedPathConvergence

/-!
# Local rates after eventual acceptance of the full Newton step
-/

open Filter Metric Set Topology
open scoped NNReal

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : E → E} {A : E → Set (E → E)} {ρ γ r : ℝ} {K : ℝ≥0}

/-- The eventually exact chart steps are bounded in distance to the zero
by the model error evaluated in the direction of that zero. -/
theorem IsDampedChartRun.eventually_error_le_model (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (h : DampedChartRemainder G A ρ K γ r)
    {u : ℕ → E} (hU : IsDampedChartRun G A ρ K γ u) {a : E}
    (ha : G a = 0) (hlim : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ k in atTop, ∃ M ∈ A (u k),
      ‖u (k + 1) - a‖ ≤ (K : ℝ) * ‖G (u k) + M (a - u k) - G a‖ := by
  have hfull := hU.eventually_exact hρ hr hrρ hγ h (hU.residual_tendsto_zero hρ hr hrρ hγ h)
  filter_upwards [hfull, hlim.eventually (ball_mem_nhds a hρ)] with k hk hnear
  obtain ⟨M, hM, d, hd, hMd, hnext⟩ := hk
  have hchart := ((h (u k)).2 M hM).2.1
  have ha' : a - u k ∈ ball 0 ρ := by
    simpa only [mem_ball_zero_iff, mem_ball, dist_eq_norm, sub_zero, norm_sub_rev a (u k)]
      using hnear
  have hh := hchart.norm_sub_le hd ha'
  rw [hMd, show -G (u k) - M (a - u k) = -(G (u k) + M (a - u k)) by abel, norm_neg] at hh
  refine ⟨M, hM, ?_⟩
  rw [hnext, show u k + d - a = d - (a - u k) by abel, ha, sub_zero]
  exact hh

set_option maxHeartbeats 1100000 in
-- The rate comparison uses the same model on the full trial and the direction to the zero.
/-- With a uniform nonsingular scheme and a global homeomorphism, the
chart-based path Newton run exists from every starting point and converges
superlinearly to the unique zero. A strong scheme yields a quadratic rate. -/
theorem uniform_nonsingular_dampedChart_convergence
    (hG : IsHomeomorph G) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hA : UniformNonsingularApproximationOn G A univ) :
    ∃ ρ > (0 : ℝ), ∃ K : ℝ≥0, 0 < K ∧
      (∀ x₀, ∃ u, u 0 = x₀ ∧ IsDampedChartRun G A ρ K γ u) ∧
      ∀ u, IsDampedChartRun G A ρ K γ u →
        ∃ a, G a = 0 ∧ (∀ y, G y = 0 → y = a) ∧ ConvergesSuperlinearly u a ∧
          (UniformNonsingularStrongApproximationOn G A univ → ConvergesWithOrder u a 2) := by
  obtain ⟨ρ, hρ, K, hK, Δ, hΔnn, hΔ, hmodels⟩ := hA
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hx (x : E) := hmodels x (mem_univ x)
  have huniform (x : E) :
      (A x).Nonempty ∧ ∀ M ∈ A x, M 0 = 0 ∧ HasModelChart M ρ K ∧
        ∀ y, ‖G x + M (y - x) - G y‖ ≤ Δ ‖y - x‖ * ‖y - x‖ :=
    ⟨(hx x).1, fun M hM ↦ ⟨((hx x).2 M hM).1, ((hx x).2 M hM).2.1,
      fun y ↦ ((hx x).2 M hM).2.2 y (mem_univ y)⟩⟩
  obtain ⟨r, hr, hrρ, hrem⟩ := exists_dampedChartRemainder_of_tendsto hρ hγ.2 hΔ huniform
  refine ⟨ρ, hρ, K, hK, exists_dampedChartRun hρ hr hrρ hγ hrem, ?_⟩
  intro u hU
  let e := hG.homeomorph G
  let a := e.symm 0
  have ha : G a = 0 := e.apply_symm_apply 0
  have hn : Tendsto (G ∘ u) atTop (𝓝 0) := hU.residual_tendsto_zero hρ hr hrρ hγ hrem
  have hlim : Tendsto u atTop (𝓝 a) := by
    have hcont := e.symm.continuous.continuousAt (x := (0 : E))
    have hl := hcont.tendsto.comp hn
    change Tendsto (fun k ↦ e.symm (e (u k))) atTop (𝓝 a) at hl
    simpa only [e.symm_apply_apply] using hl
  have hmodel := hU.eventually_error_le_model hρ hr hrρ hγ hrem ha hlim
  have hab (k : ℕ) (hk : u k = a) : u (k + 1) = a :=
    ((hU k).1 (hk.symm ▸ ha)).trans hk
  refine ⟨a, ha, fun y hy ↦ hG.injective (hy.trans ha.symm), ?_, ?_⟩
  · let q (k : ℕ) := ‖u (k + 1) - a‖ / ‖u k - a‖
    refine ⟨q, ?_, fun k ↦ ?_⟩
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      let L := max 1 (K : ℝ)
      have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
      obtain ⟨δ, hδ, hΔsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
        (hΔ.eventually (gt_mem_nhds (div_pos hε hL)))
      filter_upwards [hmodel, hlim.eventually (ball_mem_nhds a hδ)] with k hmk hnear
      obtain ⟨M, hM, hm⟩ := hmk
      by_cases hk : u k = a
      · simp [q, hk, hab k hk, hε]
      have hp : 0 < ‖u k - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
      have hp' : 0 < ‖a - u k‖ := by rwa [norm_sub_rev]
      have hdist : ‖u k - a‖ < δ := by
        simpa only [mem_ball, dist_eq_norm] using hnear
      have hd : Δ ‖a - u k‖ < ε / L := hΔsmall
        ⟨hp', by rw [norm_sub_rev]; exact hdist.le⟩
      have hn : q k ≤ (K : ℝ) * Δ ‖a - u k‖ := by
        dsimp only [q]
        apply (div_le_iff₀ hp).mpr
        have hh := ((huniform (u k)).2 M hM).2.2 a
        rw [norm_sub_rev a (u k)] at hh
        rw [norm_sub_rev a (u k)]
        calc
          ‖u (k + 1) - a‖ ≤ (K : ℝ) * ‖G (u k) + M (a - u k) - G a‖ := hm
          _ ≤ (K : ℝ) * (Δ ‖u k - a‖ * ‖u k - a‖) :=
            mul_le_mul_of_nonneg_left hh K.2
          _ = (K : ℝ) * Δ ‖u k - a‖ * ‖u k - a‖ := (mul_assoc _ _ _).symm
      rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc
        q k ≤ (K : ℝ) * Δ ‖a - u k‖ := hn
        _ ≤ L * Δ ‖a - u k‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hΔnn _ hp')
        _ < ε := by simpa only [mul_comm L] using (lt_div_iff₀ hL).mp hd
    · by_cases hk : u k = a
      · simp [q, hk, hab k hk]
      · exact ((div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hk))).symm).le
  · rintro ⟨_, _, _, _, C, hC, hstrong⟩
    refine ⟨hlim, (K : ℝ) * C, mul_pos hK' hC, ?_⟩
    filter_upwards [hmodel] with k hk
    obtain ⟨M, hM, hm⟩ := hk
    have hq := ((hstrong (u k) (mem_univ _)).2 M hM).2.2 a (mem_univ _)
    rw [norm_sub_rev a (u k)] at hq
    rw [Real.rpow_two]
    calc
      ‖u (k + 1) - a‖ ≤ (K : ℝ) * ‖G (u k) + M (a - u k) - G a‖ := hm
      _ ≤ (K : ℝ) * (C * ‖u k - a‖ ^ 2) := mul_le_mul_of_nonneg_left hq K.2
      _ = (K : ℝ) * C * ‖u k - a‖ ^ 2 := (mul_assoc _ _ _).symm

end Newton
