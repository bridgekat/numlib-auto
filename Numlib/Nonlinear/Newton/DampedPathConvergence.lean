/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DampedPath

/-!
# Residual convergence of the chart-based path Newton method
-/

open Filter LineSearch Metric Set Topology
open scoped NNReal

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : E → E} {A : E → Set (E → E)} {ρ γ r : ℝ} {K : ℝ≥0}

/-- Uniform model charts with a small common first-order remainder over
a prescribed direction ball. -/
def DampedChartRemainder (G : E → E) (A : E → Set (E → E)) (ρ : ℝ) (K : ℝ≥0)
    (γ r : ℝ) : Prop :=
  ∀ x, (A x).Nonempty ∧ ∀ M ∈ A x, M 0 = 0 ∧ HasModelChart M ρ K ∧
    ∀ d, ‖d‖ ≤ r →
      ‖G x + M d - G (x + d)‖ ≤ ((1 - γ) / max 1 (K : ℝ)) * ‖d‖

omit [NormedSpace ℝ E] in
/-- A uniform vanishing two-point remainder gives the small remainder
needed for a common safeguarded step size. -/
theorem exists_dampedChartRemainder_of_tendsto (hρ : 0 < ρ) (hγ : γ < 1)
    {Δ : ℝ → ℝ} (hΔ : Tendsto Δ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (h : ∀ x, (A x).Nonempty ∧ ∀ M ∈ A x,
      M 0 = 0 ∧ HasModelChart M ρ K ∧
      ∀ y, ‖G x + M (y - x) - G y‖ ≤ Δ ‖y - x‖ * ‖y - x‖) :
    ∃ r > (0 : ℝ), r ≤ ρ ∧ DampedChartRemainder G A ρ K γ r := by
  let C := (1 - γ) / max 1 (K : ℝ)
  have hC : 0 < C := div_pos (sub_pos.mpr hγ) (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨a, ha, haΔ⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (hΔ.eventually (gt_mem_nhds hC))
  let r := min ρ a
  refine ⟨r, lt_min hρ ha, min_le_left _ _, fun x ↦ ?_⟩
  refine ⟨(h x).1, fun M hM ↦ ?_⟩
  obtain ⟨hM0, hchart, hbound⟩ := (h x).2 M hM
  refine ⟨hM0, hchart, fun d hd ↦ ?_⟩
  by_cases hd0 : d = 0
  · simp [hd0, hM0]
  have hΔd : Δ ‖d‖ < C := haΔ ⟨norm_pos_iff.mpr hd0, hd.trans (min_le_right _ _)⟩
  have hh := hbound (x + d)
  rw [add_sub_cancel_left] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hΔd.le (norm_nonneg _))

/-- With the uniform chart remainder, one step exists at every point. -/
theorem exists_dampedChartStep (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (h : DampedChartRemainder G A ρ K γ r) (x : E) :
    ∃ y, IsDampedChartStep G A ρ K γ x y := by
  classical
  by_cases hx : G x = 0
  · exact ⟨x, fun _ ↦ rfl, fun hne ↦ (hne hx).elim⟩
  obtain ⟨M, hM⟩ := (h x).1
  obtain ⟨hM0, hchart, hrem⟩ := (h x).2 M hM
  let τ := dampedChartCutoff ρ K (G x)
  have hτ : τ ∈ Ioc (0 : ℝ) 1 := dampedChartCutoff_mem_Ioc hρ hx
  let b := r / (2 * max 1 (K : ℝ))
  have hb : 0 < b := by dsimp only [b]; positivity
  have hlim0 : Tendsto dyadicStep atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hlim : Tendsto (fun i ↦ dyadicStep i * τ * ‖G x‖) atTop (𝓝 0) := by
    simpa only [mul_assoc, zero_mul] using hlim0.mul_const (τ * ‖G x‖)
  have he : ∃ i, ∃ d, IsDampedChartTrial G M ρ γ x d (dyadicStep i * τ) := by
    obtain ⟨i, hi⟩ := (hlim.eventually (ge_mem_nhds hb)).exists
    have ht : dyadicStep i * τ ∈ Icc (0 : ℝ) 1 := ⟨
      mul_nonneg (dyadicStep_pos i).le hτ.1.le,
      (mul_le_of_le_one_left hτ.1.le (dyadicStep_le_one i)).trans hτ.2⟩
    exact ⟨i, exists_dampedChartTrial_of_small hρ hchart hM0 hγ ht hr hrρ hi hrem⟩
  obtain ⟨d, hd⟩ := Nat.find_spec he
  exact ⟨x + d, fun hz ↦ (hx hz).elim,
    fun _ ↦ ⟨M, hM, Nat.find he, d, ⟨⟨⟨d, hd⟩, fun j hj ↦ Nat.find_min' he hj⟩, hd⟩, rfl⟩⟩

/-- The chart backtracking step defines a trajectory from every initial point. -/
theorem exists_dampedChartRun (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (h : DampedChartRemainder G A ρ K γ r) (x₀ : E) :
    ∃ u, u 0 = x₀ ∧ IsDampedChartRun G A ρ K γ u := by
  classical
  choose step hstep using exists_dampedChartStep hρ hr hrρ hγ h
  refine ⟨fun k ↦ step^[k] x₀, rfl, fun k ↦ ?_⟩
  change IsDampedChartStep G A ρ K γ (step^[k] x₀) (step^[k + 1] x₀)
  rw [Function.iterate_succ_apply']
  exact hstep _

set_option maxHeartbeats 1000000 in
-- The minimal trial index gives a lower bound on accepted steps.
/-- Under the uniform chart and remainder conditions, the residuals of
the damped path Newton iteration converge to zero. -/
theorem IsDampedChartRun.residual_tendsto_zero (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (h : DampedChartRemainder G A ρ K γ r)
    {u : ℕ → E} (hU : IsDampedChartRun G A ρ K γ u) :
    Tendsto (G ∘ u) atTop (𝓝 0) := by
  let R (k : ℕ) := ‖G (u k)‖
  let S := R 0 + 1
  have hS : 0 < S := by dsimp only [S, R]; positivity
  have hanti : Antitone R := by
    apply antitone_nat_of_succ_le
    intro k
    by_cases hz : G (u k) = 0
    · simp only [R, (hU k).1 hz, le_rfl]
    · obtain ⟨M, hM, i, d, ⟨-, ht⟩, hs⟩ := (hU k).2 hz
      have ht' : 0 ≤ dyadicStep i * dampedChartCutoff ρ K (G (u k)) :=
        mul_nonneg (dyadicStep_pos i).le (dampedChartCutoff_mem_Ioc hρ hz).1.le
      change ‖G (u (k + 1))‖ ≤ ‖G (u k)‖
      rw [hs]
      exact ht.2.2.trans (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self _ (mul_nonneg hγ.1.le ht')))
  have hRS (k : ℕ) : R k ≤ S := (hanti (Nat.zero_le k)).trans (le_add_of_nonneg_right zero_le_one)
  let L := max 1 (K : ℝ)
  let b := r / (2 * L)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0 < b := div_pos hr (mul_pos zero_lt_two hL)
  let ξ := min (b / (2 * S)) (1 / 2)
  have hξ : 0 < ξ := lt_min (div_pos hb (mul_pos zero_lt_two hS)) (by norm_num)
  have hξ₁ : ξ ≤ 1 / 2 := min_le_right _ _
  have hξS : ξ ≤ b / (2 * S) := min_le_left _ _
  have he : ∀ k, R (k + 1) ≤ (1 - γ * ξ) * R k := by
    intro k
    by_cases hz : G (u k) = 0
    · simp only [R, (hU k).1 hz, hz, norm_zero, mul_zero, le_rfl]
    obtain ⟨M, hM, i, d, ⟨hmin, hh⟩, hn⟩ := (hU k).2 hz
    obtain ⟨hM0, hchart, hrem⟩ := (h (u k)).2 M hM
    let τ := dampedChartCutoff ρ K (G (u k))
    let t := dyadicStep i * τ
    have hτ : τ ∈ Ioc (0 : ℝ) 1 := dampedChartCutoff_mem_Ioc hρ hz
    have ht0 : 0 < t := mul_pos (dyadicStep_pos i) hτ.1
    have htξ : ξ ≤ t := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hRpos : 0 < R k := norm_pos_iff.mpr hz
        have hξr : ξ ≤ b / R k := hξS.trans (div_le_div_of_nonneg_left hb.le hRpos
          ((hRS k).trans (le_mul_of_one_le_left hS.le one_le_two)))
        have hbρ : b / R k ≤ ρ / (2 * L * R k) := by
          rw [show b / R k = r / (2 * L * R k) by dsimp only [b]; rw [div_div]]
          exact div_le_div_of_nonneg_right hrρ (mul_nonneg (mul_nonneg zero_le_two hL.le) hRpos.le)
        change ξ ≤ dyadicStep 0 * τ
        rw [show dyadicStep 0 = 1 by simp [dyadicStep], one_mul]
        exact le_min (hξr.trans hbρ) (hξ₁.trans (by norm_num))
      · by_contra! ht
        let l := i - 1
        let t' := dyadicStep l * τ
        have hli : l + 1 = i := by dsimp only [l]; omega
        have ht' : 2 * t = t' := by
          dsimp only [t, t']
          rw [← mul_assoc, ← hli, two_mul_dyadicStep_succ]
        have ht'I : t' ∈ Icc (0 : ℝ) 1 := ⟨
          mul_nonneg (dyadicStep_pos l).le hτ.1.le,
          (mul_le_of_le_one_left hτ.1.le (dyadicStep_le_one l)).trans hτ.2⟩
        have hbnd : t' * R k ≤ b := by
          rw [← ht']
          have hl := (lt_div_iff₀ (mul_pos zero_lt_two hS)).mp (ht.trans_le hξS)
          have hm := mul_le_mul_of_nonneg_left (hRS k) (mul_nonneg zero_le_two ht0.le)
          linarith only [hm, hl]
        obtain ⟨v, hv⟩ := exists_dampedChartTrial_of_small hρ hchart hM0 hγ ht'I hr hrρ hbnd hrem
        have hle := hmin.2 (show l ∈ {j | ∃ v, IsDampedChartTrial G M ρ γ (u k) v
          (dyadicStep j * τ)} from ⟨v, hv⟩)
        change i ≤ l at hle
        omega
    change ‖G (u (k + 1))‖ ≤ (1 - γ * ξ) * R k
    rw [hn]
    exact hh.2.2.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left htξ hγ.1.le) _) (norm_nonneg _))
  let q := 1 - γ * ξ
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨
    by
      dsimp only [q]
      nlinarith only [mul_le_mul_of_nonneg_left hξ₁ hγ.1.le, hγ.2],
    sub_lt_self _ (mul_pos hγ.1 hξ)⟩
  have hrate : IsRLinearConvergence R 0 := isRLinearConvergence_of_dist_succ_le hq fun k ↦ by
    rw [dist_zero_right, dist_zero_right, Real.norm_of_nonneg (norm_nonneg (G (u k))),
      Real.norm_of_nonneg (norm_nonneg (G (u (k + 1))))]
    exact he k
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hrate.tendsto

/-- Once the original residuals tend to zero, the chart search eventually
accepts the exact Newton step. -/
theorem IsDampedChartRun.eventually_exact (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (h : DampedChartRemainder G A ρ K γ r)
    {u : ℕ → E} (hU : IsDampedChartRun G A ρ K γ u)
    (hzero : Tendsto (G ∘ u) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∃ M ∈ A (u k), ∃ d ∈ ball 0 ρ,
      M d = -G (u k) ∧ u (k + 1) = u k + d := by
  let L := max 1 (K : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let b := r / (2 * L)
  have hb : 0 < b := div_pos hr (mul_pos zero_lt_two hL)
  have hzero' : Tendsto (fun k ↦ ‖G (u k)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, Function.comp_def] using hzero.norm
  filter_upwards [hzero'.eventually (ge_mem_nhds hb)] with k hk'
  by_cases hz : G (u k) = 0
  · obtain ⟨M, hM⟩ := (h (u k)).1
    exact ⟨M, hM, 0, mem_ball_self hρ,
      by rw [(h (u k)).2 M hM |>.1, hz, neg_zero], by rw [(hU k).1 hz, add_zero]⟩
  obtain ⟨M, hM, i, d, ⟨hmin, hd⟩, hs⟩ := (hU k).2 hz
  obtain ⟨hM0, hchart, hrem⟩ := (h (u k)).2 M hM
  have hR := norm_pos_iff.mpr hz
  have hR' : 2 * L * ‖G (u k)‖ ≤ ρ := by
    have hbnd := (le_div_iff₀ (mul_pos zero_lt_two hL)).mp hk'
    linarith only [hbnd, hrρ]
  have hcut : dampedChartCutoff ρ K (G (u k)) = 1 :=
    min_eq_right ((le_div_iff₀ (mul_pos (mul_pos zero_lt_two hL) hR)).mpr (by rwa [one_mul]))
  have hsmall : (1 : ℝ) * ‖G (u k)‖ ≤ b := by rwa [one_mul]
  obtain ⟨v, hv⟩ := exists_dampedChartTrial_of_small hρ hchart hM0 hγ
    (show (1 : ℝ) ∈ Icc 0 1 by simp) hr hrρ hsmall hrem
  have hi : i = 0 := Nat.eq_zero_of_le_zero (hmin.2
    (show (0 : ℕ) ∈ {j | ∃ v, IsDampedChartTrial G M ρ γ (u k) v
      (dyadicStep j * dampedChartCutoff ρ K (G (u k)))} from
      ⟨v, by simpa only [dyadicStep, pow_zero, hcut, one_mul] using hv⟩))
  refine ⟨M, hM, d, hd.1, ?_, hs⟩
  simpa only [hi, dyadicStep, pow_zero, hcut, one_mul, one_smul] using hd.2.1

end Newton
