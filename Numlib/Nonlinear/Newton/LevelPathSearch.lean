/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.PathLift

/-!
# Path Newton backtracking on a residual sublevel
-/

open Filter LineSearch Metric Set Topology
open scoped NNReal

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G M : E → E} {A : E → Set (E → E)} {S : Set E}
  {x y : E} {ρ γ r t : ℝ} {K : ℝ≥0}

/-- Uniform inverse charts and a forward remainder tolerance on a set of
base points. The trial direction itself may lead outside that set. -/
def DampedChartRemainderOn (G : E → E) (A : E → Set (E → E)) (S : Set E)
    (ρ : ℝ) (K : ℝ≥0) (γ r : ℝ) : Prop :=
  ∀ x ∈ S, (A x).Nonempty ∧ ∀ M ∈ A x, M 0 = 0 ∧ HasModelChart M ρ K ∧
    ∀ d, ‖d‖ ≤ r → ‖G x + M d - G (x + d)‖ ≤ ((1 - γ) / max 1 (K : ℝ)) * ‖d‖

omit [NormedSpace ℝ E] in
/-- A common vanishing forward modulus gives the fixed local tolerance
needed by the path search. -/
theorem exists_dampedChartRemainderOn_of_tendsto (hρ : 0 < ρ) (hγ : γ < 1)
    {Δ : ℝ → ℝ} (hΔ : Tendsto Δ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (h : ∀ x ∈ S, (A x).Nonempty ∧ ∀ M ∈ A x,
      M 0 = 0 ∧ HasModelChart M ρ K ∧
      ∀ d, ‖G x + M d - G (x + d)‖ ≤ Δ ‖d‖ * ‖d‖) :
    ∃ r > (0 : ℝ), r ≤ ρ ∧ DampedChartRemainderOn G A S ρ K γ r := by
  let c := (1 - γ) / max 1 (K : ℝ)
  have hc : 0 < c := div_pos (sub_pos.mpr hγ) (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨a, ha, haΔ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hΔ.eventually (gt_mem_nhds hc))
  refine ⟨min ρ a, lt_min hρ ha, min_le_left _ _, fun x hx ↦
    ⟨(h x hx).1, fun M hM ↦ ?_⟩⟩
  obtain ⟨hM0, hchart, herror⟩ := (h x hx).2 M hM
  refine ⟨hM0, hchart, fun d hd ↦ ?_⟩
  by_cases hz : d = 0
  · simp [hz, hM0]
  have hsmall : Δ ‖d‖ < c :=
    haΔ ⟨norm_pos_iff.mpr hz, hd.trans (min_le_right _ _)⟩
  exact (herror d).trans (mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _))

/-- The trial time is attainable on the model path, and its endpoint
satisfies the Armijo residual decrease. -/
def IsLevelPathTrial (G M : E → E) (γ : ℝ) (x : E) (t : ℝ) (d : E) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ (∃ p, IsModelPathLiftOn M (G x) t p ∧ p t = d) ∧
    ‖G (x + d)‖ ≤ (1 - γ * t) * ‖G x‖

/-- Take the first acceptable dyadic fraction of the maximal lift cutoff.
A root is held fixed to allow a single trajectory convention. -/
def IsLevelPathStep (G : E → E) (A : E → Set (E → E)) (γ : ℝ) (x y : E) : Prop :=
  (G x = 0 → y = x) ∧ (G x ≠ 0 → ∃ M ∈ A x, ∃ i, ∃ d,
    let b := modelPathCutoff M (G x)
    IsLeast {j | ∃ v, IsLevelPathTrial G M γ x (dyadicStep j * b) v} i ∧
      IsLevelPathTrial G M γ x (dyadicStep i * b) d ∧ y = x + d)

/-- Infinite trajectory associated to the backtracking rule. A finite
trajectory is extended by repeatedly taking its terminating root. -/
def IsLevelPathRun (G : E → E) (A : E → Set (E → E)) (γ : ℝ) (u : ℕ → E) : Prop :=
  ∀ k, IsLevelPathStep G A γ (u k) (u (k + 1))

/-- Accepted steps never increase the residual norm. -/
theorem IsLevelPathStep.norm_residual_le (h : IsLevelPathStep G A γ x y) (hγ : 0 ≤ γ) :
    ‖G y‖ ≤ ‖G x‖ := by
  by_cases hx : G x = 0
  · rw [h.1 hx]
  obtain ⟨M, _, i, d, _, ht, rfl⟩ := h.2 hx
  exact ht.2.2.trans (mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self _ (mul_nonneg hγ ht.1.1)))

/-- A small scaled residual gives a chart trial on the actual Newton path. -/
theorem exists_levelPathTrial_of_small (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hM : M 0 = 0) (hc : HasModelChart M ρ K)
    (he : ∀ d, ‖d‖ ≤ r → ‖G x + M d - G (x + d)‖ ≤ ((1 - γ) / max 1 (K : ℝ)) * ‖d‖)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : t * ‖G x‖ ≤ r / (2 * max 1 (K : ℝ))) :
    ∃ d ∈ ball 0 ρ, IsLevelPathTrial G M γ x t d := by
  obtain ⟨d, hd, hMd, hGd⟩ := exists_dampedChartTrial_of_small hρ hc hM hγ ht hr hrρ hs he
  have hs' : t * ‖G x‖ ≤ ρ / (2 * max 1 (K : ℝ)) :=
    hs.trans (div_le_div_of_nonneg_right hrρ (by positivity))
  obtain ⟨p, hp, hsmall⟩ := exists_modelPathLiftOn_of_small hρ hM hc ht hs'
  have htest : t ∈ Icc (0 : ℝ) t := ⟨ht.1, le_rfl⟩
  have h := hc.norm_sub_le (hsmall t htest) hd
  rw [(hp.2.2 t htest).1, hMd, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at h
  exact ⟨d, hd, ht, ⟨p, hp, sub_eq_zero.mp h⟩, hGd⟩

/-- Backtracking for any selected admissible model terminates at its
first acceptable trial. -/
theorem exists_levelPathIndex_of_small_remainder (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hzero : G x ≠ 0) (hM0 : M 0 = 0)
    (hc : HasModelChart M ρ K)
    (he : ∀ d, ‖d‖ ≤ r → ‖G x + M d - G (x + d)‖ ≤ ((1 - γ) / max 1 (K : ℝ)) * ‖d‖) :
    ∃ i, IsLeast {j | ∃ d,
      IsLevelPathTrial G M γ x (dyadicStep j * modelPathCutoff M (G x)) d} i := by
  classical
  let b := modelPathCutoff M (G x)
  have hb := (modelPathCutoff_mem_Ioc hρ hM0 hc hzero).1
  let c := r / (2 * max 1 (K : ℝ))
  have hcpos : 0 < c := by dsimp only [c]; positivity
  have hlim : Tendsto dyadicStep atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hsmall : Tendsto (fun i ↦ dyadicStep i * b * ‖G x‖) atTop (𝓝 0) := by
    simpa only [mul_assoc, zero_mul] using hlim.mul_const (b * ‖G x‖)
  have htrial : ∃ i, ∃ d, IsLevelPathTrial G M γ x (dyadicStep i * b) d := by
    obtain ⟨i, hi⟩ := (hsmall.eventually (ge_mem_nhds hcpos)).exists
    have ht : dyadicStep i * b ∈ Icc (0 : ℝ) 1 := ⟨
      mul_nonneg (dyadicStep_pos i).le hb.1.le,
      (mul_le_of_le_one_left hb.1.le (dyadicStep_le_one i)).trans hb.2⟩
    obtain ⟨d, _, hd⟩ := exists_levelPathTrial_of_small hρ hr hrρ hγ hM0 hc he ht hi
    exact ⟨i, d, hd⟩
  exact ⟨Nat.find htrial, Nat.find_spec htrial, fun i hi ↦ Nat.find_min' htrial hi⟩

/-- The path search step is well defined at each base in the sublevel. -/
theorem exists_levelPathStep (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (h : DampedChartRemainderOn G A S ρ K γ r)
    (hx : x ∈ S) : ∃ y, IsLevelPathStep G A γ x y := by
  by_cases hzero : G x = 0
  · exact ⟨x, fun _ ↦ rfl, fun hne ↦ (hne hzero).elim⟩
  obtain ⟨M, hM⟩ := (h x hx).1
  obtain ⟨hM0, hc, he⟩ := (h x hx).2 M hM
  obtain ⟨i, hi⟩ := exists_levelPathIndex_of_small_remainder hρ hr hrρ hγ hzero hM0 hc he
  obtain ⟨d, hd⟩ := hi.1
  exact ⟨x + d, fun h ↦ (hzero h).elim, fun _ ↦ ⟨M, hM, i, d, hi, hd, rfl⟩⟩

/-- The algorithm produces a trajectory from the initial point at which
the residual sublevel is defined. -/
theorem exists_levelPathRun (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : DampedChartRemainderOn G A {y | ‖G y‖ ≤ ‖G x‖} ρ K γ r) :
    ∃ u, u 0 = x ∧ IsLevelPathRun G A γ u := by
  classical
  let S := {y | ‖G y‖ ≤ ‖G x‖}
  have hs (z : S) : ∃ y : S, IsLevelPathStep G A γ z y := by
    obtain ⟨y, hy⟩ := exists_levelPathStep hρ hr hrρ hγ h z.2
    exact ⟨⟨y, (hy.norm_residual_le hγ.1.le).trans z.2⟩, hy⟩
  choose step hstep using hs
  let z : S := ⟨x, show ‖G x‖ ≤ ‖G x‖ from le_rfl⟩
  refine ⟨fun k ↦ (step^[k] z : E), rfl, fun k ↦ ?_⟩
  change IsLevelPathStep G A γ (step^[k] z : E) (step^[k + 1] z : E)
  rw [Function.iterate_succ_apply']
  exact hstep _

/-- The path search stays in the sublevel of its own initial point. -/
theorem IsLevelPathRun.mem_initial_sublevel {u : ℕ → E} (hu : IsLevelPathRun G A γ u)
    (hγ : 0 ≤ γ) (k : ℕ) : ‖G (u k)‖ ≤ ‖G (u 0)‖ :=
  (antitone_nat_of_succ_le (f := fun i ↦ ‖G (u i)‖)
    (fun i ↦ (hu i).norm_residual_le hγ)) (Nat.zero_le k)

set_option maxHeartbeats 700000 in
-- The minimal trial estimates and the residual contraction involve distinct cutoffs.
/-- Small trials are accepted uniformly across the initial sublevel, so
minimal dyadic backtracking gives geometric decay of the residual norms. -/
theorem IsLevelPathRun.residual_tendsto_zero {u : ℕ → E} (hu : IsLevelPathRun G A γ u)
    (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : DampedChartRemainderOn G A {y | ‖G y‖ ≤ ‖G (u 0)‖} ρ K γ r) :
    Tendsto (G ∘ u) atTop (𝓝 0) := by
  let R (k : ℕ) := ‖G (u k)‖
  let B := R 0 + 1
  let L := max 1 (K : ℝ)
  let c := r / (2 * L)
  let ξ := min (c / (2 * B)) (1 / 2)
  have hB : 0 < B := by dsimp only [B, R]; positivity
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hc : 0 < c := div_pos hr (mul_pos zero_lt_two hL)
  have hξ : 0 < ξ := lt_min (div_pos hc (mul_pos zero_lt_two hB)) (by norm_num)
  have hξ₁ : ξ ≤ 1 / 2 := min_le_right _ _
  have hξB : ξ ≤ c / (2 * B) := min_le_left _ _
  have hRB (k : ℕ) : R k ≤ B :=
    (hu.mem_initial_sublevel hγ.1.le k).trans (le_add_of_nonneg_right zero_le_one)
  have hdec : ∀ k, R (k + 1) ≤ (1 - γ * ξ) * R k := by
    intro k
    by_cases hz : G (u k) = 0
    · simp only [R, (hu k).1 hz, hz, norm_zero, mul_zero, le_rfl]
    obtain ⟨M, hM, i, d, hmin, hh, hn⟩ := (hu k).2 hz
    obtain ⟨hM0, hchart, hrem⟩ := (h (u k) (hu.mem_initial_sublevel hγ.1.le k)).2 M hM
    let b := modelPathCutoff M (G (u k))
    let t := dyadicStep i * b
    have ⟨hb, hbc⟩ := modelPathCutoff_mem_Ioc hρ hM0 hchart hz
    have ht0 : 0 < t := mul_pos (dyadicStep_pos i) hb.1
    have htξ : ξ ≤ t := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hRpos : 0 < R k := norm_pos_iff.mpr hz
        have hξr : ξ ≤ c / R k := hξB.trans (div_le_div_of_nonneg_left hc.le hRpos
          ((hRB k).trans (le_mul_of_one_le_left hB.le one_le_two)))
        have hcr : c / R k ≤ ρ / (2 * L * R k) := by
          rw [show c / R k = r / (2 * L * R k) by dsimp only [c]; rw [div_div]]
          exact div_le_div_of_nonneg_right hrρ (by positivity)
        change ξ ≤ dyadicStep 0 * b
        rw [show dyadicStep 0 = 1 by simp [dyadicStep], one_mul]
        exact (le_min (hξr.trans hcr) (hξ₁.trans (by norm_num))).trans hbc
      · by_contra! hlt
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        let t' := dyadicStep j * b
        have ht' : 2 * t = t' := by
          dsimp only [t, t']
          rw [← mul_assoc, two_mul_dyadicStep_succ]
        have ht'I : t' ∈ Icc (0 : ℝ) 1 := ⟨
          mul_nonneg (dyadicStep_pos j).le hb.1.le,
          (mul_le_of_le_one_left hb.1.le (dyadicStep_le_one j)).trans hb.2⟩
        have hsmall : t' * R k ≤ c := by
          rw [← ht']
          have hl := (lt_div_iff₀ (mul_pos zero_lt_two hB)).mp (hlt.trans_le hξB)
          have hm := mul_le_mul_of_nonneg_left (hRB k) (mul_nonneg zero_le_two ht0.le)
          linarith only [hm, hl]
        obtain ⟨v, _, hv⟩ := exists_levelPathTrial_of_small
          hρ hr hrρ hγ hM0 hchart hrem ht'I hsmall
        exact (Nat.not_succ_le_self j) (hmin.2 ⟨v, hv⟩)
    change ‖G (u (k + 1))‖ ≤ (1 - γ * ξ) * R k
    rw [hn]
    exact hh.2.2.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left htξ hγ.1.le) _) (norm_nonneg _))
  let q := 1 - γ * ξ
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨by
    dsimp only [q]
    nlinarith only [mul_le_mul_of_nonneg_left hξ₁ hγ.1.le, hγ.2],
    sub_lt_self _ (mul_pos hγ.1 hξ)⟩
  have hrate : IsRLinearConvergence R 0 := isRLinearConvergence_of_dist_succ_le hq fun k ↦ by
    rw [dist_zero_right, dist_zero_right, Real.norm_of_nonneg (norm_nonneg (G (u k))),
      Real.norm_of_nonneg (norm_nonneg (G (u (k + 1))))]
    exact hdec k
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hrate.tendsto

/-- Once residuals are small, the maximal cutoff is one and the first
trial gives the exact Newton displacement in the chart. -/
theorem IsLevelPathRun.eventually_exact {u : ℕ → E} (hu : IsLevelPathRun G A γ u)
    (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : DampedChartRemainderOn G A {y | ‖G y‖ ≤ ‖G (u 0)‖} ρ K γ r)
    (hzero : Tendsto (G ∘ u) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∃ M ∈ A (u k), ∃ d ∈ ball 0 ρ,
      M d = -G (u k) ∧ u (k + 1) = u k + d := by
  let L := max 1 (K : ℝ)
  let c := r / (2 * L)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hc : 0 < c := div_pos hr (mul_pos zero_lt_two hL)
  have hlim : Tendsto (fun k ↦ ‖G (u k)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, Function.comp_def] using hzero.norm
  filter_upwards [hlim.eventually (ge_mem_nhds hc)] with k hk
  have hmodel := h (u k) (hu.mem_initial_sublevel hγ.1.le k)
  by_cases hz : G (u k) = 0
  · obtain ⟨M, hM⟩ := hmodel.1
    exact ⟨M, hM, 0, mem_ball_self hρ,
      by rw [(hmodel.2 M hM).1, hz, neg_zero], by rw [(hu k).1 hz, add_zero]⟩
  obtain ⟨M, hM, i, d, hmin, hd, hn⟩ := (hu k).2 hz
  obtain ⟨hM0, hchart, hrem⟩ := hmodel.2 M hM
  have ⟨hb, hbc⟩ := modelPathCutoff_mem_Ioc hρ hM0 hchart hz
  have hR' : 2 * L * ‖G (u k)‖ ≤ ρ := by
    have h := (le_div_iff₀ (mul_pos zero_lt_two hL)).mp hk
    linarith only [h, hrρ]
  have hcut : dampedChartCutoff ρ K (G (u k)) = 1 :=
    min_eq_right ((le_div_iff₀ (mul_pos (mul_pos zero_lt_two hL) (norm_pos_iff.mpr hz))).mpr
      (by simpa only [one_mul] using hR'))
  have hb₁ : modelPathCutoff M (G (u k)) = 1 := le_antisymm hb.2 (hcut ▸ hbc)
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨v, hv, htest⟩ := exists_levelPathTrial_of_small hρ hr hrρ hγ hM0 hchart hrem ht
    (by simpa only [one_mul] using hk)
  have hi : i = 0 := Nat.eq_zero_of_le_zero (hmin.2
    (show (0 : ℕ) ∈ {j | ∃ v, IsLevelPathTrial G M γ (u k) (dyadicStep j *
      modelPathCutoff M (G (u k))) v} from
        ⟨v, by simpa only [dyadicStep, pow_zero, hb₁, mul_one] using htest⟩))
  have hd' : IsLevelPathTrial G M γ (u k) 1 d := by
    simpa only [hi, dyadicStep, pow_zero, hb₁, mul_one] using hd
  obtain ⟨p, hp, hpd⟩ := hd'.2.1
  obtain ⟨q, hq, hqv⟩ := htest.2.1
  have hEq : d = v := hpd.symm.trans ((hp.eqOn hq ht).trans hqv)
  exact ⟨M, hM, d, hEq.symm ▸ hv, by simpa only [hpd, one_smul] using (hp.2.2 1 ht).1, hn⟩

end Newton
