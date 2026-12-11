/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyMerit

/-!
# Cluster convergence for Fischer–Burmeister homotopy
-/

open Set Filter Metric Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z

omit [InnerProductSpace ℝ Z] in
private theorem tendsto_smoothedMerit {H : P → W} {p : ℕ → P} {q : P}
    {μ : ℕ → ℝ} {ν : ℝ} (hH : ContinuousAt H q) (hp : Tendsto p atTop (𝓝 q))
    (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun k => ‖smoothedMixedResidual H (μ k) (p k)‖ ^ 2) atTop
      (𝓝 (‖smoothedMixedResidual H ν q‖ ^ 2)) := by
  simp only [smoothedMixedResidual_sq]
  refine ((hH.tendsto.comp hp).norm.pow 2).add ?_
  refine tendsto_finsetSum _ ?_
  intro i _
  have hx : Continuous (fun p : P => p.1 i) := by fun_prop
  have hy : Continuous (fun p : P => p.2.1 i) := by fun_prop
  have hxt := (hx.tendsto q).comp hp
  have hyt := (hy.tendsto q).comp hp
  unfold smoothedFischerBurmeister
  exact ((((Real.continuous_sqrt.tendsto _).comp
    (((hxt.pow 2).add (hyt.pow 2)).add (hμ.const_mul 2))).sub hxt).sub hyt).pow 2

set_option maxHeartbeats 1500000 in
-- The proof passes two independent antitone quantities to a subsequence.
/-- Theorem 11.7.6(a) of [facchinei2003finite], expressed in terms of
its bounded Newton direction hypothesis along a cluster subsequence.
Ambient continuous differentiability at the cluster point suffices
for the two merit estimates at nearby trial points. -/
theorem theorem_11_7_6_a_of_boundedNewtonDirections {s : HomotopyParameters} {H : P → W}
    {p : ℕ → P} {μ τ : ℕ → ℝ} (hAlg : algorithm_11_7_2 s H p μ τ none)
    {q : P} (hH : ContDiffAt ℝ 1 H q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hp : Tendsto (p ∘ φ) atTop (𝓝 q))
    (hdir : ∃ B > 0, ∀ᶠ k in atTop, ∀ d : P,
      smoothedMixedResidual H (μ (φ k)) (p (φ k)) +
        fderiv ℝ (smoothedMixedResidual H (μ (φ k))) (p (φ k)) d = 0 → ‖d‖ ≤ B) :
    q ∈ domain ι Z ∧ (∀ i, q.1 i * q.2.1 i = 0) ∧ H q = 0 := by
  obtain ⟨_, hinit, hstep⟩ := hAlg
  have hpos (k : ℕ) : 0 < μ k := by
    induction k with
    | zero => simpa only [hinit] using s.μ₀_pos
    | succ k ih => exact (homotopyStep_residual ih (hstep k)).2.2.1.1
  let ν := ⨅ k, μ k
  let M (k : ℕ) := ‖smoothedMixedResidual H (μ k) (p k)‖ ^ 2
  let σ (k : ℕ) := if τ k = 0 then 1 else τ k
  let C : ℝ := (2 + 2 * Real.sqrt 2) * Fintype.card ι
  let J (k : ℕ) := M k + C * μ k
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hμanti : Antitone μ :=
    antitone_nat_of_succ_le (fun k => (homotopyStep_residual (hpos k) (hstep k)).2.2.1.2.le)
  have hνb : BddBelow (range μ) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hpos k).le⟩
  have hμlim : Tendsto μ atTop (𝓝 ν) := tendsto_atTop_ciInf hμanti hνb
  have hν : 0 ≤ ν := ge_of_tendsto' hμlim (fun k => (hpos k).le)
  have hνle (k : ℕ) : ν ≤ μ k := ciInf_le hνb _
  have hJdec (k : ℕ) : J (k + 1) + s.γ * σ k * M k ≤ J k := by
    have h := homotopyStep_residual (hpos k) (hstep k)
    have hv := (le_abs_self _).trans (abs_smoothedMixedResidual_sq_sub_le H
      (hpos (k + 1)).le (hpos k).le (p (k + 1)))
    rw [abs_of_nonpos (sub_nonpos.mpr h.2.2.1.2.le)] at hv
    have hd := h.2.1
    change ‖smoothedMixedResidual H (μ k) (p (k + 1))‖ ^ 2 ≤ (1 - s.γ * σ k) * M k at hd
    change M (k + 1) + C * μ (k + 1) + s.γ * σ k * M k ≤ M k + C * μ k
    change M (k + 1) - ‖smoothedMixedResidual H (μ k) (p (k + 1))‖ ^ 2 ≤ _ at hv
    change _ ≤ C * -(μ (k + 1) - μ k) at hv
    linarith only [hv, hd]
  have hJanti : Antitone J := by
    apply antitone_nat_of_succ_le
    intro k
    have hσ : 0 ≤ σ k := (homotopyStep_residual (hpos k) (hstep k)).1.1.le
    exact (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg s.γ_range.1.le hσ) (sq_nonneg _))).trans (hJdec k)
  have hJlim : Tendsto J atTop (𝓝 (⨅ k, J k)) :=
    tendsto_atTop_ciInf hJanti ⟨0, fun x hx => by
      obtain ⟨k, hk⟩ := hx
      rw [← hk]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hC (hpos k).le)⟩
  have hφt := hφ.tendsto_atTop
  have hφs := tendsto_atTop_mono (fun k => Nat.le_succ (φ k)) hφt
  have hJgap : Tendsto (fun k => J (φ k) - J (φ k + 1)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using (hJlim.comp hφt).sub (hJlim.comp hφs)
  have hμgap : Tendsto (fun k => μ (φ k) - μ (φ k + 1)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using (hμlim.comp hφt).sub (hμlim.comp hφs)
  let m := ‖smoothedMixedResidual H ν q‖ ^ 2
  have hMlim : Tendsto (M ∘ φ) atTop (𝓝 m) :=
    tendsto_smoothedMerit hH.continuousAt hp (hμlim.comp hφt)
  have hm : m = 0 := by
    by_contra hne
    have hmpos : 0 < m := (sq_nonneg _).lt_of_ne (Ne.symm hne)
    obtain ⟨B, hB, hBf⟩ := hdir
    obtain ⟨r, hr, b, hb, hacc⟩ := exists_homotopy_uniform_acceptance hH hB (half_pos hmpos)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one s.ρ_range.1.le s.ρ_range.2
    obtain ⟨j₀, hj₀⟩ := (hpow.eventually (ge_mem_nhds hb)).exists
    have hτ : s.ρ ^ j₀ ∈ Ioc (0 : ℝ) 1 :=
      ⟨pow_pos s.ρ_range.1 _, pow_le_one₀ s.ρ_range.1.le s.ρ_range.2.le⟩
    have hevent : ∀ᶠ k in atTop, s.γ * s.ρ ^ j₀ * (m / 2) ≤ J (φ k) - J (φ k + 1) := by
      filter_upwards [hMlim.eventually (le_mem_nhds (half_lt_self hmpos)),
        hp.eventually (closedBall_mem_nhds q hr), hBf] with k hmk hpk hdk
      obtain ⟨_, ⟨d, hd, hgo, _⟩, _⟩ := hstep (φ k)
      have hσk : s.ρ ^ j₀ ≤ σ (φ k) := by
        rcases hgo with ⟨_, he⟩ | ⟨_, j, hj, he⟩
        · simpa [σ, he] using hτ.2
        · have ha : homotopyNewtonAccepts s H (p (φ k)) d (μ (φ k)) j₀ := by
            refine (hacc _ hpk d (hdk d hd) _ (hpos _) hmk hd _ ⟨hτ.1.le, hj₀⟩).trans ?_
            have hx := mul_le_of_le_one_left hτ.1.le s.γ_range.2.le
            exact mul_le_mul_of_nonneg_right (sub_le_sub_left hx _) (sq_nonneg _)
          have hle : j ≤ j₀ := hj.2 ha
          have hpow := pow_le_pow_of_le_one s.ρ_range.1.le s.ρ_range.2.le hle
          simpa only [σ, he, ite_eq_right (pow_pos s.ρ_range.1 j).ne'] using hpow
      have hsmall : s.γ * s.ρ ^ j₀ * (m / 2) ≤ s.γ * σ (φ k) * M (φ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hσk s.γ_range.1.le)
          hmk (half_pos hmpos).le (mul_nonneg s.γ_range.1.le (hτ.1.le.trans hσk))
      exact hsmall.trans (le_sub_iff_add_le.mpr (by
        rw [add_comm]
        exact hJdec (φ k)))
    exact (mul_pos (mul_pos s.γ_range.1 hτ.1) (half_pos hmpos)).not_ge
      (ge_of_tendsto hJgap hevent)
  have hν₀ : ν = 0 := by
    by_contra hne
    have hvpos := hν.lt_of_ne (Ne.symm hne)
    have hCη : 0 < C + s.η := add_pos_of_nonneg_of_pos hC s.η_pos
    have hb : 0 < s.η / (2 * (s.γ' * (C + s.η))) :=
      div_pos s.η_pos (mul_pos two_pos (mul_pos s.γ'_range.1 hCη))
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one s.ρ'_range.1.le s.ρ'_range.2
    obtain ⟨j₀, hj₀⟩ := (hpow.eventually (ge_mem_nhds hb)).exists
    have hc : s.γ' * s.ρ' ^ j₀ * (C + s.η) ≤ s.η / 2 := by
      have e := (le_div_iff₀ (mul_pos two_pos (mul_pos s.γ'_range.1 hCη))).mp hj₀
      linarith only [e]
    have hevent : ∀ᶠ k in atTop, s.γ' * s.ρ' ^ j₀ * ν ≤ μ (φ k) - μ (φ k + 1) := by
      rw [hm] at hMlim
      filter_upwards [hMlim.eventually (ge_mem_nhds (half_pos (mul_pos s.η_pos hvpos)))]
        with k hmk
      let l := φ k
      let θ := s.γ' * s.ρ' ^ j₀
      have hθ : 0 < θ := mul_pos s.γ'_range.1 (pow_pos s.ρ'_range.1 _)
      have hθ' : θ < 1 :=
        (mul_le_of_le_one_right s.γ'_range.1.le
          (pow_le_one₀ s.ρ'_range.1.le s.ρ'_range.2.le)).trans_lt s.γ'_range.2
      have hnext := homotopyStep_residual (hpos l) (hstep l)
      have hMer : ‖smoothedMixedResidual H (μ l) (p (l + 1))‖ ^ 2 ≤ M l :=
        hnext.2.1.trans (mul_le_of_le_one_left (sq_nonneg _)
          (sub_le_self _ (mul_nonneg s.γ_range.1.le hnext.1.1.le)))
      have hv := (le_abs_self _).trans (abs_smoothedMixedResidual_sq_sub_le H
        (mul_nonneg (sub_nonneg.mpr hθ'.le) (hpos l).le) (hpos l).le (p (l + 1)))
      change _ ≤ C * |(1 - θ) * μ l - μ l| at hv
      rw [show (1 - θ) * μ l - μ l = -(θ * μ l) by ring, abs_neg,
        abs_of_pos (mul_pos hθ (hpos l))] at hv
      have ha : homotopyParameterAccepts s H (p 0) (p (l + 1)) (μ l) j₀ := by
        have hmb : M l ≤ s.η / 2 * μ l := by
          have he := mul_le_mul_of_nonneg_left (hνle l) s.η_pos.le
          change M l ≤ s.η * ν / 2 at hmk
          linarith only [hmk, he]
        have hh := mul_le_mul_of_nonneg_right hc (hpos l).le
        have h₀ := sq_nonneg ‖H (p 0)‖
        change ‖smoothedMixedResidual H ((1 - θ) * μ l) (p (l + 1))‖ ^ 2 ≤
          ‖H (p 0)‖ ^ 2 + (1 - θ) * s.η * μ l
        linarith only [hv, hMer, hmb, hh, h₀]
      obtain ⟨_, _, j, hj, he⟩ := hstep l
      have hle := pow_le_pow_of_le_one s.ρ'_range.1.le s.ρ'_range.2.le (hj.2 ha)
      have hg : θ * ν ≤ (s.γ' * s.ρ' ^ j) * μ l :=
        mul_le_mul (mul_le_mul_of_nonneg_left hle s.γ'_range.1.le) (hνle l)
          hν (mul_nonneg s.γ'_range.1.le (pow_nonneg s.ρ'_range.1.le _))
      change θ * ν ≤ μ l - μ (l + 1)
      rw [he]
      linarith only [hg]
    exact (mul_pos (mul_pos s.γ'_range.1 (pow_pos s.ρ'_range.1 _)) hvpos).not_ge
      (ge_of_tendsto hμgap hevent)
  have hzero : smoothedMixedResidual H 0 q = 0 := by
    change ‖smoothedMixedResidual H ν q‖ ^ 2 = 0 at hm
    rw [hν₀] at hm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  exact (smoothedMixedResidual_eq_zero_iff le_rfl).mp hzero

end FacchineiPang.Chapter11
