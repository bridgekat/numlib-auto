/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Order.SummableDescent
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LineSearch

/-!
# Stationarity of accumulation points of smoothing runs
-/

open Set Filter LineSearch InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter11

variable {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem squaredResidualMerit_nonneg (G : E → E) (x : E) :
    0 ≤ squaredResidualMerit G x := mul_nonneg (by norm_num) (sq_nonneg _)

private theorem smoothingCycle_merit_le_of_not_halves {s : SmoothingSearchParameters}
    {G F : E → E} {ε : P} {x z : E} (h : smoothingCycle s G F ε x z)
    (hn : ¬ smoothingHalves G x z) :
    squaredResidualMerit F z ≤ squaredResidualMerit F x := by
  obtain ⟨m, y, d, i, _, h₀, hm, hstep, hno, _⟩ := h
  let f := squaredResidualMerit F
  have hle (j : ℕ) (hj : j ≤ m) : f (y j) ≤ f (y 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      have hs := (hstep j hj').2
      have hnot : ¬ smoothingHalves G x (y (j + 1)) := by
        rcases hj.lt_or_eq with hlt | he
        · exact fun hh => hno _ (Nat.succ_pos j) hlt (Or.inr hh)
        · rw [he, hm]
          exact hn
      have ha := hs.2.1.1
      change DiniArmijo f s.γ (-fderiv ℝ f (y j) (d j)) (y j) (d j) (dyadicStep (i j)) ∨
        smoothingHalves G x (y j + dyadicStep (i j) • d j) at ha
      rw [hs.2.2] at hnot
      have hat := ha.resolve_right hnot
      have hslope : 0 ≤ -fderiv ℝ f (y j) (d j) := by
        have hgrad (hd : d j = -gradient f (y j)) :
            0 ≤ -fderiv ℝ f (y j) (d j) := by
          rw [hd, ← inner_gradient_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
          positivity
        rcases hs.1 with ⟨v, _, ⟨hg, hd⟩ | ⟨_, hd⟩⟩ | ⟨_, hd⟩
        · rw [hd]
          exact (mul_nonneg s.ρ_pos.le (Real.rpow_nonneg (norm_nonneg _) _)).trans hg.1
        · exact hgrad hd
        · exact hgrad hd
      unfold DiniArmijo at hat
      rw [← hs.2.2] at hat
      exact (hat.trans (sub_le_self _ (mul_nonneg (mul_nonneg s.γ_range.1.le
        (dyadicStep_pos _).le) hslope))).trans (ih hj'.le)
  simpa only [h₀, hm] using hle m le_rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem squaredResidualMerit_le_quarter_of_halves {G : E → E} {x z : E}
    (h : smoothingHalves G x z) :
    squaredResidualMerit G z ≤ (1 / 4) * squaredResidualMerit G x := by
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold squaredResidualMerit
  nlinarith only [he]

/-- Parameter norms tend to zero geometrically along the infinite
outer run of Algorithm 11.8.6. -/
theorem smoothingParameters_tendsto_zero {s : SmoothingSearchParameters} {G : E → E}
    {S : P → E → E} {P₀ : Set P} {x : ℕ → E} {ε : ℕ → P}
    (h : algorithm_11_8_6 s G S P₀ x ε) : Tendsto ε atTop (𝓝 0) := by
  have hle (k : ℕ) : ‖ε k‖ ≤ (1 / 2 : ℝ) ^ k * ‖ε 0‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := (h.2 k).2.trans (min_le_left _ _)
      rw [pow_succ']
      simpa only [mul_assoc] using he.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun k => norm_nonneg _) hle ?_
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)
  simpa only [zero_mul] using hp.mul_const (‖ε 0‖)

/-- The gradient-exit case of Theorem 11.8.8(a) of [facchinei2003finite]
needs no control of the variation of outer merit values. -/
theorem theorem_11_8_8_a_of_gradient_exits {s : SmoothingSearchParameters} {G : E → E}
    {S : P → E → E} {P₀ : Set P} {x : ℕ → E} {ε : ℕ → P} {q : E}
    (h : algorithm_11_8_6 s G S P₀ x ε) (hS : IsSmoothingOn S G P₀ univ)
    (hG : ContinuousAt G q)
    (hJ : HasSmoothingJacobianLimitsIn S P₀ univ q (clarkeJacobianWithin G univ q))
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (hq : Tendsto (fun k => x (κ k + 1)) atTop (𝓝 q))
    (hg : ∀ k,
      ‖gradient (squaredResidualMerit (S (ε (κ k)))) (x (κ k + 1))‖ ≤ ‖ε (κ k)‖ * s.η) :
    0 ∈ clarkeJacobianWithin (squaredResidualMerit G) univ q := by
  have hε := (smoothingParameters_tendsto_zero h).comp hκ
  have hgD : Tendsto (fun k =>
      fderiv ℝ (squaredResidualMerit (S (ε (κ k)))) (x (κ k + 1))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hr : Tendsto (fun k => ‖ε (κ k)‖ * s.η) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, norm_zero, zero_mul] using hε.norm.mul_const s.η
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hr
    rw [← toDual_gradient, (toDual ℝ E).norm_map]
    exact hg k
  obtain ⟨A, hA, hz⟩ := hS.exists_squaredResidualMeritDifferential_eq_zero isOpen_univ
    (mem_univ q) hJ (fun k => ⟨(h.1 (κ k)).1, (h.1 (κ k)).2.1, mem_univ _⟩) hε hq hgD
  rw [← hz]
  exact squaredResidualMeritDifferential_mem_clarkeJacobianWithin hG hA

set_option maxHeartbeats 750000 in
-- A gradient-exit subsequence is stationary; otherwise the halving inequality passes to the limit.
/-- Theorem 11.8.8(a) of [facchinei2003finite] with summable
smoothing merit errors at the outer endpoints. This error control
makes repeated halving exits effective even when the two exit types
are interleaved. -/
theorem theorem_11_8_8_a {s : SmoothingSearchParameters} {G : E → E}
    {S : P → E → E} {P₀ : Set P} {x : ℕ → E} {ε : ℕ → P} {q : E}
    (h : algorithm_11_8_6 s G S P₀ x ε) (hS : IsSmoothingOn S G P₀ univ)
    (hG : ContinuousAt G q)
    (hJ : HasSmoothingJacobianLimitsIn S P₀ univ q (clarkeJacobianWithin G univ q))
    (herr : Summable (fun k =>
      |squaredResidualMerit (S (ε k)) (x k) - squaredResidualMerit G (x k)| +
      |squaredResidualMerit (S (ε k)) (x (k + 1)) - squaredResidualMerit G (x (k + 1))|))
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (hq : Tendsto (x ∘ κ) atTop (𝓝 q)) :
    0 ∈ clarkeJacobianWithin (squaredResidualMerit G) univ q := by
  let M (k : ℕ) := squaredResidualMerit G (x k)
  let e (k : ℕ) :=
    |squaredResidualMerit (S (ε k)) (x k) - M k| +
    |squaredResidualMerit (S (ε k)) (x (k + 1)) - M (k + 1)|
  have hstep (k : ℕ) : M (k + 1) ≤ M k + e k := by
    by_cases hh : smoothingHalves G (x k) (x (k + 1))
    · have h₀ := squaredResidualMerit_nonneg G (x k)
      have h₁ := squaredResidualMerit_le_quarter_of_halves hh
      have he : 0 ≤ e k := add_nonneg (abs_nonneg _) (abs_nonneg _)
      change M (k + 1) ≤ _ at h₁
      change 0 ≤ M k at h₀
      linarith only [h₀, h₁, he]
    · have hmono := smoothingCycle_merit_le_of_not_halves (h.2 k).1 hh
      have h₁ := le_abs_self (squaredResidualMerit (S (ε k)) (x k) - M k)
      have h₂ := neg_le_abs (squaredResidualMerit (S (ε k)) (x (k + 1)) - M (k + 1))
      dsimp only [e]
      linarith only [hmono, h₁, h₂]
  obtain ⟨v, hv⟩ := exists_tendsto_of_nonneg_of_le_add_summable
    (fun k => squaredResidualMerit_nonneg G (x k)) hstep herr
  have hv' : Tendsto M atTop (𝓝 (squaredResidualMerit G q)) := by
    have hq' : Tendsto (M ∘ κ) atTop (𝓝 (squaredResidualMerit G q)) := by
      have hh := (hG.tendsto.comp hq).norm.pow 2
      exact hh.const_mul (1 / 2)
    rw [tendsto_nhds_unique (hv.comp hκ.tendsto_atTop) hq'] at hv
    exact hv
  let i (k : ℕ) := κ (k + 1) - 1
  have hi : Tendsto i atTop atTop := by
    apply tendsto_atTop_mono (f := fun k => k) (g := i) _ tendsto_id
    intro k
    have hk : k + 1 ≤ κ (k + 1) := hκ.id_le (k + 1)
    dsimp only [i]
    omega
  have hie (k : ℕ) : i k + 1 = κ (k + 1) := by
    have hk : k + 1 ≤ κ (k + 1) := hκ.id_le (k + 1)
    dsimp only [i]
    omega
  have hq' : Tendsto (fun k => x (i k + 1)) atTop (𝓝 q) := by
    simp only [hie]
    exact hq.comp (tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id)
  let gradEx (k : ℕ) :=
    ‖gradient (squaredResidualMerit (S (ε (i k)))) (x (i k + 1))‖ ≤ ‖ε (i k)‖ * s.η
  by_cases hg : ∃ᶠ k in atTop, gradEx k
  · obtain ⟨φ, hφ, hgrad⟩ := exists_seq_forall_of_frequently hg
    exact theorem_11_8_8_a_of_gradient_exits h hS hG hJ (hi.comp hφ) (hq'.comp hφ) hgrad
  · have hh : ∀ᶠ k in atTop, M (i k + 1) ≤ (1 / 4) * M (i k) := by
      filter_upwards [not_frequently.mp hg] with k hk
      obtain ⟨m, y, d, j, _, _, _, _, _, he⟩ := (h.2 (i k)).1
      exact squaredResidualMerit_le_quarter_of_halves (he.resolve_left hk)
    have hs := tendsto_atTop_mono (fun k => Nat.le_succ (i k)) hi
    have hz := le_of_tendsto_of_tendsto (hv'.comp hs) ((hv'.comp hi).const_mul (1 / 4)) hh
    have hz' := squaredResidualMerit_nonneg G q
    have hzero : squaredResidualMerit G q = 0 := by linarith only [hz, hz']
    have hGq : G q = 0 := by
      unfold squaredResidualMerit at hzero
      have hh : ‖G q‖ ^ 2 = 0 := by linarith only [hzero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    have ht := smoothingParameters_tendsto_zero h
    obtain ⟨⟨A, φ, hφ, hA⟩, hall⟩ := hJ ε (fun _ => q)
      (fun k => ⟨(h.1 k).1, (h.1 k).2.1, mem_univ _⟩) ht tendsto_const_nhds
    have hcl := squaredResidualMeritDifferential_mem_clarkeJacobianWithin hG (hall A φ hφ hA)
    rwa [hGq, squaredResidualMeritDifferential, map_zero, ContinuousLinearMap.zero_comp] at hcl

end FacchineiPang.Chapter11
