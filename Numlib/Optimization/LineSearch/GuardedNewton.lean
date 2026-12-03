/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Sequences
import Numlib.Optimization.LineSearch.SmoothArmijo

/-!
# Safeguarded Newton directions in a dyadic Armijo search
-/

open Bornology Filter InnerProductSpace Metric Set Topology

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {M : E → Set (E →L[ℝ] E)} {ρ p γ : ℝ}
  {x d : ℕ → E} {i κ : ℕ → ℕ} {y : E}

/-- The slope safeguard for a proposed Newton direction. -/
def satisfiesNewtonDescent (f : E → ℝ) (ρ p : ℝ) (y v : E) : Prop :=
  ρ * ‖v‖ ^ p ≤ -fderiv ℝ f y v

/-- An infinite Newton line search chooses a linear model and a solution of its
linearized equation. The gradient direction is used when the model equation
has no solution or the chosen direction fails the slope safeguard. -/
structure GuardedNewtonArmijoRun (f : E → ℝ) (M : E → Set (E →L[ℝ] E)) (ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  nonstationary : ∀ k, gradient f (x k) ≠ 0
  direction : ∀ k, ∃ H ∈ M (x k),
    ((¬ ∃ v, gradient f (x k) + H v = 0) ∧ d k = -gradient f (x k)) ∨
      (∃ v, gradient f (x k) + H v = 0 ∧
        ((satisfiesNewtonDescent f ρ p (x k) v ∧ d k = v) ∨
         (¬ satisfiesNewtonDescent f ρ p (x k) v ∧ d k = -gradient f (x k))))
  leastIndex : ∀ k, IsDiniArmijoIndex f γ (-fderiv ℝ f (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

private theorem GuardedNewtonArmijoRun.direction_cases
    (h : GuardedNewtonArmijoRun f M ρ p γ x d i) (k : ℕ) :
    d k = -gradient f (x k) ∨
      ∃ H ∈ M (x k), gradient f (x k) + H (d k) = 0 ∧
        satisfiesNewtonDescent f ρ p (x k) (d k) := by
  obtain ⟨H, hH, ⟨_, he⟩ | ⟨v, hv, ⟨hs, he⟩ | ⟨_, he⟩⟩⟩ := h.direction k
  · exact Or.inl he
  · exact Or.inr ⟨H, hH, he.symm ▸ hv, he.symm ▸ hs⟩
  · exact Or.inl he

private theorem norm_pow_eq_forcing_of_gradient {y v : E} (hv : v = -gradient f y) :
    ‖v‖ ^ 2 = -fderiv ℝ f y v := by
  rw [hv, norm_neg, ← inner_gradient_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq]

private theorem GuardedNewtonArmijoRun.slope_neg (hρ : 0 < ρ)
    (h : GuardedNewtonArmijoRun f M ρ p γ x d i) (k : ℕ) :
    fderiv ℝ f (x k) (d k) < 0 := by
  rcases h.direction_cases k with hg | ⟨H, _, hv, hd⟩
  · have he := norm_pow_eq_forcing_of_gradient hg
    have hn : d k ≠ 0 := by
      rw [hg, neg_ne_zero]
      exact h.nonstationary k
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
    rw [he] at hp
    exact neg_pos.mp hp
  · have hn : d k ≠ 0 := by
      intro hz
      rw [hz, map_zero, add_zero] at hv
      exact h.nonstationary k hv
    exact neg_pos.mp ((mul_pos hρ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _)).trans_le hd)

private theorem continuous_gradient_of_contDiff_one (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem GuardedNewtonArmijoRun.bounded_directions_of_tendsto_subseq
    (hρ : 0 < ρ) (hp : 1 < p) (hf : ContDiff ℝ 1 f)
    (h : GuardedNewtonArmijoRun f M ρ p γ x d i) (hκ : Tendsto (x ∘ κ) atTop (𝓝 y)) :
    IsBounded (range (d ∘ κ)) := by
  have hGlim := (continuous_gradient_of_contDiff_one hf).continuousAt.tendsto.comp hκ
  obtain ⟨C, hC, hCbd⟩ := (Metric.isBounded_range_of_tendsto _ hGlim).exists_pos_norm_le
  have hCk (k : ℕ) : ‖gradient f (x (κ k))‖ ≤ C := hCbd _ (mem_range_self k)
  let R := (C / ρ) ^ (p - 1)⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hC hρ) _
  refine isBounded_iff_forall_norm_le.mpr ⟨max C R, ?_⟩
  rintro _ ⟨k, rfl⟩
  change ‖d (κ k)‖ ≤ max C R
  rcases h.direction_cases (κ k) with hg | ⟨_, _, _, hd⟩
  · rw [hg, norm_neg]
    exact (hCk k).trans (le_max_left _ _)
  · suffices hle : ‖d (κ k)‖ ≤ R by exact hle.trans (le_max_right _ _)
    by_cases hn : d (κ k) = 0
    · simpa [hn] using hR.le
    have hpos := norm_pos_iff.mpr hn
    have hs : -fderiv ℝ f (x (κ k)) (d (κ k)) ≤ C * ‖d (κ k)‖ := by
      rw [← inner_gradient_left, ← inner_neg_left]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (by simpa only [norm_neg] using hCk k) (norm_nonneg _))
    have he := hd.trans hs
    change ρ * ‖d (κ k)‖ ^ p ≤ C * ‖d (κ k)‖ at he
    rw [show p = p - 1 + 1 by ring, Real.rpow_add hpos, Real.rpow_one, ← mul_assoc] at he
    have hpow := le_of_mul_le_mul_right he hpos
    have hlt : ‖d (κ k)‖ ^ (p - 1) ≤ C / ρ := (le_div_iff₀ hρ).mpr (by simpa [mul_comm] using hpow)
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) hR.le (sub_pos.mpr hp)).mp
    change ‖d (κ k)‖ ^ (p - 1) ≤ ((C / ρ) ^ (p - 1)⁻¹) ^ (p - 1)
    rwa [Real.rpow_inv_rpow (div_nonneg hC.le hρ.le) (sub_ne_zero.mpr hp.ne')]

variable [FiniteDimensional ℝ E]

/-- On every convergent subsequence of a smooth safeguarded Newton run, the
directions tend to zero. -/
theorem GuardedNewtonArmijoRun.tendsto_direction_of_tendsto_subseq
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ 1 f) (h : GuardedNewtonArmijoRun f M ρ p γ x d i)
    (hκ : StrictMono κ) (hy : Tendsto (x ∘ κ) atTop (𝓝 y)) :
    Tendsto (d ∘ κ) atTop (𝓝 0) := by
  have hD := h.bounded_directions_of_tendsto_subseq hρ hp hf hy
  have hU := (hf.continuous_fderiv one_ne_zero).uniformlyContinuousNearSet_of_isBounded
    (Metric.isBounded_range_of_tendsto _ hy)
  have hV := (Metric.isBounded_range_of_tendsto _
    (hf.continuous.continuousAt.tendsto.comp hy)).bddBelow
  have hforce := tendsto_forcing_of_smoothArmijo (hf.differentiable one_ne_zero)
    hγ hκ (h.slope_neg hρ) h.leastIndex h.next hV hU hD
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < min (ε ^ 2) (ρ * ε ^ p) :=
    lt_min (sq_pos_of_pos hε) (mul_pos hρ (Real.rpow_pos_of_pos hε _))
  filter_upwards [hforce.eventually (gt_mem_nhds hδ)] with k hk
  rw [dist_zero_right, Function.comp_apply]
  rcases h.direction_cases (κ k) with hg | ⟨_, _, _, hd⟩
  · have he := norm_pow_eq_forcing_of_gradient hg
    have ht := hk.trans_le (min_le_left _ _)
    rw [← he] at ht
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ht
  · have ht := hd.trans_lt (hk.trans_le (min_le_right _ _))
    have he := lt_of_mul_lt_mul_left ht hρ.le
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le (zero_lt_one.trans hp)).mp he

/-- A subsequential limit is stationary if the models are bounded near the
subsequence. -/
theorem GuardedNewtonArmijoRun.gradient_eq_zero_of_tendsto_subseq
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ 1 f) (h : GuardedNewtonArmijoRun f M ρ p γ x d i)
    (hκ : StrictMono κ) (hy : Tendsto (x ∘ κ) atTop (𝓝 y))
    {C : ℝ} (hC : ∀ᶠ k in atTop, ∀ H ∈ M (x (κ k)), ‖H‖ ≤ C) :
    gradient f y = 0 := by
  have hD := h.tendsto_direction_of_tendsto_subseq hρ hp hγ hf hκ hy
  have hG := (continuous_gradient_of_contDiff_one hf).continuousAt.tendsto.comp hy
  have hzero : Tendsto (fun k => gradient f (x (κ k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k => max 1 C * ‖d (κ k)‖) ?_ ?_
    · filter_upwards [hC] with k hk
      rcases h.direction_cases (κ k) with hg | ⟨H, hH, he, _⟩
      · have hn : ‖gradient f (x (κ k))‖ = ‖d (κ k)‖ := by rw [hg, norm_neg]
        rw [hn]
        exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
      · have he' : gradient f (x (κ k)) = -(H (d (κ k))) := by
          rw [← add_sub_cancel_right (gradient f (x (κ k))) (H (d (κ k))), he, zero_sub]
        rw [he', norm_neg]
        exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hk H hH).trans (le_max_right _ _)) (norm_nonneg _))
    · simpa only [Function.comp_apply, norm_zero, mul_zero] using hD.norm.const_mul (max 1 C)
  exact tendsto_nhds_unique hG hzero

/-- An isolated subsequential limit attracts the whole sequence. Otherwise
there are arbitrarily late exits from a small ball, and the last iterates
before such exits have a subsequential limit on its boundary. -/
theorem GuardedNewtonArmijoRun.tendsto_of_isolated_subseqLimit
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ 1 f) (h : GuardedNewtonArmijoRun f M ρ p γ x d i)
    (hκ : StrictMono κ) (hy : Tendsto (x ∘ κ) atTop (𝓝 y))
    (hIso : ∃ r > 0, ∀ z, dist z y < r →
      (∃ η : ℕ → ℕ, StrictMono η ∧ Tendsto (x ∘ η) atTop (𝓝 z)) → z = y) :
    Tendsto x atTop (𝓝 y) := by
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hout⟩ := hn
  obtain ⟨R, hR, hiso⟩ := hIso
  let r := min ε (R / 2)
  have hr : 0 < r := lt_min hε (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hLate : ∃ᶠ k in atTop, r ≤ dist (x k) y :=
    hout.mono fun _ hk => (min_le_left _ _).trans hk
  have hNear : ∀ᶠ k in atTop, dist (x (κ k)) y < r := hy.eventually (ball_mem_nhds y hr)
  have hExit : ∃ᶠ k in atTop, dist (x k) y < r ∧ r ≤ dist (x (k + 1)) y := by
    rw [frequently_atTop]
    intro N
    obtain ⟨j, hj, hclose⟩ := ((eventually_ge_atTop N).and hNear).exists
    let k := κ j
    have hkN : N ≤ k := hj.trans (hκ.id_le j)
    obtain ⟨s, hs, hfar⟩ := frequently_atTop.mp hLate k
    have hfound : ∃ l : ℕ, r ≤ dist (x (k + l)) y := by
      refine ⟨s - k, ?_⟩
      rwa [Nat.add_sub_of_le hs]
    have hpos : Nat.find hfound ≠ 0 := by
      intro he
      have hspec := Nat.find_spec hfound
      rw [he, add_zero] at hspec
      exact (not_le_of_gt hclose) hspec
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hmi : m < Nat.find hfound := by rw [hm]; exact Nat.lt_succ_self _
    refine ⟨k + m, hkN.trans (Nat.le_add_right _ _), lt_of_not_ge (Nat.find_min hfound hmi), ?_⟩
    simpa only [hm, Nat.succ_eq_add_one, Nat.add_assoc] using Nat.find_spec hfound
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hExit
  obtain ⟨z, _, η, hη, hz⟩ := tendsto_subseq_of_bounded
    (isBounded_closedBall (x := y) (r := r)) (x := x ∘ ψ)
    (fun k => mem_closedBall.mpr (hψP k).1.le)
  let φ := ψ ∘ η
  have hφ : StrictMono φ := hψ.comp hη
  have hz' : Tendsto (x ∘ φ) atTop (𝓝 z) := hz
  have hd := h.tendsto_direction_of_tendsto_subseq hρ hp hγ hf hφ hz'
  have hstep : Tendsto (fun k => x (φ k + 1) - x (φ k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => ‖d (φ k)‖) (fun k => ?_) ?_
    · rw [h.next, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (dyadicStep_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (dyadicStep_le_one _)
    · simpa only [Function.comp_apply, norm_zero] using hd.norm
  have hsucc : Tendsto (fun k => x (φ k + 1)) atTop (𝓝 z) := by
    have hs := hstep.add hz'
    rw [zero_add] at hs
    exact hs.congr fun k => sub_add_cancel _ _
  have hdist₁ : dist z y ≤ r :=
    le_of_tendsto (hz'.dist tendsto_const_nhds)
      (Eventually.of_forall fun k => (hψP (η k)).1.le)
  have hdist₂ : r ≤ dist z y :=
    ge_of_tendsto (hsucc.dist tendsto_const_nhds)
      (Eventually.of_forall fun k => (hψP (η k)).2)
  have he := hiso z (hdist₁.trans_lt hrR) ⟨φ, hφ, hz'⟩
  rw [he, dist_self] at hdist₂
  exact (not_le_of_gt hr) hdist₂

end LineSearch
