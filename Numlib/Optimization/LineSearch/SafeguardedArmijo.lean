/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Sequences
import Numlib.Optimization.LineSearch.SmoothArmijo
import Numlib.Topology.MetricSpace.SequenceCluster

/-!
# Safeguarded directions in a dyadic Armijo search
-/

open Bornology Filter InnerProductSpace Metric Set Topology

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {ρ p γ : ℝ}
  {x d : ℕ → E} {i κ : ℕ → ℕ} {y : E}

/-- A dyadic Armijo run using the negative gradient or a nonzero direction satisfying
the slope safeguard. -/
structure SafeguardedArmijoRun (f : E → ℝ) (ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  nonstationary : ∀ k, gradient f (x k) ≠ 0
  direction : ∀ k, d k = -gradient f (x k) ∨
    d k ≠ 0 ∧ ρ * ‖d k‖ ^ p ≤ -fderiv ℝ f (x k) (d k)
  leastIndex : ∀ k, IsDiniArmijoIndex f γ (-fderiv ℝ f (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

private theorem norm_pow_eq_forcing_of_gradient {y v : E} (hv : v = -gradient f y) :
    ‖v‖ ^ 2 = -fderiv ℝ f y v := by
  rw [hv, norm_neg, ← inner_gradient_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq]

private theorem SafeguardedArmijoRun.slope_neg (hρ : 0 < ρ)
    (h : SafeguardedArmijoRun f ρ p γ x d i) (k : ℕ) :
    fderiv ℝ f (x k) (d k) < 0 := by
  rcases h.direction k with hg | ⟨hn, hd⟩
  · have he := norm_pow_eq_forcing_of_gradient hg
    have hn : d k ≠ 0 := by
      rw [hg, neg_ne_zero]
      exact h.nonstationary k
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
    rw [he] at hp
    exact neg_pos.mp hp
  · exact neg_pos.mp ((mul_pos hρ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _)).trans_le hd)

/-- Armijo acceptance with a nonnegative Armijo parameter makes the merit
nonincreasing along the safeguarded run. -/
theorem SafeguardedArmijoRun.merit_antitone (h : SafeguardedArmijoRun f ρ p γ x d i)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) : Antitone (f ∘ x) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have htest := (h.leastIndex k).1
  change f (x k + dyadicStep (i k) • d k) ≤ f (x k) - γ * dyadicStep (i k) *
    (-fderiv ℝ f (x k) (d k)) at htest
  change f (x (k + 1)) ≤ f (x k)
  rw [h.next]
  exact htest.trans (sub_le_self _ (mul_nonneg (mul_nonneg hγ (dyadicStep_pos _).le)
    (neg_nonneg.mpr (h.slope_neg hρ k).le)))

private theorem continuous_gradient_of_contDiff_one (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem SafeguardedArmijoRun.bounded_directions_of_tendsto_subseq
    (hρ : 0 < ρ) (hp : 1 < p) (hf : ContDiff ℝ 1 f)
    (h : SafeguardedArmijoRun f ρ p γ x d i) (hκ : Tendsto (x ∘ κ) atTop (𝓝 y)) :
    IsBounded (range (d ∘ κ)) := by
  have hGlim := (continuous_gradient_of_contDiff_one hf).continuousAt.tendsto.comp hκ
  obtain ⟨C, hC, hCbd⟩ := (Metric.isBounded_range_of_tendsto _ hGlim).exists_pos_norm_le
  have hCk (k : ℕ) : ‖gradient f (x (κ k))‖ ≤ C := hCbd _ (mem_range_self k)
  let R := (C / ρ) ^ (p - 1)⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hC hρ) _
  refine isBounded_iff_forall_norm_le.mpr ⟨max C R, ?_⟩
  rintro _ ⟨k, rfl⟩
  change ‖d (κ k)‖ ≤ max C R
  rcases h.direction (κ k) with hg | ⟨hn, hd⟩
  · rw [hg, norm_neg]
    exact (hCk k).trans (le_max_left _ _)
  · suffices hle : ‖d (κ k)‖ ≤ R by exact hle.trans (le_max_right _ _)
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

/-- On every convergent subsequence of a smooth safeguarded Armijo run, the
directions tend to zero. -/
theorem SafeguardedArmijoRun.tendsto_direction_of_tendsto_subseq
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ 1 f) (h : SafeguardedArmijoRun f ρ p γ x d i)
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
  rcases h.direction (κ k) with hg | ⟨_, hd⟩
  · have he := norm_pow_eq_forcing_of_gradient hg
    have ht := hk.trans_le (min_le_left _ _)
    rw [← he] at ht
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ht
  · have ht := hd.trans_lt (hk.trans_le (min_le_right _ _))
    have he := lt_of_mul_lt_mul_left ht hρ.le
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le (zero_lt_one.trans hp)).mp he

/-- An isolated subsequential limit attracts the whole sequence. Otherwise
there are arbitrarily late exits from a small ball, and the last iterates
before such exits have a subsequential limit on its boundary. -/
theorem SafeguardedArmijoRun.tendsto_of_isolated_subseqLimit
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ 1 f) (h : SafeguardedArmijoRun f ρ p γ x d i)
    (hκ : StrictMono κ) (hy : Tendsto (x ∘ κ) atTop (𝓝 y))
    (hIso : ∃ r > 0, ∀ z, dist z y < r →
      (∃ η : ℕ → ℕ, StrictMono η ∧ Tendsto (x ∘ η) atTop (𝓝 z)) → z = y) :
    Tendsto x atTop (𝓝 y) := by
  apply tendsto_of_isolated_mapClusterPt_of_subseq_steps
    (MapClusterPt.of_comp hκ.tendsto_atTop hy.mapClusterPt)
  · obtain ⟨r, hr, h⟩ := hIso
    exact ⟨r, hr, fun z hz hcl ↦ h z hz hcl.tendsto_subseq⟩
  · intro φ hφ hlim
    have hd := h.tendsto_direction_of_tendsto_subseq hρ hp hγ hf hφ hlim
    refine squeeze_zero (g := fun k ↦ ‖d (φ k)‖) (fun _ ↦ dist_nonneg) (fun k ↦ ?_) ?_
    · rw [dist_eq_norm, h.next, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (dyadicStep_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (dyadicStep_le_one _)
    · simpa only [Function.comp_apply, norm_zero] using hd.norm

end LineSearch
