/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Order

/-!
# Superlinear Newton directions and full steps
-/

open Filter Set Topology

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] {u d : ℕ → E} {a : E}

/-- Full trial displacements are superlinear relative to the iterates if
their errors divided by the current errors tend to zero. -/
def SuperlinearDirections (u d : ℕ → E) (a : E) : Prop :=
  Tendsto (fun k ↦ ‖u k + d k - a‖ / ‖u k - a‖) atTop (𝓝 0)

/-- Superlinear directions have length asymptotic to the distance of the
current iterate from the limiting point. -/
theorem SuperlinearDirections.tendsto_norm_ratio (h : SuperlinearDirections u d a)
    (hne : ∀ᶠ k in atTop, u k ≠ a) :
    Tendsto (fun k ↦ ‖d k‖ / ‖u k - a‖) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hne, h.eventually (gt_mem_nhds hε)] with k hk he
  have hn : 0 < ‖u k - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  have hh := abs_norm_sub_norm_le (d k) (-(u k - a))
  rw [norm_neg, sub_neg_eq_add, show d k + (u k - a) = u k + d k - a by abel] at hh
  calc
    dist (‖d k‖ / ‖u k - a‖) 1 = |‖d k‖ - ‖u k - a‖| / ‖u k - a‖ := by
      rw [Real.dist_eq]
      calc
        _ = |‖d k‖ / ‖u k - a‖ - ‖u k - a‖ / ‖u k - a‖| := by rw [div_self hn.ne']
        _ = _ := by rw [← sub_div, abs_div, abs_of_nonneg hn.le]
    _ ≤ ‖u k + d k - a‖ / ‖u k - a‖ := div_le_div_of_nonneg_right hh hn.le
    _ < ε := he

/-- Superlinear full trial displacements approach the same limit as the iterates. -/
theorem SuperlinearDirections.tendsto_trial (h : SuperlinearDirections u d a)
    (hu : Tendsto u atTop (𝓝 a)) (hne : ∀ᶠ k in atTop, u k ≠ a) :
    Tendsto (fun k ↦ u k + d k) atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he : Tendsto (fun k ↦ ‖u k - a‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub (tendsto_const_nhds (x := a))).norm
  have hm := h.mul he
  rw [zero_mul] at hm
  apply hm.congr'
  filter_upwards [hne] with k hk
  rw [dist_eq_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hk))]

variable [NormedSpace ℝ E] {t : ℕ → ℝ} {ρ : ℝ}

/-- For a damped iteration whose nonunit steps are bounded away from one,
any two of superlinear directions, eventual unit steps, and superlinear
iterates imply the third. -/
theorem superlinearDirections_fullStep_convergence (hne : ∀ k, u k ≠ a)
    (hnext : ∀ k, u (k + 1) = u k + t k • d k)
    (ht : ∀ k, t k ∈ Ioc (0 : ℝ) 1) (hρ : ρ < 1)
    (hstep : ∀ k, t k = 1 ∨ t k ≤ ρ) :
    ((∀ᶠ k in atTop, t k = 1) → (SuperlinearDirections u d a ↔ ConvergesSuperlinearly u a)) ∧
      (SuperlinearDirections u d a → ConvergesSuperlinearly u a → ∀ᶠ k in atTop, t k = 1) := by
  rw [convergesSuperlinearly_iff_tendsto_ratio hne]
  constructor
  · intro hunit
    have he : (fun k ↦ ‖u k + d k - a‖ / ‖u k - a‖) =ᶠ[atTop]
        (fun k ↦ ‖u (k + 1) - a‖ / ‖u k - a‖) := by
      filter_upwards [hunit] with k hk
      rw [hnext, hk, one_smul]
    exact ⟨fun h ↦ h.congr' he, fun h ↦ h.congr' he.symm⟩
  · intro hd hu
    have hsum : Tendsto (fun k ↦
        ‖u k + d k - a‖ / ‖u k - a‖ + ‖u (k + 1) - a‖ / ‖u k - a‖) atTop (𝓝 0) := by
      simpa only [add_zero] using hd.add hu
    have hpos : (0 : ℝ) < 1 - ρ := sub_pos.mpr hρ
    have hsmall := hsum.eventually (gt_mem_nhds hpos)
    filter_upwards [hsmall] with k hk
    rcases hstep k with h | h
    · exact h
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
    have hcomb : (1 - t k) • (u k - a) =
        (u (k + 1) - a) - t k • (u k + d k - a) := by
      simp only [hnext, sub_smul, one_smul, smul_sub, smul_add]
      abel
    have he := norm_sub_le (u (k + 1) - a) (t k • (u k + d k - a))
    rw [← hcomb, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht k).2),
      Real.norm_of_nonneg (ht k).1.le] at he
    have he' := he.trans (add_le_add le_rfl
      (mul_le_of_le_one_left (norm_nonneg (u k + d k - a)) (ht k).2))
    have hratio : 1 - t k ≤
        ‖u k + d k - a‖ / ‖u k - a‖ + ‖u (k + 1) - a‖ / ‖u k - a‖ := by
      rw [← add_div]
      exact (le_div_iff₀ hn).mpr (by simpa only [add_comm] using he')
    linarith only [hratio, hk, h]

end Newton
