/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Nonlinear Newton models

A set-valued family of direction maps is a Newton approximation when its models
vanish at zero and approximate the residual at a fixed target to first order,
uniformly over the chosen model. A strong approximation gives a quadratic error.
Uniformly inverse-Lipschitz charts give unique local model steps and a pointwise
error bound for the original equation.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {G : E → F} {A : E → Set (E → F)} {a : E}

/-- A Newton approximation at $a$ is a nonempty family of models near $a$,
each vanishing at zero and giving the stated first-order residual estimate at $a$.
The modulus is continuous at zero and vanishes there. -/
def ApproximationAt (G : E → F) (A : E → Set (E → F)) (a : E) : Prop :=
  ∃ Δ : ℝ → ℝ, ContinuousAt Δ 0 ∧ Δ 0 = 0 ∧ (∀ t, 0 ≤ Δ t) ∧
    ∀ᶠ x in 𝓝 a, (A x).Nonempty ∧ ∀ M ∈ A x, M 0 = 0 ∧
      ‖G x + M (a - x) - G a‖ ≤ Δ ‖x - a‖ * ‖x - a‖

/-- A strong Newton approximation has a uniform quadratic residual bound. -/
def StrongApproximationAt (G : E → F) (A : E → Set (E → F)) (a : E) : Prop :=
  ∃ C > 0, ∀ᶠ x in 𝓝 a, (A x).Nonempty ∧ ∀ M ∈ A x, M 0 = 0 ∧
    ‖G x + M (a - x) - G a‖ ≤ C * ‖x - a‖ ^ 2

/-- The quadratic residual bound gives a Newton approximation. -/
theorem StrongApproximationAt.approximationAt (h : StrongApproximationAt G A a) :
    ApproximationAt G A a := by
  obtain ⟨C, hC, happ⟩ := h
  refine ⟨fun t ↦ C * |t|, (continuous_const.mul continuous_abs).continuousAt,
    by simp, fun t ↦ mul_nonneg hC.le (abs_nonneg t), ?_⟩
  filter_upwards [happ] with x hx
  refine ⟨hx.1, fun M hM ↦ ⟨(hx.2 M hM).1, ?_⟩⟩
  simpa only [abs_of_nonneg (norm_nonneg (x - a)), pow_two, mul_assoc] using (hx.2 M hM).2

/-- The first-order residual constant can be made arbitrarily small uniformly over nearby models. -/
theorem ApproximationAt.eventually_small (h : ApproximationAt G A a) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in 𝓝 a, (A x).Nonempty ∧ ∀ M ∈ A x, M 0 = 0 ∧
      ‖G x + M (a - x) - G a‖ ≤ c * ‖x - a‖ := by
  obtain ⟨Δ, hΔ, hΔ0, _, happ⟩ := h
  have hnorm : ContinuousAt (fun x : E ↦ ‖x - a‖) a :=
    (continuous_id.sub continuous_const).norm.continuousAt
  have hlim : Tendsto (fun x : E ↦ Δ ‖x - a‖) (𝓝 a) (𝓝 0) := by
    change Tendsto (Δ ∘ fun x : E ↦ ‖x - a‖) (𝓝 a) (𝓝 0)
    rw [← hΔ0]
    exact hΔ.tendsto.comp (by simpa using hnorm.tendsto)
  filter_upwards [happ, hlim.eventually (gt_mem_nhds hc)] with x hx hcx
  exact ⟨hx.1, fun M hM ↦ ⟨(hx.2 M hM).1,
    (hx.2 M hM).2.trans (mul_le_mul_of_nonneg_right hcx.le (norm_nonneg _))⟩⟩

/-- A model is bi-Lipschitz between open direction and residual sets, both containing the ball of
radius $ρ$ about zero. The common bound $K$ concerns the inverse. -/
def HasModelChart (M : E → F) (ρ : ℝ) (K : ℝ≥0) : Prop :=
  ∃ U : Set E, ∃ V : Set F, IsOpen U ∧ IsOpen V ∧ ball 0 ρ ⊆ U ∧ ball 0 ρ ⊆ V ∧
    BijOn M U V ∧ (∃ L : ℝ≥0, LipschitzOnWith L M U) ∧
      AntilipschitzWith K (fun d : U ↦ M d)

/-- A Newton family is uniformly nonsingular near its base point if every model has a chart
with the same inner radius and inverse Lipschitz bound. -/
def NonsingularAt (A : E → Set (E → F)) (a : E) (ρ : ℝ) (K : ℝ≥0) : Prop :=
  ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, HasModelChart M ρ K

variable {M : E → F} {ρ ε : ℝ} {K : ℝ≥0}

/-- The inverse Lipschitz bound restricted to the chart's common inner ball. -/
theorem HasModelChart.norm_sub_le (hM : HasModelChart M ρ K) {d e : E}
    (hd : d ∈ ball 0 ρ) (he : e ∈ ball 0 ρ) :
    ‖d - e‖ ≤ (K : ℝ) * ‖M d - M e‖ := by
  obtain ⟨U, _, _, _, hU, _, _, _, hK⟩ := hM
  simpa only [Subtype.dist_eq, dist_eq_norm] using hK.le_mul_dist ⟨d, hU hd⟩ ⟨e, hU he⟩

/-- A small residual has a unique model preimage in the requested smaller ball. -/
theorem HasModelChart.existsUnique_of_norm_lt (hM : HasModelChart M ρ K)
    (hM0 : M 0 = 0) (hε : 0 < ε) (hερ : ε ≤ ρ) {b : F}
    (hb : ‖b‖ < ε) (hKb : (K : ℝ) * ‖b‖ < ε) :
    ∃! d : E, d ∈ ball 0 ε ∧ M d = b := by
  obtain ⟨U, V, _, _, hU, hV, hBij, _, hK⟩ := hM
  have h0U : (0 : E) ∈ U := hU (mem_ball_self (hε.trans_le hερ))
  obtain ⟨d, hd, hMd⟩ := hBij.surjOn (hV (mem_ball_zero_iff.mpr (hb.trans_le hερ)))
  have hbound : ‖d‖ ≤ (K : ℝ) * ‖b‖ := by
    simpa only [Subtype.dist_eq, dist_zero_right, hM0, hMd] using
      hK.le_mul_dist ⟨d, hd⟩ ⟨0, h0U⟩
  exact ⟨d, ⟨mem_ball_zero_iff.mpr (hbound.trans_lt hKb), hMd⟩, fun e he ↦
    hBij.injOn (hU (ball_subset_ball hερ he.1)) hd (he.2.trans hMd.symm)⟩

/-- The direction is inside the prescribed ball and satisfies the residual-relative forcing rule. -/
def IsInexactModelStep (G : E → F) (M : E → F) (ε η : ℝ) (x d : E) : Prop :=
  d ∈ ball 0 ε ∧ ‖G x + M d‖ ≤ η * ‖G x‖

/-- For each prescribed admissible residual and each model, the small inexact direction is unique.
The local residual size condition needs only continuity of $G$ at its zero. -/
theorem existsUnique_inexactModelDirection (ha : G a = 0) (hG : ContinuousAt G a)
    (hA : ApproximationAt G A a) (hN : NonsingularAt A a ρ K) (hε : 0 < ε)
    (hερ : ε ≤ ρ) {ηbar : ℝ} (hηbar : 0 ≤ ηbar) :
    ∃ δ > 0, ∀ x ∈ ball a δ, ∀ M ∈ A x, ∀ η ≤ ηbar, ∀ r : F,
      ‖r‖ ≤ η * ‖G x‖ → ∃! d : E, d ∈ ball 0 ε ∧ G x + M d = r := by
  have hc : ContinuousAt (fun x ↦ max 1 (K : ℝ) * (1 + ηbar) * ‖G x‖) a :=
    continuousAt_const.mul hG.norm
  have he : ∀ᶠ x in 𝓝 a, max 1 (K : ℝ) * (1 + ηbar) * ‖G x‖ < ε := by
    have hz : max 1 (K : ℝ) * (1 + ηbar) * ‖G a‖ < ε := by simpa [ha] using hε
    exact hc.eventually (gt_mem_nhds hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hA.eventually_small one_pos).and (hN.and he))
  refine ⟨δ, hδ, fun x hx M hM η hη r hr ↦ ?_⟩
  obtain ⟨happ, hchart, hsmall⟩ := hball hx
  have hh : ‖r - G x‖ ≤ (1 + ηbar) * ‖G x‖ := calc
    ‖r - G x‖ ≤ ‖r‖ + ‖G x‖ := norm_sub_le _ _
    _ ≤ ηbar * ‖G x‖ + ‖G x‖ :=
      add_le_add_left (hr.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))) _
    _ = (1 + ηbar) * ‖G x‖ := by ring
  have hnonneg : 0 ≤ (1 + ηbar) * ‖G x‖ := by positivity
  have hsmall' : max 1 (K : ℝ) * ((1 + ηbar) * ‖G x‖) < ε := by
    rwa [← mul_assoc]
  have hb : ‖r - G x‖ < ε := hh.trans_lt ((le_mul_of_one_le_left hnonneg
    (le_max_left 1 (K : ℝ))).trans_lt hsmall')
  have hKb : (K : ℝ) * ‖r - G x‖ < ε := (mul_le_mul_of_nonneg_left hh K.2).trans_lt
    ((mul_le_mul_of_nonneg_right (le_max_right 1 (K : ℝ)) hnonneg).trans_lt hsmall')
  simpa only [eq_sub_iff_add_eq, add_comm (M _)] using
    (hchart M hM).existsUnique_of_norm_lt (happ.2 M hM).1 hε hερ hb hKb

/-- Uniform norm growth of one model at each nearby point gives a local error bound
for the original equation. -/
theorem ApproximationAt.eventually_norm_sub_le_mul_norm (hA : ApproximationAt G A a)
    (ha : G a = 0) {c : ℝ} (hc : 0 < c) {U : Set E} (hU : U ∈ 𝓝 (0 : E))
    (hlower : ∀ᶠ x in 𝓝 a, ∃ M ∈ A x, ∀ d ∈ U, c * ‖d‖ ≤ ‖M d‖) :
    ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ 2 / c * ‖G x‖ := by
  have hdir : ∀ᶠ x in 𝓝 a, a - x ∈ U := by
    have hsub : ContinuousAt (fun x : E ↦ a - x) a :=
      (continuous_const.sub continuous_id).continuousAt
    exact hsub.eventually (by simpa using hU)
  filter_upwards [hA.eventually_small (half_pos hc), hlower, hdir] with x hx hlow hd
  obtain ⟨M, hM, hl⟩ := hlow
  have hbound := (hx.2 M hM).2
  rw [ha, sub_zero] at hbound
  have ht : ‖M (a - x)‖ ≤ ‖G x + M (a - x)‖ + ‖G x‖ := by
    simpa only [add_comm (G x), add_sub_cancel_right] using norm_sub_le (G x + M (a - x)) (G x)
  have hle := (hl (a - x) hd).trans (ht.trans (add_le_add_left hbound _))
  rw [norm_sub_rev a x] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end Newton
