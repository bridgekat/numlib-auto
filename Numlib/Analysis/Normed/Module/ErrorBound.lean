/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Error bounds from residuals

A small-residual distance bound implies a global weighted distance bound, and then
uniform bounds on compact test sets. With one bounded sublevel, the corresponding
bounds near all zeros imply a bound on a small-residual sublevel.
-/

open Bornology Filter Metric Set
open scoped Topology

namespace ErrorBound

/-- A residual is nonnegative and its zeros are exactly the points of the target set. -/
def IsResidual {E : Type*} (r : E → ℝ) (X : Set E) : Prop :=
  (∀ x, 0 ≤ r x) ∧ ∀ x, r x = 0 ↔ x ∈ X

/-- An error bound on the test set, for a given multiplicative constant and power. -/
def holdsWith {E : Type*} [MetricSpace E] (X : Set E) (r : E → ℝ) (S : Set E)
    (c γ : ℝ) : Prop :=
  ∀ x ∈ S, infDist x X ≤ c * r x ^ γ

/-- Two-sided absolute bounds yield relative bounds against any nonzero residual
reference point in the same test set. -/
theorem relative_of_absolute {E : Type*} [MetricSpace E] {X S : Set E} {r : E → ℝ}
    (hr : IsResidual r X) {c₁ c₂ γ₁ γ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hL : ∀ x ∈ S, c₁ * r x ^ γ₁ ≤ infDist x X) (hU : holdsWith X r S c₂ γ₂)
    {a : E} (haS : a ∈ S) (haX : a ∉ X) :
    ∀ x ∈ S, (c₁ / c₂) * (r x ^ γ₁ / r a ^ γ₂) ≤ infDist x X / infDist a X ∧
      infDist x X / infDist a X ≤ (c₂ / c₁) * (r x ^ γ₂ / r a ^ γ₁) := by
  have ha : 0 < r a := lt_of_le_of_ne (hr.1 a) (Ne.symm (mt (hr.2 a).mp haX))
  have hpos₁ : 0 < c₁ * r a ^ γ₁ := mul_pos hc₁ (Real.rpow_pos_of_pos ha _)
  have hpos₂ : 0 < c₂ * r a ^ γ₂ := mul_pos hc₂ (Real.rpow_pos_of_pos ha _)
  have hd : 0 < infDist a X := hpos₁.trans_le (hL a haS)
  intro x hx
  constructor
  · rw [div_mul_div_comm]
    calc
      c₁ * r x ^ γ₁ / (c₂ * r a ^ γ₂) ≤ infDist x X / (c₂ * r a ^ γ₂) :=
        div_le_div_of_nonneg_right (hL x hx) hpos₂.le
      _ ≤ infDist x X / infDist a X :=
        div_le_div_of_nonneg_left infDist_nonneg hd (hU a haS)
  · rw [div_mul_div_comm]
    calc
      infDist x X / infDist a X ≤ infDist x X / (c₁ * r a ^ γ₁) :=
        div_le_div_of_nonneg_left infDist_nonneg hpos₁ (hL a haS)
      _ ≤ c₂ * r x ^ γ₂ / (c₁ * r a ^ γ₁) :=
        div_le_div_of_nonneg_right (hU x hx) hpos₁.le

section Normed

variable {E : Type*} [NormedAddCommGroup E] {X : Set E} {r : E → ℝ}

/-- A linear bound on a residual sublevel gives the weighted global bound. -/
theorem weighted_of_small_residual (hne : X.Nonempty)
    (h : ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x, r x ≤ ε → infDist x X ≤ c * r x) :
    ∃ C > (0 : ℝ), ∀ x : E, infDist x X ≤ C * (1 + ‖x‖) * r x := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨c, hc, ε, hε, hloc⟩ := h
  let M := max 1 ‖a‖
  let C := max c (M / ε)
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hC : c ≤ C := le_max_left _ _
  have hCpos : 0 < C := hc.trans_le hC
  refine ⟨C, hCpos, fun x => ?_⟩
  by_cases hx : r x ≤ ε
  · have hrx : 0 ≤ r x := nonneg_of_mul_nonneg_right (infDist_nonneg.trans (hloc x hx)) hc
    have hw : c ≤ C * (1 + ‖x‖) := by
      calc
        c ≤ C := hC
        _ ≤ C * (1 + ‖x‖) := le_mul_of_one_le_right hCpos.le
          (le_add_of_nonneg_right (norm_nonneg _))
    exact (hloc x hx).trans (mul_le_mul_of_nonneg_right hw hrx)
  · have hεx := lt_of_not_ge hx
    have hMC : M ≤ C * ε := (div_le_iff₀ hε).mp (le_max_right c (M / ε))
    calc
      infDist x X ≤ dist x a := infDist_le_dist_of_mem ha
      _ ≤ ‖x‖ + ‖a‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ M * ‖x‖ + M :=
        add_le_add (le_mul_of_one_le_left (norm_nonneg _) hM) (le_max_right _ _)
      _ = M * (1 + ‖x‖) := by rw [mul_add, mul_one, add_comm]
      _ ≤ (C * ε) * (1 + ‖x‖) := mul_le_mul_of_nonneg_right hMC (by positivity)
      _ ≤ (C * r x) * (1 + ‖x‖) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hεx.le hCpos.le) (by positivity)
      _ = C * (1 + ‖x‖) * r x := mul_right_comm _ _ _

/-- A global weighted error bound gives a uniform linear constant on any compact set. -/
theorem compact_of_weighted (hr : IsResidual r X)
    (h : ∃ C > (0 : ℝ), ∀ x : E, infDist x X ≤ C * (1 + ‖x‖) * r x) :
    ∀ S : Set E, IsCompact S → ∃ c > (0 : ℝ), ∀ x ∈ S, infDist x X ≤ c * r x := by
  obtain ⟨C, hC, h⟩ := h
  intro S hS
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  refine ⟨C * (1 + max R 0), by positivity, fun x hx => (h x).trans ?_⟩
  have hn := (hR x hx).trans (le_max_left R 0)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [hn]) hC.le) (hr.1 x)

/-- Uniform bounds on compact sets imply a linear distance bound near each point. -/
theorem near_of_compact [ProperSpace E]
    (h : ∀ S : Set E, IsCompact S → ∃ c > (0 : ℝ), ∀ x ∈ S, infDist x X ≤ c * r x) :
    ∀ a ∈ X, ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ ball a ε, infDist x X ≤ c * r x := by
  intro a _
  obtain ⟨c, hc, hd⟩ := h _ (isCompact_closedBall a 1)
  exact ⟨c, hc, 1, zero_lt_one, fun x hx => hd x (ball_subset_closedBall hx)⟩

/-- With one bounded residual sublevel, bounds near all zeros give a uniform
linear bound on a small residual sublevel. -/
theorem small_residual_of_near_of_isBounded [ProperSpace E] (hr : IsResidual r X)
    (hcont : Continuous r)
    {δ : ℝ} (hδ : 0 < δ) (hb : IsBounded {x | r x ≤ δ})
    (h : ∀ a ∈ X, ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ x ∈ ball a ε, infDist x X ≤ c * r x) :
    ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x, r x ≤ ε → infDist x X ≤ c * r x := by
  classical
  by_contra! hn
  have hpos (k : ℕ) : 0 < (k : ℝ) + 1 := by positivity
  choose x hres hfail using fun k : ℕ => hn ((k : ℝ) + 1) (hpos k)
    (δ / ((k : ℝ) + 1)) (div_pos hδ (hpos k))
  have hc : IsCompact {x : E | r x ≤ δ} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const) hb
  have hxBound (k : ℕ) : x k ∈ {x : E | r x ≤ δ} :=
    (hres k).trans (div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg k)))
  obtain ⟨a, -, φ, hφ, hlim⟩ := hc.tendsto_subseq hxBound
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hr0 : Tendsto (fun k => r (x k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => hr.1 (x k)) hres (hnat.const_div_atTop δ)
  have hlimr := hcont.continuousAt.tendsto.comp hlim
  have haz : r a = 0 := tendsto_nhds_unique hlimr (hr0.comp hφ.tendsto_atTop)
  obtain ⟨c, hc, ε, hε, hnear⟩ := h a ((hr.2 a).mp haz)
  have hcEventually := (hnat.comp hφ.tendsto_atTop).eventually_ge_atTop c
  obtain ⟨k, hk, hk'⟩ := ((hlim.eventually (ball_mem_nhds a hε)).and hcEventually).exists
  have hle := (hnear (x (φ k)) hk).trans
    (mul_le_mul_of_nonneg_right hk' (hr.1 (x (φ k))))
  exact (hfail (φ k)).not_ge hle

/-- A local bound for two nonnegative residual terms is global if the second term
has positive upper linear growth along every unbounded sequence outside the local region. -/
theorem global_of_small_residual_of_pos_limsup {r₁ r₂ : E → ℝ}
    (hne : X.Nonempty) (h₁ : ∀ x, 0 ≤ r₁ x) (h₂ : ∀ x, 0 ≤ r₂ x)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hloc : ∀ x, r₁ x ≤ ε → infDist x X ≤ c * (r₁ x + r₂ x))
    (hgrowth : ∀ x : ℕ → E, ¬IsBounded (range x) → (∀ k, ε < r₁ (x k)) →
      0 < limsup (fun k => r₂ (x k) / ‖x k‖) atTop) :
    ∃ C > (0 : ℝ), ∀ x, infDist x X ≤ C * (r₁ x + r₂ x) := by
  classical
  obtain ⟨a, ha⟩ := hne
  by_contra! hn
  let b (k : ℕ) := c + 1 + (k : ℝ)
  have hb (k : ℕ) : 0 < b k := by dsimp only [b]; positivity
  choose x hx using fun k => hn (b k) (hb k)
  have hout (k : ℕ) : ε < r₁ (x k) := by
    by_contra! hh
    have hcb : c ≤ b k := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (hx k).not_ge ((hloc (x k) hh).trans
      (mul_le_mul_of_nonneg_right hcb (add_nonneg (h₁ _) (h₂ _))))
  have hupper (k : ℕ) : infDist (x k) X ≤ ‖x k‖ + ‖a‖ := by
    exact (infDist_le_dist_of_mem ha).trans (by rw [dist_eq_norm]; exact norm_sub_le _ _)
  have hbtop : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left atTop (c + 1) tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun k => ‖x k‖) atTop atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [hbtop.eventually_gt_atTop ((R + ‖a‖) / ε)] with k hk
    have h1 := (div_lt_iff₀ hε).mp hk
    have h2 := mul_lt_mul_of_pos_left (hout k) (hb k)
    have h3 : b k * r₁ (x k) ≤ b k * (r₁ (x k) + r₂ (x k)) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (h₂ (x k))) (hb k).le
    linarith only [h1, h2, h3, hx k, hupper k]
  have hunbounded : ¬IsBounded (range x) := by
    intro hbounded
    obtain ⟨R, hR⟩ := hbounded.exists_norm_le
    obtain ⟨k, hk⟩ := (htop.eventually_gt_atTop R).exists
    exact hk.not_ge (hR (x k) (mem_range_self k))
  have hr₂ : Tendsto (fun k => r₂ (x k) / ‖x k‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => div_nonneg (h₂ _) (norm_nonneg _))
      ?_ (hbtop.const_div_atTop 2)
    filter_upwards [htop.eventually_gt_atTop ‖a‖] with k hk
    have hxpos := (norm_nonneg _).trans_lt hk
    rw [div_le_div_iff₀ hxpos (hb k)]
    have h1 : b k * r₂ (x k) ≤ b k * (r₁ (x k) + r₂ (x k)) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (h₁ (x k))) (hb k).le
    linarith only [h1, hx k, hupper k, hk]
  have hp := hgrowth x hunbounded hout
  rw [hr₂.limsup_eq] at hp
  exact (lt_irrefl _) hp

end Normed

end ErrorBound
