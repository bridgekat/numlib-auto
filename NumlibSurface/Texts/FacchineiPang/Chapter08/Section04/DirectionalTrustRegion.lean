/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.EReal.Inv
import Numlib.Optimization.ModelBased.TrustRegion.DirectionalModel

/-!
# Directional trust-region method

The quadratic predicted decrease, feasible fraction-of-optimal directions and
the surrogate stationarity measure use the general decrement measure. The
Cauchy bound uses the full radial factor when the quadratic term vanishes.
The consistency condition printed in (8.4.5) and (TR2) includes the zero trial
direction, which already forces stationarity in the corresponding limit.
-/

namespace FacchineiPang.Chapter08

open Filter Metric Optimization Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial lower semicontinuous model conditions (TR1a–c). -/
structure TrustRegionDirectionalModel (X : Set E) (a : E → E → ℝ) : Prop where
  radial (x : E) (hx : x ∈ X) : IsRadialDirectionalModel (a x)
  locally_bounded (x : ℕ → E) (hx : Bornology.IsBounded (range x)) :
    ∃ Δ > 0, ∃ C > 0, ∀ k d, ‖d‖ ≤ Δ → |a (x k) d| ≤ C

/-- An infinite run of Algorithm 8.4.1. A direction of zero predicted decrease terminates
the method, so every step in an infinite run has positive predicted decrease. -/
structure TrustRegionRun (θ : E → ℝ) (a : E → E → ℝ) (X : Set E) (γ₁ γ₂ Δmin ρ : ℝ)
    (H : ℕ → E →L[ℝ] E) (x d : ℕ → E) (Δ : ℕ → ℝ) : Prop where
  acceptance_parameters : γ₁ ∈ Ioo 0 γ₂ ∧ γ₂ < 1
  fraction : ρ ∈ Ioc (0 : ℝ) 1
  radius_floor : 0 < Δmin
  radius_pos (k : ℕ) : 0 < Δ k
  feasible (k : ℕ) : x k ∈ X
  symmetric (k : ℕ) : (H k : E →ₗ[ℝ] E).IsSymmetric
  direction (k : ℕ) :
    IsApproxMeasureStep (directionalPredictedDecrease (a (x k)) (H k))
      (Δ k) (feasibleSteps X (x k)) ρ (d k)
  predicted_pos (k : ℕ) : 0 < directionalPredictedDecrease (a (x k)) (H k) (d k)
  update (k : ℕ) :
    let s := directionalPredictedDecrease (a (x k)) (H k) (d k)
    let actual := θ (x k + d k) - θ (x k)
    if actual ≤ -γ₁ * s then
      x (k + 1) = x k + d k ∧
        Δ (k + 1) = if actual ≤ -γ₂ * s then max (2 * Δ k) Δmin else max (Δ k) Δmin
    else x (k + 1) = x k ∧ Δ (k + 1) = Δ k / 2

/-- Consistency condition (TR2) for an already reindexed sequence of base points. -/
def TrustRegionConsistency (θ : E → ℝ) (a : E → E → ℝ) (X : Set E) (x : ℕ → E) : Prop :=
  ∀ (d : ℕ → E) (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
    (∀ k, d k ∈ closedBall (0 : E) (t k) ∩ feasibleSteps X (x k)) →
    limsup (fun k => (((θ (x k + d k) - θ (x k) +
      directionalCriticality (a (x k)) X (x k) (t k)) / t k : ℝ) : EReal)) atTop ≤ 0

variable [FiniteDimensional ℝ E]
variable {X : Set E} {a : E → E → ℝ} {θ : E → ℝ} {x d : E} {H : E →L[ℝ] E}
variable {ρ Δ : ℝ}

/-- Step 2 of Algorithm 8.4.1 is well defined, and a direction of zero predicted decrease
occurs only at a point where the directional criticality measure vanishes. -/
theorem algorithm_8_4_1_direction (hX : IsClosed X) (hconv : Convex ℝ X) (hx : x ∈ X)
    (ha : TrustRegionDirectionalModel X a) (hΔ : 0 < Δ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    (∃ d, IsApproxMeasureStep (directionalPredictedDecrease (a x) H)
      Δ (feasibleSteps X x) ρ d) ∧
    ∀ d, IsApproxMeasureStep (directionalPredictedDecrease (a x) H)
        Δ (feasibleSteps X x) ρ d →
      directionalPredictedDecrease (a x) H d = 0 → directionalCriticality (a x) X x 1 = 0 := by
  have hr := ha.radial x hx
  obtain ⟨e, he, hmax⟩ := exists_decrementMeasure_eq_of_upperSemicontinuous
    (hr.upperSemicontinuous_predictedDecrease H) hX hx hΔ.le
  have hopt :
      0 ≤ decrementMeasure (directionalPredictedDecrease (a x) H) Δ (feasibleSteps X x) := by
    refine decrementMeasure_nonneg ?_ (zero_mem_feasibleSteps.mpr hx) hΔ.le ?_
    · let := FiniteDimensional.proper_real E
      exact UpperSemicontinuousOn.bddAbove_of_isCompact
        ((isCompact_closedBall 0 Δ).inter_right (isClosed_feasibleSteps hX x))
        ((hr.upperSemicontinuous_predictedDecrease H).upperSemicontinuousOn _)
    · simp [directionalPredictedDecrease, hr.map_zero]
  refine ⟨⟨e, he, ?_⟩, ?_⟩
  · rw [hmax]
    exact mul_le_of_le_one_left hopt hρ.2
  intro d hd hzero
  have hC := cauchy_le_directionalPredictedDecrease hr hX hconv hx hΔ.le hρ.1.le hd
  rw [hzero] at hC
  have hs' := directionalCriticality_nonneg hr hX hx zero_le_one
  by_contra! hn
  have hs'pos := lt_of_le_of_ne hs' (Ne.symm hn)
  have hspos : 0 < directionalCriticality (a x) X x Δ :=
    (mul_pos (lt_min hΔ zero_lt_one) hs'pos).trans_le
      (min_mul_directionalCriticality_le hr hX hconv hx hΔ.le)
  have ht : 0 < directionalCauchyFactor (directionalCriticality (a x) X x Δ) (‖H‖ * Δ ^ 2) := by
    unfold directionalCauchyFactor
    split_ifs with h
    · exact zero_lt_one
    · exact lt_min zero_lt_one (div_pos hspos (lt_of_le_of_ne (by positivity) (Ne.symm h)))
  exact (not_lt_of_ge hC) (mul_pos (mul_pos (div_pos hρ.1 (by norm_num)) hspos) ht)

/-- Proposition 8.4.2(a–d). The model may have a zero quadratic part. -/
theorem proposition_8_4_2 (hX : IsClosed X) (hconv : Convex ℝ X) (hx : x ∈ X)
    (ha : TrustRegionDirectionalModel X a) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    (∀ Δ ≥ 0, 0 ≤ directionalCriticality (a x) X x Δ) ∧
    MonotoneOn (directionalCriticality (a x) X x) (Ici 0) ∧
    (∀ Δ ≥ 0, min Δ 1 * directionalCriticality (a x) X x 1 ≤
      directionalCriticality (a x) X x Δ) ∧
    (∀ Δ > 0, ∀ d,
      IsApproxMeasureStep (directionalPredictedDecrease (a x) H) Δ (feasibleSteps X x) ρ d →
      ρ / 2 * directionalCriticality (a x) X x Δ *
        directionalCauchyFactor (directionalCriticality (a x) X x Δ) (‖H‖ * Δ ^ 2) ≤
      directionalPredictedDecrease (a x) H d) ∧
    (∀ Δ > 0, ∀ d ∈ closedBall (0 : E) Δ ∩ feasibleSteps X x,
      directionalPredictedDecrease (a x) H d ≤ directionalCriticality (a x) X x Δ +
        Δ ^ 2 / 2 * ‖H‖) := by
  have hr := ha.radial x hx
  exact ⟨fun _ hΔ => directionalCriticality_nonneg hr hX hx hΔ,
    fun _ hΔ _ _ hle => directionalCriticality_mono hr hX hx hΔ hle,
    fun _ hΔ => min_mul_directionalCriticality_le hr hX hconv hx hΔ,
    fun _ hΔ _ hd => cauchy_le_directionalPredictedDecrease hr hX hconv hx hΔ.le hρ.1.le hd,
    fun _ _ _ hd => directionalPredictedDecrease_le hr hX hd⟩

/-- Testing (TR2) at zero trial displacements forces convergence of the criticality measures
along the sequence to which (TR2) applies. -/
theorem TrustRegionConsistency.tendsto_criticality {z : ℕ → E}
    (h : TrustRegionConsistency θ a X z) (hX : IsClosed X) (hconv : Convex ℝ X)
    (ha : TrustRegionDirectionalModel X a) (hz : ∀ k, z k ∈ X) :
    Tendsto (fun k => directionalCriticality (a (z k)) X (z k) 1) atTop (𝓝 0) := by
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htest := h (fun _ => 0) t ht htlim fun k =>
    ⟨mem_closedBall_self (ht k).le, zero_mem_feasibleSteps.mpr (hz k)⟩
  simp only [add_zero, sub_self, zero_add] at htest
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim := eventually_lt_of_limsup_lt (htest.trans_lt (EReal.coe_pos.mpr hε))
  have ht1 := htlim.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hlim, ht1] with k hk hk1
  have hr := ha.radial (z k) (hz k)
  have hsmall := min_mul_directionalCriticality_le hr hX hconv (hz k) (ht k).le
  rw [min_eq_left hk1.le, mul_comm] at hsmall
  have hle := (le_div_iff₀ (ht k)).mpr hsmall
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (directionalCriticality_nonneg hr hX (hz k) zero_le_one)]
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mp hk)

/-- Under the universal quantifier printed in (8.4.5), a fixed base point satisfying that
condition already has zero surrogate stationarity measure. -/
theorem proposition_8_4_3_consistency_forces_stationarity
    (hX : IsClosed X) (hconv : Convex ℝ X) (hx : x ∈ X) (ha : TrustRegionDirectionalModel X a)
    (h : TrustRegionConsistency θ a X (fun _ => x)) :
    directionalCriticality (a x) X x 1 = 0 :=
  tendsto_nhds_unique tendsto_const_nhds (h.tendsto_criticality hX hconv ha fun _ => hx)

/-- Proposition 8.4.3 with its printed condition (8.4.5). -/
theorem proposition_8_4_3 (hX : IsClosed X) (hconv : Convex ℝ X) (hx : x ∈ X)
    (ha : TrustRegionDirectionalModel X a) (hpos : 0 < directionalCriticality (a x) X x 1)
    (_hρ : ρ ∈ Ioo (0 : ℝ) 1) (h : TrustRegionConsistency θ a X (fun _ => x))
    {γ : ℝ} (_hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ Δbar > 0, ∀ Δ ∈ Ioc 0 Δbar, ∀ d ∈ closedBall (0 : E) Δ ∩ feasibleSteps X x,
      θ (x + d) - θ x ≤ -γ * directionalPredictedDecrease (a x) H d :=
  (hpos.ne' (proposition_8_4_3_consistency_forces_stationarity hX hconv hx ha h)).elim

/-- Theorem 8.4.4. Its consistency assumption already forces the stated limit along the
selected subsequence. -/
theorem theorem_8_4_4 (hX : IsClosed X) (hconv : Convex ℝ X) (_hθ : LocallyLipschitzOn X θ)
    (ha : TrustRegionDirectionalModel X a) {H : ℕ → E →L[ℝ] E}
    (_hH : Bornology.IsBounded (range H)) {x d : ℕ → E} {Δ : ℕ → ℝ} {γ₁ γ₂ Δmin : ℝ}
    (hrun : TrustRegionRun θ a X γ₁ γ₂ Δmin ρ H x d Δ)
    {κ : ℕ → ℕ} (_hκ : StrictMono κ) (_hBD : BddBelow (range (θ ∘ x ∘ κ)))
    (h : TrustRegionConsistency θ a X (x ∘ κ)) :
    Tendsto (fun k => directionalCriticality (a (x (κ k))) X (x (κ k)) 1) atTop (𝓝 0) :=
  h.tendsto_criticality hX hconv ha (fun k => hrun.feasible (κ k))

end FacchineiPang.Chapter08
