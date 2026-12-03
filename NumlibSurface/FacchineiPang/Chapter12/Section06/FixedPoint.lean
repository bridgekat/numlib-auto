/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.FixedPoint.ResidualRate

/-!
# Section 12.6. Linear rates for fixed-point iterations
-/

open Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter12

/-- **Theorem 12.6.1** of [facchinei2003finite]. Residual decrease and the local
bound yield R-linear convergence of the residuals and of the iterates to a
fixed point. The domain is assumed closed to ensure that it contains the limit. -/
theorem theorem_12_6_1 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {D : Set X} {Φ : X → X} {ψ : X → ℝ} {x : ℕ → X}
    (hD : IsClosed D) (hΦ : ContinuousOn Φ D) (hψ : ∀ z ∈ D, 0 ≤ ψ z)
    (hx : ∀ k, x k ∈ D) (hstep : ∀ k, x (k + 1) = Φ (x k))
    {η₁ η₂ δ : ℝ} (h₁ : 0 < η₁) (h₂ : 0 < η₂) (hδ : 0 < δ)
    (hdecrease : ∀ z ∈ D, ψ (Φ z) ≤ ψ z - η₁ * dist z (Φ z) ^ 2)
    (hlocal : ∀ z ∈ D, dist z (Φ z) ≤ δ →
      min (ψ z) (ψ (Φ z)) ≤ η₂ * dist z (Φ z) ^ 2) :
    IsRLinearConvergence (fun k ↦ ψ (x k)) 0 ∧
      ∃ a ∈ D, Φ a = a ∧ IsRLinearConvergence x a :=
  rLinear_of_residual_decrease hD hΦ hψ hx hstep h₁ h₂ hδ hdecrease hlocal

/-- The conditions of Theorem 12.6.1 without the closed-domain assumption
allow the iterates to converge to a missing boundary point. The domain
contains a fixed point and the residual satisfies both bounds everywhere. -/
theorem counterexample_12_6_1_without_closed_domain :
    ∃ (D : Set ℝ) (Φ ψ : ℝ → ℝ) (x : ℕ → ℝ),
      ContinuousOn Φ D ∧ MapsTo Φ D D ∧ (∃ a ∈ D, Φ a = a) ∧
      ContinuousOn ψ D ∧
      (∀ z ∈ D, 0 ≤ ψ z ∧ (ψ z = 0 ↔ Φ z = z)) ∧
      (∀ k, x k ∈ D ∧ x (k + 1) = Φ (x k)) ∧
      (∀ z ∈ D, ψ (Φ z) ≤ ψ z - dist z (Φ z) ^ 2) ∧
      (∀ z ∈ D, min (ψ z) (ψ (Φ z)) ≤ dist z (Φ z) ^ 2) ∧
      Tendsto x atTop (𝓝 0) ∧ 0 ∉ D := by
  let D : Set ℝ := Ioi 0 ∪ {-1}
  let Φ (z : ℝ) : ℝ := if 0 < z then z / 2 else -1
  let ψ (z : ℝ) : ℝ := (max z 0) ^ 2
  let x (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
  have hD (z : ℝ) : z ∈ D ↔ 0 < z ∨ z = -1 := by rfl
  have hΦpos {z : ℝ} (hz : 0 < z) : Φ z = z / 2 := ite_eq_left hz
  have hΦneg : Φ (-1) = -1 := by norm_num [Φ]
  have hψpos {z : ℝ} (hz : 0 < z) : ψ z = z ^ 2 := by
    rw [show ψ z = (max z 0) ^ 2 from rfl, max_eq_left hz.le]
  have hψneg : ψ (-1) = 0 := by norm_num [ψ]
  have hdist {z : ℝ} (hz : 0 < z) : dist z (Φ z) = z / 2 := by
    rw [Real.dist_eq, hΦpos hz, show z - z / 2 = z / 2 by ring, abs_of_pos (half_pos hz)]
  refine ⟨D, Φ, ψ, x, ?_, ?_, ⟨-1, (hD _).2 (Or.inr rfl), hΦneg⟩,
    ((continuous_id.max continuous_const).pow 2).continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    rcases (hD z).mp hz with hz | rfl
    · apply (continuous_id.div_const (2 : ℝ)).continuousAt.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw
      exact hΦpos hw
    · have hc : ContinuousAt (fun _ : ℝ ↦ (-1 : ℝ)) (-1) := continuous_const.continuousAt
      apply hc.congr_of_eventuallyEq
      filter_upwards [isOpen_Iio.mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with w hw
      exact ite_eq_right (not_lt_of_ge (mem_Iio.mp hw).le)
  · intro z hz
    rcases (hD z).mp hz with hz | rfl
    · exact (hD _).2 (Or.inl (hΦpos hz ▸ half_pos hz))
    · exact (hD _).2 (Or.inr hΦneg)
  · intro z hz
    refine ⟨sq_nonneg _, ?_⟩
    rcases (hD z).mp hz with hz | rfl
    · rw [hψpos hz, hΦpos hz]
      constructor <;> intro he
      · exact ((pow_pos hz 2).ne' he).elim
      · linarith
    · simp [hψneg, hΦneg]
  · intro k
    have hpos : 0 < x k := pow_pos (by norm_num) _
    refine ⟨(hD _).2 (Or.inl hpos), ?_⟩
    rw [hΦpos hpos]
    dsimp [x]
    rw [pow_succ]
    ring
  · intro z hz
    rcases (hD z).mp hz with hz | rfl
    · rw [hdist hz, hΦpos hz, hψpos hz, hψpos (half_pos hz)]
      nlinarith only [sq_nonneg z]
    · simp [hΦneg, hψneg]
  · intro z hz
    rcases (hD z).mp hz with hz | rfl
    · rw [hdist hz, hΦpos hz, hψpos (half_pos hz)]
      exact min_le_right _ _
    · simp [hΦneg, hψneg]
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · norm_num [hD]

end FacchineiPang.Chapter12
