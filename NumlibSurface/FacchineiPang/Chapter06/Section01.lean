/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Convex.Extremum.ErrorBound

/-!
# General properties of error bounds

Section 6.1 of [facchinei2003finite] compares absolute and relative error bounds,
distinguishes different scopes of Lipschitzian error bounds, and gives
convexity and growth conditions for extending local estimates globally.
-/

open Bornology ErrorBound Filter Metric Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 6.1.1** of [facchinei2003finite]. A two-sided absolute bound
gives the two-sided relative bound at every test point. -/
theorem proposition_6_1_1 {X S : Set E} {r : E → ℝ} (hr : IsResidual r X)
    {c₁ c₂ γ₁ γ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hL : ∀ x ∈ S, c₁ * r x ^ γ₁ ≤ infDist x X) (hU : holdsWith X r S c₂ γ₂)
    {a : E} (haS : a ∈ S) (haX : a ∉ X) :
    ∀ x ∈ S, (c₁ / c₂) * (r x ^ γ₁ / r a ^ γ₂) ≤ infDist x X / infDist a X ∧
      infDist x X / infDist a X ≤ (c₂ / c₁) * (r x ^ γ₂ / r a ^ γ₁) :=
  relative_of_absolute hr hc₁ hc₂ hL hU haS haX

/-- **Proposition 6.1.2** of [facchinei2003finite]. A residual-sublevel bound gives a
weighted global bound, which gives compact-set bounds and distance bounds near
each zero. One bounded positive residual sublevel closes the cycle.

In (d), the bound is on the distance to the solution set near each solution.
This permits nonisolated solutions, as required by the implication (c) to (d). -/
theorem proposition_6_1_2 {X : Set E} {r : E → ℝ} (hne : X.Nonempty) (_hX : IsClosed X)
    (hr : IsResidual r X) (hcont : Continuous r) :
    let A := ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x, r x ≤ ε → infDist x X ≤ c * r x
    let B := ∃ C > (0 : ℝ), ∀ x, infDist x X ≤ C * (1 + ‖x‖) * r x
    let C := ∀ S : Set E, IsCompact S → ∃ c > (0 : ℝ), ∀ x ∈ S, infDist x X ≤ c * r x
    let D := ∀ a ∈ X, ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ ball a ε, infDist x X ≤ c * r x
    (A → B) ∧ (B → C) ∧ (C → D) ∧ ((∃ ε > (0 : ℝ), IsBounded {x | r x ≤ ε}) → D → A) := by
  dsimp only
  exact ⟨weighted_of_small_residual hne, compact_of_weighted hr, near_of_compact,
    fun ⟨ε, hε, hb⟩ => small_residual_of_near_of_isBounded hr hcont hε hb⟩

/-- For the residual given by distance to $[0,1]$, the local linear bound holds
with unit constant, and the zero at the origin is nonisolated. This refutes
the implication in Proposition 6.1.2 if (d) includes isolation. -/
theorem proposition_6_1_2_nonisolated_counterexample :
    let X := Icc (0 : ℝ) 1
    let r := fun x => infDist x X
    X.Nonempty ∧ IsClosed X ∧ IsResidual r X ∧ Continuous r ∧
      (∀ x, infDist x X ≤ 1 * r x) ∧ 0 ∈ X ∧
      ∀ ε > (0 : ℝ), ∃ y ∈ X ∩ ball 0 ε, y ≠ 0 := by
  dsimp only
  have hx : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, hx⟩
  refine ⟨hne, isClosed_Icc, ⟨fun _ => infDist_nonneg, fun _ =>
    (isClosed_Icc.mem_iff_infDist_zero hne).symm⟩, continuous_infDist_pt _, by simp, hx, ?_⟩
  intro ε hε
  let y := min (ε / 2) (1 / 2)
  have hy : 0 < y := lt_min (half_pos hε) (by norm_num)
  refine ⟨y, ⟨⟨hy.le, (min_le_right _ _).trans (by norm_num)⟩, ?_⟩, hy.ne'⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hy]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- **Proposition 6.1.3** of [facchinei2003finite]. For a convex residual, a
linear-plus-power bound on a positive sublevel is global. -/
theorem proposition_6_1_3 {X : Set E} {r : E → ℝ} (hne : X.Nonempty) (hcl : IsClosed X)
    (hr : IsResidual r X) (hcv : ConvexOn ℝ univ r) {c ε γ : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (hγ : 0 ≤ γ) (h : ∀ x, r x ≤ ε → infDist x X ≤ c * (r x + r x ^ γ)) :
    ∃ C > (0 : ℝ), ∀ x, infDist x X ≤ C * (r x + r x ^ γ) :=
  global_of_small_residual_of_convexOn hne hcl hr hcv hc hε hγ h

/-- **Proposition 6.1.4** of [facchinei2003finite]. A strictly feasible point of a
convex inequality gives a global weighted bound. If its zero sublevel is bounded,
the residual alone controls distance globally. -/
theorem proposition_6_1_4 {g : E → ℝ} (hcv : ConvexOn ℝ univ g) {a : E} (ha : g a < 0) :
    let X := {x | g x ≤ 0}
    (∃ C > (0 : ℝ), ∀ x, infDist x X ≤ C * (1 + ‖x‖) * max (g x) 0) ∧
    (IsBounded X → ∃ C > (0 : ℝ), ∀ x, infDist x X ≤ C * max (g x) 0) :=
  ⟨weighted_of_convexOn_of_exists_neg hcv ha, global_of_convexOn_of_exists_neg_of_isBounded hcv ha⟩

/-- **Proposition 6.1.5** of [facchinei2003finite]. The sum of two nonnegative
residual terms gives a global bound when it gives a bound on the first small
sublevel and the second term has positive upper linear growth outside that sublevel. -/
theorem proposition_6_1_5 {X : Set E} {r₁ r₂ : E → ℝ}
    (hne : X.Nonempty) (_hX : IsClosed X) (h₁ : ∀ x, 0 ≤ r₁ x) (h₂ : ∀ x, 0 ≤ r₂ x)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hloc : ∀ x, r₁ x ≤ ε → infDist x X ≤ c * (r₁ x + r₂ x))
    (hgrowth : ∀ x : ℕ → E, ¬IsBounded (range x) → (∀ k, ε < r₁ (x k)) →
      0 < limsup (fun k => r₂ (x k) / ‖x k‖) atTop) :
    ∃ C > (0 : ℝ), ∀ x, infDist x X ≤ C * (r₁ x + r₂ x) :=
  global_of_small_residual_of_pos_limsup hne h₁ h₂ hc hε hloc hgrowth

end FacchineiPang.Chapter06
