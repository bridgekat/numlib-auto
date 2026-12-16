/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.Algorithm

/-!
# Ye, Section 9.4.3: The known-minimum case

The exact minimum makes the objective gap at any feasible iterate
at most the objective range. The KKT weight only needs the
dimension and relative tolerance in this case.
-/

open Matrix Set WithLp

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **§9.4.3**, after Theorem 9.28, of [ye1997interior]. When the exact
minimum is available, it suffices to use this smaller potential weight. -/
noncomputable def indefiniteQpExactMinimumWeight (n : Type*) [Fintype n] (ε : ℝ) : ℝ :=
  2 * ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) / ε

/-- **§9.4.3**, after Theorem 9.28, of [ye1997interior]. The exact
minimum removes the squared dimension factor from the weight. -/
theorem indefiniteQpWeight_exactMinimum_mul (n : Type*) [Fintype n] (ε : ℝ) :
    indefiniteQpWeight n ε = (Fintype.card n : ℝ) ^ 2 * indefiniteQpExactMinimumWeight n ε := by
  unfold indefiniteQpWeight indefiniteQpExactMinimumWeight
  ring

/-- **§9.4.3**, after Theorem 9.28, of [ye1997interior]. The smaller
weight certifies the same relative tolerance with the exact lower bound. -/
theorem indefiniteQpExactMinimum_approxKKT [Fintype m] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {c x d : n → ℝ} {y : m → ℝ}
    {α ε μ : ℝ} (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx : x ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x j) (hα : α < 1) (hε : 0 < ε)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c) :
    let ν := indefiniteQpExactMinimumWeight n ε
    let Δ := quadraticProgramObjective Q c x - quadraticProgramMinValue Q A b c
    0 < Δ →
    indefiniteQpBallStep (A * diagonal x) (indefiniteQpScaledHessian Q x)
      (indefiniteQpScaledGradient Q c x Δ ν) d α μ y →
    μ * α < Δ / ν →
    IsApproxQuadraticKKTPoint Q A b c (indefiniteQpTrial x d) y
      (Q *ᵥ indefiniteQpTrial x d + c - Aᵀ *ᵥ y) ε := by
  dsimp only
  set ν := indefiniteQpExactMinimumWeight n ε
  set Δ := quadraticProgramObjective Q c x - quadraticProgramMinValue Q A b c
  intro hΔ hstep hsmall
  have hν : 0 < ν := by dsimp [ν, indefiniteQpExactMinimumWeight]; positivity
  have hparam : 2 * (1 : ℝ) * ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) ≤ ε * ν := by
    dsimp [ν, indefiniteQpExactMinimumWeight]
    apply le_of_eq
    field_simp
  obtain ⟨_, xx, _, hmax, hv⟩ := quadraticProgram_min_and_max ⟨x, hx⟩ hbd Q c
  have hle : quadraticProgramObjective Q c x ≤ quadraticProgramMaxValue Q A b c :=
    hv ▸ isMaxOn_iff.mp hmax x hx
  have hΔle : Δ ≤ (1 : ℝ) *
      (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c) := by
    rw [one_mul]
    exact sub_le_sub_right hle _
  refine (indefiniteQpTrial_approxKKT_of_residual_lt (y := y) hx hpos hν hε hα zero_lt_one
    hrange hparam hΔ hΔle hstep.1 ?_).2
  dsimp only
  rw [indefiniteQpBallStep_residual_norm hstep]
  exact hsmall

/-- **§9.4.3**, after Theorem 9.28, of [ye1997interior]. The known
minimum decreases the weight-dependent part of the potential budget.
The logarithmic coordinate contribution is also present in the new budget. -/
theorem indefiniteQpExactMinimum_budget_eq [Nonempty n] (ε : ℝ) :
    let N : ℝ := Fintype.card n
    indefiniteQpExactMinimumWeight n ε * (-Real.log ε) + N * Real.log (N + 1) =
      (indefiniteQpWeight n ε * (-Real.log ε)) / N ^ 2 + N * Real.log (N + 1) := by
  dsimp only
  have hn : 0 < (Fintype.card n : ℝ) := by positivity
  rw [indefiniteQpWeight_exactMinimum_mul]
  field_simp

end Ye
