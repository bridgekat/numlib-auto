/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.ApproximateIteration

/-!
# Ye, Section 9.4.3: The outer approximate iteration count

The fixed decrement from the inexact ball solve determines the number
of outer iterations sufficient for the primal or KKT stopping test.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **§9.4.3**, before Theorem 9.28, of [ye1997interior]. The potential
budget divided by the inexact decrement bounds the outer iterations. -/
noncomputable def indefiniteQpApproximateIterationBound (n : Type*) [Fintype n]
    (ν ε : ℝ) : ℕ :=
  ⌈(ν * (-Real.log ε) + (Fintype.card n : ℝ) * Real.log ((Fintype.card n : ℝ) + 1)) /
    (2 / 96)⌉₊

/-- **§9.4.3**, before Theorem 9.28, of [ye1997interior]. A method
supplying the inexact step alternative returns a relative minimizer
or KKT point within the outer iteration budget. A KKT exit can occur
before the final potential test. -/
theorem indefiniteQpApproximateRun_termination [Fintype m]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {c x₀ : n → ℝ} {ν z ε : ℝ}
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx₀ : x₀ ∈ quadraticProgramFeasible A b) (hpos₀ : ∀ j, 0 < x₀ j)
    (hν : 0 < ν) (hε : 0 < ε) (hε' : ε ≤ 1) (hz : z ≤ quadraticProgramMinValue Q A b c)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hout : quadraticProgramFeasible A b ⊆
      indefiniteQpCoordinateEllipsoid A b x₀ (Fintype.card n))
    (hgap : ∀ x ∈ quadraticProgramFeasible A b, (∀ j, 0 < x j) →
      0 < quadraticProgramObjective Q c x - z)
    (hnext : ∀ x ∈ quadraticProgramFeasible A b, (∀ j, 0 < x j) →
      (∃ u y s, IsApproxQuadraticKKTPoint Q A b c u y s ε) ∨
      (∃ u ∈ quadraticProgramFeasible A b, (∀ j, 0 < u j) ∧
        indefiniteQpPotential Q c u ν z - indefiniteQpPotential Q c x ν z ≤ -(2 / 96))) :
    let K := indefiniteQpApproximateIterationBound n ν ε
    (∃ k < K, ∃ x ∈ quadraticProgramFeasible A b, (∀ j, 0 < x j) ∧
      indefiniteQpPotential Q c x ν z - indefiniteQpPotential Q c x₀ ν z ≤
        -(k : ℝ) * (2 / 96) ∧
      ∃ u y s, IsApproxQuadraticKKTPoint Q A b c u y s ε) ∨
    (∃ x ∈ quadraticProgramFeasible A b, (∀ j, 0 < x j) ∧
      indefiniteQpPotential Q c x ν z - indefiniteQpPotential Q c x₀ ν z ≤
        -(K : ℝ) * (2 / 96) ∧ IsApproxQuadraticMinimizer Q A b c x ε) := by
  dsimp only
  let Φ := fun x ↦ indefiniteQpPotential Q c x ν z
  let K := indefiniteQpApproximateIterationBound n ν ε
  let good (k : ℕ) (x : n → ℝ) :=
    x ∈ quadraticProgramFeasible A b ∧ (∀ j, 0 < x j) ∧
      Φ x - Φ x₀ ≤ -(k : ℝ) * (2 / 96)
  let halt := fun k : ℕ ↦ ∃ j < k, ∃ x, good j x ∧
    ∃ u y s, IsApproxQuadraticKKTPoint Q A b c u y s ε
  have hrun (k : ℕ) : halt k ∨ ∃ x, good k x := by
    induction k with
    | zero => exact Or.inr ⟨x₀, hx₀, hpos₀, by simp⟩
    | succ k ih =>
      rcases ih with ⟨j, hj, x, hx, hcert⟩ | ⟨x, hxfeas, hxpos, hdecrease⟩
      · exact Or.inl ⟨j, hj.trans (Nat.lt_succ_self _), x, hx, hcert⟩
      · rcases hnext x hxfeas hxpos with hcert | ⟨u, hufeas, hupos, hu⟩
        · exact Or.inl ⟨k, Nat.lt_succ_self _, x, ⟨hxfeas, hxpos, hdecrease⟩, hcert⟩
        · refine Or.inr ⟨u, hufeas, hupos, ?_⟩
          change Φ u - Φ x ≤ -(2 / 96) at hu
          push_cast
          linarith only [hdecrease, hu]
  rcases hrun K with ⟨j, hj, x, ⟨hf, hp, hdrop⟩, hcert⟩ | ⟨x, hf, hp, hdrop⟩
  · exact Or.inl ⟨j, hj, x, hf, hp, hdrop, hcert⟩
  · have hk := Nat.le_ceil ((ν * (-Real.log ε) +
        (Fintype.card n : ℝ) * Real.log ((Fintype.card n : ℝ) + 1)) / (2 / 96))
    change _ ≤ (K : ℝ) at hk
    have hbudget := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2 / 96)).mp hk
    have hpot : Φ x - Φ x₀ ≤
        ν * Real.log ε - (Fintype.card n : ℝ) * Real.log ((Fintype.card n : ℝ) + 1) := by
      linarith only [hbudget, hdrop]
    exact Or.inr ⟨x, hf, hp, hdrop,
      indefiniteQpPotential_barrierBudget hbd hx₀ hf hpos₀ hp hν hε hε' hz hrange
        (hgap x₀ hx₀ hpos₀) (hgap x hf hp)
        (indefiniteQpCoordinateEllipsoid_coord_le hpos₀ (hout hf))
        hpot⟩

end Ye
