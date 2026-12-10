/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DampedPathRate
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section01.UniformApproximation

/-!
# Section 8.1. Damped path Newton iteration on uniform charts
-/

open Set Newton
open scoped NNReal

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 8.1.9** of [facchinei2003finite] with the trial interval
confined to a uniform model chart. The run selects the first acceptable
dyadic trial and stays at a zero once it is reached. -/
abbrev algorithm_8_1_9_chart (G : E → E) (A : E → Set (E → E)) (ρ : ℝ)
    (K : ℝ≥0) (γ : ℝ) (u : ℕ → E) : Prop :=
  IsDampedChartRun G A ρ K γ u

/-- **Theorem 8.1.10** of [facchinei2003finite] for the chart-based trial
interval. Every starting point admits a run, every run converges
Q-superlinearly to the unique zero, and a strong uniform scheme gives
Q-quadratic convergence. -/
theorem theorem_8_1_10_chart {G : E → E} {A : E → Set (E → E)} {γ : ℝ}
    (hG : LocallyLipschitz G) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hA : definition_8_1_1 G A univ) :
    ∃ ρ > (0 : ℝ), ∃ K : ℝ≥0, 0 < K ∧
      (∀ x₀, ∃ u, u 0 = x₀ ∧ algorithm_8_1_9_chart G A ρ K γ u) ∧
      ∀ u, algorithm_8_1_9_chart G A ρ K γ u →
        ∃ a, G a = 0 ∧ (∀ y, G y = 0 → y = a) ∧ ConvergesSuperlinearly u a ∧
          (definition_8_1_1_strong G A univ → ConvergesWithOrder u a 2) :=
  uniform_nonsingular_dampedChart_convergence (theorem_8_1_4 hG.continuous hA) hγ hA

end FacchineiPang.Chapter08
