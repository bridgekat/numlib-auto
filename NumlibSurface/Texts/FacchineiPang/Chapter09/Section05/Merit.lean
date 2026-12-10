/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.LTKYF

/-!
# Exercise 9.5.2 of [facchinei2003finite]
-/

open Complementarity InnerProductSpace Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Pair" => ℝ × ℝ

/-- Exercise 9.5.2(a). LTKYF is an unconstrained merit for nonlinear complementarity. -/
theorem exercise_9_5_2_a {φ₀ : ℝ → ℝ} {φ : Fin n → Pair → ℝ} {F : E → E}
    (hF : Continuous F) (h₀ : IsNonpositivePenalty φ₀) (hφ : ∀ i, IsNonpositivePenalty (φ i)) :
    Continuous (ltkyfMerit φ₀ φ F) ∧ (∀ x, 0 ≤ ltkyfMerit φ₀ φ F x) ∧
      ∀ x, ltkyfMerit φ₀ φ F x = 0 ↔ IsNonlinearSolution F x :=
  ⟨continuous_ltkyfMerit h₀ hφ hF, ltkyfMerit_nonneg h₀ hφ F, ltkyfMerit_eq_zero_iff h₀ hφ F⟩

/-- Exercise 9.5.2(b). LTKYF is convex for a positive semidefinite affine
field with convex penalties. -/
theorem exercise_9_5_2_b {φ₀ : ℝ → ℝ} {φ : Fin n → Pair → ℝ} (A : E →ₗ[ℝ] E) (q : E)
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (h₀ : IsNonpositivePenalty φ₀)
    (hc : ConvexOn ℝ univ φ₀) (hφ : ∀ i, ConvexOn ℝ univ (φ i)) :
    ConvexOn ℝ univ (ltkyfMerit φ₀ φ (fun x ↦ A x + q)) :=
  convexOn_ltkyfMerit_affine A q hA h₀ hc hφ

end FacchineiPang.Chapter09
