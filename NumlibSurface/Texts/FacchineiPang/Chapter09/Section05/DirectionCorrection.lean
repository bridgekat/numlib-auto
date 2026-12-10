/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.FischerBurmeister.Differential
import Numlib.Nonlinear.FixedPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A source counterexample for the printed descent direction

Source: [facchinei2003finite], Volume II, Exercise 9.5.6(a), printed page 878.
-/

open Numlib.Optimization

namespace FacchineiPang.Chapter09

/-- The bound in Exercise 9.5.6(a) fails for the printed direction.
At the solution of the unit-modulus field `x ↦ x - 1`, the standalone
Fischer–Burmeister residual has second partial derivative `-1`, while the
derivative of the least-squares merit is zero. -/
theorem exercise_9_5_6_a_counterexample :
    let F := fun x : ℝ ↦ x - 1
    let θ := fun x ↦ fischerBurmeister x (F x) ^ 2 / 2
    let d := -(deriv (fun b ↦ fischerBurmeister 1 b) (F 1))
    IsStronglyMonotoneWith ℝ F 1 ∧
      0 ≤ (1 : ℝ) ∧ 0 ≤ F 1 ∧ (1 : ℝ) * F 1 = 0 ∧
      ¬ deriv θ 1 * d ≤ -(1 : ℝ) * ‖d‖ ^ 2 := by
  let F := fun x : ℝ ↦ x - 1
  let θ := fun x ↦ fischerBurmeister x (F x) ^ 2 / 2
  let d := -(deriv (fun b ↦ fischerBurmeister 1 b) (F 1))
  change IsStronglyMonotoneWith ℝ F 1 ∧
    0 ≤ (1 : ℝ) ∧ 0 ≤ F 1 ∧ (1 : ℝ) * F 1 = 0 ∧
    ¬ deriv θ 1 * d ≤ -(1 : ℝ) * ‖d‖ ^ 2
  refine ⟨?_, zero_le_one, by norm_num [F], by norm_num [F], ?_⟩
  · rw [isStronglyMonotoneWith_real_iff]
    intro x y
    rw [show F x - F y = x - y by simp [F], Real.inner_apply, one_mul,
      Real.norm_eq_abs, sq_abs, pow_two]
  · have hp : ((1, 0) : ℝ × ℝ) ≠ 0 := by
      intro h
      have he := congrArg Prod.fst h
      norm_num at he
    have hB := hasFDerivAt_fischerBurmeister hp
    have hP : HasDerivAt (fun b : ℝ ↦ ((1 : ℝ), b)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have hdb := (hB.comp_hasDerivAt 0 hP).deriv
    have hd : d = 1 := by
      change -(deriv (fun b ↦ fischerBurmeister 1 b) (F 1)) = 1
      rw [show F 1 = 0 by norm_num [F]]
      change -(deriv ((fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2) ∘ fun b : ℝ ↦ (1, b)) 0) = 1
      rw [hdb]
      norm_num [fischerBurmeisterWeights, fischerBurmeisterRadius]
    have hθ : IsLocalMin θ 1 := by
      apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
      intro x _
      have hF : fischerBurmeister 1 (F 1) = 0 :=
        fischerBurmeister_eq_zero_iff.mpr ⟨zero_le_one, by norm_num [F], by norm_num [F]⟩
      change (fischerBurmeister 1 (F 1)) ^ 2 / 2 ≤ (fischerBurmeister x (F x)) ^ 2 / 2
      simp only [hF, zero_pow (by decide : 2 ≠ 0), zero_div]
      positivity
    rw [hθ.deriv_eq_zero, hd]
    norm_num

end FacchineiPang.Chapter09
