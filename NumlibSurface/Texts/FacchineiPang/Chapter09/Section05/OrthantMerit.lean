/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.NonnegativePenalty
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nonnegative orthant merit and strict complementarity

Source: [facchinei2003finite], Volume II, Exercise 9.5.10, printed page 880.
-/

open Complementarity Filter Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Exercise 9.5.10. On the nonnegative orthant the merit is nonnegative
and its zeros are exactly the complementarity solutions. A continuous
field gives a continuous merit. -/
theorem exercise_9_5_10_a (F : E → E) :
    (∀ x ∈ nonnegOrthant (Fin n), 0 ≤ orthantMerit F x ∧
      (orthantMerit F x = 0 ↔ IsNonlinearSolution F x)) ∧
    (Continuous F → Continuous (orthantMerit F)) :=
  ⟨fun _ hx ↦ ⟨orthantMerit_nonneg hx, orthantMerit_eq_zero_iff hx⟩, continuous_orthantMerit⟩

/-- Exercise 9.5.10 with differentiability at the solution. The KKT
multipliers are the squared field coordinates and strictly complement
the primal variables at a nondegenerate solution. -/
theorem exercise_9_5_10_b_of_differentiable {F : E → E} {x : E}
    (hx : IsNonlinearSolution F x) (hF : DifferentiableAt ℝ F x)
    (hnd : ∀ i, 0 < x i + F x i) :
    IsNonlinearSolution (gradient (orthantMerit F)) x ∧
      ∀ i, 0 < x i + gradient (orthantMerit F) x i := by
  have h := (hasGradientAt_orthantMerit_of_solution hx hF).gradient
  have hSol := isNonlinearSolution_iff.mp hx
  refine ⟨isNonlinearSolution_iff.mpr (fun i ↦ ?_), fun i ↦ ?_⟩
  · rw [h]
    change 0 ≤ x i ∧ 0 ≤ (F x i) ^ 2 ∧ x i * (F x i) ^ 2 = 0
    exact ⟨(hSol i).1, sq_nonneg _, by
      rw [pow_two, ← mul_assoc, (hSol i).2.2, zero_mul]⟩
  · rw [h]
    change 0 < x i + (F x i) ^ 2
    rcases lt_or_eq_of_le (hSol i).1 with hi | hi
    · exact add_pos_of_pos_of_nonneg hi (sq_nonneg _)
    · rw [← hi, zero_add]
      have hn := hnd i
      rw [← hi, zero_add] at hn
      exact sq_pos_of_pos hn

/-- The differentiability needed for the KKT formulation does not follow
from continuity or nondegeneracy. The scalar field `sqrt |x - 1|` gives
a nondegenerate solution at one where the merit has a kink. -/
theorem exercise_9_5_10_nondifferentiable_counterexample :
    let F := fun x : ℝ ↦ √|x - 1|
    let θ := fun x : ℝ ↦ x * (max 0 (F x)) ^ 2 + (max 0 (-(F x))) ^ 2
    Continuous F ∧ (0 ≤ (1 : ℝ) ∧ 0 ≤ F 1 ∧ (1 : ℝ) * F 1 = 0) ∧
      0 < (1 : ℝ) + F 1 ∧ ¬ DifferentiableAt ℝ θ 1 := by
  intro F θ
  have hF : Continuous F :=
    Real.continuous_sqrt.comp (f := fun x : ℝ ↦ |x - 1|) (continuous_sub_right (1 : ℝ)).abs
  have hF1 : F 1 = 0 := by
    change √|(1 : ℝ) - 1| = 0
    rw [sub_self, abs_zero, Real.sqrt_zero]
  refine And.intro hF (And.intro ⟨zero_le_one, Real.sqrt_nonneg _, by rw [hF1, mul_zero]⟩
    (And.intro (by rw [hF1, add_zero]; exact zero_lt_one) ?_))
  have he (x : ℝ) : θ x = x * |x - 1| := by
    dsimp [θ, F]
    rw [max_eq_right (Real.sqrt_nonneg _), max_eq_left (neg_nonpos.mpr (Real.sqrt_nonneg _)),
      Real.sq_sqrt (abs_nonneg _), zero_pow two_ne_zero, add_zero]
  intro h
  have hq := h.div differentiableAt_id (by norm_num : (1 : ℝ) ≠ 0)
  have hh : DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1|) 1 := by
    have heq : (fun x : ℝ ↦ |x - 1|) =ᶠ[𝓝 1] fun x ↦ θ x / id x := by
      filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
      rw [id, he, mul_comm, mul_div_cancel_right₀ _ hx.ne']
    exact hq.congr_of_eventuallyEq heq
  have hh' : DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1|) ((fun x : ℝ ↦ id x + 1) 0) := by
    simpa only [id, zero_add] using hh
  have hg : DifferentiableAt ℝ (fun x : ℝ ↦ id x + 1) 0 := differentiableAt_id.add_const (1 : ℝ)
  have hcomp := hh'.comp (f := fun x : ℝ ↦ id x + 1) 0 hg
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, id_eq, add_sub_cancel_right] using hcomp

end FacchineiPang.Chapter09
