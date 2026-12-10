/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ImplicitLagrangian

/-!
# The implicit Lagrangian merit function
-/

open Complementarity Complementarity.ImplicitLagrangian

namespace FacchineiPang.Chapter10

/-- **Proposition 10.3.13** of [facchinei2003finite]. The scalar implicit
Lagrangian is a complementarity function. Its two partials have a nonnegative
product, and the dual partial has the stated signs on the specified slices. -/
theorem proposition_10_3_13 {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsComplementarityFunction (scalar a b) ∧
    (∀ u v, scalar a b (u, v) = 0 ↔ fderiv ℝ (scalar a b) (u, v) = 0) ∧
    (∀ u v, 0 ≤ (deriv (fun t => scalar a b (t, v)) u) *
      (deriv (fun t => scalar a b (u, t)) v)) ∧
    (∀ u v, 0 ≤ u → 0 ≤ v → 0 ≤ deriv (fun t => scalar a b (u, t)) v) ∧
    (∀ v, deriv (fun t => scalar a b (t, v)) 0 = 0 ∧ 0 ≥ deriv (fun t => scalar a b (0, t)) v) := by
  refine ⟨isComplementarityFunction_scalar ha hab,
    fun _ _ => scalar_eq_zero_iff_fderiv_eq_zero ha hab, ?_, ?_, ?_⟩
  · intro u v
    rw [(hasDerivAt_primal ha hab).deriv, (hasDerivAt_dual ha hab).deriv]
    exact partialPrimal_mul_partialDual_nonneg ha hab
  · intro u v _ hv
    rw [(hasDerivAt_dual ha hab).deriv]
    exact partialDual_nonneg_of_dual_nonneg ha hab hv
  · intro v
    rw [(hasDerivAt_primal ha hab).deriv, (hasDerivAt_dual ha hab).deriv]
    exact partials_at_primal_zero ha hab v

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 10.3.14** of [facchinei2003finite]. At a stationary point of the
orthant D-gap, the vanishing of the dual partials characterizes NCP solutions.
The proof uses the primal and dual partials, correcting the repeated dual partial
in the displayed equality in the source proof. -/
theorem lemma_10_3_14 {a b : ℝ} (ha : 0 < a) (hab : a < b) {F : E → E}
    (hF : ContDiff ℝ 1 F) {x : E} (hx : gradient (merit a b F) x = 0) :
    IsNonlinearSolution F x ↔
      ∀ i : Fin n, deriv (fun t => scalar a b (x i, t)) (F x i) = 0 := by
  rw [isSolution_iff_dualGradient_eq_zero ha hab (hF.differentiable one_ne_zero x) hx]
  constructor
  · intro h i
    rw [(hasDerivAt_dual ha hab).deriv]
    exact congrArg (fun y : E => y i) h
  · intro h
    ext i
    have hi := h i
    rwa [(hasDerivAt_dual ha hab).deriv] at hi

end FacchineiPang.Chapter10
