/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Quasi-variational inequalities

The feasible set in a quasi-variational inequality is evaluated at the candidate solution.
With the zero map, solutions are precisely the fixed points of the set-valued feasible-set map.
-/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A point solves a quasi-variational inequality when it solves the standard variational
inequality over the feasible set evaluated at that point. -/
def IsQuasiVariationalInequalitySolution (K : V → Set V) (F : V → V) (x : V) : Prop :=
  IsVariationalInequalitySolution F 0 0 (K x) x

/-- A quasi-variational inequality requires feasibility and a nonnegative pairing against every
displacement to the feasible set at the candidate. -/
theorem isQuasiVariationalInequalitySolution_iff {K : V → Set V} {F : V → V} {x : V} :
    IsQuasiVariationalInequalitySolution K F x ↔
      x ∈ K x ∧ ∀ y ∈ K x, 0 ≤ inner ℝ (F x) (y - x) :=
  isVariationalInequalitySolution_zero_zero_iff

/-- With the zero map the quasi-variational inequality is the fixed-point condition. -/
@[simp] theorem isQuasiVariationalInequalitySolution_zero_iff {K : V → Set V} {x : V} :
    IsQuasiVariationalInequalitySolution K 0 x ↔ x ∈ K x := by
  simp only [isQuasiVariationalInequalitySolution_iff, Pi.zero_apply, inner_zero_left, le_refl,
    implies_true, and_true]
