/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.InnerProductSpace.MonotonicityDerivative

/-!
# Jacobian criteria for monotone maps

Section 2.3 of [facchinei2003finite] characterizes monotonicity by a sign condition
on the quadratic forms of the Jacobians. The Jacobians may be nonsymmetric.
-/

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- **Proposition 2.3.2(a)** of [facchinei2003finite]. Monotonicity is equivalent to
nonnegative quadratic forms of the Jacobians. -/
theorem proposition_2_3_2_a (ho : IsOpen U) (hc : Convex ℝ U) (hF : ContDiffOn ℝ 1 F U) :
    IsMonotoneOperatorOn F U ↔ ∀ x ∈ U, ∀ v : E, 0 ≤ inner ℝ (fderiv ℝ F x v) v :=
  isMonotoneOperatorOn_iff_fderiv_nonneg ho hc hF.differentiableOn_one

/-- **Proposition 2.3.2(b)** of [facchinei2003finite]. Positive definite quadratic forms
of the Jacobians imply strict monotonicity. -/
theorem proposition_2_3_2_b (ho : IsOpen U) (hc : Convex ℝ U) (hF : ContDiffOn ℝ 1 F U)
    (h : ∀ x ∈ U, ∀ v : E, v ≠ 0 → 0 < inner ℝ (fderiv ℝ F x v) v) :
    IsStrictlyMonotoneOn F U :=
  isStrictlyMonotoneOn_of_fderiv_pos ho hc hF.differentiableOn_one h

/-- **Proposition 2.3.2(c)** of [facchinei2003finite]. Strong monotonicity is equivalent to
uniformly positive definite quadratic forms of the Jacobians. -/
theorem proposition_2_3_2_c (ho : IsOpen U) (hc : Convex ℝ U) (hF : ContDiffOn ℝ 1 F U) :
    IsStronglyMonotoneOn F U ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ F x v) v :=
  isStronglyMonotoneOn_iff_fderiv_lower_bound ho hc hF.differentiableOn_one

end FacchineiPang.Chapter02
