/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Hull
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian

/-!
# The Clarke generalized Jacobian
-/

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} {a : E}

/-- The Clarke generalized Jacobian is the convex hull of the limiting Jacobian. -/
def clarkeJacobianWithin (f : E → F) (U : Set E) (a : E) : Set (E →L[ℝ] F) :=
  convexHull ℝ (limitingJacobianWithin f U a)

/-- A limiting Jacobian belongs to the Clarke generalized Jacobian. -/
theorem limitingJacobianWithin_subset_clarkeJacobianWithin :
    limitingJacobianWithin f U a ⊆ clarkeJacobianWithin f U a :=
  subset_convexHull ℝ _

/-- The Clarke generalized Jacobian is convex. -/
theorem convex_clarkeJacobianWithin : Convex ℝ (clarkeJacobianWithin f U a) :=
  convex_convexHull ℝ _
