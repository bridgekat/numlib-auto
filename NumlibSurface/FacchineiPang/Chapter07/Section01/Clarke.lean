/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke

/-!
# Clarke generalized Jacobians
-/

namespace FacchineiPang.Chapter07

variable {n m : ℕ}

/-- **Definition 7.1.1** of [facchinei2003finite]. The Clarke generalized
Jacobian is the convex hull of all limits of nearby classical Jacobians. -/
noncomputable abbrev definition_7_1_1
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  clarkeJacobianWithin G U a

end FacchineiPang.Chapter07
