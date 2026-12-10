/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.BorderedPositivity
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section01.ExtendedStrongStability

/-!
# A null-space condition for extended strong stability
-/

open Complementarity.KKT Matrix

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}

/-- **Proposition 10.1.7** of [facchinei2003finite]. The equality gradients
and all binding gradients with nonnegative multipliers are independent.
The Lagrangian Jacobian is positive definite on the null space determined
by the equalities and the positive multipliers. -/
theorem proposition_10_1_7 {Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin e) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {g l : Fin m → ℝ}
    (hInd : LinearIndependent ℝ (constraintRows B C (positive g l ∪ biactive g l)).row)
    (hQ : ∀ v, constraintRows B C (positive g l) *ᵥ v = 0 → v ≠ 0 →
      0 < v ⬝ᵥ (Q *ᵥ v)) : definition_10_1_3 Q B C g l :=
  extendedStrongStability_of_nullspace_positive hInd hQ

end FacchineiPang.Chapter10
