/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.EndpointStability
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section01.ExtendedStrongStability

/-!
# Endpoint matrices and extended strong stability
-/

open Complementarity.KKT Numlib.Optimization Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}

/-- **Theorem 10.1.5(a)–(b)** of [facchinei2003finite]. At a complementary
input, the entire row family is nonsingular exactly when the Extended Strong
Stability Condition holds. Only the complementary part of the KKT system is
needed for this algebraic equivalence. -/
theorem theorem_10_1_5_a_iff_b {Q : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin e) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ} {g l : Fin m → ℝ}
    (h : ∀ i, fischerBurmeister (l i) (-g i) = 0) :
    definition_10_1_3 Q B C g l ↔
      ∀ H ∈ fischerBurmeisterKKTMatrixFamily Q B C g l, IsUnit H := by
  constructor
  · intro hESSC H hH
    exact theorem_10_1_4 hESSC hH
  · intro hU
    exact extendedStrongStability_of_all_rowModels_isUnit h
      (fun w hw => hU _ ⟨w, hw, rfl⟩)

end FacchineiPang.Chapter10
