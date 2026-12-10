/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Semicopositive

/-!
# Exercise 9.5.13 of [facchinei2003finite]
-/

namespace FacchineiPang.Chapter09

/-- A matrix is strictly semicopositive exactly when all its
principal submatrices are S. -/
theorem exercise_9_5_13 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsStrictlySemicopositive ↔
      ∀ s : Finset (Fin n), (M.submatrix Subtype.val Subtype.val : Matrix s s ℝ).IsS :=
  Matrix.isStrictlySemicopositive_iff_principal_isS M

end FacchineiPang.Chapter09
