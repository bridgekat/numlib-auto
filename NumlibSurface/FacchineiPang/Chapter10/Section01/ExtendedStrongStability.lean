/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ExtendedStrongStability

/-!
# Extended strong stability for the Fischer–Burmeister KKT system
-/

open Complementarity.KKT Numlib.Optimization Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}

local notation "KKTIndex" => (Fin n ⊕ Fin e) ⊕ Fin m

/-- The matrix family in **Proposition 10.1.1** of [facchinei2003finite].
The supplied data are the Lagrangian derivative and the equality and inequality
derivatives at the base point. The scalar inputs are the inequality values
and multipliers there. -/
def fischerBurmeisterKKTMatrixFamily (Q : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin e) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (g l : Fin m → ℝ) :
    Set (Matrix KKTIndex KKTIndex ℝ) :=
  {H | ∃ w : Fin m → ℝ × ℝ,
    (∀ i, IsFischerBurmeisterWeights (l i, -g i) (w i)) ∧ H = rowModel (saddleMatrix Q B C) w}

/-- **Definition 10.1.3** of [facchinei2003finite], using positive products
with the determinant for the empty selection to express a common nonzero sign. -/
abbrev definition_10_1_3 (Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin e) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (g l : Fin m → ℝ) : Prop :=
  HasExtendedStrongStability (saddleMatrix Q B C) (positive g l) (biactive g l) (residual g l)

/-- **Theorem 10.1.4** of [facchinei2003finite]. The extended strong stability
condition forces every matrix in the Fischer–Burmeister row family to be nonsingular. -/
theorem theorem_10_1_4 {Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin e) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {g l : Fin m → ℝ}
    (h : definition_10_1_3 Q B C g l) {H : Matrix KKTIndex KKTIndex ℝ}
    (hH : H ∈ fischerBurmeisterKKTMatrixFamily Q B C g l) : IsUnit H := by
  obtain ⟨w, hw, rfl⟩ := hH
  exact isUnit_rowModel_of_extendedStrongStability h hw

end FacchineiPang.Chapter10
