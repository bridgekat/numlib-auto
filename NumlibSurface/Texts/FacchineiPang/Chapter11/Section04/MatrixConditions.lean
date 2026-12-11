/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.ColumnMonotone
import Numlib.Analysis.Variational.Inequality.Complementarity.PZeroPair

/-!
# Matrix conditions for implicit mixed complementarity
-/

open Complementarity Matrix
open scoped Matrix

namespace FacchineiPang.Chapter11

variable {n m : ℕ}

/-- **Definition 11.4.1** of [facchinei2003finite]. The three-block matrix
has the mixed P₀ property when its last block is injective and its kernel
has the required coordinate sign condition. -/
abbrev definition_11_4_1 (A B : Matrix (Fin (n + m)) (Fin n) ℝ)
    (C : Matrix (Fin (n + m)) (Fin m) ℝ) : Prop :=
  IsMixedPZero A.toLin' B.toLin' C.toLin'

/-- The P₀ pair clause of **Definition 11.4.1** of [facchinei2003finite]. -/
abbrev definition_11_4_1_pair (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPZeroPair A.toLin' B.toLin'

/-- **Proposition 11.4.2** of [facchinei2003finite]. The pair consisting of
the identity and a negated matrix is P₀ exactly for a P₀ matrix. -/
theorem proposition_11_4_2 (M : Matrix (Fin n) (Fin n) ℝ) :
    M.HasNonnegPrincipalMinors ↔ definition_11_4_1_pair 1 (-M) := by
  rw [definition_11_4_1_pair]
  simpa only [Matrix.toLin'_one, map_neg] using (isPZeroPair_id_neg_matrix_iff M).symm

/-- **Lemma 11.4.3** of [facchinei2003finite]. The square augmented block
system with positive diagonal weights is nonsingular exactly when the
original blocks have the mixed P₀ property. Nonsingularity is stated
as injectivity of the linear map between the two coordinate products. -/
theorem lemma_11_4_3 (A B : Matrix (Fin (n + m)) (Fin n) ℝ)
    (C : Matrix (Fin (n + m)) (Fin m) ℝ) :
    definition_11_4_1 A B C ↔ ∀ r s : Fin n → ℝ,
      (∀ j, 0 < r j) → (∀ j, 0 < s j) →
      Function.Injective (mixedAugmentation A.toLin' B.toLin' C.toLin' r s) :=
  isMixedPZero_iff_injective_mixedAugmentation

/-- **Definition 11.4.4** of [facchinei2003finite]. A column-monotone pair
has a nonnegative pairing on its kernel. -/
abbrev definition_11_4_4 (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsColumnMonotonePair A.toLin' B.toLin'

/-- **Proposition 11.4.5** of [facchinei2003finite]. Column monotonicity is
equivalent to a nonsingular column representative whose elimination
matrix is positive semidefinite in the quadratic-form sense. -/
theorem proposition_11_4_5 (A B : Matrix (Fin n) (Fin n) ℝ) :
    definition_11_4_4 A B ↔
      ∃ s : Finset (Fin n), (columnRepresentative A B s).det ≠ 0 ∧
        ∀ v : Fin n → ℝ,
          0 ≤ ∑ i, ((-(columnRepresentative A B s)⁻¹ *
            columnRepresentative B A s) *ᵥ v) i * v i :=
  isColumnMonotonePair_iff_exists_nonneg_quadratic

end FacchineiPang.Chapter11
