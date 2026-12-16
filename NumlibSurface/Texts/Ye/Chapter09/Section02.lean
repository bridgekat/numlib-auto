/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.PMatrixSolvability

/-!
# Ye, Section 9.2: Linear complementarity

Positive principal minors and sufficiency characterize matrix classes used to
study potential reduction for linear complementarity problems [ye1997interior].

## Main definitions

* Definition 9.1, `Ye.IsPMatrix`: strictly positive principal minors.
* Definition 9.2, `Ye.IsRowSufficient`, `Ye.IsColumnSufficient`, and
  `Ye.IsSufficient`: sufficiency for a square matrix or its transpose.

## Main results

* Lemma 9.18, `Ye.lemma_9_18`: a scalar quadratic inequality.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {n : Type*} [Fintype n]

/-- **Definition 9.1** of [ye1997interior]. A square real matrix is a
**P-matrix** if all of its principal submatrices have strictly positive determinant. -/
def IsPMatrix [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  ∀ S : Finset n, 0 < (M.submatrix (Subtype.val : S → n) Subtype.val).det

/-- The P-matrix property is equivalent to unique solvability of every shifted
linear complementarity problem. -/
theorem isPMatrix_iff_existsUnique_linear [DecidableEq n] {M : Matrix n n ℝ} :
    IsPMatrix M ↔
      ∀ q : n → ℝ, ∃! x : n → ℝ,
        ∀ i, 0 ≤ x i ∧ 0 ≤ q i + (M *ᵥ x) i ∧ x i * (q i + (M *ᵥ x) i) = 0 :=
  Complementarity.hasPositivePrincipalMinors_iff_existsUnique_linear M

/-- **Lemma 9.18** of [ye1997interior]. For real $a,b,c$ one has
$(a+b)^2+(a+c)^2\geq a^2-2bc$. -/
theorem lemma_9_18 (a b c : ℝ) : a ^ 2 - 2 * b * c ≤ (a + b) ^ 2 + (a + c) ^ 2 := by
  nlinarith only [sq_nonneg (a + b + c)]

/-- **Definition 9.2** of [ye1997interior]. A square matrix $M$ is **row-sufficient**
if coordinatewise nonpositivity of $\operatorname{diag}(\xi)M^T\xi$ implies that
this vector vanishes, for every real $\xi$. -/
def IsRowSufficient (M : Matrix n n ℝ) : Prop :=
  ∀ ξ : n → ℝ, (∀ i, ξ i * (Mᵀ *ᵥ ξ) i ≤ 0) → ∀ i, ξ i * (Mᵀ *ᵥ ξ) i = 0

/-- **Definition 9.2** of [ye1997interior]. A square matrix is
**column-sufficient** when its transpose is row-sufficient. -/
def IsColumnSufficient (M : Matrix n n ℝ) : Prop :=
  IsRowSufficient Mᵀ

/-- **Definition 9.2** of [ye1997interior]. A square matrix is **sufficient**
if it is row-sufficient and column-sufficient. -/
def IsSufficient (M : Matrix n n ℝ) : Prop :=
  IsRowSufficient M ∧ IsColumnSufficient M

end Ye
