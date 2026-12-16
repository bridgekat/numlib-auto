/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section05.GaussianElimination
import Numlib.NumericalLinearAlgebra.Direct.Substitution

/-!
# Ye, Section 1.5: Reusing a dense Gaussian factorization

The row and column permutations recorded by the reduction apply to each
new right-hand side. Two triangular substitutions then recover the solution
in the original variable order.
This is §1.5 of [ye1997interior].
-/

namespace Ye

open Matrix

/-- Solve with previously computed Gaussian factors and undo their column
permutation. The right-hand side is supplied independently of the reduction. -/
noncomputable def GaussianReduction.solve {m : ℕ} (R : GaussianReduction m m)
    (b : Fin m → ℝ) : Fin m → ℝ :=
  luSolve R.lower R.coefficients (b ∘ R.rowOrder) ∘ R.columnOrder.symm

/-- A nonsingular square reduction produces triangular factors with
nonzero diagonal, and so can be reused for any right-hand side. -/
theorem gaussianElimination_isLU {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (b : Fin m → ℝ) :
    let R := gaussianElimination A b
    IsLU (A.submatrix R.rowOrder R.columnOrder) R.lower R.coefficients ∧
      ∀ i, R.coefficients i i ≠ 0 := by
  let R := gaussianElimination A b
  obtain ⟨hL, hF⟩ := gaussianElimination_lu A b
  obtain ⟨hle, hzero, hdiag⟩ := gaussianElimination_echelon A b
  have hG : IsUnit (A.submatrix R.rowOrder R.columnOrder) :=
    (isUnit_submatrix_equiv _ _).2 hA
  have hd : R.coefficients.det ≠ 0 := by
    have hprod := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hG)
    rw [show A.submatrix R.rowOrder R.columnOrder = R.lower * R.coefficients from hF,
      det_mul] at hprod
    exact right_ne_zero_of_mul hprod
  have hpivots : R.pivots = m := by
    refine le_antisymm (hle.trans (min_le_left _ _)) ?_
    by_contra! hm
    let i : Fin m := ⟨R.pivots, hm⟩
    exact hd (det_eq_zero_of_row_eq_zero i fun j ↦ hzero i j (Or.inl le_rfl))
  refine ⟨⟨hL, fun i j hij ↦ hzero i j (Or.inr hij), hF.symm⟩, fun i ↦ ?_⟩
  exact hdiag i i rfl (hpivots.symm ▸ i.isLt)

/-- Solving a new right-hand side through the recorded factors gives a
solution to the original square system. -/
theorem gaussianElimination_mulVec_solve {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (b₀ b : Fin m → ℝ) :
    A *ᵥ (gaussianElimination A b₀).solve b = b := by
  let R := gaussianElimination A b₀
  let z := luSolve R.lower R.coefficients (b ∘ R.rowOrder)
  obtain ⟨hLU, hdiag⟩ := gaussianElimination_isLU hA b₀
  have hsolve : A.submatrix R.rowOrder R.columnOrder *ᵥ z = b ∘ R.rowOrder :=
    mulVec_luSolve _ hLU hdiag
  rw [submatrix_mulVec_equiv] at hsolve
  exact R.rowOrder.surjective.injective_comp_right hsolve

end Ye
