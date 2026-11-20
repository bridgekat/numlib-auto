/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix inverses as characteristic polynomials

Cayley–Hamilton expresses a nonsingular matrix inverse as a polynomial
of degree less than the matrix dimension.
-/

open Polynomial

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]

/-- Removing the constant term of the characteristic polynomial and dividing
by X gives the inverse polynomial after normalization by the opposite
reciprocal of its constant term. -/
theorem aeval_charpolyDivX_inv (A : Matrix ι ι R) (hA : IsUnit A.det) :
    aeval A (C (-(A.charpoly.coeff 0)⁻¹) * A.charpoly.divX) = A⁻¹ := by
  let c := A.charpoly.coeff 0
  have hc : c ≠ 0 := by
    intro hc
    apply hA.ne_zero
    rw [det_eq_sign_charpoly_coeff, show A.charpoly.coeff 0 = 0 from hc, mul_zero]
  have hp := congrArg (aeval A) (X_mul_divX_add A.charpoly)
  simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    aeval_self_charpoly] at hp
  have hm : A * aeval A A.charpoly.divX = -(c • (1 : Matrix ι ι R)) :=
    eq_neg_of_add_eq_zero_left hp
  have hright : A * aeval A (C (-c⁻¹) * A.charpoly.divX) = 1 := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, hm, smul_neg, smul_smul,
      neg_mul, inv_mul_cancel₀ hc, neg_smul, one_smul, neg_neg]
  calc
    _ = A⁻¹ * (A * aeval A (C (-c⁻¹) * A.charpoly.divX)) :=
      (nonsing_inv_mul_cancel_left _ _ hA).symm
    _ = A⁻¹ := by rw [hright, mul_one]

/-- The Cayley–Hamilton inverse polynomial has degree below the matrix size. -/
theorem degree_charpolyDivX_inv_lt (A : Matrix ι ι R) (hA : IsUnit A.det) :
    (C (-(A.charpoly.coeff 0)⁻¹) * A.charpoly.divX).degree < Fintype.card ι := by
  have hc : A.charpoly.coeff 0 ≠ 0 := by
    intro h
    apply hA.ne_zero
    rw [det_eq_sign_charpoly_coeff, h, mul_zero]
  rw [degree_C_mul (neg_ne_zero.mpr (inv_ne_zero hc)), ← charpoly_degree_eq_dim A]
  exact degree_divX_lt A.charpoly_monic.ne_zero

end Matrix
