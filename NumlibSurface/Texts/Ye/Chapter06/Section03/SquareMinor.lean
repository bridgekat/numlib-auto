/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Assembly
import Numlib.Analysis.Matrix.OperatorNorm

/-!
# Ye, Section 6.3.2: The square-minor factors in the termination cutoff

This module relates the factor $\|\hat A_B^{-1}\hat A_Z\|$ of [ye1997interior], Lemma 6.21, to
generalized inverses: a selected square row or column minor of full rank gives a generalized inverse
of a rectangular block.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ye

variable {m p z : Type*} [Fintype m] [Fintype p] [Fintype z]

omit [Fintype p] [Fintype z] in
private theorem gather_mul [DecidableEq m] (f : p → m) (C : Matrix m z ℝ) :
    (connectivity f : Matrix m p ℝ)ᵀ * C = C.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- A selected square row minor gives a generalized inverse for the primal
block and the factor in (6.20) obtained by keeping the same rows of $A_Z$. -/
theorem exists_homogeneousRowMinorInverse [DecidableEq p] [DecidableEq z]
    (B : Matrix m p ℝ) (C : Matrix m z ℝ) (f : p ↪ m) (hf : IsUnit (B.submatrix f id).det) :
    ∃ T : Matrix p m ℝ, B * T * B = B ∧
      ‖T * C‖ = ‖(B.submatrix f id)⁻¹ * C.submatrix f id‖ := by
  classical
  let S : Matrix m p ℝ := connectivity f
  let D := B.submatrix f id
  refine ⟨D⁻¹ * Sᵀ, ?_, ?_⟩
  · calc
      _ = B * (D⁻¹ * (Sᵀ * B)) := by simp only [Matrix.mul_assoc]
      _ = B * (D⁻¹ * D) := by rw [gather_mul]
      _ = B := by rw [Matrix.nonsing_inv_mul _ hf, Matrix.mul_one]
  · rw [Matrix.mul_assoc, gather_mul]

/-- A selected square column minor gives a generalized inverse for the
primal block. Extending the minor's inverse by zero on the other columns
preserves the Euclidean operator norm in (6.20). -/
theorem exists_homogeneousColumnMinorInverse [DecidableEq m] [DecidableEq z]
    (B : Matrix m p ℝ) (C : Matrix m z ℝ) (f : m ↪ p) (hf : IsUnit (B.submatrix id f).det) :
    ∃ T : Matrix p m ℝ, B * T * B = B ∧
      ‖T * C‖ = ‖(B.submatrix id f)⁻¹ * C‖ := by
  classical
  let S : Matrix p m ℝ := connectivity f
  let D := B.submatrix id f
  have hBS : B * S = D := by
    apply transpose_injective
    rw [transpose_mul, gather_mul]
    exact rfl
  have hS : Sᵀ * S = 1 := by
    rw [gather_mul]
    ext i j
    simp only [submatrix_apply, id_eq, S, connectivity_apply_of_injective f.injective,
      Matrix.one_apply]
  refine ⟨S * D⁻¹, ?_, ?_⟩
  · rw [← Matrix.mul_assoc B, hBS, Matrix.mul_nonsing_inv _ hf, Matrix.one_mul]
  · rw [Matrix.mul_assoc]
    apply Matrix.l2_opNorm_mul_of_conjTranspose_mul_self_eq_one
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS

end Ye
