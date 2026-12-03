/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NoncommRing

/-!
# Determinants of projector models and their saddle matrices

A Schur-complement factorization with the constraint Gram matrix
relates the determinant of the saddle matrix to the determinant
of the projector-compressed operator.
-/

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The saddle determinant is the constraint Gram determinant times
the determinant of the associated normal projector model. -/
theorem det_projectionSaddle (M : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hB : Function.Injective B.vecMul) :
    let G := B * B.transpose
    let R := B.transpose * G⁻¹ * B
    (fromBlocks M B.transpose (-B) 0).det = G.det * (M * (1 - R) + R).det := by
  let G := B * B.transpose
  let R := B.transpose * G⁻¹ * B
  let W := M * B.transpose * G⁻¹
  have hG : G.PosDef := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self B hB
  let _ := hG.isUnit.invertible
  have h_inv : ⅟G = G⁻¹ := invOf_eq_nonsing_inv G
  have hWB : W * B = M * R := by simp only [W, R, Matrix.mul_assoc]
  have hRB : R * B.transpose = B.transpose := by
    calc
      _ = B.transpose * G⁻¹ * G := by simp only [R, G, Matrix.mul_assoc]
      _ = _ := nonsing_inv_mul_cancel_right G _ (Matrix.isUnit_det_of_invertible G)
  let U : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 W 0 1
  let V : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 (-B.transpose) 0 1
  let S : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks M B.transpose (-B) 0
  have hprod : U * S * V = fromBlocks (M * (1 - R)) B.transpose (-B) G := by
    dsimp only [U, S, V]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, hWB]
    congr 1
    · noncomm_ring
    · rw [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc M R, hRB, add_neg_cancel, neg_zero,
        zero_add]
  have hU : U.det = 1 := by simp [U]
  have hV : V.det = 1 := by simp [V]
  have hdet := congrArg Matrix.det hprod
  rw [det_mul, det_mul, hU, hV, one_mul, mul_one,
    det_fromBlocks₂₂ (M * (1 - R)) B.transpose (-B) G, h_inv, Matrix.mul_neg,
    sub_neg_eq_add] at hdet
  exact hdet

/-- The determinants of the left and right projector models agree,
by the Weinstein–Aronszajn identity. -/
theorem det_projectionNormal_eq_det_projectionNatural
    (M R : Matrix n n ℝ) :
    (M * (1 - R) + R).det = ((1 - R) * M + R).det := by
  have h₁ : M * (1 - R) + R = 1 + (M - 1) * (1 - R) := by noncomm_ring
  have h₂ : (1 - R) * M + R = 1 + (1 - R) * (M - 1) := by noncomm_ring
  rw [h₁, h₂, det_one_add_mul_comm]

end Matrix
