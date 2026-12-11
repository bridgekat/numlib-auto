/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Block.ProjectionSaddle

/-!
# Matrix tests for orientation of the affine VI normal map

The two projection-model determinants agree, and each saddle
determinant differs by a positive Gram factor.
-/

open Matrix

namespace FacchineiPang.Chapter04

/-- The three matrix tests in **Proposition 4.2.7(b,c,d)** of
[facchinei2003finite] are equivalent for any full-row-rank normal
family, with the number of selected rows allowed to depend on the cell. -/
theorem proposition_4_2_7_matrix_conditions {ι : Type*} {n : ℕ}
    {m : ι → ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : ∀ i, Matrix (Fin (m i)) (Fin n) ℝ) (hB : ∀ i, Function.Injective (B i).vecMul) :
    let R (i : ι) := (B i).transpose * (B i * (B i).transpose)⁻¹ * B i
    let b := (∀ i, 0 < (M * (1 - R i) + R i).det) ∨ (∀ i, (M * (1 - R i) + R i).det < 0)
    let c := (∀ i, 0 < (fromBlocks M (B i).transpose (-B i) 0).det) ∨
      (∀ i, (fromBlocks M (B i).transpose (-B i) 0).det < 0)
    let d := (∀ i, 0 < ((1 - R i) * M + R i).det) ∨ (∀ i, ((1 - R i) * M + R i).det < 0)
    (b ↔ c) ∧ (b ↔ d) := by
  dsimp only
  have hgram (i : ι) : 0 < (B i * (B i).transpose).det := by
    have hpos : (B i * (B i).transpose).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.mul_conjTranspose_self (B i) (hB i)
    exact hpos.det_pos
  have hneg (i : ι) (s : ℝ) : (B i * (B i).transpose).det * s < 0 ↔ s < 0 := by
    simpa only [mul_zero] using
      (mul_lt_mul_iff_of_pos_left (hgram i) :
        (B i * (B i).transpose).det * s < (B i * (B i).transpose).det * 0 ↔ s < 0)
  simp only [det_projectionSaddle M (B _) (hB _), mul_pos_iff_of_pos_left (hgram _),
    hneg, det_projectionNormal_eq_det_projectionNatural, and_self]

end FacchineiPang.Chapter04
