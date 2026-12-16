/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm

/-!
# Condition numbers of two-dimensional matrices
-/

open scoped Matrix.Norms.Frobenius

namespace Matrix

private theorem frobenius_norm_adjugate_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A.adjugate‖ = ‖A‖ := by
  have h : ‖A.adjugate‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, adjugate_fin_two]
    simp [Fin.sum_univ_two]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The Frobenius norm of the inverse of a real $2 \times 2$ matrix is the
Frobenius norm of the matrix divided by the absolute determinant. -/
theorem frobenius_norm_inv_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A⁻¹‖ = ‖A‖ / |A.det| := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', norm_smul, frobenius_norm_adjugate_fin_two,
    Real.norm_eq_abs, abs_inv, div_eq_mul_inv, mul_comm]

/-- The Euclidean condition number of a real 2×2 matrix is at most the squared
Frobenius norm divided by the absolute determinant. Both sides are zero for
singular matrices under the totalized inverse and division conventions. -/
theorem condNumberLp_two_le_frobenius_sq_div_abs_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    condNumberLp 2 A ≤ ‖A‖ ^ 2 / |A.det| := by
  calc
    condNumberLp 2 A ≤ ‖A‖ * ‖A⁻¹‖ :=
      mul_le_mul (lpOpNorm_two_le_frobenius_norm A) (lpOpNorm_two_le_frobenius_norm A⁻¹)
        (lpOpNorm_nonneg _ _) (norm_nonneg _)
    _ = ‖A‖ ^ 2 / |A.det| := by rw [frobenius_norm_inv_fin_two]; ring

end Matrix
