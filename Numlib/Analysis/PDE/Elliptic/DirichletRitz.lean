/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.Dirichlet

/-!
# Best approximation in the Dirichlet gradient seminorm
-/

open TopologicalSpace SobolevMultiIndex

namespace Elliptic

/-- Gradient best approximation follows from orthogonality of the error
to the difference between the two discrete functions. -/
theorem gradNorm_error_le_of_orthogonal {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v w : SobolevEuclidean d 1 2 Ω} (h : dirichletForm Ω (u - v) (v - w) = 0) :
    gradNorm (u - v) ≤ gradNorm (u - w) := by
  have hs : dirichletForm Ω (v - w) (u - v) = 0 := by
    rw [dirichletForm_isHermitian Ω (v - w) (u - v), h, map_zero]
  have he : u - w = (u - v) + (v - w) := by abel
  have hp : gradNorm (u - w) ^ 2 = gradNorm (u - v) ^ 2 + gradNorm (v - w) ^ 2 := by
    simp only [← dirichletForm_self_eq_gradNorm_sq]
    rw [he]
    simp only [map_add, add_apply, h, hs, add_zero, zero_add]
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (gradNorm_nonneg _)
  rw [hp]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Elliptic
