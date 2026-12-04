/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.InverseGraph

/-!
# Correction of small piecewise affine residuals
-/

open ConvexAnalysis Set

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A point with a sufficiently small piecewise affine residual can be corrected
to an exact zero, with displacement bounded by a fixed multiple of the residual. -/
theorem IsPiecewiseAffine.exists_pos_correct_zero {f : E → F} (hf : IsPiecewiseAffine f) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x, ‖f x‖ < ε →
      ∃ y, f y = 0 ∧ ‖x - y‖ ≤ C * ‖f x‖ := by
  obtain ⟨C, hC, ε, hε, h⟩ := hf.isPolyhedralMultifunction_preimage_singleton
    |>.exists_local_upper_bound (0 : F)
  refine ⟨C, hC, ε, hε, fun x hx => ?_⟩
  obtain ⟨y, hy, hd⟩ := h (f x) (by simpa only [dist_zero_right] using hx) x rfl
  exact ⟨y, hy, by simpa only [dist_eq_norm, sub_zero] using hd⟩
