/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Convex.Polyhedral.ErrorBound
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.Convex.Polyhedral.Tangent

/-!
# An implied halfspace error estimate

Distance to the halfspace system controls the violation of the implied
linear inequality.
-/

open Metric Set ConvexAnalysis

namespace FacchineiPang.Chapter06

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- **Lemma 6.4.9** of [facchinei2003finite]. If the given feasible halfspace
system implies a lower bound on a linear functional, its row residuals
control the violation of the implied inequality at arbitrary points. -/
theorem lemma_6_4_9 (a : ι → E) (b : ι → ℝ) (p u : E)
    (hu : ∀ i, inner ℝ u (a i) ≤ b i)
    (h : ∀ x, (∀ i, inner ℝ x (a i) ≤ b i) → 0 ≤ inner ℝ p (x - u)) :
    ∃ η > (0 : ℝ), ∀ x,
      max 0 (-inner ℝ p (x - u)) ≤
        η * ‖(WithLp.toLp 2 (fun i => max 0 (inner ℝ x (a i) - b i)) : EuclideanSpace ℝ ι)‖ := by
  let K : Set E := {x | ∀ i, inner ℝ x (a i) ≤ b i}
  have hK : IsClosed K := by
    have he : K = ⋂ i, {x | inner ℝ x (a i) ≤ b i} := by ext x; simp [K]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le (continuous_id.inner continuous_const)
      continuous_const
  obtain ⟨L, hL, hH⟩ := exists_pos_infDist_halfspaces_le a
  refine ⟨(‖p‖ + 1) * L, mul_pos (by positivity) hL, fun x => ?_⟩
  let r : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => max 0 (inner ℝ x (a i) - b i))
  obtain ⟨y, hy, hd⟩ := hK.exists_infDist_eq_dist ⟨u, hu⟩ x
  have hb : infDist x K ≤ L * ‖r‖ := by
    apply hH b ⟨u, hu⟩ x ‖r‖ (norm_nonneg _)
    intro i
    have hi := PiLp.norm_apply_le r i
    change ‖max 0 (inner ℝ x (a i) - b i)‖ ≤ ‖r‖ at hi
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)] at hi
    exact (le_max_right _ _).trans hi
  have hle : -inner ℝ p (x - u) ≤ ‖p‖ * infDist x K := by
    have he : inner ℝ p (x - u) = inner ℝ p (x - y) + inner ℝ p (y - u) := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hmin := h y hy
    have hD := neg_le_of_abs_le (abs_real_inner_le_norm p (x - y))
    rw [← dist_eq_norm, ← hd] at hD
    linarith only [he, hmin, hD]
  have hmul := mul_le_mul_of_nonneg_left hb (norm_nonneg p)
  apply max_le (by positivity)
  apply hle.trans (hmul.trans _)
  nlinarith only [mul_nonneg hL.le (norm_nonneg r)]

end FacchineiPang.Chapter06
