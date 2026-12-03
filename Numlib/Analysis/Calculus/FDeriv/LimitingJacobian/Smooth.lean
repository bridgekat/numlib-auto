/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke

/-!
# Clarke Jacobians at smooth points
-/

open Filter Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} {x : E}

/-- The Clarke Jacobian at a continuously differentiable point is the
singleton containing the ordinary derivative. -/
theorem ContDiffAt.clarkeJacobianWithin_eq_singleton (h : ContDiffAt ℝ 1 f x)
    (hx : x ∈ U) : clarkeJacobianWithin f U x = {fderiv ℝ f x} := by
  have he : limitingJacobianWithin f U x = {fderiv ℝ f x} := by
    refine Subset.antisymm ?_ ?_
    · rintro A ⟨y, _, hy, hA⟩
      exact mem_singleton_iff.mpr (tendsto_nhds_unique hA
        ((h.continuousAt_fderiv one_ne_zero).tendsto.comp hy))
    · rintro A hA
      rw [mem_singleton_iff.mp hA]
      exact ⟨fun _ ↦ x, fun _ ↦ ⟨hx, h.differentiableAt one_ne_zero⟩,
        tendsto_const_nhds, tendsto_const_nhds⟩
  rw [clarkeJacobianWithin, he, convexHull_singleton]
