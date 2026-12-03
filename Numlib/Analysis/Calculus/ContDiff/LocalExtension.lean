/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Extending a smooth germ
-/

open Filter Metric Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function of class Cᵏ at a point in a finite-dimensional domain
agrees locally with a globally Cᵏ function. -/
theorem ContDiffAt.exists_contDiff_eventuallyEq {k : ℕ} {f : E → F} {a : E}
    (hf : ContDiffAt ℝ k f a) :
    ∃ g : E → F, ContDiff ℝ k g ∧ g =ᶠ[𝓝 a] f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually (by simp))
  let φ : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun x => φ x • f x, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · by_cases hx : x ∈ ball a r
    · exact φ.contDiffAt.smul (hball x hx)
    · have hxφ : x ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro hx'
        apply hx
        exact (mem_closedBall.mp hx').trans_lt (half_lt_self hr)
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxφ] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  · filter_upwards [ball_mem_nhds a (show 0 < r / 4 by positivity)] with x hx
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
