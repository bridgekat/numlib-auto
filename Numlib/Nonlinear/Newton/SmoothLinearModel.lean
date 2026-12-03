/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Numlib.Analysis.Calculus.Deriv.MeanValue
import Numlib.Nonlinear.Newton.LinearApproximation

/-!
# The strong linear Newton model of a smooth outer function
-/

open Filter Metric Set Topology

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {a : E}

/-- At a twice continuously differentiable point, the ordinary derivative
gives a strong linear Newton model. -/
theorem ContDiffAt.strong_linearApproximationAt_fderiv (h : ContDiffAt ℝ 2 f a) :
    IsLinearApproximationAt f (fun x => {fderiv ℝ f x}) a ∧
      StrongApproximationAt f (fun x => {(fderiv ℝ f x : E → F)}) a := by
  have h₁ : ContDiffAt ℝ 1 f a := h.of_le (by norm_num)
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) a := h.fderiv_right (by norm_num)
  obtain ⟨C, V, hV, hC⟩ := hfd.exists_lipschitzOnWith
  have hdiff : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x :=
    (h₁.eventually (by simp)).mono fun _ hx => hx.differentiableAt one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and hV)
  have hS : StrongApproximationAt f (fun x => {(fderiv ℝ f x : E → F)}) a := by
    refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
    filter_upwards [ball_mem_nhds a hr] with x hx
    refine ⟨singleton_nonempty _, fun M hM => ?_⟩
    rcases mem_singleton_iff.mp hM with rfl
    refine ⟨map_zero _, ?_⟩
    have he := (convex_ball a r).norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le
      (fun y hy => (hball y hy).1.hasFDerivAt) hx (mem_ball_self hr) (fun y hy =>
        by simpa only [dist_eq_norm] using hC.dist_le_mul y (hball y hy).2 x (hball x hx).2)
    rw [norm_sub_rev a x] at he
    have heq : f x + fderiv ℝ f x (a - x) - f a = -(f a - f x - fderiv ℝ f x (a - x)) := by
      abel
    rw [heq, norm_neg]
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith [C.coe_nonneg]) (sq_nonneg _))
  have hUHC : UpperHemicontinuousAt (fun x => {fderiv ℝ f x}) a := by
    rw [upperHemicontinuousAt_iff]
    intro S hS
    rw [nhdsSet_singleton] at hS
    obtain ⟨O, hOS, hO, haO⟩ := _root_.mem_nhds_iff.mp hS
    filter_upwards [hfd.continuousAt.tendsto.eventually (hO.mem_nhds haO)] with x hx
    rw [nhdsSet_singleton]
    exact mem_of_superset (hO.mem_nhds hx) hOS
  refine ⟨⟨h₁.exists_lipschitzOnWith, ?_, fun _ => singleton_nonempty _,
    fun _ => isCompact_singleton, hUHC⟩, hS⟩
  simpa only [image_singleton] using hS.approximationAt

end Newton
