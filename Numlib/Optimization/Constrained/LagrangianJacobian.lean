/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.SchurModel

/-!
# Lagrangian Jacobian and the projection metric
-/

open ContinuousLinearMap Optimization

namespace Constrained

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype ι] {F : E → E} {g : ι → E → ℝ} {x : E}

/-- The derivative of the fixed-multiplier inequality Lagrangian is the
field derivative plus the projection metric with the identity removed. -/
theorem fderiv_inequalityLagrangian_eq_add_projectionNewtonMetric_sub_one
    (hF : DifferentiableAt ℝ F x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (l : ι → ℝ) :
    (fderiv ℝ (fun y => F y + ∑ i, l i • gradient (g i) y) x).toLinearMap =
      (fderiv ℝ F x).toLinearMap +
        projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun i => l i)) - 1 := by
  classical
  have h (i : ι) : HasFDerivAt (fun y => l i • gradient (g i) y)
      (l i • hessianOperator (g i) x) x :=
    (hasFDerivAt_gradient_hessianOperator (hg i)).const_smul (l i)
  have hL : HasFDerivAt (fun y => F y + ∑ i, l i • gradient (g i) y)
      (fderiv ℝ F x + ∑ i, l i • hessianOperator (g i) x) x := by
    convert hF.hasFDerivAt.add (HasFDerivAt.sum (u := Finset.univ) fun i _ => h i) using 1
    funext y
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [hL.fderiv]
  ext u
  simp only [projectionNewtonMetric, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.one_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, add_apply, sum_apply, smul_apply]
  rw [Finset.sum_coe_sort Finset.univ (fun i => l i • hessianOperator (g i) x u)]
  abel

end Constrained
