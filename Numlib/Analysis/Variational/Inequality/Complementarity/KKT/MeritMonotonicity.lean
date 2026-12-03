/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Saddle.Differential
import Numlib.Analysis.InnerProductSpace.MonotonicityDerivative
import Numlib.Optimization.Constrained.VariationalInequality
import Numlib.Optimization.Optimality.Approximate

/-!
# Positive semidefiniteness of the primal Lagrangian derivative
-/

open Constrained InnerProductSpace Set

namespace Complementarity.KKT

variable {E e m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype e] [Fintype m]

/-- A monotone field, affine equalities, and convex inequalities with nonnegative
multipliers give a positive semidefinite primal Lagrangian derivative. -/
theorem fderiv_vectorLagrangian_nonneg_of_monotone_affine_convex
    {F : E → E} (hF : Differentiable ℝ F) (hmono : IsMonotoneOperatorOn F univ)
    (h : e → E →ᵃ[ℝ] ℝ) {g : m → E → ℝ}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hconv : ∀ i, ConvexOn ℝ univ (g i))
    (μ : e → ℝ) (lam : m → ℝ) (hl : ∀ i, 0 ≤ lam i) (x v : E) :
    0 ≤ inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F (fun j y ↦ h j y) g y μ lam) x v) := by
  let L (y : E) := vectorLagrangian F (fun j y ↦ h j y) g y μ lam
  have hgrad (j : e) (y : E) :
      gradient (fun z ↦ h j z) y = gradient (fun z ↦ h j z) x := by
    rw [gradient, gradient, ((h j).hasFDerivAt_of_finiteDimensional y).fderiv,
      ((h j).hasFDerivAt_of_finiteDimensional x).fderiv]
  have hG (i : m) : Differentiable ℝ (gradient (g i)) := fun y ↦
    (Optimization.hasFDerivAt_gradient_hessianOperator (hg i).contDiffAt).differentiableAt
  have hL : Differentiable ℝ L := by
    have he : L = fun y ↦ F y + (∑ j, μ j • gradient (fun z ↦ h j z) x) +
        ∑ i, lam i • gradient (g i) y := by
      funext y
      simp only [L, vectorLagrangian, hgrad]
    rw [he]
    have hgs := Differentiable.sum (u := Finset.univ) fun i _ ↦ (hG i).const_smul (lam i)
    have hgs' : Differentiable ℝ (fun y ↦ ∑ i, lam i • gradient (g i) y) := by
      convert hgs using 1
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply]
    exact (hF.add (differentiable_const _)).add hgs'
  have hLm : IsMonotoneOperatorOn L univ := by
    rw [isMonotoneOperatorOn_iff]
    intro y _ z _
    have he : L y - L z = F y - F z + ∑ i, lam i • (gradient (g i) y - gradient (g i) z) := by
      simp only [L, vectorLagrangian, hgrad, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [he, inner_add_left, sum_inner]
    refine add_nonneg (isMonotoneOperatorOn_iff.mp hmono (mem_univ y) (mem_univ z))
      (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [real_inner_smul_left]
    apply mul_nonneg (hl i)
    have hy := ConvexAnalysis.le_add_of_hasFDerivAt_of_convexOn isOpen_univ (hconv i)
      (mem_univ y) ((hg i).differentiable (by norm_num) y).hasFDerivAt (mem_univ z)
    have hz := ConvexAnalysis.le_add_of_hasFDerivAt_of_convexOn isOpen_univ (hconv i)
      (mem_univ z) ((hg i).differentiable (by norm_num) z).hasFDerivAt (mem_univ y)
    rw [← inner_gradient_left, inner_sub_right] at hy hz
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith only [hy, hz]
  rw [real_inner_comm]
  exact (isMonotoneOperatorOn_iff_fderiv_nonneg isOpen_univ convex_univ hL.differentiableOn).mp
    hLm x (mem_univ x) v

end Complementarity.KKT
