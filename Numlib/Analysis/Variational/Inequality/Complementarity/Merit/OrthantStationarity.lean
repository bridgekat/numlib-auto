/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity

/-!
# Fischer–Burmeister stationarity on the orthant
-/

open InnerProductSpace Numlib.Optimization

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- FB regularity characterizes NCP solutions among stationary points on the orthant. -/
theorem isNonlinearSolution_iff_isFischerBurmeisterRegular_of_orthantStationary
    {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (hx : IsNonlinearSolution (gradient (fischerBurmeisterMerit F)) x) :
    IsNonlinearSolution F x ↔ IsFischerBurmeisterRegular F x := by
  rw [isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero]
  constructor
  · intro h z hz hzC _ _
    exact (hz (by ext i; exact hzC i (congrArg (fun r : E ↦ r i) h))).elim
  · intro h
    by_contra hf
    obtain ⟨y, hyC, hyN, hy⟩ := exists_pos_fischerBurmeisterMerit_fderiv_of_regular hF h hf
    rw [← inner_gradient_left, PiLp.inner_apply] at hy
    apply not_lt_of_ge _ hy
    refine Finset.sum_nonpos fun i _ ↦ ?_
    let g := gradient (fischerBurmeisterMerit F) x
    have hi := isNonlinearSolution_iff.mp hx i
    rw [Real.inner_apply]
    change g i * y i ≤ 0
    rcases mul_eq_zero.mp hi.2.2 with hxi | hgi
    · have hR : 0 ≤ fischerBurmeisterResidual F x i := le_of_not_gt (fun hneg ↦
        (fischerBurmeister_neg_iff.mp hneg).1.ne' hxi)
      rcases hR.eq_or_lt with he | hp
      · rw [hyC i he.symm, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos hi.2.1 (hyN i hp)
    · rw [show g i = 0 from hgi, zero_mul]

end Complementarity
