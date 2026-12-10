/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Pointwise Fischer–Burmeister regularity

Source: [facchinei2003finite], Volume II, §9.1.2.
-/

open InnerProductSpace Set Complementarity Numlib.Optimization

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Definition 9.1.13. The FB regularity condition at a point. -/
abbrev definition_9_1_13 (F : E → E) (x : E) : Prop :=
  IsFischerBurmeisterRegular F x

/-- The zero, negative, and positive FB residual coordinates correspond to
the source's complementary, positive and negative index sets, respectively. -/
theorem fbRegular_residual_index_sets (F : E → E) (x : E) (i : Fin n) :
    (fischerBurmeisterResidual F x i = 0 ↔ 0 ≤ x i ∧ 0 ≤ F x i ∧ x i * F x i = 0) ∧
    (fischerBurmeisterResidual F x i < 0 ↔ 0 < x i ∧ 0 < F x i) ∧
    (0 < fischerBurmeisterResidual F x i ↔ x i < 0 ∨ F x i < 0) := by
  simp only [fischerBurmeisterResidual_apply]
  exact ⟨fischerBurmeister_eq_zero_iff, fischerBurmeister_neg_iff, fischerBurmeister_pos_iff⟩

/-- Theorem 9.1.14. At a stationary point, FB regularity characterizes
solutions of the nonlinear complementarity problem. -/
theorem theorem_9_1_14 {F : E → E} (hF : ContDiff ℝ 1 F) {x : E}
    (hx : gradient (fischerBurmeisterMerit F) x = 0) :
    Chapter01.definition_1_1_5 F x ↔ definition_9_1_13 F x := by
  have h₀ := congrArg (toDual ℝ E) hx
  rw [toDual_gradient, map_zero] at h₀
  exact isNonlinearSolution_iff_isFischerBurmeisterRegular_of_stationary
    (hF.differentiable one_ne_zero x) h₀

/-- Definition 9.1.15. The signed S₀ property of the derivative at a point. -/
abbrev definition_9_1_15 (F : E → E) (x : E) : Prop :=
  IsFischerBurmeisterSignedSZero F x

/-- Corollary 9.1.16, stationary-point clause. A signed S₀ derivative at
each singular stationary point suffices to make every stationary point
a solution. -/
theorem corollary_9_1_16_stationary {F : E → E} (hF : ContDiff ℝ 1 F)
    (h : ∀ x : E, gradient (fischerBurmeisterMerit F) x = 0 →
      (∀ H ∈ clarkeJacobianWithin (fischerBurmeisterResidual F) univ x, ¬ IsUnit H) →
      definition_9_1_15 F x) {x : E}
    (hx : gradient (fischerBurmeisterMerit F) x = 0) :
    Chapter01.definition_1_1_5 F x := by
  by_contra hs
  have hR : fischerBurmeisterResidual F x ≠ 0 := fun hr ↦
    hs ((isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F x).mpr hr)
  have hsing : ∀ H ∈ clarkeJacobianWithin (fischerBurmeisterResidual F) univ x, ¬ IsUnit H := by
    intro H hH hu
    obtain ⟨v, hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2
      (fischerBurmeisterResidual F x)
    have hEq := fischerBurmeisterMerit_fderiv_eq_inner_clarke
      isOpen_univ (mem_univ x) hF.contDiffOn hH v
    rw [← inner_gradient_left, hx, inner_zero_left, hv] at hEq
    exact hR (inner_self_eq_zero.mp hEq.symm)
  exact hs ((theorem_9_1_14 hF hx).mpr
    ((h x hx hsing).isFischerBurmeisterRegular))

end FacchineiPang.Chapter09
