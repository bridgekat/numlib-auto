/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.PositiveDefiniteness
import Mathlib.Analysis.Convex.Mul

/-!
# Nonemptiness in the quadratic KKT positive-definiteness criterion
-/

open Set InnerProductSpace Complementarity.InteriorPoint
open scoped Gradient RealInnerProductSpace

namespace FacchineiPang.Chapter11

local notation "X" => WithLp 2 (ℝ × ℝ)
local notation "V" => EuclideanSpace ℝ Unit

/-- The printed Proposition 11.5.9(b) of [facchinei2003finite] needs a
nonempty feasible set. The inequality is one plus the square of the
first coordinate. Its Hessian vanishes on the second coordinate axis. -/
theorem counterexample_11_5_9_b_empty_feasible :
    ∃ g : Unit → X → ℝ,
      (∀ i, ContDiff ℝ 2 (g i) ∧ ConvexOn ℝ univ (g i)) ∧
      (∀ i, ∃ (c : ℝ) (v : X) (Q : X →L[ℝ] X),
        (Q : X →ₗ[ℝ] X).IsSymmetric ∧ g i = fun y => c + Subproblem.quadModel v Q y) ∧
      relaxedKKTFeasible g (0 : X →ₗ[ℝ] X) 0 0 0 = ∅ ∧
      ∃ l : V, (∀ i, 0 < l i) ∧
        ¬ KKTPositiveDefiniteness (kktInequalityJacobian g 0)
          (fderiv ℝ (fun z => lagrangianField (fun _ => 0) g (0 : X →ₗ[ℝ] X) l z 0) 0
            ).toLinearMap (0 : X →ₗ[ℝ] X) := by
  let e : X := WithLp.toLp 2 (1, 0)
  let d : X := WithLp.toLp 2 (0, 1)
  let Q : X →L[ℝ] X := ((2 : ℝ) • innerSL ℝ e).smulRight e
  have hQa (x : X) : Q x = (2 * ⟪e, x⟫) • e := rfl
  have hQ : (Q : X →ₗ[ℝ] X).IsSymmetric := by
    intro x y
    change ⟪Q x, y⟫ = ⟪x, Q y⟫
    simp only [hQa, real_inner_smul_left, real_inner_smul_right, real_inner_comm x e]
    ring
  let f (x : X) := 1 + Subproblem.quadModel 0 Q x
  have hf (x : X) : f x = 1 + ⟪e, x⟫ ^ 2 := by
    simp only [f, Subproblem.quadModel, hQa, inner_zero_left, zero_add, real_inner_smul_right,
      real_inner_comm e x]
    ring
  have hfun : f = fun x => 1 + ⟪e, x⟫ ^ 2 := funext hf
  have hcd : ContDiff ℝ 2 f := by
    rw [hfun]
    exact contDiff_const.add ((innerSL ℝ e).contDiff.pow 2)
  have hconv : ConvexOn ℝ univ f := by
    have hsq : ConvexOn ℝ univ (fun t : ℝ => 1 + t ^ 2) := by
      exact (convexOn_const 1 (convex_univ : Convex ℝ (univ : Set ℝ))).add
        ((show Even (2 : ℕ) by decide).convexOn_pow)
    have h := hsq.comp_linearMap (innerSL ℝ e).toLinearMap
    rw [hfun]
    have heq : (fun t : ℝ => 1 + t ^ 2) ∘ (innerSL ℝ e).toLinearMap =
        fun x => 1 + ⟪e, x⟫ ^ 2 := rfl
    simpa only [preimage_univ, heq] using h
  have hgrad : gradient f = fun x => Q x := by
    funext x
    apply HasGradientAt.gradient
    apply Subproblem.hasGradientAt_of_hasFDerivAt_innerSL
    change HasFDerivAt (fun z => 1 + Subproblem.quadModel 0 Q z) (innerSL ℝ (Q x)) x
    simpa only [zero_add] using (Subproblem.hasFDerivAt_quadModel (g := 0) hQ x).const_add 1
  let l : V := WithLp.toLp 2 (fun _ => 1)
  refine ⟨fun _ => f, fun _ => ⟨hcd, hconv⟩, fun _ => ⟨1, 0, Q, hQ, rfl⟩, ?_,
    l, fun _ => one_pos, ?_⟩
  · ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    have hineq : f x ≤ 0 := hx.1 ()
    rw [hf] at hineq
    nlinarith only [hineq, sq_nonneg ⟪e,x⟫]
  · intro hPD
    have hne : d ≠ 0 := by
      intro hh
      have h := congrArg (WithLp.snd : X → ℝ) hh
      exact one_ne_zero h
    have hed : ⟪e, d⟫ = 0 := by
      simp [e, d, WithLp.prod_inner_apply]
    have hQd : Q d = 0 := by rw [hQa, hed, mul_zero, zero_smul]
    have hG : kktInequalityJacobian (fun _ => f) (0 : X) d = (0 : V) := by
      ext i
      change fderiv ℝ f 0 d = 0
      rw [← inner_gradient_left, hgrad]
      change ⟪Q 0, d⟫ = 0
      rw [map_zero, inner_zero_left]
    have hL : (fun z => lagrangianField (fun _ => 0) (fun _ => f)
        (0 : X →ₗ[ℝ] X) l z 0) = fun z => Q z := by
      funext z
      simp [lagrangianField, hgrad, l]
    have hJ := hPD.2 d (by simp) hG hne
    have hH : fderiv ℝ (fun z => Q z) 0 = Q := Q.hasFDerivAt.fderiv
    change 0 < ⟪d, fderiv ℝ (fun z => lagrangianField (fun _ => 0) (fun _ => f)
      (0 : X →ₗ[ℝ] X) l z 0) 0 d⟫ at hJ
    rw [hL, hH, hQd, inner_zero_right] at hJ
    exact lt_irrefl 0 hJ

end FacchineiPang.Chapter11
