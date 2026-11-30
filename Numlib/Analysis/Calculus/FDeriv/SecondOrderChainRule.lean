/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second-order chain rule and its operator norm bound
-/

open ContinuousLinearMap
open scoped ContDiff

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The second-order chain rule in the two directions, including the Hessian of the map. -/
theorem iteratedFDeriv_two_comp_apply {u : Y → Z} {F : X → Y}
    (hu : ContDiff ℝ 2 u) (hF : ContDiff ℝ 2 F) (x : X) (z : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (u ∘ F) x z =
      iteratedFDeriv ℝ 2 u (F x) (fun i => fderiv ℝ F x (z i)) +
        fderiv ℝ u (F x) (iteratedFDeriv ℝ 2 F x z) := by
  have hU : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by decide)
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hF' := hF.differentiable (by decide : (2 : ℕ∞ω) ≠ 0)
  have hu' := hu.differentiable (by decide : (2 : ℕ∞ω) ≠ 0)
  have hU' := hU.differentiable one_ne_zero
  have hD' := hD.differentiable one_ne_zero
  have hfirst : fderiv ℝ (u ∘ F) = fun p => ((fderiv ℝ u ∘ F) p).comp (fderiv ℝ F p) :=
    funext fun p => fderiv_comp p (hu' (F p)) (hF' p)
  rw [iteratedFDeriv_two_apply, hfirst,
    fderiv_clm_comp ((hU' (F x)).comp x (hF' x)) (hD' x),
    fderiv_comp x (hU' (F x)) (hF' x)]
  simp only [iteratedFDeriv_two_apply, add_apply, comp_apply, compL_apply, flip_apply,
    Function.comp_apply]
  abel

/-- The operator-norm bound from the second-order chain rule. -/
theorem norm_iteratedFDeriv_two_comp_le {u : Y → Z} {F : X → Y}
    (hu : ContDiff ℝ 2 u) (hF : ContDiff ℝ 2 F) (x : X) :
    ‖iteratedFDeriv ℝ 2 (u ∘ F) x‖ ≤
      ‖iteratedFDeriv ℝ 2 u (F x)‖ * ‖fderiv ℝ F x‖ ^ 2 +
        ‖fderiv ℝ u (F x)‖ * ‖iteratedFDeriv ℝ 2 F x‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro z
  rw [iteratedFDeriv_two_comp_apply hu hF]
  let p := ∏ i, ‖z i‖
  have hl : ‖iteratedFDeriv ℝ 2 u (F x) (fun i => fderiv ℝ F x (z i))‖ ≤
      ‖iteratedFDeriv ℝ 2 u (F x)‖ * ‖fderiv ℝ F x‖ ^ 2 * p := by
    rw [mul_assoc]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    dsimp [p]
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    calc
      _ ≤ (‖fderiv ℝ F x‖ * ‖z 0‖) * (‖fderiv ℝ F x‖ * ‖z 1‖) :=
        mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hr : ‖fderiv ℝ u (F x) (iteratedFDeriv ℝ 2 F x z)‖ ≤
      ‖fderiv ℝ u (F x)‖ * ‖iteratedFDeriv ℝ 2 F x‖ * p := by
    rw [mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add hl hr).trans_eq (add_mul _ _ _).symm)
