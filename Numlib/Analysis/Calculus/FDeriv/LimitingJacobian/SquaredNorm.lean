/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke

/-!
# A smooth squared norm of a vector map

If the squared norm of a continuous vector map is continuously
differentiable, its derivative agrees with the pairing from every
Clarke Jacobian of the vector map.
-/

open Filter Set
open scoped InnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every Clarke Jacobian gives the same derivative of a continuously
differentiable squared-norm objective. -/
theorem fderiv_sq_norm_apply_of_mem_clarkeJacobianWithin {G : E → F} {U : Set E}
    (hG : Continuous G) (hθ : ContDiff ℝ 1 (fun x ↦ ‖G x‖ ^ 2))
    {x v : E} {A : E →L[ℝ] F} (hA : A ∈ clarkeJacobianWithin G U x) :
    fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) x v = 2 * inner ℝ (G x) (A v) := by
  let C : Set (E →L[ℝ] F) :=
    {B | fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) x v = 2 * inner ℝ (G x) (B v)}
  have hC : Convex ℝ C := by
    intro P hP Q hQ a b _ _ hab
    change fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) x v = 2 * inner ℝ (G x) (P v) at hP
    change fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) x v = 2 * inner ℝ (G x) (Q v) at hQ
    change fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) x v = 2 * inner ℝ (G x) ((a • P + b • Q) v)
    rw [add_apply, smul_apply,
      smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
    calc
      _ = (a + b) * fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) x v := by rw [hab, one_mul]
      _ = a * (2 * inner ℝ (G x) (P v)) + b * (2 * inner ℝ (G x) (Q v)) := by
        rw [add_mul, ← hP, ← hQ]
      _ = _ := by ring
  have hSub : limitingJacobianWithin G U x ⊆ C := by
    rintro B ⟨z, hz, hzx, hJ⟩
    have hval (k : ℕ) :
        fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) (z k) v =
          2 * inner ℝ (G (z k)) (fderiv ℝ G (z k) v) := by
      rw [((hz k).2.hasFDerivAt.norm_sq).fderiv]
      simp
    have hL := ((hθ.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := v))).continuousAt.tendsto.comp hzx
    have hG' := hG.continuousAt.tendsto.comp hzx
    have hJ' := (ContinuousLinearMap.apply ℝ F v).continuous.continuousAt.tendsto.comp hJ
    have hR := (hG'.inner hJ').const_mul (2 : ℝ)
    exact tendsto_nhds_unique hL (hR.congr fun k ↦ (hval k).symm)
  exact convexHull_min hSub hC hA
