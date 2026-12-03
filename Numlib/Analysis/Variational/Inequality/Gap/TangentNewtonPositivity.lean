/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewtonPositivity

/-!
# Tangent-space positivity of the D-gap Newton model

The two regularization weights use distinct tangent-space inverses for curved
constraints. Both weak equations use the same multiplier Hessian before scaling.
-/

open ContinuousLinearMap InnerProductSpace

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {a b : ℝ} {H D A B : E →L[ℝ] E} {S : Submodule ℝ E}

local notation "I" => ContinuousLinearMap.id ℝ E

/-- The projector model of weight c maps into the tangent space and solves
the weak equation for c times the identity plus the common Hessian. -/
structure IsTangentProjectionModel (H : E →L[ℝ] E) (S : Submodule ℝ E) (c : ℝ)
    (A : E →L[ℝ] E) : Prop where
  mem_tangent (v : E) : A v ∈ S
  weakEquation (v : E) {w : E} (hw : w ∈ S) :
    c * inner ℝ (A v) w + inner ℝ (H (A v)) w = c * inner ℝ v w

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem tangentProjection_scaledEquation {c : ℝ} (hc : 0 < c)
    (hA : IsTangentProjectionModel H S c A) (v : E) {w : E} (hw : w ∈ S) :
    c * inner ℝ (c⁻¹ • A v) w + inner ℝ (H (c⁻¹ • A v)) w = inner ℝ v w := by
  have he := congrArg (fun r : ℝ => c⁻¹ * r) (hA.weakEquation v hw)
  rw [map_smul, real_inner_smul_left, real_inner_smul_left]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul] at he
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  exact he

omit [FiniteDimensional ℝ E] in
private theorem tangentModel_quadratic {c : ℝ} (hc : 0 < c) (D A : E →L[ℝ] E) (v : E) :
    inner ℝ (regularizedGradientNewtonModel c D A v) v =
      inner ℝ ((D + D.adjoint) v) v - c * ‖v‖ ^ 2 +
        inner ℝ (D v - c • v) (c⁻¹ • A (D v - c • v)) := by
  rw [regularizedGradientNewtonModel_eq_congruence hc]
  simp only [add_apply, sub_apply, smul_apply, comp_apply, inner_add_left, inner_sub_left,
    id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_smul_right]
  have he := (D - c • I).adjoint_inner_left v (A (D v - c • v))
  change inner ℝ ((D - c • I).adjoint (A (D v - c • v))) v =
    inner ℝ (A (D v - c • v)) (D v - c • v) at he
  rw [he, real_inner_comm (D v - c • v), inner_sub_left, real_inner_smul_left]
  ring

/-- For the two weight-dependent tangent models, the D-gap gradient model
is positive definite when the common constraint Hessian is positive semidefinite
and the field Jacobian is coercive. -/
theorem sub_regularizedGradientNewtonModel_isSymmetricCoercive_of_tangent
    (ha : 0 < a) (hab : a < b) (hH : H.IsPositive)
    (hD : (D : E →ₗ[ℝ] E).IsCoercive)
    (hA : IsTangentProjectionModel H S a A) (hB : IsTangentProjectionModel H S b B)
    (hAp : A.IsPositive) (hBp : B.IsPositive) :
    ((regularizedGradientNewtonModel a D A - regularizedGradientNewtonModel b D B :
      E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  have hb := ha.trans hab
  refine ⟨(regularizedGradientNewtonModel_isSymmetric ha hAp).sub
    (regularizedGradientNewtonModel_isSymmetric hb hBp),
    (LinearMap.isCoercive_iff_forall_pos _).mpr ?_⟩
  intro v hv
  let p := S.starProjection v
  let h := D v + H p
  let z (c : ℝ) (C : E →L[ℝ] E) := c⁻¹ • C (D v - c • v) + p
  let u := z a A
  let w := z b B
  have hp : p ∈ S := S.starProjection_apply_mem v
  have hpInner {q : E} (hq : q ∈ S) : inner ℝ v q = inner ℝ p q := by
    have he := S.starProjection_inner_eq_zero v q hq
    change inner ℝ (v - p) q = 0 at he
    rwa [inner_sub_left, sub_eq_zero] at he
  have hpNorm : ‖v‖ ^ 2 - ‖p‖ ^ 2 = ‖v - p‖ ^ 2 := by
    rw [norm_sub_sq_real, hpInner hp, real_inner_self_eq_norm_sq]
    ring
  have hzMem (c : ℝ) (C : E →L[ℝ] E) (hC : IsTangentProjectionModel H S c C) :
      z c C ∈ S :=
    S.add_mem (S.smul_mem _ (hC.mem_tangent _)) hp
  have hzWeak (c : ℝ) (hc : 0 < c) (C : E →L[ℝ] E)
      (hC : IsTangentProjectionModel H S c C) {q : E} (hq : q ∈ S) :
      c * inner ℝ (z c C) q + inner ℝ (H (z c C)) q = inner ℝ h q := by
    have he := tangentProjection_scaledEquation hc hC (D v - c • v) hq
    simp only [inner_sub_left, real_inner_smul_left, hpInner hq] at he
    simp only [z, h, map_add, inner_add_left, real_inner_smul_left, mul_add]
    linarith only [he]
  have hu := hzMem a A hA
  have hw := hzMem b B hB
  have huw := S.sub_mem hu hw
  have huWeak {q : E} (hq : q ∈ S) : a * inner ℝ u q + inner ℝ (H u) q = inner ℝ h q :=
    hzWeak a ha A hA hq
  have hwWeak {q : E} (hq : q ∈ S) : b * inner ℝ w q + inner ℝ (H w) q = inner ℝ h q :=
    hzWeak b hb B hB hq
  have hPair (c : ℝ) (q : E) (hq : q ∈ S)
      (hWeak : c * inner ℝ q p + inner ℝ (H q) p = inner ℝ h p) :
      inner ℝ (D v - c • v) (q - p) =
        inner ℝ h q - 2 * inner ℝ h p + c * ‖p‖ ^ 2 + inner ℝ (H p) p := by
    have hS₁ : inner ℝ (H q) p = inner ℝ (H p) q :=
      (hH.isSymmetric q p).trans (real_inner_comm _ _)
    rw [hS₁, real_inner_comm p q] at hWeak
    simp only [h, inner_add_left] at hWeak ⊢
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, hpInner hq, hpInner hp, real_inner_self_eq_norm_sq]
    linarith only [hWeak]
  have hQa : inner ℝ (D v - a • v) (a⁻¹ • A (D v - a • v)) =
      inner ℝ h u - 2 * inner ℝ h p + a * ‖p‖ ^ 2 + inner ℝ (H p) p := by
    have he := hPair a u hu (huWeak hp)
    simpa only [u, z, add_sub_cancel_right] using he
  have hQb : inner ℝ (D v - b • v) (b⁻¹ • B (D v - b • v)) =
      inner ℝ h w - 2 * inner ℝ h p + b * ‖p‖ ^ 2 + inner ℝ (H p) p := by
    have he := hPair b w hw (hwWeak hp)
    simpa only [w, z, add_sub_cancel_right] using he
  have hquad :
      inner ℝ (regularizedGradientNewtonModel a D A v - regularizedGradientNewtonModel b D B v)
        v = (b - a) * ‖v - p‖ ^ 2 + inner ℝ h (u - w) := by
    rw [inner_sub_left, tangentModel_quadratic ha, tangentModel_quadratic hb, hQa, hQb,
      ← hpNorm, inner_sub_right]
    ring
  have hsym₁ : inner ℝ (H w) (u - w) = inner ℝ (H (u - w)) w :=
    (hH.isSymmetric w (u - w)).trans (real_inner_comm _ _)
  have he :
      inner ℝ h (u - w) = (b - a) * ‖w‖ ^ 2 +
        (a * ‖u - w‖ ^ 2 + inner ℝ (H (u - w)) (u - w)) := by
    have he₁ := huWeak (q := u - w) huw
    have he₂ := huWeak (q := w) hw
    have he₃ := hwWeak (q := w) hw
    rw [real_inner_self_eq_norm_sq] at he₃
    have he₄ : a * inner ℝ w (u - w) + inner ℝ (H w) (u - w) = (b - a) * ‖w‖ ^ 2 := by
      rw [hsym₁, real_inner_comm (u - w), map_sub, inner_sub_left, inner_sub_left,
        real_inner_self_eq_norm_sq]
      linarith only [he₂, he₃]
    rw [← he₁, ← he₄, ← real_inner_self_eq_norm_sq (u - w)]
    simp only [map_sub, inner_sub_left]
    ring
  have hweakPos : 0 ≤ a * ‖u - w‖ ^ 2 + inner ℝ (H (u - w)) (u - w) :=
    add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (hH.re_inner_nonneg_left _)
  have hstrict : 0 < ‖v - p‖ ^ 2 + ‖w‖ ^ 2 := by
    by_contra! hn
    have h₁ : ‖v - p‖ = 0 := by nlinarith [sq_nonneg ‖w‖]
    have h₂ : ‖w‖ = 0 := by nlinarith [sq_nonneg ‖v - p‖]
    have hvp : v = p := sub_eq_zero.mp (norm_eq_zero.mp h₁)
    have hw₀ : w = 0 := norm_eq_zero.mp h₂
    have hc := hwWeak (show v ∈ S from hvp ▸ hp)
    rw [hw₀, map_zero, inner_zero_left, mul_zero, add_zero] at hc
    have he' : 0 < inner ℝ h v := by
      change 0 < inner ℝ (D v + H p) v
      rw [inner_add_left, ← hvp]
      exact add_pos_of_pos_of_nonneg (hD.inner_self_pos hv) (hH.re_inner_nonneg_left _)
    exact he'.ne' hc.symm
  change 0 < inner ℝ
    (regularizedGradientNewtonModel a D A v - regularizedGradientNewtonModel b D B v) v
  rw [hquad, he]
  nlinarith only [mul_pos (sub_pos.mpr hab) hstrict, hweakPos]

end DGap
