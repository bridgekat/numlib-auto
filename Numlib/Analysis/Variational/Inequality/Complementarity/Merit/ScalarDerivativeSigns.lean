/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke

/-!
# Closed convex bounds on scalar residual derivatives
-/

open Filter Set Topology

namespace Complementarity

local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- A scalar residual with zero slope along the positive first axis and
strictly positive outward slope along the negative first axis is not
differentiable at the origin. -/
theorem not_differentiableAt_zero_of_scalar_axis_slopes {ψ : Pair → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ t : ℝ, 0 ≤ t → ψ (t, 0) = 0)
    (hneg : ∀ t : ℝ, 0 ≤ t → ψ (-t, 0) = c * t) :
    ¬ DifferentiableAt ℝ ψ 0 := by
  let d : Pair := (1, 0)
  have h₁ (t : ℝ) (ht : 0 ≤ t) : ψ (0 + t • d) = 0 := by
    simpa [d, smul_eq_mul] using hpos t ht
  have h₂ (t : ℝ) (ht : 0 ≤ t) : ψ (0 + t • (-d)) = c * t := by
    simpa [d, smul_eq_mul] using hneg t ht
  have hA : HasRightLineDerivAt ψ 0 0 d :=
    (hasDerivWithinAt_const 0 (Ici 0) 0).congr (fun t ht ↦ h₁ t ht) (h₁ 0 le_rfl)
  have hB : HasRightLineDerivAt ψ c 0 (-d) := by
    have hD : HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).hasDerivWithinAt (s := Ici 0)
    exact hD.congr (fun t ht ↦ h₂ t ht) (by simpa using h₂ 0 le_rfl)
  intro h
  have hf := h.hasFDerivAt
  have hA' := (hf.hasRightLineDerivAt d).bouligandDerivative_eq.symm.trans hA.bouligandDerivative_eq
  have hB' := (hf.hasRightLineDerivAt (-d)).bouligandDerivative_eq.symm.trans
    hB.bouligandDerivative_eq
  rw [map_neg, hA', neg_zero] at hB'
  exact hc.ne' hB'.symm

/-- Coefficient upper bounds by zero and a uniform upper bound on the sum
pass from classical derivatives to Clarke derivatives. -/
theorem clarkeJacobianWithin_nonpos_coefficients_of_fderiv {ψ : Pair → ℝ} {U : Set Pair}
    {p : Pair} {κ : ℝ}
    (h : ∀ x ∈ U, DifferentiableAt ℝ ψ x →
      fderiv ℝ ψ x (1, 0) ≤ 0 ∧ fderiv ℝ ψ x (0, 1) ≤ 0 ∧
        fderiv ℝ ψ x (1, 0) + fderiv ℝ ψ x (0, 1) ≤ κ)
    {J : Row} (hJ : J ∈ clarkeJacobianWithin ψ U p) :
    J (1, 0) ≤ 0 ∧ J (0, 1) ≤ 0 ∧ J (1, 0) + J (0, 1) ≤ κ := by
  let A := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Pair)
  let B := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Pair)
  let S : Set Row := {J | A J ≤ 0} ∩ {J | B J ≤ 0} ∩ {J | (A + B) J ≤ κ}
  have hC : Convex ℝ S := (convex_halfSpace_le A.toLinearMap.isLinear _).inter
    (convex_halfSpace_le B.toLinearMap.isLinear _) |>.inter
      (convex_halfSpace_le (A + B).toLinearMap.isLinear _)
  have hClosed : IsClosed S := ((isClosed_le A.continuous continuous_const).inter
    (isClosed_le B.continuous continuous_const)).inter
      (isClosed_le (A + B).continuous continuous_const)
  have hSub : limitingJacobianWithin ψ U p ⊆ S := by
    rintro D ⟨x, hx, _, hD⟩
    apply hClosed.mem_of_tendsto hD
    exact Eventually.of_forall fun k ↦ by
      obtain ⟨ha, hb, hab⟩ := h (x k) (hx k).1 (hx k).2
      exact ⟨⟨ha, hb⟩, hab⟩
  obtain ⟨⟨ha, hb⟩, hab⟩ := convexHull_min hSub hC hJ
  exact ⟨ha, hb, hab⟩

end Complementarity
