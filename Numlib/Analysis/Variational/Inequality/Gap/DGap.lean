/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.Derivative

/-!
# The difference of regularized gap functions

The D-gap is an unconstrained merit function: control of one projected step
gives a zero-set characterization throughout the ambient space.
-/

open Set

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K U : Set E} {A : E →ₗ[ℝ] E} {F : E → E} {a b : ℝ} {x : E}

/-- The difference of two regularized gaps in the same metric. -/
noncomputable def value (K : Set E) (A : E →ₗ[ℝ] E) (F : E → E) (a b : ℝ) (x : E) : ℝ :=
  RegularizedGap.value K (a • A) F x - RegularizedGap.value K (b • A) F x

/-- Combining the two comparisons of a pair of weighted VI steps bounds the
pairing of their displacement with the field. -/
theorem scaled_pairing_bound {v u w x : E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : inner ℝ (v + a • A (u - x)) (u - w) ≤ 0)
    (hw : 0 ≤ inner ℝ (v + b • A (w - x)) (u - w)) :
    (b - a) * inner ℝ v (u - w) + (a * b) * inner ℝ (A (u - w)) (u - w) ≤ 0 := by
  have he : inner ℝ (A (u - w)) (u - w) =
      inner ℝ (A (u - x)) (u - w) - inner ℝ (A (w - x)) (u - w) := by
    rw [← inner_sub_left, ← map_sub, sub_sub_sub_cancel_right]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hb hu
  have h₂ := mul_nonneg ha hw
  rw [inner_add_left, real_inner_smul_left] at h₁ h₂
  rw [he]
  nlinarith only [h₁, h₂]

variable [FiniteDimensional ℝ E]
  (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
  (hA : A.IsCoercive) (hS : A.IsSymmetric)

/-- The maximizing point of the regularized gap with weight `c`. -/
noncomputable abbrev point {c : ℝ} (hc : 0 < c) (F : E → E) (x : E) : E :=
  RegularizedGap.maximizer hne hcl hcv (RegularizedGap.isCoercive_smul hA hc) F x

/-- The maximizing point satisfies the VI of the regularized objective. -/
theorem point_spec {c : ℝ} (hc : 0 < c) (F : E → E) (x : E) :
    let y := point hne hcl hcv hA hc F x
    y ∈ K ∧ ∀ z ∈ K, 0 ≤ inner ℝ (F x + c • A (y - x)) (z - y) :=
  RegularizedGap.maximizer_spec hne hcl hcv (RegularizedGap.isCoercive_smul hA hc) F x

include hS in
/-- The smaller-weight and larger-weight maximizing points bound the D-gap
through their quadratic distances from the trial point. -/
theorem value_bounds (ha : 0 < a) (hb : 0 < b) (F : E → E) (x : E) :
    let yₐ := point hne hcl hcv hA ha F x
    let yᵦ := point hne hcl hcv hA hb F x
    (b - a) / 2 * inner ℝ (A (x - yᵦ)) (x - yᵦ) ≤ value K A F a b x ∧
      value K A F a b x ≤ (b - a) / 2 * inner ℝ (A (x - yₐ)) (x - yₐ) := by
  let hₐ := RegularizedGap.isCoercive_smul hA ha
  let hᵦ := RegularizedGap.isCoercive_smul hA hb
  let hsₐ := RegularizedGap.isSymmetric_smul hS a
  let hsᵦ := RegularizedGap.isSymmetric_smul hS b
  let yₐ := point hne hcl hcv hA ha F x
  let yᵦ := point hne hcl hcv hA hb F x
  have haK : yₐ ∈ K := (point_spec hne hcl hcv hA ha F x).1
  have hbK : yᵦ ∈ K := (point_spec hne hcl hcv hA hb F x).1
  have h₁ := RegularizedGap.objective_le_value hne hcl hcv hₐ hsₐ F x hbK
  have h₂ := RegularizedGap.objective_le_value hne hcl hcv hᵦ hsᵦ F x haK
  have hva : RegularizedGap.value K (a • A) F x = RegularizedGap.objective (a • A) F x yₐ :=
    RegularizedGap.value_eq_objective_maximizer hne hcl hcv hₐ hsₐ F x
  have hvb : RegularizedGap.value K (b • A) F x = RegularizedGap.objective (b • A) F x yᵦ :=
    RegularizedGap.value_eq_objective_maximizer hne hcl hcv hᵦ hsᵦ F x
  change _ ≤ _ ∧ _ ≤ _
  unfold value
  simp only [RegularizedGap.objective, LinearMap.smul_apply, real_inner_smul_left] at *
  exact ⟨by linarith only [h₁, hvb], by linarith only [h₂, hva]⟩

include hne hcl hcv hA hS in
/-- The D-gap is nonnegative at every point of the ambient space. -/
theorem value_nonneg (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    0 ≤ value K A F a b x := by
  let y := point hne hcl hcv hA (ha.trans hab) F x
  have hq : 0 ≤ inner ℝ (A (x - y)) (x - y) := by
    obtain ⟨m, hm, hbound⟩ := hA
    exact (mul_nonneg hm.le (sq_nonneg _)).trans (hbound _)
  exact (mul_nonneg (by linarith) hq).trans
    (value_bounds hne hcl hcv hA hS ha (ha.trans hab) F x).1

include hne hcl hcv hA hS in
/-- The zeros of the D-gap coincide with the VI solutions. -/
theorem value_eq_zero_iff (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    value K A F a b x = 0 ↔ IsVariationalInequalitySolution F 0 0 K x := by
  have hb := ha.trans hab
  let y := point hne hcl hcv hA hb F x
  let hₐ := RegularizedGap.isCoercive_smul hA ha
  let hᵦ := RegularizedGap.isCoercive_smul hA hb
  constructor
  · intro hz
    have he : y = x := by
      by_contra hne'
      have hpos : 0 < inner ℝ (A (x - y)) (x - y) :=
        hA.inner_self_pos (sub_ne_zero.mpr (Ne.symm hne'))
      have hlt : 0 < (b - a) / 2 * inner ℝ (A (x - y)) (x - y) :=
        mul_pos (by linarith) hpos
      have hh := hlt.trans_le (value_bounds hne hcl hcv hA hS ha hb F x).1
      exact hh.ne' hz
    exact (RegularizedGap.maximizer_eq_self_iff hne hcl hcv hᵦ F x).mp he
  · intro hx
    have h₁ := ((RegularizedGap.value_eq_zero_iff hne hcl hcv hₐ
      (RegularizedGap.isSymmetric_smul hS a) F x).mpr hx).2
    have h₂ := ((RegularizedGap.value_eq_zero_iff hne hcl hcv hᵦ
      (RegularizedGap.isSymmetric_smul hS b) F x).mpr hx).2
    rw [value, h₁, h₂, sub_self]

include hne hcl hcv hA hS

/-- The D-gap inherits continuity of the field. -/
theorem continuousOn_value (ha : 0 < a) (hb : 0 < b) (hF : ContinuousOn F U) :
    ContinuousOn (value K A F a b) U :=
  (RegularizedGap.continuousOn_value hne hcl hcv (RegularizedGap.isCoercive_smul hA ha)
      (RegularizedGap.isSymmetric_smul hS a) hF).sub
    (RegularizedGap.continuousOn_value hne hcl hcv (RegularizedGap.isCoercive_smul hA hb)
      (RegularizedGap.isSymmetric_smul hS b) hF)

/-- The D-gap inherits continuous differentiability of the field. -/
theorem contDiffOn_value (ha : 0 < a) (hb : 0 < b) (hF : ContDiffOn ℝ 1 F U) :
    ContDiffOn ℝ 1 (value K A F a b) U :=
  (RegularizedGap.contDiffOn_value hne hcl hcv (RegularizedGap.isCoercive_smul hA ha)
      (RegularizedGap.isSymmetric_smul hS a) hF).sub
    (RegularizedGap.contDiffOn_value hne hcl hcv (RegularizedGap.isCoercive_smul hA hb)
      (RegularizedGap.isSymmetric_smul hS b) hF)

/-- The D-gap gradient is the difference of the regularized gap gradients. -/
theorem hasGradientAt_value (ha : 0 < a) (hb : 0 < b) {D : E →L[ℝ] E}
    (hF : HasFDerivAt F D x) :
    let yₐ := point hne hcl hcv hA ha F x
    let yᵦ := point hne hcl hcv hA hb F x
    HasGradientAt (value K A F a b)
      (D.adjoint (yᵦ - yₐ) + a • A (yₐ - x) - b • A (yᵦ - x)) x := by
  let yₐ := point hne hcl hcv hA ha F x
  let yᵦ := point hne hcl hcv hA hb F x
  have hₐ := RegularizedGap.hasGradientAt_value hne hcl hcv (RegularizedGap.isCoercive_smul hA ha)
    (RegularizedGap.isSymmetric_smul hS a) hF
  have hᵦ := RegularizedGap.hasGradientAt_value hne hcl hcv (RegularizedGap.isCoercive_smul hA hb)
    (RegularizedGap.isSymmetric_smul hS b) hF
  have he : (F x + D.adjoint (x - yₐ) - a • A (x - yₐ)) -
      (F x + D.adjoint (x - yᵦ) - b • A (x - yᵦ)) =
      D.adjoint (yᵦ - yₐ) + a • A (yₐ - x) - b • A (yᵦ - x) := by
    simp only [map_sub, smul_sub]
    abel
  change HasGradientAt (value K A F a b)
    (D.adjoint (yᵦ - yₐ) + a • A (yₐ - x) - b • A (yᵦ - x)) x
  rw [← he, hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_iff_hasFDerivAt.mp hₐ).sub (hasGradientAt_iff_hasFDerivAt.mp hᵦ)

end DGap
