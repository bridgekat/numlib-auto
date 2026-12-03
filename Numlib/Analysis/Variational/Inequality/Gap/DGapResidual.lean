/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGap
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Comparison of the D-gap with scaled natural residuals
-/

open Set

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E} {a b : ℝ} {x : E}

/-- The identity is the symmetric coercive operator for the usual metric. -/
theorem isSymmetricCoercive_id : (LinearMap.id : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  exact ⟨fun _ _ => rfl, 1, zero_lt_one, fun x => by simp⟩

variable [FiniteDimensional ℝ E] (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)

/-- In the usual metric the regularized maximizer is the orthogonal projection
of the scaled VI step. -/
theorem point_eq_bestApprox {c : ℝ} (hc : 0 < c) (F : E → E) (x : E) :
    point hne hcl hcv isSymmetricCoercive_id.isCoercive hc F x =
      bestApprox K (x - c⁻¹ • F x) := by
  let y := point hne hcl hcv isSymmetricCoercive_id.isCoercive hc F x
  obtain ⟨hy, hv⟩ := point_spec hne hcl hcv isSymmetricCoercive_id.isCoercive hc F x
  apply ((bestApprox_eq_iff hne hcl hcv).mpr ⟨hy, fun z hz => ?_⟩).symm
  have h := hv z hz
  change 0 ≤ inner ℝ (F x + c • (y - x)) (z - y) at h
  have hm := mul_nonneg (inv_nonneg.mpr hc.le) h
  rw [inner_add_left, real_inner_smul_left, mul_add, ← mul_assoc c⁻¹ c,
    inv_mul_cancel₀ hc.ne', one_mul, inner_sub_left] at hm
  change inner ℝ (x - c⁻¹ • F x - y) (z - y) ≤ 0
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
  linarith only [hm]

/-- The norm of the natural residual for the field rescaled by the inverse weight. -/
noncomputable def residualNorm (K : Set E) (F : E → E) (c : ℝ) (x : E) : ℝ :=
  ‖variationalInequalityNaturalMap K (fun z => c⁻¹ • F z) x‖

/-- The scaled natural residual is the displacement to the maximizing point
of the corresponding regularized gap. -/
theorem residualNorm_eq_norm_sub_point {c : ℝ} (hc : 0 < c) (F : E → E) (x : E) :
    residualNorm K F c x = ‖x - point hne hcl hcv isSymmetricCoercive_id.isCoercive hc F x‖ := by
  rw [point_eq_bestApprox hne hcl hcv hc]
  rfl

private theorem inner_pairing_between (ha : 0 < a) (hb : 0 < b) (F : E → E) (x : E) :
    let u := x - point hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
    let v := x - point hne hcl hcv isSymmetricCoercive_id.isCoercive hb F x
    a * inner ℝ u (u - v) ≤ inner ℝ (F x) (u - v) ∧
      inner ℝ (F x) (u - v) ≤ b * inner ℝ v (u - v) := by
  let yₐ := point hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
  let yᵦ := point hne hcl hcv isSymmetricCoercive_id.isCoercive hb F x
  let u := x - yₐ
  let v := x - yᵦ
  change a * inner ℝ u (u - v) ≤ inner ℝ (F x) (u - v) ∧
    inner ℝ (F x) (u - v) ≤ b * inner ℝ v (u - v)
  obtain ⟨haK, haVI⟩ := point_spec hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
  obtain ⟨hbK, hbVI⟩ := point_spec hne hcl hcv isSymmetricCoercive_id.isCoercive hb F x
  have hₐ := haVI yᵦ hbK
  have hᵦ := hbVI yₐ haK
  change 0 ≤ inner ℝ (F x + a • (yₐ - x)) (yᵦ - yₐ) at hₐ
  change 0 ≤ inner ℝ (F x + b • (yᵦ - x)) (yₐ - yᵦ) at hᵦ
  rw [show yᵦ - yₐ = u - v by dsimp [u, v]; abel,
    show yₐ - x = -u from (neg_sub _ _).symm, smul_neg, ← sub_eq_add_neg,
    inner_sub_left, real_inner_smul_left] at hₐ
  rw [show yₐ - yᵦ = -(u - v) by dsimp [u, v]; abel,
    show yᵦ - x = -v from (neg_sub _ _).symm, smul_neg, ← sub_eq_add_neg,
    inner_neg_right, inner_sub_left, real_inner_smul_left] at hᵦ
  exact ⟨sub_nonneg.mp hₐ, sub_nonpos.mp (neg_nonneg.mp hᵦ)⟩

include hne hcl hcv in
/-- The scaled natural residual norm decreases with the weight, and its
product with the weight increases. -/
theorem residualNorm_comparison (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    residualNorm K F b x ≤ residualNorm K F a x ∧
      a * residualNorm K F a x ≤ b * residualNorm K F b x := by
  have hb := ha.trans hab
  let u := x - point hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
  let v := x - point hne hcl hcv isSymmetricCoercive_id.isCoercive hb F x
  rw [residualNorm_eq_norm_sub_point hne hcl hcv ha, residualNorm_eq_norm_sub_point hne hcl hcv hb]
  change ‖v‖ ≤ ‖u‖ ∧ a * ‖u‖ ≤ b * ‖v‖
  have h := inner_pairing_between hne hcl hcv ha hb F x
  have hle : a * inner ℝ u (u - v) ≤ b * inner ℝ v (u - v) := h.1.trans h.2
  rw [inner_sub_right u u v, inner_sub_right v u v, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm u v] at hle
  have hc := mul_le_mul_of_nonneg_left (real_inner_le_norm u v) (show 0 ≤ a + b by positivity)
  have hh : (b * ‖v‖ - a * ‖u‖) * (‖v‖ - ‖u‖) ≤ 0 := by nlinarith only [hle, hc]
  constructor
  · by_contra! hn
    have hm : a * ‖u‖ < b * ‖v‖ :=
      (mul_lt_mul_of_pos_left hn ha).trans_le (mul_le_mul_of_nonneg_right hab.le (norm_nonneg _))
    exact (not_le_of_gt (mul_pos (sub_pos.mpr hm) (sub_pos.mpr hn))) hh
  · by_contra! hn
    have hm : ‖v‖ < ‖u‖ := by
      by_contra! h
      exact (not_le_of_gt hn)
        ((mul_le_mul_of_nonneg_left h ha.le).trans
          (mul_le_mul_of_nonneg_right hab.le (norm_nonneg _)))
    exact (not_le_of_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hn) (sub_neg.mpr hm))) hh

private theorem value_eq_pairing (ha : 0 < a) (hb : 0 < b) (F : E → E) (x : E) :
    let u := x - point hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
    let v := x - point hne hcl hcv isSymmetricCoercive_id.isCoercive hb F x
    value K LinearMap.id F a b x = inner ℝ (F x) (u - v) -
      a / 2 * ‖u‖ ^ 2 + b / 2 * ‖v‖ ^ 2 := by
  let u := x - point hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
  let v := x - point hne hcl hcv isSymmetricCoercive_id.isCoercive hb F x
  change value K LinearMap.id F a b x = inner ℝ (F x) (u - v) -
    a / 2 * ‖u‖ ^ 2 + b / 2 * ‖v‖ ^ 2
  rw [value, RegularizedGap.value_eq_objective_maximizer hne hcl hcv
      (RegularizedGap.isCoercive_smul isSymmetricCoercive_id.isCoercive ha)
      (RegularizedGap.isSymmetric_smul isSymmetricCoercive_id.isSymmetric a),
    RegularizedGap.value_eq_objective_maximizer hne hcl hcv
      (RegularizedGap.isCoercive_smul isSymmetricCoercive_id.isCoercive hb)
      (RegularizedGap.isSymmetric_smul isSymmetricCoercive_id.isSymmetric b)]
  change (inner ℝ (F x) u - (1 / 2 : ℝ) * inner ℝ (a • u) u) -
      (inner ℝ (F x) v - (1 / 2 : ℝ) * inner ℝ (b • v) v) = _
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, inner_sub_right (F x) u v]
  ring

include hne hcl hcv in
/-- The D-gap is comparable to either squared scaled natural residual and
bounds the squared distance to the feasible set. -/
theorem value_residualNorm_bounds (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    let ρₐ := residualNorm K F a x
    let ρᵦ := residualNorm K F b x
    let θ := value K LinearMap.id F a b x
    ((b - a) / 2 * ρᵦ ^ 2 ≤ θ ∧ θ ≤ (b - a) / 2 * ρₐ ^ 2) ∧
    (a * (b - a) / (2 * b) * ρₐ ^ 2 ≤ θ ∧ θ ≤ b * (b - a) / (2 * a) * ρᵦ ^ 2) ∧
    (b - a) / 2 * ‖x - bestApprox K x‖ ^ 2 ≤ θ := by
  have hb := ha.trans hab
  let yₐ := point hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
  let yᵦ := point hne hcl hcv isSymmetricCoercive_id.isCoercive hb F x
  let u := x - yₐ
  let v := x - yᵦ
  let θ := value K LinearMap.id F a b x
  change ((b - a) / 2 * residualNorm K F b x ^ 2 ≤ θ ∧
      θ ≤ (b - a) / 2 * residualNorm K F a x ^ 2) ∧
    (a * (b - a) / (2 * b) * residualNorm K F a x ^ 2 ≤ θ ∧
      θ ≤ b * (b - a) / (2 * a) * residualNorm K F b x ^ 2) ∧
    (b - a) / 2 * ‖x - bestApprox K x‖ ^ 2 ≤ θ
  rw [residualNorm_eq_norm_sub_point hne hcl hcv ha, residualNorm_eq_norm_sub_point hne hcl hcv hb]
  have hbnd : (b - a) / 2 * ‖v‖ ^ 2 ≤ θ ∧ θ ≤ (b - a) / 2 * ‖u‖ ^ 2 := by
    simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq] using
      value_bounds hne hcl hcv isSymmetricCoercive_id.isCoercive
        isSymmetricCoercive_id.isSymmetric ha hb F x
  refine ⟨hbnd, ⟨?_, ?_⟩, ?_⟩
  · change a * (b - a) / (2 * b) * ‖u‖ ^ 2 ≤ θ
    have h := (inner_pairing_between hne hcl hcv ha hb F x).1
    change a * inner ℝ u (u - v) ≤ inner ℝ (F x) (u - v) at h
    rw [inner_sub_right u u v, real_inner_self_eq_norm_sq] at h
    have hc := mul_le_mul_of_nonneg_left (real_inner_le_norm u v) ha.le
    have hθ : θ = inner ℝ (F x) (u - v) - a / 2 * ‖u‖ ^ 2 + b / 2 * ‖v‖ ^ 2 :=
      value_eq_pairing hne hcl hcv ha hb F x
    have hp : 0 ≤ (b * ‖v‖ - a * ‖u‖) ^ 2 / (2 * b) := by positivity
    have he : a / 2 * ‖u‖ ^ 2 - a * ‖u‖ * ‖v‖ + b / 2 * ‖v‖ ^ 2 =
        a * (b - a) / (2 * b) * ‖u‖ ^ 2 + (b * ‖v‖ - a * ‖u‖) ^ 2 / (2 * b) := by
      field_simp
      ring
    nlinarith only [hp, he, h, hc, hθ]
  · change θ ≤ b * (b - a) / (2 * a) * ‖v‖ ^ 2
    have h := (inner_pairing_between hne hcl hcv ha hb F x).2
    change inner ℝ (F x) (u - v) ≤ b * inner ℝ v (u - v) at h
    rw [inner_sub_right v u v, real_inner_self_eq_norm_sq] at h
    have hc := mul_le_mul_of_nonneg_left (real_inner_le_norm v u) hb.le
    have hθ : θ = inner ℝ (F x) (u - v) - a / 2 * ‖u‖ ^ 2 + b / 2 * ‖v‖ ^ 2 :=
      value_eq_pairing hne hcl hcv ha hb F x
    have hp : 0 ≤ (b * ‖v‖ - a * ‖u‖) ^ 2 / (2 * a) := by positivity
    have he : b * ‖v‖ * ‖u‖ - a / 2 * ‖u‖ ^ 2 - b / 2 * ‖v‖ ^ 2 =
        b * (b - a) / (2 * a) * ‖v‖ ^ 2 - (b * ‖v‖ - a * ‖u‖) ^ 2 / (2 * a) := by
      field_simp
      ring
    nlinarith only [hp, he, h, hc, hθ]
  · have hy : yᵦ ∈ K := (point_spec hne hcl hcv isSymmetricCoercive_id.isCoercive hb F x).1
    have hdist := (isBestApprox_bestApprox_of_isClosed hne hcl hcv x).2 yᵦ hy
    have hn : ‖x - bestApprox K x‖ ≤ ‖v‖ := by
      simpa only [dist_eq_norm, norm_sub_rev, v] using hdist
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
      (by linarith)).trans hbnd.1

include hne hcl hcv in
/-- At a feasible point, the regularized gap bounds the squared scaled natural residual. -/
theorem half_mul_residualNorm_sq_le_regularizedValue (ha : 0 < a) (F : E → E) (hx : x ∈ K) :
    a / 2 * residualNorm K F a x ^ 2 ≤ RegularizedGap.value K (a • LinearMap.id) F x := by
  let y := point hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x
  have h := (point_spec hne hcl hcv isSymmetricCoercive_id.isCoercive ha F x).2 x hx
  change 0 ≤ inner ℝ (F x + a • (y - x)) (x - y) at h
  rw [← neg_sub x y, smul_neg, ← sub_eq_add_neg, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  rw [residualNorm_eq_norm_sub_point hne hcl hcv ha,
    RegularizedGap.value_eq_objective_maximizer hne hcl hcv
      (RegularizedGap.isCoercive_smul isSymmetricCoercive_id.isCoercive ha)
      (RegularizedGap.isSymmetric_smul isSymmetricCoercive_id.isSymmetric a)]
  change a / 2 * ‖x - y‖ ^ 2 ≤ RegularizedGap.objective (a • LinearMap.id) F x y
  simp only [RegularizedGap.objective, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith only [h]

end DGap
