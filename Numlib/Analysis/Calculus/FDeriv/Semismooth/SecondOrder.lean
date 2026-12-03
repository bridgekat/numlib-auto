/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Clarke

/-!
# The generalized Hessian expansion of an SC¹ function
-/

open Asymptotics Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {a : E} {U : Set E}

/-- An SC¹ function is continuously differentiable near the base point and
has a semismooth derivative there. The derivative takes values in the continuous dual. -/
def IsSemismoothDifferentiableAt (f : E → ℝ) (a : E) : Prop :=
  ContDiffAt ℝ 1 f a ∧ IsSemismoothAt (fderiv ℝ f) a

/-- An SC¹ function has a quadratic expansion using the Bouligand
derivative of its gradient at the base point. -/
theorem IsSemismoothDifferentiableAt.eventually_secondOrder_bouligand_le
    (h : IsSemismoothDifferentiableAt f a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a,
      ‖f x - f a - fderiv ℝ f a (x - a) -
        (bouligandDerivative (fderiv ℝ f) a (x - a) (x - a)) / 2‖ ≤ ε * ‖x - a‖ ^ 2 := by
  let F := fderiv ℝ f
  let D := bouligandDerivative F a
  have hB := h.2.1.self_of_nhds.hasBouligandDerivativeAt
  have hsmall := hB.isLittleO_error.bound hε
  have hDiff : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x :=
    (h.1.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hDiff.and hsmall)
  filter_upwards [ball_mem_nhds a hr] with x hx
  let d := x - a
  let path (t : ℝ) := a + t • d
  have hPath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ ball a r := by
    change dist (a + t • d) a < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa only [mem_ball, dist_eq_norm] using hx)
  let q (t : ℝ) := f (path t) - f a - t * F a d - t ^ 2 / 2 * D d d
  let q' (t : ℝ) := F (path t) d - F a d - t * D d d
  have hq' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt q (q' t) t := by
    have hp : HasDerivAt path d t := by
      simpa only [path, id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add a
    have hf := (hball (path t) (hPath t ht)).1.hasFDerivAt.comp_hasDerivAt t hp
    have hLin : HasDerivAt (fun s : ℝ ↦ s * F a d) (F a d) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (F a d)
    have hSq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * D d d) (t * D d d) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).mul_const (D d d) using 1
      norm_num
    exact ((hf.sub_const (f a)).sub hLin).sub hSq
  have hq : ContinuousOn q (Icc 0 1) := fun t ht ↦ (hq' t ht).continuousAt.continuousWithinAt
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖q' t‖ ≤ ε * ‖d‖ ^ 2 := by
    obtain ⟨_, hb'⟩ := hball (path t) (hPath t (Ico_subset_Icc_self ht))
    have he : path t - a = t • d := add_sub_cancel_left _ _
    rw [he, hB.map_nonneg_smul ht.1, norm_smul, Real.norm_of_nonneg ht.1] at hb'
    let A := F (path t) - F a - t • D d
    have hA : ‖A‖ ≤ ε * (t * ‖d‖) := hb'
    have eqA : q' t = A d := by simp [q', A, smul_eq_mul]
    rw [eqA]
    have htd : t * ‖d‖ ≤ ‖d‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (Ico_subset_Icc_self ht).2
    rw [pow_two, ← mul_assoc]
    exact (A.le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hA.trans (mul_le_mul_of_nonneg_left htd hε.le)) (norm_nonneg _))
  have hm := norm_image_sub_le_of_norm_deriv_right_le_segment hq
    (fun t ht ↦ (hq' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hb 1
    (right_mem_Icc.mpr zero_le_one)
  simpa only [q, F, D, path, d, one_smul, zero_smul, add_zero, add_sub_cancel, one_mul,
    one_pow, one_div_mul_eq_div, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul,
    sub_self, sub_zero, mul_one] using hm

/-- An SC¹ function has a second-order expansion with every generalized
Hessian at the endpoint. -/
theorem IsSemismoothDifferentiableAt.eventually_secondOrder_clarke_le
    (h : IsSemismoothDifferentiableAt f a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ∀ A ∈ clarkeJacobianWithin (fderiv ℝ f) U x,
      ‖f x - f a - fderiv ℝ f a (x - a) - (A (x - a) (x - a)) / 2‖ ≤ ε * ‖x - a‖ ^ 2 := by
  have hDir := eventually_norm_sub_clarke_apply_le (k := 0) (U := U) h.2.1.self_of_nhds
    (by simpa only [zero_add, pow_one] using h.2.2.bound hε)
  filter_upwards [h.eventually_secondOrder_bouligand_le (half_pos hε), hDir] with x hx hJac A hA
  let d := x - a
  let B := bouligandDerivative (fderiv ℝ f) a d
  let M := f x - f a - fderiv ℝ f a d
  have he : M - A d d / 2 = (M - B d / 2) - (A d - B) d / 2 := by
    rw [sub_apply]
    ring
  change ‖M - A d d / 2‖ ≤ ε * ‖d‖ ^ 2
  rw [he]
  have hsub : ‖(A d - B) d / 2‖ ≤ ε / 2 * ‖d‖ ^ 2 := by
    rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hp : ‖(A d - B) d‖ ≤ ε * ‖d‖ * ‖d‖ :=
      ((A d - B).le_opNorm d).trans
        (mul_le_mul_of_nonneg_right (by simpa only [zero_add, pow_one] using hJac A hA)
          (norm_nonneg _))
    linarith only [hp, show ε / 2 * ‖d‖ ^ 2 * 2 = ε * ‖d‖ * ‖d‖ by ring]
  exact (norm_sub_le _ _).trans ((add_le_add hx hsub).trans_eq (by ring))
