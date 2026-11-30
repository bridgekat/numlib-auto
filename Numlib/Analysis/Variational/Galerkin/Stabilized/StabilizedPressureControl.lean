/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Stabilized.StabilizedMixed

/-!
# Mixed stability from pressure control
-/

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

set_option maxHeartbeats 2200000 in
-- The mixed product is evaluated in the sum norm and its dual.
/-- A uniform generalized pressure inf–sup bound and velocity coercivity
give uniform stability of the mixed form with a nonnegative pressure
penalty. The pressure control is the sum of the dual divergence norm and
the square root of the penalty energy. -/
theorem exists_mixed_bStable_of_pressure_control
    {α δ M : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ γ > 0, ∀ {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup P] [NormedSpace ℝ P]
      (a : U →L[ℝ] U →L[ℝ] ℝ) (b : P →L[ℝ] U →L[ℝ] ℝ) (c : P →L[ℝ] P →L[ℝ] ℝ),
      ‖a‖ ≤ M →
      (∀ v, α * ‖v‖ ^ 2 ≤ a v v) →
      (∀ p, 0 ≤ c p p) →
      (∀ p, δ * ‖p‖ ≤ ‖b p‖ + Real.sqrt (c p p)) →
      ∀ z : WithLp 1 (U × P),
        let i := (WithLp.prodContinuousLinearEquiv 1 ℝ U P).toContinuousLinearMap
        γ * ‖z‖ ≤ ‖(stabilizedMixedForm a b c).bilinearComp i i z‖ := by
  let K := 1 + 2 / α + 6 / δ ^ 2 * (2 + M ^ 2 / α)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have h₁ : 0 ≤ 2 / α := by positivity
    have h₂ : 0 ≤ 6 / δ ^ 2 * (2 + M ^ 2 / α) := by positivity
    linarith only [h₁, h₂]
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  intro U P _ _ _ _ a b c ha hb hc hp z
  let i := (WithLp.prodContinuousLinearEquiv 1 ℝ U P).toContinuousLinearMap
  let A := (stabilizedMixedForm a b c).bilinearComp i i
  let r := ‖A z‖
  let u := z.fst
  let p := z.snd
  let s := Real.sqrt (c p p)
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  have hv : 0 ≤ ‖p‖ := norm_nonneg p
  have hr : 0 ≤ r := norm_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsum : ‖z‖ = ‖u‖ + ‖p‖ := WithLp.prod_norm_eq_of_L1 z
  change K⁻¹ * ‖z‖ ≤ r
  rw [inv_mul_eq_div, div_le_iff₀ hK]
  by_cases hbig : ‖z‖ ≤ r
  · exact hbig.trans (le_mul_of_one_le_right hr hK1)
  have hrsq : r ^ 2 ≤ r * ‖z‖ := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hbig) hr
  have energy : α * ‖u‖ ^ 2 + s ^ 2 ≤ r * ‖z‖ := by
    let w : WithLp 1 (U × P) := WithLp.toLp 1 (u, -p)
    have hw : ‖w‖ = ‖z‖ := by
      rw [WithLp.prod_norm_eq_of_L1, hsum]
      change ‖u‖ + ‖-p‖ = _
      rw [norm_neg]
    have hrow : A z w = a u u + c p p := by
      change stabilizedMixedForm a b c (u, p) (u, -p) = _
      rw [stabilizedMixedForm_apply, map_neg, neg_apply, map_neg]
      ring
    have h := (le_abs_self (A z w)).trans ((A z).le_opNorm w)
    rw [hrow, hw] at h
    have hs2 : s ^ 2 = c p p := Real.sq_sqrt (hc p)
    linarith only [h, hb u, hs2]
  have hs2 : s ^ 2 ≤ r * ‖z‖ := by
    linarith only [energy, mul_nonneg hα.le (sq_nonneg ‖u‖)]
  have hu2 : ‖u‖ ^ 2 ≤ r * ‖z‖ / α :=
    (le_div_iff₀ hα).mpr (by nlinarith only [energy, sq_nonneg s])
  have hdiv : ‖b p‖ ≤ r + M * ‖u‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    let w : WithLp 1 (U × P) := WithLp.toLp 1 (v, 0)
    have hw : ‖w‖ = ‖v‖ := by
      rw [WithLp.prod_norm_eq_of_L1]
      change ‖v‖ + ‖(0 : P)‖ = _
      simp
    have hrow : A z w = a u v - b p v := by
      change stabilizedMixedForm a b c (u, p) (v, 0) = _
      simp [stabilizedMixedForm_apply]
    have hm := (A z).le_opNorm w
    rw [hrow, hw] at hm
    calc
      _ = ‖a u v - (a u v - b p v)‖ := congrArg norm (by abel)
      _ ≤ ‖a u v‖ + ‖a u v - b p v‖ := norm_sub_le _ _
      _ ≤ (M * ‖u‖) * ‖v‖ + r * ‖v‖ := add_le_add
        ((a.le_opNorm₂ u v).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hu) (norm_nonneg _))) hm
      _ = _ := by ring
  have hp₀ : δ * ‖p‖ ≤ r + M * ‖u‖ + s := (hp p).trans (add_le_add hdiv le_rfl)
  have hp₁ : (δ * ‖p‖) ^ 2 ≤ 3 * (r ^ 2 + (M * ‖u‖) ^ 2 + s ^ 2) := by
    have hh := pow_le_pow_left₀ (mul_nonneg hδ.le hv) hp₀ 2
    nlinarith only [hh, sq_nonneg (r - M * ‖u‖), sq_nonneg (r - s),
      sq_nonneg (M * ‖u‖ - s)]
  have hp₂ : ‖p‖ ^ 2 ≤ 3 * (r ^ 2 + (M * ‖u‖) ^ 2 + s ^ 2) / δ ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
    nlinarith only [hp₁]
  have hq2 : ‖p‖ ^ 2 ≤ (3 / δ ^ 2 * (2 + M ^ 2 / α)) * (r * ‖z‖) := by
    refine hp₂.trans ?_
    have hx := mul_le_mul_of_nonneg_left hu2 (sq_nonneg M)
    rw [mul_pow]
    have htotal : r ^ 2 + M ^ 2 * ‖u‖ ^ 2 + s ^ 2 ≤
        (2 + M ^ 2 / α) * (r * ‖z‖) := by
      have he : M ^ 2 * (r * ‖z‖ / α) = (M ^ 2 / α) * (r * ‖z‖) := by ring
      rw [he] at hx
      nlinarith only [hrsq, hs2, hx]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htotal (by norm_num))
      (sq_nonneg δ)).trans_eq (by ring)
  have hz2 : ‖z‖ ^ 2 ≤ K * (r * ‖z‖) := by
    have hsq : ‖z‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖p‖ ^ 2 := by
      rw [hsum]
      nlinarith only [sq_nonneg (‖u‖ - ‖p‖)]
    have hu' : ‖u‖ ^ 2 ≤ (1 / α) * (r * ‖z‖) := hu2.trans_eq (by ring)
    refine hsq.trans ?_
    calc
      _ ≤ 2 * ((1 / α) * (r * ‖z‖)) + 2 * ((3 / δ ^ 2 * (2 + M ^ 2 / α)) * (r * ‖z‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left hu' (by norm_num))
          (mul_le_mul_of_nonneg_left hq2 (by norm_num))
      _ = (K - 1) * (r * ‖z‖) := by dsimp only [K]; ring
      _ ≤ K * (r * ‖z‖) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (mul_nonneg hr (norm_nonneg _))
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  calc
    ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := by ring
    _ ≤ K * (r * ‖z‖) := hz2
    _ = r * K * ‖z‖ := by ring

end
end NonlinearGalerkin
