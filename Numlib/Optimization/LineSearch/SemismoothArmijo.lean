/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.SecondOrder
import Numlib.Nonlinear.Newton.DirectionRates

/-!
# Full Armijo steps for SC¹ functions
-/

open Filter Set Topology Newton
open scoped NNReal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {a : E} {x d : ℕ → E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem eventually_trial_le (hd : SuperlinearDirections x d a)
    (hne : ∀ k, x k ≠ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖(x k + d k) - a‖ ≤ ε * ‖x k - a‖ := by
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with k hk
  exact ((div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k)))).mp hk).le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem eventually_direction_twoSided (hd : SuperlinearDirections x d a)
    (hne : ∀ k, x k ≠ a) :
    ∀ᶠ k in atTop, ‖d k‖ ≤ 2 * ‖x k - a‖ ∧ ‖x k - a‖ ≤ 2 * ‖d k‖ := by
  filter_upwards [eventually_trial_le hd hne (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk
  have hd' := norm_sub_le ((x k + d k) - a) (x k - a)
  rw [show ((x k + d k) - a) - (x k - a) = d k by abel] at hd'
  have he := norm_sub_le ((x k + d k) - a) (d k)
  rw [show ((x k + d k) - a) - d k = x k - a by abel] at he
  constructor <;> linarith only [norm_nonneg (x k - a), hk, hd', he]

omit [FiniteDimensional ℝ E] in
private theorem exists_norm_bouligand_le (h : IsSemismoothDifferentiableAt f a) :
    ∃ K : NNReal, ∀ e : E, ‖bouligandDerivative (fderiv ℝ f) a e‖ ≤ (K : ℝ) * ‖e‖ := by
  have hD := h.2.1.self_of_nhds.hasBouligandDerivativeAt
  obtain ⟨K, U, hU, hL⟩ := hD.1
  refine ⟨K, fun e ↦ ?_⟩
  have hz : bouligandDerivative (fderiv ℝ f) a 0 = 0 := by
    simpa using hD.map_nonneg_smul (a := 0) le_rfl (0 : E)
  simpa only [dist_eq_norm, hz, sub_zero] using (hD.lipschitzWith hU hL).dist_le_mul e 0

/-- The trial direction pairing differs from the negative radial
Bouligand quadratic by a negligible second-order error. -/
theorem IsSemismoothDifferentiableAt.eventually_trial_derivative_le
    (h : IsSemismoothDifferentiableAt f a) (hstat : fderiv ℝ f a = 0)
    (hx : Tendsto x atTop (𝓝 a)) (hd : SuperlinearDirections x d a)
    (hne : ∀ k, x k ≠ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      ‖fderiv ℝ f (x k) (d k) + bouligandDerivative (fderiv ℝ f) a (x k - a) (x k - a)‖ ≤
        ε * ‖x k - a‖ ^ 2 := by
  let F := fderiv ℝ f
  let D := bouligandDerivative F a
  obtain ⟨K, hK⟩ := exists_norm_bouligand_le h
  let δ := ε / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hF := h.2.1.self_of_nhds.hasBouligandDerivativeAt.isLittleO_error.bound
    (show 0 < ε / 4 by positivity)
  have hδK : (K : ℝ) * δ ≤ ε / 2 := by
    dsimp only [δ]
    have hh : (K : ℝ) * (ε / (2 * ((K : ℝ) + 1))) ≤
        ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
        (div_nonneg hε.le (by positivity))
    have hscale : ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1))) = ε / 2 := by
      field_simp
    exact hh.trans_eq hscale
  filter_upwards [hx.eventually hF, eventually_trial_le hd hne hδ,
    eventually_direction_twoSided hd hne] with k hk ht hd'
  let e := x k - a
  let w := x k + d k - a
  have hR : ‖F (x k) - D e‖ ≤ ε / 4 * ‖e‖ := by simpa only [F, D, e, hstat, sub_zero] using hk
  change ‖F (x k) (d k) + D e e‖ ≤ ε * ‖e‖ ^ 2
  have heq : F (x k) (d k) + D e e = (F (x k) - D e) (d k) + D e w := by
    rw [sub_apply, show w = d k + e by dsimp [w, e]; abel, map_add]
    abel
  rw [heq]
  have h₁ : ‖(F (x k) - D e) (d k)‖ ≤ (ε / 4 * ‖e‖) * (2 * ‖e‖) :=
    ((F (x k) - D e).le_opNorm _).trans (mul_le_mul hR hd'.1 (norm_nonneg _) (by positivity))
  have h₂ : ‖D e w‖ ≤ ((K : ℝ) * ‖e‖) * (δ * ‖e‖) :=
    (D e).le_opNorm _ |>.trans (mul_le_mul (hK e) ht (norm_nonneg _) (by positivity))
  exact (norm_add_le _ _).trans (by
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_right hδK (sq_nonneg ‖e‖)])

/-- A stationary SC¹ point with quadratic growth gives uniform descent
along superlinear full trial directions. -/
theorem IsSemismoothDifferentiableAt.exists_eventually_quadratic_descent
    (h : IsSemismoothDifferentiableAt f a) (hstat : fderiv ℝ f a = 0)
    (hx : Tendsto x atTop (𝓝 a)) (hd : SuperlinearDirections x d a) (hne : ∀ k, x k ≠ a)
    {c : ℝ} (hc : 0 < c) (hgrow : ∀ᶠ y in 𝓝 a, f a + c * ‖y - a‖ ^ 2 ≤ f y) :
    ∃ ρ > (0 : ℝ), ∀ᶠ k in atTop, fderiv ℝ f (x k) (d k) ≤ -ρ * ‖d k‖ ^ 2 := by
  refine ⟨c / 8, by positivity, ?_⟩
  let F := fderiv ℝ f
  let D := bouligandDerivative F a
  have hT := h.eventually_secondOrder_bouligand_le (show 0 < c / 4 by positivity)
  have hP := h.eventually_trial_derivative_le hstat hx hd hne (show 0 < c / 2 by positivity)
  filter_upwards [hx.eventually hgrow, hx.eventually hT, hP,
    eventually_direction_twoSided hd hne] with k hk hTk hPk hdk
  let e := x k - a
  rw [hstat, zero_apply, sub_zero, Real.norm_eq_abs] at hTk
  have hquad := (le_abs_self _).trans hTk
  have hrad : c * ‖e‖ ^ 2 ≤ D e e := by
    dsimp only [e, D, F]
    nlinarith only [hk, hquad, mul_nonneg hc.le (sq_nonneg ‖x k - a‖)]
  have hslope := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hPk)
  have hsq : ‖d k‖ ^ 2 ≤ (2 * ‖e‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdk.1
  change F (x k) (d k) ≤ -(c / 8) * ‖d k‖ ^ 2
  have hpow := mul_le_mul_of_nonneg_left hsq (show 0 ≤ c / 8 by positivity)
  dsimp only [D, F, e] at hrad ⊢
  nlinarith only [hrad, hslope, hpow]

/-- Quadratic descent and superlinear full trials yield eventual unit
Armijo acceptance for every coefficient below one half. -/
theorem IsSemismoothDifferentiableAt.eventually_full_armijo
    (h : IsSemismoothDifferentiableAt f a) (hstat : fderiv ℝ f a = 0)
    (hx : Tendsto x atTop (𝓝 a)) (hd : SuperlinearDirections x d a) (hne : ∀ k, x k ≠ a)
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : γ < 1 / 2)
    (hdescent : ∀ᶠ k in atTop, fderiv ℝ f (x k) (d k) ≤ -ρ * ‖d k‖ ^ 2) :
    ∀ᶠ k in atTop, f (x k + d k) ≤ f (x k) + γ * fderiv ℝ f (x k) (d k) := by
  let F := fderiv ℝ f
  let D := bouligandDerivative F a
  let ε := (1 / 2 - γ) * ρ
  have hε : 0 < ε := mul_pos (sub_pos.mpr hγ) hρ
  obtain ⟨K, hK⟩ := exists_norm_bouligand_le h
  let C := 1 + (K : ℝ) / 2
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := min 1 (ε / (16 * C))
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hCδ : C * δ ≤ ε / 16 := by
    have hb := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (16 * C))) hC.le
    have heq : C * (ε / (16 * C)) = ε / 16 := by field_simp
    exact hb.trans_eq heq
  have htrial := hd.tendsto_trial hx (Eventually.of_forall hne)
  have hupper : ∀ᶠ z in 𝓝 a, f z ≤ f a + C * ‖z - a‖ ^ 2 := by
    filter_upwards [h.eventually_secondOrder_bouligand_le one_pos] with z hz
    rw [hstat, zero_apply, sub_zero, Real.norm_eq_abs, one_mul] at hz
    have hq := (D (z - a)).le_opNorm (z - a)
    have hcq := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hq)
    have he := hcq.trans (mul_le_mul_of_nonneg_right (hK (z - a)) (norm_nonneg _))
    have hfz := (le_abs_self _).trans hz
    dsimp only [C, D, F] at he ⊢
    nlinarith only [he, hfz]
  filter_upwards [hdescent, htrial.eventually hupper, eventually_trial_le hd hne hδ,
    hx.eventually (h.eventually_secondOrder_bouligand_le (show 0 < ε / 16 by positivity)),
    h.eventually_trial_derivative_le hstat hx hd hne (show 0 < ε / 8 by positivity),
    eventually_direction_twoSided hd hne] with k hk hfz hzk hfk hpk hd'
  let e := x k - a
  let z := x k + d k - a
  have hzle : ‖z‖ ≤ ‖e‖ := hzk.trans (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
  have hzsq : C * ‖z‖ ^ 2 ≤ ε / 16 * ‖e‖ ^ 2 := by
    have hv := mul_le_mul hzk hzle (norm_nonneg _) (mul_nonneg hδ.le (norm_nonneg _))
    have hv' : ‖z‖ ^ 2 ≤ δ * ‖e‖ ^ 2 := by simpa only [pow_two, mul_assoc] using hv
    calc
      C * ‖z‖ ^ 2 ≤ C * (δ * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left hv' hC.le
      _ ≤ ε / 16 * ‖e‖ ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCδ (sq_nonneg _)
  rw [hstat, zero_apply, sub_zero, Real.norm_eq_abs] at hfk
  have hfk' := (neg_le_abs _).trans hfk
  have hpk' := (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hpk)
  have hsq : ‖e‖ ^ 2 ≤ (2 * ‖d k‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hd'.2
  have herr : f (x k + d k) - f (x k) - F (x k) (d k) / 2 ≤ ε / 4 * ‖e‖ ^ 2 := by
    dsimp only [D, F, e, z] at hzsq ⊢
    nlinarith only [hfz, hfk', hpk', hzsq, mul_nonneg hε.le (sq_nonneg ‖x k - a‖)]
  have hk' := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hγ.le)
  have hsq' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ ε / 4 by positivity)
  dsimp only [F, ε] at herr hsq'
  nlinarith only [herr, hk', hsq']
