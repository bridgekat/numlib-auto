/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LocalConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.OuterStationarity

/-!
# Rates with first-order accuracy of the smoothing values
-/

open Set Filter Metric Asymptotics
open scoped Topology

namespace FacchineiPang.Chapter11

variable {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : E → E} {S : P → E → E} {P₀ : Set P} {q : E}

/-- Locally uniform first-order accuracy of the smoothing values. -/
def HasFirstOrderSmoothingValueErrorAt (S : P → E → E) (G : E → E)
    (P₀ : Set P) (q : E) : Prop :=
  ∃ C ≥ 0, ∃ r > 0, ∀ y ∈ ball q r, ∀ p ∈ P₀, ‖p‖ < r → ‖S p y - G y‖ ≤ C * ‖p‖

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem smoothing_parameter_error_quadratic
    (hV : HasFirstOrderSmoothingValueErrorAt S G P₀ q) {δ : ℝ → ℝ}
    (hδ₀ : ∀ t, 0 ≤ δ t) (hδ : δ =O[𝓝[>] (0 : ℝ)] id)
    {K R : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hUpper : ∀ y ∈ ball q R, ‖G y‖ ≤ K * ‖y - q‖) :
    ∃ T ≥ 0, ∀ᶠ y in 𝓝 q, ∀ p ∈ P₀, p ≠ 0 → ‖p‖ ≤ squaredResidualMerit G y →
      ‖S p y - G y‖ + δ ‖p‖ ≤ T * ‖y - q‖ ^ 2 := by
  obtain ⟨C, hC, r, hr, hV⟩ := hV
  obtain ⟨D, hD⟩ := hδ.bound
  obtain ⟨b, hb, hδb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hD
  let Q := (1 / 2 : ℝ) * K ^ 2
  have hQ : 0 ≤ Q := by positivity
  let T := (C + |D|) * Q
  have hT : 0 ≤ T := mul_nonneg (add_nonneg hC (abs_nonneg _)) hQ
  refine ⟨T, hT, ?_⟩
  have hc : Continuous (fun y : E => Q * ‖y - q‖ ^ 2) := by fun_prop
  have ht : Tendsto (fun y : E => Q * ‖y - q‖ ^ 2) (𝓝 q) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using hc.tendsto q
  filter_upwards [ball_mem_nhds q hR, ball_mem_nhds q hr,
    ht.eventually (gt_mem_nhds (lt_min hb hr))] with y hyR hyr hnear p hp hpn hcap
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (hUpper y hyR) 2
  have hcap' : ‖p‖ ≤ Q * ‖y - q‖ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    change ‖p‖ ≤ (1 / 2) * ‖G y‖ ^ 2 at hcap
    dsimp only [Q]
    nlinarith only [hcap, hh]
  have hb' : ‖p‖ ∈ Ioc (0 : ℝ) b :=
    ⟨norm_pos_iff.mpr hpn, (hcap'.trans_lt (hnear.trans_le (min_le_left _ _))).le⟩
  have hδ' := hδb hb'
  change ‖δ ‖p‖‖ ≤ D * ‖id ‖p‖‖ at hδ'
  rw [id_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hδ₀ _),
    abs_of_nonneg (norm_nonneg p)] at hδ'
  have hδ'' := hδ'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg p))
  have hV' := hV y hyr p hp (hcap'.trans_lt (hnear.trans_le (min_le_right _ _)))
  calc
    _ ≤ C * ‖p‖ + |D| * ‖p‖ := add_le_add hV' hδ''
    _ = (C + |D|) * ‖p‖ := by ring
    _ ≤ (C + |D|) * (Q * ‖y - q‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcap' (add_nonneg hC (abs_nonneg _))
    _ = _ := by rw [← mul_assoc]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem augmented_model_of_superlinear
    (hM : HasSuperlinearSmoothingModelAt S G P₀ univ q)
    (hV : HasFirstOrderSmoothingValueErrorAt S G P₀ q)
    (hq : G q = 0) {K R : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hUpper : ∀ y ∈ ball q R, ‖G y‖ ≤ K * ‖y - q‖) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 q, G y ≠ 0 → ∀ p ∈ P₀, p ≠ 0 → ‖p‖ ≤ squaredResidualMerit G y →
      ‖S p y + fderiv ℝ (S p) y (q - y)‖ ≤ η * ‖y - q‖ := by
  obtain ⟨δ₁, δ₂, _, hδ₂, hlim, hO, N, hN, _, hmodel⟩ := hM
  obtain ⟨T, hT, hparam⟩ := smoothing_parameter_error_quadratic hV hδ₂ hO hK hR hUpper
  obtain ⟨r, hr, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (ge_mem_nhds (half_pos hη)))
  have hc : Continuous (fun y : E => T * ‖y - q‖) := by fun_prop
  have ht : Tendsto (fun y : E => T * ‖y - q‖) (𝓝 q) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto q
  filter_upwards [hN, ball_mem_nhds q hr, hparam,
    ht.eventually (ge_mem_nhds (half_pos hη))] with y hy hnear hpa hsmall hy₀ p hp hp₀ hcap
  have hnorm : 0 < ‖y - q‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (fun he => hy₀ (he.symm ▸ hq)))
  have hs := hδ₁ (show ‖y - q‖ ∈ Ioc (0 : ℝ) r from
    ⟨hnorm, (show ‖y - q‖ < r from by simpa only [mem_ball, dist_eq_norm] using hnear).le⟩)
  let A := fderiv ℝ (S p) y
  have hpa' := hpa p hp hp₀ hcap
  have hm := hmodel y hy p hp hp₀
  rw [hq, sub_zero] at hm
  have hta := norm_add_le (G y + A (q - y)) (S p y - G y)
  rw [show G y + A (q - y) + (S p y - G y) = S p y + A (q - y) by abel] at hta
  have h₁ := mul_le_mul_of_nonneg_left (show δ₁ ‖y - q‖ ≤ η / 2 from hs) hnorm.le
  have h₂ := mul_le_mul_of_nonneg_right (show T * ‖y - q‖ ≤ η / 2 from hsmall) hnorm.le
  change ‖S p y + A (q - y)‖ ≤ _
  nlinarith only [hta, hm, hpa', h₁, h₂]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem residual_upper_of_locallyLipschitzOn
    (hG : LocallyLipschitzOn univ G) (hq : G q = 0) :
    ∃ K > 0, ∃ R > 0, ∀ y ∈ ball q R, ‖G y‖ ≤ K * ‖y - q‖ := by
  obtain ⟨K, U, hU, hL⟩ := hG (mem_univ q)
  rw [nhdsWithin_univ] at hU
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨(K : ℝ) + 1, by positivity, r, hr, fun y hy => ?_⟩
  have he := hL.dist_le_mul y (hb hy) q (hb (mem_ball_self hr))
  rw [dist_eq_norm, dist_eq_norm, hq, sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- The printed superlinear Jacobian model gives Q-superlinear
convergence once the smoothing values are also first-order accurate. -/
theorem theorem_11_8_8_b_superlinear {s : SmoothingSearchParameters}
    {x : ℕ → E} {ε : ℕ → P} (h : algorithm_11_8_6 s G S P₀ x ε)
    (hS : IsSmoothingOn S G P₀ univ) (hq₀ : G q = 0)
    (hJ : HasSmoothingJacobianLimitsIn S P₀ univ q (clarkeJacobianWithin G univ q))
    (hReg : ∀ A ∈ clarkeJacobianWithin G univ q, Function.Bijective A)
    (hM : HasSuperlinearSmoothingModelAt S G P₀ univ q)
    (hV : HasFirstOrderSmoothingValueErrorAt S G P₀ q)
    (hG : LocallyLipschitzOn univ G)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (hq : Tendsto (x ∘ κ) atTop (𝓝 q)) :
    Tendsto x atTop (𝓝 q) ∧ Tendsto (fun k => ‖x (k + 1) - q‖ / ‖x k - q‖) atTop (𝓝 0) := by
  obtain ⟨K, hK, R, hR, hUpper⟩ := residual_upper_of_locallyLipschitzOn hG hq₀
  obtain ⟨hx, hr, _⟩ := theorem_11_8_8_b_corrected h hS hq₀ hJ hReg hK hR hUpper
    (fun _ => augmented_model_of_superlinear hM hV hq₀ hK hR hUpper) hκ hq
  exact ⟨hx, hr⟩

/-- The quadratic Jacobian model and first-order value accuracy give
Q-quadratic convergence for the smoothing line search. -/
theorem theorem_11_8_8_b_quadratic {s : SmoothingSearchParameters}
    {x : ℕ → E} {ε : ℕ → P} (h : algorithm_11_8_6 s G S P₀ x ε)
    (hS : IsSmoothingOn S G P₀ univ) (hq₀ : G q = 0)
    (hJ : HasSmoothingJacobianLimitsIn S P₀ univ q (clarkeJacobianWithin G univ q))
    (hReg : ∀ A ∈ clarkeJacobianWithin G univ q, Function.Bijective A)
    (hM : HasQuadraticSmoothingModelAt S G P₀ univ q)
    (hV : HasFirstOrderSmoothingValueErrorAt S G P₀ q)
    (hG : LocallyLipschitzOn univ G)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (hq : Tendsto (x ∘ κ) atTop (𝓝 q)) :
    Tendsto x atTop (𝓝 q) ∧ ∃ C > 0, ∀ᶠ k in atTop,
      ‖x (k + 1) - q‖ ≤ C * ‖x k - q‖ ^ 2 := by
  obtain ⟨K, hK, R, hR, hUpper⟩ := residual_upper_of_locallyLipschitzOn hG hq₀
  obtain ⟨hx, _, hnew⟩ := theorem_11_8_8_b_corrected h hS hq₀ hJ hReg hK hR hUpper
    (fun _ => augmented_model_of_superlinear hM.hasSuperlinearSmoothingModelAt hV hq₀ hK hR hUpper)
    hκ hq
  obtain ⟨c, hc, r, hr, hJb⟩ := hJ.exists_uniform_bounds hReg
  obtain ⟨B, hB, δ, hδ, hO, N, hN, _, hm⟩ := hM
  obtain ⟨T, hT, hparam⟩ := smoothing_parameter_error_quadratic hV hδ hO hK hR hUpper
  have hp := smoothingParameters_tendsto_zero h
  have ht : Tendsto (fun k => ‖ε k‖) atTop (𝓝 0) := by simpa only [norm_zero] using hp.norm
  refine ⟨hx, (B + T) / c, div_pos (add_pos_of_pos_of_nonneg hB hT) hc, ?_⟩
  filter_upwards [hx.eventually hN, hx.eventually (ball_mem_nhds q hr),
    ht.eventually (gt_mem_nhds hr), hnew, hx.eventually hparam, eventually_ge_atTop (1 : ℕ)]
    with k hkN hkx hkε hknew hkparam hk₀
  obtain ⟨hkp, hne, _⟩ := h.1 k
  have hcap : ‖ε k‖ ≤ squaredResidualMerit G (x k) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by omega : k ≠ 0)).ne'
    exact (h.2 j).2.trans (min_le_right _ _)
  have hd := norm_smoothing_fullNewton_error_le hc
    (hJb (x k) (mem_univ _) (by simpa only [mem_ball, dist_eq_norm] using hkx)
      (ε k) hkp hne hkε).2 hknew hq₀
    (hm (x k) hkN (ε k) hkp hne)
    (le_rfl (a := ‖S (ε k) (x k) - G (x k)‖))
  have hh := hkparam (ε k) hkp hne hcap
  have hh' : B * ‖x k - q‖ ^ 2 + δ ‖ε k‖ + ‖S (ε k) (x k) - G (x k)‖ ≤
      (B + T) * ‖x k - q‖ ^ 2 := by
    nlinarith only [hh]
  rw [show x k + (x (k + 1) - x k) = x (k + 1) by abel] at hd
  exact hd.trans (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hh' hc.le)

end FacchineiPang.Chapter11
