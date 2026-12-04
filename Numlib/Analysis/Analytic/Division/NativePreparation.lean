/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Order
import Numlib.Analysis.Analytic.Division.ConvergentSeries
import Numlib.Analysis.Analytic.Division.PlaneExpansion

/-!
# Weierstrass preparation for real analytic plane germs
-/

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace AnalyticAt

private abbrev PlaneCoeffs := lp (fun _ : ℕ × ℕ ↦ ℝ) 1

private theorem verticalEvaluation (f : PlaneCoeffs) (t : ℝ) (ht : ‖t‖ ≤ 1) :
    lp.evaluatePlaneCoefficients f (0, t) = ∑' j, t ^ j * f (0, j) := by
  have h := (lp.summable_planeCoefficients_eval f (z := (0, t)) (by simp) ht).of_norm
  unfold lp.evaluatePlaneCoefficients
  rw [h.tsum_prod, tsum_eq_single 0]
  · simp
  · intro i hi
    change (∑' j : ℕ, ((0 : ℝ) ^ i * t ^ j) * f (i, j)) = 0
    simp [zero_pow hi]

private theorem verticalEvaluation_analyticAt (f : PlaneCoeffs) :
    AnalyticAt ℝ (fun t : ℝ ↦ lp.evaluatePlaneCoefficients f (0, t)) 0 :=
  (lp.analyticAt_evaluatePlaneCoefficients f).fun_comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl

private theorem verticalEvaluation_factor (f : PlaneCoeffs) (d : ℕ)
    (h : ∀ j < d, f (0, j) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), lp.evaluatePlaneCoefficients f (0, t) =
      t ^ d * lp.evaluatePlaneCoefficients (lp.degreeTail (𝕜 := ℝ) d f) (0, t) := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ ≤ 1 :=
    (show ∀ᶠ t : ℝ in 𝓝 0, t ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono
      fun _ ht ↦ (mem_ball_zero_iff.mp ht).le
  filter_upwards [hnear] with t ht
  have hs := (lp.summable_planeCoefficients_eval f (z := (0, t)) (by simp) ht).of_norm
  have hs₀ := hs.prod_factor 0
  have hs' : Summable fun j ↦ t ^ j * f (0, j) := by simpa using hs₀
  have he := (hasSum_nat_add_iff' d).2 hs'.hasSum
  have hzero : ∑ j ∈ Finset.range d, t ^ j * f (0, j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [h j (Finset.mem_range.mp hj), mul_zero]
  rw [hzero, sub_zero] at he
  rw [verticalEvaluation f t ht, verticalEvaluation _ t ht, ← he.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [lp.degreeTail_apply, pow_add]
  ring

private theorem coeffs_of_vertical_order (f : PlaneCoeffs) {d : ℕ}
    (hd : analyticOrderAt (fun t : ℝ ↦ lp.evaluatePlaneCoefficients f (0, t)) 0 = d) :
    (∀ j < d, f (0, j) = 0) ∧ f (0, d) ≠ 0 := by
  classical
  have hsome : ∃ j, f (0, j) ≠ 0 := by
    by_contra! hnone
    apply ENat.top_ne_natCast (a := d)
    rw [← hd, eq_comm, analyticOrderAt_eq_top]
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ ≤ 1 :=
      (show ∀ᶠ t : ℝ in 𝓝 0, t ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono
        fun _ ht ↦ (mem_ball_zero_iff.mp ht).le
    filter_upwards [hnear] with t ht
    simp [verticalEvaluation f t ht, hnone]
  let k := Nat.find hsome
  have hlow (j : ℕ) (hj : j < k) : f (0, j) = 0 := by
    by_contra hn
    exact (not_le_of_gt hj) (Nat.find_min' hsome hn)
  have hk : f (0, k) ≠ 0 := Nat.find_spec hsome
  let u (t : ℝ) := lp.evaluatePlaneCoefficients (lp.degreeTail (𝕜 := ℝ) k f) (0, t)
  have hu : AnalyticAt ℝ u 0 := verticalEvaluation_analyticAt _
  have hu₀ : u 0 ≠ 0 := by
    change lp.evaluatePlaneCoefficients (lp.degreeTail (𝕜 := ℝ) k f) (0, 0) ≠ 0
    simpa only [lp.evaluatePlaneCoefficients_at_zero, lp.degreeTail_apply, zero_add] using hk
  have horder : analyticOrderAt (fun t : ℝ ↦ lp.evaluatePlaneCoefficients f (0, t)) 0 = k :=
    (verticalEvaluation_analyticAt f).analyticOrderAt_eq_natCast.mpr
      ⟨u, hu, hu₀, by
        simpa only [sub_zero, smul_eq_mul, u] using verticalEvaluation_factor f k hlow⟩
  have he : k = d := by exact_mod_cast horder.symm.trans hd
  exact ⟨he ▸ hlow, he ▸ hk⟩

private theorem vertical_order_under_scaling {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    {d : ℕ} (hd : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d)
    {r : ℝ} (hr : r ≠ 0) :
    analyticOrderAt (fun t : ℝ ↦ f (0, r * t)) 0 = d := by
  have hline : AnalyticAt ℝ (fun t : ℝ ↦ ((0 : ℝ), t)) 0 :=
    analyticAt_const.prod analyticAt_id
  have hv : AnalyticAt ℝ (fun t : ℝ ↦ f (0, t)) 0 := hf.fun_comp_of_eq hline rfl
  obtain ⟨g, hg, hg₀, he⟩ := hv.analyticOrderAt_eq_natCast.mp hd
  have hm : AnalyticAt ℝ (fun t : ℝ ↦ r * t) 0 := analyticAt_const.mul analyticAt_id
  have hm₀ : r * (0 : ℝ) = 0 := mul_zero _
  have hS : Tendsto (fun t : ℝ ↦ r * t) (𝓝 0) (𝓝 0) := by
    simpa only [hm₀] using hm.continuousAt.tendsto
  have hf' : AnalyticAt ℝ (fun t : ℝ ↦ f (0, r * t)) 0 := hv.fun_comp_of_eq hm hm₀
  refine hf'.analyticOrderAt_eq_natCast.mpr
    ⟨fun t ↦ r ^ d * g (r * t), analyticAt_const.mul (hg.fun_comp_of_eq hm hm₀),
      by simpa only [hm₀] using mul_ne_zero (pow_ne_zero d hr) hg₀, ?_⟩
  filter_upwards [hS.eventually he] with t ht
  rw [ht, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul, mul_pow]
  ring

private theorem regular_of_scaledPlaneExpansion {f : ℝ × ℝ → ℝ} {c : PlaneCoeffs}
    (hf : AnalyticAt ℝ f (0, 0)) {d : ℕ}
    (hd : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d)
    {r : ℝ} (hr : r ≠ 0)
    (hc : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), f (r • z) = lp.evaluatePlaneCoefficients c z) :
    (∀ j < d, c (0, j) = 0) ∧ c (0, d) ≠ 0 := by
  have hline : Tendsto (fun t : ℝ ↦ ((0 : ℝ), t)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hV : (fun t : ℝ ↦ f (0, r * t)) =ᶠ[𝓝 0]
      fun t ↦ lp.evaluatePlaneCoefficients c (0, t) := by
    filter_upwards [hline.eventually hc] with t ht
    simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_zero] using ht
  exact coeffs_of_vertical_order c ((analyticOrderAt_congr hV).symm.trans
    (vertical_order_under_scaling hf hd hr))

/-- Weierstrass preparation at the origin for a real analytic plane function whose
vertical restriction has finite analytic order. The unit is nonzero at the origin,
and the nonleading vertical polynomial coefficients vanish there. -/
theorem exists_weierstrass_preparation_plane {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    {d : ℕ} (hd : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d) :
    ∃ (u : ℝ × ℝ → ℝ) (a : ℕ → ℝ → ℝ), AnalyticAt ℝ u (0, 0) ∧ u (0, 0) ≠ 0 ∧
      (∀ j, AnalyticAt ℝ (a j) 0) ∧ (∀ j < d, a j 0 = 0) ∧
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), f z =
        u z * (z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j) := by
  have hf₀ := hf
  obtain ⟨p, R, hP⟩ := hf
  obtain ⟨r₀, hr₀, hrP⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hP.r_pos.trans_le hP.r_le)
  let r : ℝ≥0 := r₀ / 2
  have hr : 0 < r := div_pos (by exact_mod_cast hr₀) (by norm_num)
  have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hrP' : ((2 * r : ℝ≥0) : ℝ≥0∞) < p.radius := by
    have he : 2 * r = r₀ := by dsimp [r]; field_simp
    rwa [he]
  obtain ⟨c, _, hc⟩ := hP.exists_summable_planeCoefficients hrP'
  obtain ⟨hlow, hcd⟩ := regular_of_scaledPlaneExpansion hf₀ hd hrpos.ne' hc
  obtain ⟨U, A, hU, hU₀, hA, hA₀, hEq⟩ :=
    lp.exists_analytic_preparation_evaluatePlaneCoefficients c d hlow hcd
  let Φ (z : ℝ × ℝ) := ((r : ℝ)⁻¹ • z)
  have hΦ : AnalyticAt ℝ Φ (0, 0) :=
    (((r : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (ℝ × ℝ)).analyticAt _
  have hΦ₀ : Φ (0, 0) = (0, 0) := smul_zero _
  have hΦT : Tendsto Φ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [hΦ₀] using hΦ.continuousAt.tendsto
  let u (z : ℝ × ℝ) := ((r : ℝ) ^ d)⁻¹ * U (Φ z)
  let a (j : ℕ) (x : ℝ) := ((r : ℝ) ^ d * (r : ℝ)⁻¹ ^ j) * A j ((r : ℝ)⁻¹ * x)
  have hu : AnalyticAt ℝ u (0, 0) :=
    analyticAt_const.mul (hU.fun_comp_of_eq hΦ hΦ₀)
  have hu₀ : u (0, 0) ≠ 0 := by
    change ((r : ℝ) ^ d)⁻¹ * U (Φ (0, 0)) ≠ 0
    rw [hΦ₀, hU₀]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hrpos.ne')) hcd
  have ha (j : ℕ) : AnalyticAt ℝ (a j) 0 := by
    have h : AnalyticAt ℝ (fun x : ℝ ↦ (r : ℝ)⁻¹ * x) 0 :=
      analyticAt_const.mul analyticAt_id
    exact analyticAt_const.mul ((hA j).fun_comp_of_eq h (mul_zero _))
  have ha₀ (j : ℕ) (hj : j < d) : a j 0 = 0 := by simp [a, hA₀ j hj]
  refine ⟨u, a, hu, hu₀, ha, ha₀, ?_⟩
  filter_upwards [hΦT.eventually hc, hΦT.eventually hEq] with z hz hEqz
  have hRescale : (r : ℝ) • Φ z = z := by
    change (r : ℝ) • ((r : ℝ)⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  rw [hRescale, hEqz] at hz
  rw [hz]
  have hFactor : z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j =
      (r : ℝ) ^ d *
        ((Φ z).2 ^ d + ∑ j ∈ Finset.range d, A j (Φ z).1 * (Φ z).2 ^ j) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · change _ = (r : ℝ) ^ d * ((r : ℝ)⁻¹ * z.2) ^ d
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hrpos.ne', one_pow, one_mul]
    · apply Finset.sum_congr rfl
      intro j _
      change ((r : ℝ) ^ d * (r : ℝ)⁻¹ ^ j) * A j ((r : ℝ)⁻¹ * z.1) * z.2 ^ j =
        (r : ℝ) ^ d * (A j ((r : ℝ)⁻¹ * z.1) * ((r : ℝ)⁻¹ * z.2) ^ j)
      rw [mul_pow]
      ring
  rw [hFactor]
  dsimp only [u]
  field_simp [pow_ne_zero d hrpos.ne']

/-- Weierstrass division at the origin of a real analytic plane dividend by a real
analytic divisor of finite vertical order. The remainder is a vertical polynomial of
smaller degree with analytic horizontal coefficient germs. -/
theorem exists_weierstrass_division_plane {f g : ℝ × ℝ → ℝ}
    (hf : AnalyticAt ℝ f (0, 0)) (hg : AnalyticAt ℝ g (0, 0))
    {d : ℕ} (hd : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d) :
    ∃ (q : ℝ × ℝ → ℝ) (a : ℕ → ℝ → ℝ), AnalyticAt ℝ q (0, 0) ∧
      (∀ j, AnalyticAt ℝ (a j) 0) ∧
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), g z = f z * q z +
        ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j := by
  have hf₀ := hf
  obtain ⟨p, R, hP⟩ := hf
  obtain ⟨s, S, hS⟩ := hg
  have hmin : 0 < min p.radius s.radius :=
    lt_min (hP.r_pos.trans_le hP.r_le) (hS.r_pos.trans_le hS.r_le)
  obtain ⟨r₀, hr₀, hradius⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hmin
  let r : ℝ≥0 := r₀ / 2
  have hr : 0 < r := div_pos (by exact_mod_cast hr₀) (by norm_num)
  have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have he : 2 * r = r₀ := by dsimp [r]; field_simp
  obtain ⟨c, _, hc⟩ := hP.exists_summable_planeCoefficients
    (show ((2 * r : ℝ≥0) : ℝ≥0∞) < p.radius from he ▸ (lt_min_iff.mp hradius).1)
  obtain ⟨b, _, hb⟩ := hS.exists_summable_planeCoefficients
    (show ((2 * r : ℝ≥0) : ℝ≥0∞) < s.radius from he ▸ (lt_min_iff.mp hradius).2)
  obtain ⟨hlow, hcd⟩ := regular_of_scaledPlaneExpansion hf₀ hd hrpos.ne' hc
  obtain ⟨Q, A, hQ, hA, hEq⟩ := lp.exists_analytic_division_evaluatePlaneCoefficients c b d hlow hcd
  let Φ (z : ℝ × ℝ) := ((r : ℝ)⁻¹ • z)
  have hΦ : AnalyticAt ℝ Φ (0, 0) :=
    (((r : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (ℝ × ℝ)).analyticAt _
  have hΦ₀ : Φ (0, 0) = (0, 0) := smul_zero _
  have hΦT : Tendsto Φ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [hΦ₀] using hΦ.continuousAt.tendsto
  let a (j : ℕ) (x : ℝ) := (r : ℝ)⁻¹ ^ j * A j ((r : ℝ)⁻¹ * x)
  have ha (j : ℕ) : AnalyticAt ℝ (a j) 0 := by
    have h : AnalyticAt ℝ (fun x : ℝ ↦ (r : ℝ)⁻¹ * x) 0 :=
      analyticAt_const.mul analyticAt_id
    exact analyticAt_const.mul ((hA j).fun_comp_of_eq h (mul_zero _))
  refine ⟨Q ∘ Φ, a, hQ.comp_of_eq hΦ hΦ₀, ha, ?_⟩
  filter_upwards [hΦT.eventually hc, hΦT.eventually hb, hΦT.eventually hEq] with z hz hz' hz''
  have hRescale : (r : ℝ) • Φ z = z := by
    change (r : ℝ) • ((r : ℝ)⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  rw [hRescale] at hz hz'
  rw [hz', hz'', ← hz]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change A j ((r : ℝ)⁻¹ * z.1) * ((r : ℝ)⁻¹ * z.2) ^ j =
    (r : ℝ)⁻¹ ^ j * A j ((r : ℝ)⁻¹ * z.1) * z.2 ^ j
  rw [mul_pow]
  ring

end AnalyticAt
