/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Numlib.Analysis.Analytic.Division.MultiindexExpansion
import Numlib.Analysis.Analytic.Division.VerticalSeriesPreparation

/-!
# Weierstrass preparation with a finite-dimensional horizontal base
-/

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace AnalyticAt

variable {ι : Type*} [Fintype ι]

private abbrev Coordinates (ι : Type*) := (ι → ℝ) × ℝ
private abbrev Coeffs (ι : Type*) := lp (fun _ : (ι →₀ ℕ) × ℕ ↦ ℝ) 1

/-- After shrinking by a positive scalar, a native real analytic germ on finitely
many horizontal coordinates and one vertical coordinate has absolutely summable coefficients. -/
theorem exists_vertical_coordinate_expansion {f : Coordinates ι → ℝ}
    (hf : AnalyticAt ℝ f 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : Coeffs ι,
      ∀ᶠ z in 𝓝 (0 : Coordinates ι), f (r • z) = lp.evaluateVerticalCoefficients c z := by
  let e : Coordinates ι ≃L[ℝ] (Option ι → ℝ) := lp.verticalCoordinateEquiv
  let g := f ∘ e.symm
  have hg : AnalyticAt ℝ g 0 :=
    hf.comp_of_eq (e.symm.toContinuousLinearMap.analyticAt _) (map_zero _)
  obtain ⟨p, R, hP⟩ := hg
  obtain ⟨r₀, hr₀, hrP⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hP.r_pos.trans_le hP.r_le)
  let n : ℝ≥0 := Fintype.card (Option ι)
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Option ι))
  let r : ℝ≥0 := r₀ / n
  have hr : 0 < r := div_pos (by exact_mod_cast hr₀) hn
  have hrP' : ((n * r : ℝ≥0) : ℝ≥0∞) < p.radius := by
    have he : n * r = r₀ := by dsimp [r]; field_simp [hn.ne']
    rwa [he]
  obtain ⟨c, hc⟩ := hP.exists_summable_multiindexCoefficients hrP'
  let E := lp.verticalExponentEquiv (ι := ι)
  let C : Coeffs ι := lp.restrictByInjection (𝕜 := ℝ) E.symm E.symm.injective c
  have hReindex : lp.restrictByInjection (𝕜 := ℝ) E E.injective C = c := by
    apply Subtype.ext
    funext m
    change C (E m) = c m
    simp [C, lp.restrictByInjection_apply]
  have heT : Tendsto e (𝓝 (0 : Coordinates ι)) (𝓝 0) := by
    simpa using e.continuous.continuousAt.tendsto (x := (0 : Coordinates ι))
  refine ⟨r, NNReal.coe_pos.mpr hr, C, ?_⟩
  filter_upwards [heT.eventually hc] with z hz
  rw [lp.evaluateVerticalCoefficients_eq_evaluateMultiindex]
  change f ((r : ℝ) • z) = lp.evaluateMultiindexCoefficients
    (lp.restrictByInjection (𝕜 := ℝ) E E.injective C) (e z)
  rw [hReindex, ← hz]
  change f ((r : ℝ) • z) = f (e.symm ((r : ℝ) • e z))
  rw [map_smul, e.symm_apply_apply]

private theorem verticalEvaluation_analyticAt (f : (Coeffs ι)) :
    AnalyticAt ℝ (fun t : ℝ ↦ lp.evaluateVerticalCoefficients f (0, t)) 0 :=
  (lp.analyticAt_evaluateVerticalCoefficients f).fun_comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl

private theorem verticalEvaluation_factor (f : (Coeffs ι)) (d : ℕ)
    (h : ∀ j < d, f (0, j) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), lp.evaluateVerticalCoefficients f (0, t) =
      t ^ d * lp.evaluateVerticalCoefficients (lp.degreeTail (𝕜 := ℝ) d f) (0, t) := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ ≤ 1 :=
    (show ∀ᶠ t : ℝ in 𝓝 0, t ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono
      fun _ ht ↦ (mem_ball_zero_iff.mp ht).le
  filter_upwards [hnear] with t ht
  have hnorm : Summable fun m ↦ ‖f m‖ := by
    simpa using (lp.memℓp f).summable (by simp : 0 < (1 : ENNReal).toReal)
  have hnormVertical : Summable fun j : ℕ ↦ ‖f (0, j)‖ :=
    hnorm.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hs' : Summable fun j ↦ t ^ j * f (0, j) := by
    apply Summable.of_norm
    refine hnormVertical.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  have he := (hasSum_nat_add_iff' d).2 hs'.hasSum
  have hzero : ∑ j ∈ Finset.range d, t ^ j * f (0, j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [h j (Finset.mem_range.mp hj), mul_zero]
  rw [hzero, sub_zero] at he
  rw [lp.evaluateVerticalCoefficients_vertical f t ht,
    lp.evaluateVerticalCoefficients_vertical _ t ht, ← he.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [lp.degreeTail_apply, pow_add]
  ring

private theorem coeffs_of_vertical_order (f : (Coeffs ι)) {d : ℕ}
    (hd : analyticOrderAt (fun t : ℝ ↦ lp.evaluateVerticalCoefficients f (0, t)) 0 = d) :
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
    simp [lp.evaluateVerticalCoefficients_vertical f t ht, hnone]
  let k := Nat.find hsome
  have hlow (j : ℕ) (hj : j < k) : f (0, j) = 0 := by
    by_contra hn
    exact (not_le_of_gt hj) (Nat.find_min' hsome hn)
  have hk : f (0, k) ≠ 0 := Nat.find_spec hsome
  let u (t : ℝ) := lp.evaluateVerticalCoefficients (lp.degreeTail (𝕜 := ℝ) k f) (0, t)
  have hu : AnalyticAt ℝ u 0 := verticalEvaluation_analyticAt _
  have hu₀ : u 0 ≠ 0 := by
    change lp.evaluateVerticalCoefficients (lp.degreeTail (𝕜 := ℝ) k f) (0 : Coordinates ι) ≠ 0
    simpa only [lp.evaluateVerticalCoefficients_at_zero, lp.degreeTail_apply, zero_add] using hk
  have horder : analyticOrderAt (fun t : ℝ ↦ lp.evaluateVerticalCoefficients f (0, t)) 0 = k :=
    (verticalEvaluation_analyticAt f).analyticOrderAt_eq_natCast.mpr
      ⟨u, hu, hu₀, by
        simpa only [sub_zero, smul_eq_mul, u] using verticalEvaluation_factor f k hlow⟩
  have he : k = d := by exact_mod_cast horder.symm.trans hd
  exact ⟨he ▸ hlow, he ▸ hk⟩

private theorem vertical_order_under_scaling {f : Coordinates ι → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    {d : ℕ} (hd : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d)
    {r : ℝ} (hr : r ≠ 0) :
    analyticOrderAt (fun t : ℝ ↦ f (0, r * t)) 0 = d := by
  have hline : AnalyticAt ℝ (fun t : ℝ ↦ ((0 : ι → ℝ), t)) 0 :=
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

private theorem regular_of_scaledVerticalExpansion {f : Coordinates ι → ℝ} {c : (Coeffs ι)}
    (hf : AnalyticAt ℝ f (0, 0)) {d : ℕ}
    (hd : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d)
    {r : ℝ} (hr : r ≠ 0)
    (hc : ∀ᶠ z : Coordinates ι in 𝓝 (0, 0), f (r • z) = lp.evaluateVerticalCoefficients c z) :
    (∀ j < d, c (0, j) = 0) ∧ c (0, d) ≠ 0 := by
  have hline : Tendsto (fun t : ℝ ↦ ((0 : ι → ℝ), t)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hV : (fun t : ℝ ↦ f (0, r * t)) =ᶠ[𝓝 0]
      fun t ↦ lp.evaluateVerticalCoefficients c (0, t) := by
    filter_upwards [hline.eventually hc] with t ht
    simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_zero] using ht
  exact coeffs_of_vertical_order c ((analyticOrderAt_congr hV).symm.trans
    (vertical_order_under_scaling hf hd hr))

/-- Real analytic preparation over a finite coordinate space. The unit is nonzero
at the origin and every coefficient below the leading degree vanishes there. -/
theorem exists_weierstrass_preparation_coordinates {f : Coordinates ι → ℝ}
    (hf : AnalyticAt ℝ f (0, 0)) {d : ℕ}
    (hd : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d) :
    ∃ (u : Coordinates ι → ℝ) (a : ℕ → (ι → ℝ) → ℝ), AnalyticAt ℝ u (0, 0) ∧
      u (0, 0) ≠ 0 ∧ (∀ j, AnalyticAt ℝ (a j) 0) ∧ (∀ j < d, a j 0 = 0) ∧
      ∀ᶠ z in 𝓝 ((0, 0) : Coordinates ι), f z =
        u z * (z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j) := by
  obtain ⟨r, hrpos, c, hc⟩ := hf.exists_vertical_coordinate_expansion
  obtain ⟨hlow, hcd⟩ := regular_of_scaledVerticalExpansion hf hd hrpos.ne' hc
  obtain ⟨U, A, hU, hU₀, hA, hA₀, hEq⟩ :=
    lp.exists_analytic_preparation_evaluateVerticalCoefficients c d hlow hcd
  let Φ (z : Coordinates ι) := (r⁻¹ • z)
  have hΦ : AnalyticAt ℝ Φ (0, 0) :=
    ((r⁻¹) • ContinuousLinearMap.id ℝ (Coordinates ι)).analyticAt _
  have hΦ₀ : Φ (0, 0) = (0, 0) := smul_zero _
  have hΦT : Tendsto Φ (𝓝 ((0, 0) : Coordinates ι)) (𝓝 (0, 0)) := by
    simpa only [hΦ₀] using hΦ.continuousAt.tendsto
  let u (z : Coordinates ι) := (r ^ d)⁻¹ * U (Φ z)
  let a (j : ℕ) (x : ι → ℝ) := (r ^ d * r⁻¹ ^ j) * A j (r⁻¹ • x)
  have hu : AnalyticAt ℝ u (0, 0) :=
    analyticAt_const.mul (hU.fun_comp_of_eq hΦ hΦ₀)
  have hu₀ : u (0, 0) ≠ 0 := by
    change (r ^ d)⁻¹ * U (Φ (0, 0)) ≠ 0
    rw [hΦ₀, hU₀]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hrpos.ne')) hcd
  have ha (j : ℕ) : AnalyticAt ℝ (a j) 0 := by
    have h : AnalyticAt ℝ (fun x : ι → ℝ ↦ r⁻¹ • x) 0 :=
      (r⁻¹ • ContinuousLinearMap.id ℝ (ι → ℝ)).analyticAt _
    exact analyticAt_const.mul ((hA j).fun_comp_of_eq h (smul_zero _))
  have ha₀ (j : ℕ) (hj : j < d) : a j 0 = 0 := by simp [a, hA₀ j hj]
  refine ⟨u, a, hu, hu₀, ha, ha₀, ?_⟩
  filter_upwards [hΦT.eventually hc, hΦT.eventually hEq] with z hz hEqz
  have hRescale : r • Φ z = z := by
    change r • (r⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  rw [hRescale, hEqz] at hz
  rw [hz]
  have hFactor : z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j =
      r ^ d *
        ((Φ z).2 ^ d + ∑ j ∈ Finset.range d, A j (Φ z).1 * (Φ z).2 ^ j) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · change _ = r ^ d * (r⁻¹ * z.2) ^ d
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hrpos.ne', one_pow, one_mul]
    · apply Finset.sum_congr rfl
      intro j _
      change (r ^ d * r⁻¹ ^ j) * A j (r⁻¹ • z.1) * z.2 ^ j =
        r ^ d * (A j (r⁻¹ • z.1) * (r⁻¹ * z.2) ^ j)
      rw [mul_pow]
      ring
  rw [hFactor]
  dsimp only [u]
  field_simp [pow_ne_zero d hrpos.ne']

/-- Weierstrass preparation at the origin with an arbitrary finite-dimensional real
horizontal base and one real vertical variable. -/
theorem exists_weierstrass_preparation_vertical {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E × ℝ → ℝ}
    (hf : AnalyticAt ℝ f (0, 0)) {d : ℕ}
    (hd : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d) :
    ∃ (u : E × ℝ → ℝ) (a : ℕ → E → ℝ), AnalyticAt ℝ u (0, 0) ∧ u (0, 0) ≠ 0 ∧
      (∀ j, AnalyticAt ℝ (a j) 0) ∧ (∀ j < d, a j 0 = 0) ∧
      ∀ᶠ z in 𝓝 ((0, 0) : E × ℝ), f z =
        u z * (z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j) := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let ep := e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let g := f ∘ ep.symm
  have hg : AnalyticAt ℝ g 0 :=
    hf.comp_of_eq (ep.symm.toContinuousLinearMap.analyticAt _) (map_zero _)
  have hgd : analyticOrderAt (fun t : ℝ ↦ g (0, t)) 0 = d := by
    have heq (t : ℝ) : ep.symm (0, t) = (0, t) := by simp [ep]
    simpa only [g, Function.comp_apply, heq] using hd
  obtain ⟨u, a, hu, hu₀, ha, ha₀, hEq⟩ := hg.exists_weierstrass_preparation_coordinates hgd
  have hep₀ : ep 0 = 0 := map_zero _
  have he : Tendsto ep (𝓝 0) (𝓝 0) := by
    simpa only [hep₀] using ep.continuous.continuousAt.tendsto (x := (0 : E × ℝ))
  refine ⟨u ∘ ep, fun j ↦ a j ∘ e, hu.comp_of_eq (ep.toContinuousLinearMap.analyticAt _) hep₀,
    ?_, fun j ↦ (ha j).comp_of_eq (e.toContinuousLinearMap.analyticAt _) (map_zero _),
    ?_, ?_⟩
  · change u (ep (0 : E × ℝ)) ≠ 0
    rwa [hep₀]
  · intro j hj
    simpa only [Function.comp_apply, map_zero] using ha₀ j hj
  · filter_upwards [he.eventually hEq] with z hz
    change f (ep.symm (ep z)) = _ at hz
    rw [ep.symm_apply_apply] at hz
    simpa only [ep, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.refl_apply, Function.comp_apply] using hz

end AnalyticAt
