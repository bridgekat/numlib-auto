/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Numlib.Analysis.Analytic.Division.MultiindexEvaluation

/-!
# Expanding finite-variable analytic germs into scalar monomials
-/

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace HasFPowerSeriesOnBall

variable {ι : Type*} [Fintype ι]
private abbrev AxisTerms (ι : Type*) := Σ n : ℕ, Fin n → ι
private abbrev CoordinateSeries (ι : Type*) [Fintype ι] :=
  FormalMultilinearSeries ℝ (ι → ℝ) ℝ
private abbrev Coeffs (ι : Type*) := lp (fun _ : ι →₀ ℕ ↦ ℝ) 1

private noncomputable def axisVector (i : ι) : ι → ℝ := by
  classical
  exact Pi.single i 1

private theorem norm_axisVector_le (i : ι) : ‖axisVector i‖ ≤ 1 := by
  classical
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j = i <;> simp [axisVector, h]

private theorem axis_expansion (x : ι → ℝ) :
    (∑ i, x i • axisVector i) = x := by
  classical
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [axisVector]
  · intro i _ h
    simp [axisVector, Ne.symm h]

private noncomputable def exponent (w : AxisTerms ι) : ι →₀ ℕ := by
  classical
  exact Finsupp.equivFunOnFinite.symm (fun i ↦ (Finset.univ.filter (fun k ↦ w.2 k = i)).card)

private noncomputable def amplitude (p : CoordinateSeries ι) (r : ℝ) (w : AxisTerms ι) : ℝ :=
  r ^ w.1 * p w.1 (fun k ↦ axisVector (w.2 k))

private theorem norm_amplitude_le (p : CoordinateSeries ι) {r : ℝ} (hr : 0 ≤ r)
    (w : AxisTerms ι) :
    ‖amplitude p r w‖ ≤ r ^ w.1 * ‖p w.1‖ := by
  rw [amplitude, norm_mul, Real.norm_of_nonneg (pow_nonneg hr _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
  have h := (p w.1).le_opNorm (fun k ↦ axisVector (w.2 k))
  refine h.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  calc
    _ ≤ ∏ _ : Fin w.1, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ norm_axisVector_le (w.2 k))
    _ = 1 := by simp

private theorem summable_norm_amplitude (p : CoordinateSeries ι) (r : ℝ≥0)
    (hr : (((Fintype.card ι : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) < p.radius) :
    Summable fun w : AxisTerms ι ↦ ‖amplitude p r w‖ := by
  classical
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  have h := p.summable_norm_mul_pow hr
  refine h.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _a : Fin n → ι, (r : ℝ) ^ n * ‖p n‖ :=
      Finset.sum_le_sum fun a _ ↦ norm_amplitude_le p r.coe_nonneg ⟨n, a⟩
    _ = _ := by
      simp [nsmul_eq_mul, mul_pow]
      ring

private noncomputable def gatherCoefficients (p : CoordinateSeries ι) (r : ℝ≥0)
    (hr : (((Fintype.card ι : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) < p.radius) : Coeffs ι :=
  ⟨fun m ↦ ∑' w : exponent ⁻¹' {m}, amplitude p r w, by
    have h := summable_norm_amplitude p r hr
    have hsum := (h.hasSum.tsum_fiberwise exponent).summable
    have hbound (m : ι →₀ ℕ) :
        ‖∑' w : exponent ⁻¹' {m}, amplitude p r w‖ ≤
          ∑' w : exponent ⁻¹' {m}, ‖amplitude p r w‖ :=
      norm_tsum_le_tsum_norm (h.subtype _)
    apply (memℓp_gen_iff (p := 1) (by simp)).mpr
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound⟩

private theorem product_pattern {n : ℕ} (a : Fin n → ι) (x : ι → ℝ) :
    (∏ k : Fin n, x (a k)) = lp.multiindexMonomial x (exponent ⟨n, a⟩) := by
  classical
  have he := Fintype.prod_fiberwise' a x
  rw [← he, lp.multiindexMonomial]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_const]
  congr 1
  rw [exponent, Finsupp.coe_equivFunOnFinite_symm]
  let A := Finset.univ.filter (fun k : Fin n ↦ a k = i)
  have hA : {k : Fin n | a k = i} = (A : Set (Fin n)) := by
    ext k
    simp [A]
  exact (Fintype.card_congr (Set.equivOfEq hA)).trans (Fintype.card_coe A)

private theorem multilinear_pattern {n : ℕ} (a : Fin n → ι) (p : CoordinateSeries ι)
    (x : ι → ℝ) (r : ℝ) :
    p n (fun k ↦ (r * x (a k)) • axisVector (a k)) =
      lp.multiindexMonomial x (exponent ⟨n, a⟩) * amplitude p r ⟨n, a⟩ := by
  have h := (p n).toMultilinearMap.map_smul_univ (fun k ↦ r * x (a k))
    (fun k ↦ axisVector (a k))
  change p n (fun k ↦ (r * x (a k)) • axisVector (a k)) =
    (∏ k : Fin n, r * x (a k)) • p n (fun k ↦ axisVector (a k)) at h
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    product_pattern, smul_eq_mul, amplitude]
  ring

private theorem sum_eval_gatherCoefficients (p : CoordinateSeries ι) (r : ℝ≥0)
    (hr : (((Fintype.card ι : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) < p.radius)
    {x : ι → ℝ} (hx : ‖x‖ ≤ 1) :
    lp.evaluateMultiindexCoefficients (gatherCoefficients p r hr) x = p.sum ((r : ℝ) • x) := by
  classical
  let a (w : AxisTerms ι) := lp.multiindexMonomial x (exponent w) * amplitude p r w
  have ha : Summable fun w ↦ ‖a w‖ := by
    apply (summable_norm_amplitude p r hr).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro w
    change ‖lp.multiindexMonomial x (exponent w) * amplitude p r w‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (lp.norm_multiindexMonomial_le_one hx _)
  have hgrp := ha.of_norm.hasSum.tsum_fiberwise exponent
  have hEval : lp.evaluateMultiindexCoefficients (gatherCoefficients p r hr) x =
      ∑' w, a w := by
    rw [← hgrp.tsum_eq]
    apply tsum_congr
    intro m
    change lp.multiindexMonomial x m * (∑' w : exponent ⁻¹' {m}, amplitude p r w) = _
    rw [← tsum_mul_left]
    exact tsum_congr fun w ↦ by
      have hw : exponent w.1 = m := w.2
      change lp.multiindexMonomial x m * amplitude p r w =
        lp.multiindexMonomial x (exponent w.1) * amplitude p r w
      rw [hw]
  rw [hEval, ha.of_norm.tsum_sigma]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  have h := (p n).toMultilinearMap.map_sum
    (fun _ : Fin n ↦ fun i : ι ↦ ((r : ℝ) * x i) • axisVector i)
  have hex : (∑ i, ((r : ℝ) * x i) • axisVector i) = (r : ℝ) • x :=
    axis_expansion ((r : ℝ) • x)
  change p n (fun _ ↦ ∑ i, ((r : ℝ) * x i) • axisVector i) =
    ∑ a : Fin n → ι, p n (fun k ↦ ((r : ℝ) * x (a k)) • axisVector (a k)) at h
  rw [hex] at h
  rw [h]
  exact Finset.sum_congr rfl fun a _ ↦ (multilinear_pattern a p x r).symm

/-- A real analytic germ on a finite coordinate space admits an absolutely summable
multi-index expansion after shrinking the coordinates sufficiently. -/
theorem exists_summable_multiindexCoefficients {f : (ι → ℝ) → ℝ}
    {p : CoordinateSeries ι} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 R) {r : ℝ≥0}
    (hr : (((Fintype.card ι : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) < p.radius) :
    ∃ c : Coeffs ι, ∀ᶠ x : ι → ℝ in 𝓝 0,
      f ((r : ℝ) • x) = lp.evaluateMultiindexCoefficients c x := by
  refine ⟨gatherCoefficients p r hr, ?_⟩
  have hnear : ∀ᶠ x : ι → ℝ in 𝓝 0, ‖x‖ ≤ 1 :=
    (show ∀ᶠ x : ι → ℝ in 𝓝 0, x ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono
      fun _ hx ↦ (mem_ball_zero_iff.mp hx).le
  have hs : Tendsto (fun x : ι → ℝ ↦ (r : ℝ) • x) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using ((continuous_const_smul (r : ℝ)).continuousAt
      (x := (0 : ι → ℝ))).tendsto
  have hb : ∀ᶠ x : ι → ℝ in 𝓝 0, x ∈ eball 0 R := eball_mem_nhds _ hf.r_pos
  filter_upwards [hnear, hs.eventually hb] with x hx hxR
  have h := hf.sum hxR
  rw [zero_add] at h
  exact h.trans (sum_eval_gatherCoefficients p r hr hx).symm

end HasFPowerSeriesOnBall
