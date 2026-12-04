/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Numlib.Analysis.Analytic.Division.AnalyticEvaluation

/-!
# Expanding analytic plane germs in scalar monomials
-/

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace HasFPowerSeriesOnBall

private abbrev PlaneCoeffs := lp (fun _ : ℕ × ℕ ↦ ℝ) 1
private abbrev PlaneSeries := FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ
private abbrev PlaneTerms := Σ n : ℕ, Finset (Fin n)

private def exponent (t : PlaneTerms) : ℕ × ℕ := (t.2.card, t.1 - t.2.card)

private def axisInputs {n : ℕ} (A : Finset (Fin n)) (z : ℝ × ℝ) : Fin n → ℝ × ℝ :=
  A.piecewise (fun _ ↦ (z.1, 0)) (fun _ ↦ (0, z.2))

private noncomputable def amplitude (p : PlaneSeries) (r : ℝ) (t : PlaneTerms) : ℝ :=
  r ^ t.1 * p t.1 (axisInputs t.2 (1, 1))

private theorem norm_amplitude_le (p : PlaneSeries) {r : ℝ} (hr : 0 ≤ r)
    (t : PlaneTerms) :
    ‖amplitude p r t‖ ≤ r ^ t.1 * ‖p t.1‖ := by
  rw [amplitude, norm_mul, Real.norm_of_nonneg (pow_nonneg hr _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
  have h : (∏ k : Fin t.1, ‖axisInputs t.2 (1, 1) k‖) = 1 := by
    have he (k : Fin t.1) : ‖axisInputs t.2 (1, 1) k‖ = 1 := by
      by_cases hk : k ∈ t.2 <;> simp [axisInputs, Finset.piecewise, hk, Prod.norm_def]
    simp only [he, Finset.prod_const_one]
  exact ((p t.1).le_opNorm (axisInputs t.2 (1, 1))).trans_eq (by rw [h, mul_one])

private theorem summable_norm_amplitude (p : PlaneSeries) (r : ℝ≥0)
    (hr : ((2 * r : ℝ≥0) : ℝ≥0∞) < p.radius) :
    Summable fun t : PlaneTerms ↦ ‖amplitude p r t‖ := by
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  have h := p.summable_norm_mul_pow hr
  refine h.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _A : Finset (Fin n), (r : ℝ) ^ n * ‖p n‖ :=
      Finset.sum_le_sum fun A _ ↦ norm_amplitude_le p r.coe_nonneg ⟨n, A⟩
    _ = _ := by
      simp [nsmul_eq_mul, Fintype.card_finset, mul_pow]
      ring

private noncomputable def gatherCoefficients (p : PlaneSeries) (r : ℝ≥0)
    (hr : ((2 * r : ℝ≥0) : ℝ≥0∞) < p.radius) : PlaneCoeffs :=
  ⟨fun ij ↦ ∑' t : exponent ⁻¹' {ij}, amplitude p r t, by
    have h := summable_norm_amplitude p r hr
    have hsum := (h.hasSum.tsum_fiberwise exponent).summable
    have hbound (ij : ℕ × ℕ) :
        ‖∑' t : exponent ⁻¹' {ij}, amplitude p r t‖ ≤
          ∑' t : exponent ⁻¹' {ij}, ‖amplitude p r t‖ :=
      norm_tsum_le_tsum_norm (h.subtype _)
    apply (memℓp_gen_iff (p := 1) (by simp)).mpr
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound⟩

private theorem gatherCoefficients_vertical (p : PlaneSeries) (r : ℝ≥0)
    (hr : ((2 * r : ℝ≥0) : ℝ≥0∞) < p.radius) (j : ℕ) :
    gatherCoefficients p r hr (0, j) = (r : ℝ) ^ j * p j (fun _ ↦ (0, 1)) := by
  let t₀ : exponent ⁻¹' {((0, j) : ℕ × ℕ)} := ⟨⟨j, ∅⟩, by simp [exponent]⟩
  change (∑' t : exponent ⁻¹' {((0, j) : ℕ × ℕ)}, amplitude p r t) = _
  rw [tsum_eq_single t₀]
  · simp [t₀, amplitude, axisInputs]
  · intro t ht
    exfalso
    apply ht
    apply Subtype.ext
    obtain ⟨⟨n, A⟩, hA⟩ := t
    have h : exponent ⟨n, A⟩ = (0, j) := hA
    have hcard : A.card = 0 := (Prod.mk.inj h).1
    obtain rfl := Finset.card_eq_zero.mp hcard
    have hn : n = j := by simpa [exponent] using (Prod.mk.inj h).2
    subst n
    rfl

private theorem axisInputs_smul {n : ℕ} (A : Finset (Fin n)) (p : PlaneSeries)
    (z : ℝ × ℝ) (r : ℝ) :
    p n (axisInputs A (r • z)) =
      (z.1 ^ A.card * z.2 ^ (n - A.card)) * amplitude p r ⟨n, A⟩ := by
  let c (k : Fin n) := if k ∈ A then r * z.1 else r * z.2
  have hinput : axisInputs A (r • z) = fun k ↦ c k • axisInputs A (1, 1) k := by
    funext k
    by_cases hk : k ∈ A <;> simp [axisInputs, Finset.piecewise, c, hk]
  have hc : (∏ k, c k) = (r * z.1) ^ A.card * (r * z.2) ^ (n - A.card) := by
    dsimp [c]
    rw [Finset.prod_ite]
    have he : (Finset.univ.filter fun k : Fin n ↦ k ∉ A) = Aᶜ := by
      ext k
      simp
    rw [he, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [Finset.card_compl]
  have hmul := (p n).toMultilinearMap.map_smul_univ c (axisInputs A (1, 1))
  change p n (fun k ↦ c k • axisInputs A (1, 1) k) =
    (∏ k, c k) • p n (axisInputs A (1, 1)) at hmul
  rw [hinput, hmul, hc, smul_eq_mul, amplitude, mul_pow, mul_pow]
  have hcard : A.card ≤ n := by simpa using Finset.card_le_univ A
  rw [show r ^ n = r ^ A.card * r ^ (n - A.card) by rw [← pow_add, Nat.add_sub_of_le hcard]]
  ring

private theorem tsum_eval_gatherCoefficients (p : PlaneSeries) (r : ℝ≥0)
    (hr : ((2 * r : ℝ≥0) : ℝ≥0∞) < p.radius) {z : ℝ × ℝ}
    (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    lp.evaluatePlaneCoefficients (gatherCoefficients p r hr) z = p.sum ((r : ℝ) • z) := by
  let w (ij : ℕ × ℕ) := z.1 ^ ij.1 * z.2 ^ ij.2
  have hw (ij : ℕ × ℕ) : ‖w ij‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hx)
        (pow_le_one₀ (norm_nonneg _) hy) (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = 1 := one_mul _
  let a (t : PlaneTerms) := w (exponent t) * amplitude p r t
  have ha : Summable fun t ↦ ‖a t‖ := by
    apply (summable_norm_amplitude p r hr).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro t
    change ‖w (exponent t) * amplitude p r t‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw _)
  have hgrp := ha.of_norm.hasSum.tsum_fiberwise exponent
  have hEval : lp.evaluatePlaneCoefficients (gatherCoefficients p r hr) z = ∑' t, a t := by
    rw [← hgrp.tsum_eq]
    apply tsum_congr
    intro ij
    change w ij * (∑' t : exponent ⁻¹' {ij}, amplitude p r t) = _
    rw [← tsum_mul_left]
    exact tsum_congr fun t ↦ by
      have ht : exponent t.1 = ij := t.2
      change w ij * amplitude p r t = w (exponent t.1) * amplitude p r t
      rw [ht]
  rw [hEval, ha.of_norm.tsum_sigma]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  have h := (p n).toMultilinearMap.map_add_univ
    (fun _ ↦ (((r : ℝ) • z).1, 0)) (fun _ ↦ (0, ((r : ℝ) • z).2))
  have hsplit : ((fun _ : Fin n ↦ (((r : ℝ) • z).1, (0 : ℝ))) +
      (fun _ : Fin n ↦ ((0 : ℝ), ((r : ℝ) • z).2))) =
      (fun _ : Fin n ↦ (r : ℝ) • z) := by
    funext k
    exact Prod.ext (by simp [Pi.add_apply]) (by simp [Pi.add_apply])
  rw [hsplit] at h
  change p n (fun _ ↦ (r : ℝ) • z) = ∑ A : Finset (Fin n), p n (axisInputs A ((r : ℝ) • z))
    at h
  rw [h]
  exact Finset.sum_congr rfl fun A _ ↦ (axisInputs_smul A p z r).symm

/-- A real analytic plane germ on a power-series ball is represented near zero by
absolutely summable bivariate coefficients after rescaling by less than half the convergence
radius. The vertical coefficients are restrictions of the original multilinear Taylor terms. -/
theorem exists_summable_planeCoefficients {f : ℝ × ℝ → ℝ} {p : PlaneSeries}
    {R : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p (0, 0) R) {r : ℝ≥0}
    (hr : ((2 * r : ℝ≥0) : ℝ≥0∞) < p.radius) :
    ∃ c : PlaneCoeffs,
      (∀ j, c (0, j) = (r : ℝ) ^ j * p j (fun _ ↦ (0, 1))) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), f ((r : ℝ) • z) = lp.evaluatePlaneCoefficients c z := by
  refine ⟨gatherCoefficients p r hr, gatherCoefficients_vertical p r hr, ?_⟩
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ‖z‖ < 1 :=
    (show ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), z ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono
      fun _ hz ↦ mem_ball_zero_iff.mp hz
  have hs : Tendsto (fun z : ℝ × ℝ ↦ (r : ℝ) • z) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa using ((continuous_const_smul (r : ℝ)).continuousAt (x := ((0, 0) : ℝ × ℝ))).tendsto
  have hb : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), z ∈ eball 0 R := eball_mem_nhds _ hf.r_pos
  filter_upwards [hnear, hs.eventually hb] with z hz hzR
  have hh := hf.sum hzR
  change f ((0 : ℝ × ℝ) + (r : ℝ) • z) = _ at hh
  rw [zero_add] at hh
  exact hh.trans (tsum_eval_gatherCoefficients p r hr ((norm_fst_le z).trans hz.le)
    ((norm_snd_le z).trans hz.le)).symm

end HasFPowerSeriesOnBall
