/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Gaussian.Real
import NumlibSurface.Texts.Ye.Chapter06.Section01

/-!
# Ye, Section 6.2.1: Polynomial bounds for conditioned independent coordinates

This module proves Propositions 6.7 and 6.8 of [ye1997interior]. Let $\hat x_1, \dots, \hat x_n$ be
independent standard Gaussian (respectively Cauchy) variables, conditioned on the event that all of
them are nonnegative. Then with high probability $n^{-2} \le \hat x_j \le n^2$ for every $j$. The
proof combines polynomial scalar tail bounds with Lemma 6.1.

## Main results

* Proposition 6.7, `Ye.proposition_6_7`: the Gaussian case.
* Proposition 6.8, `Ye.proposition_6_8`: the Cauchy case.

## Implementation notes

* The conditioning is applied to the product law of the coordinates: the law of one coordinate
  does not determine the joint conditional law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Ye

/-- Draw independent coordinates with law `μ` and condition all of them
to be nonnegative. -/
noncomputable def positiveCoordinateConditional (μ : Measure ℝ) (n : ℕ) :
    Measure (Fin n → ℝ) :=
  cond (Measure.pi (fun _ : Fin n ↦ μ)) (Set.univ.pi fun _ ↦ Ici 0)

private theorem prod_inverse_eq_inverse_prod {α : Type*} [Fintype α] (f : α → ℝ≥0∞)
    (h₀ : ∀ i, f i ≠ 0) (hinf : ∀ i, f i ≠ ∞) :
    (∏ i, (f i)⁻¹) = (∏ i, f i)⁻¹ := by
  classical
  have h : (∏ i, f i) * ∏ i, (f i)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ ↦ ENNReal.mul_inv_cancel (h₀ i) (hinf i))
  calc
    _ = ((∏ i, f i)⁻¹ * (∏ i, f i)) * ∏ i, (f i)⁻¹ := by
      rw [ENNReal.inv_mul_cancel (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h₀ i)
        (ENNReal.prod_ne_top fun i _ ↦ hinf i), one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

/-- Conditioning independent coordinates on the orthant yields the product
of their individual nonnegative conditional probabilities. -/
theorem positiveCoordinateConditional_eq_pi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Ici 0) ≠ 0) (n : ℕ) :
    positiveCoordinateConditional μ n = Measure.pi (fun _ : Fin n ↦ cond μ (Ici 0)) := by
  let : IsProbabilityMeasure (cond μ (Ici 0)) := cond_isProbabilityMeasure hμ
  symm
  apply Measure.pi_eq
  intro t ht
  rw [positiveCoordinateConditional, cond_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici),
    ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi, ← prod_inverse_eq_inverse_prod
      (f := fun _ : Fin n ↦ μ (Ici 0)) (fun _ ↦ hμ) (fun _ ↦ measure_ne_top _ _),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun _ _ ↦ (cond_apply measurableSet_Ici μ _).symm)

/-- If $\mu([0, \infty)) \ne 0$, conditioning $n$ independent coordinates with law $\mu$ on the
nonnegative orthant gives a probability measure. -/
theorem positiveCoordinateConditional_probability {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Ici 0) ≠ 0) (n : ℕ) :
    IsProbabilityMeasure (positiveCoordinateConditional μ n) := by
  rw [positiveCoordinateConditional_eq_pi μ hμ]
  let : IsProbabilityMeasure (cond μ (Ici 0)) := cond_isProbabilityMeasure hμ
  infer_instance

private theorem conditional_scalar_bad_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Ici 0) ≠ 0) {C a b : ℝ} (hb : 0 < b)
    (hsmall : μ.real (Ico 0 a) ≤ C * a) (hbig : μ.real (Ioi b) ≤ C / b) :
    (cond μ (Ici 0)).real (Icc a b)ᶜ ≤ (C * a + C / b) / μ.real (Ici 0) := by
  have hdenom : 0 < μ.real (Ici 0) :=
    ENNReal.toReal_pos hμ (measure_ne_top _ _)
  rw [Measure.real, cond_apply measurableSet_Ici, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hset : Ici (0 : ℝ) ∩ (Icc a b)ᶜ = Ico 0 a ∪ Ioi b := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union,
      mem_Ico, mem_Ioi]
    constructor
    · rintro ⟨hx, hlo | hhi⟩
      · exact Or.inl ⟨hx, hlo⟩
      · exact Or.inr hhi
    · rintro (⟨hx, hlo⟩ | hhi)
      · exact ⟨hx, Or.inl hlo⟩
      · exact ⟨hb.le.trans hhi.le, Or.inr hhi⟩
  rw [hset, div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hdenom.le)
  change μ.real (Ico 0 a ∪ Ioi b) ≤ C * a + C / b
  exact (measureReal_union_le _ _).trans (add_le_add hsmall hbig)

/-- Polynomially small and large scalar tails give simultaneous bounds
`n⁻² ≤ xᵢ ≤ n²` after conditioning independent coordinates. -/
theorem positiveCoordinateConditional_polynomial_bounds {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Ici 0) ≠ 0) (C : ℝ)
    (hsmall : ∀ a > 0, μ.real (Ico 0 a) ≤ C * a)
    (hbig : ∀ b > 0, μ.real (Ioi b) ≤ C / b) :
    let : ∀ n, IsProbabilityMeasure (positiveCoordinateConditional μ n) :=
      positiveCoordinateConditional_probability hμ
    withHighProbability (positiveCoordinateConditional μ)
      (fun n ↦ {x | ∀ i, ((n : ℝ) ^ 2)⁻¹ ≤ x i ∧ x i ≤ (n : ℝ) ^ 2}) := by
  intro hν
  let : IsProbabilityMeasure (cond μ (Ici 0)) := cond_isProbabilityMeasure hμ
  let K := 2 * C / μ.real (Ici 0)
  let E (n : ℕ) : Set ℝ := Icc (((n : ℝ) ^ 2)⁻¹) ((n : ℝ) ^ 2)
  let μn := positiveCoordinateConditional μ
  let B (n : ℕ) : Set (Fin n → ℝ) := ⋃ i, (Function.eval i) ⁻¹' (E n)ᶜ
  have hB (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion (fun i ↦ (measurable_pi_apply i) measurableSet_Icc.compl)
  have hbound : ∀ᶠ n : ℕ in atTop, (μn n).real (B n) ≤ K / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
    have hb : 0 < (n : ℝ) ^ 2 := by positivity
    have hh := conditional_scalar_bad_le hμ hb
      (hsmall _ (inv_pos.mpr hb)) (hbig _ hb)
    have heq (i : Fin n) : (μn n).real ((Function.eval i) ⁻¹' (E n)ᶜ) =
        (cond μ (Ici 0)).real (E n)ᶜ := by
      change (positiveCoordinateConditional μ n).real _ = _
      rw [positiveCoordinateConditional_eq_pi μ hμ]
      exact congrArg ENNReal.toReal
        ((measurePreserving_eval (fun _ : Fin n ↦ cond μ (Ici 0)) i).measure_preimage
          (measurableSet_Icc.compl.nullMeasurableSet : NullMeasurableSet (E n)ᶜ _))
    calc
      _ ≤ ∑ i : Fin n, (μn n).real ((Function.eval i) ⁻¹' (E n)ᶜ) :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, (C * ((n : ℝ) ^ 2)⁻¹ + C / (n : ℝ) ^ 2) / μ.real (Ici 0) :=
        Finset.sum_le_sum (fun i _ ↦ (heq i).trans_le hh)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K]
        have hd := ENNReal.toReal_pos hμ (measure_ne_top μ (Ici 0))
        field_simp [hn₀.ne', hd.ne']; ring
  have hfail : Tendsto (fun n ↦ (μn n).real (B n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat K)
      (Eventually.of_forall (fun _ ↦ measureReal_nonneg)) hbound
  have heq (n : ℕ) : {x : Fin n → ℝ | ∀ i, ((n : ℝ) ^ 2)⁻¹ ≤ x i ∧ x i ≤ (n : ℝ) ^ 2} =
      (B n)ᶜ := by
    ext x
    simp [B, E]
  change Tendsto (fun n ↦ (μn n).real _) atTop (𝓝 1)
  simp_rw [heq]
  simpa only [probReal_compl_eq_one_sub (hB _), sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hfail

private theorem polynomialBounds_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity (ENNReal.ofReal ∘ f))
    (hint : Integrable f) (hf : ∀ x, 0 < f x)
    (h0 : ∀ x, f x ≤ 2) (hinf : ∀ x > 0, f x ≤ 2 * x ^ (-2 : ℝ)) :
    (∀ a > 0, μ.real (Ico 0 a) ≤ 2 * a) ∧
    (∀ a > 0, μ.real (Ioi a) ≤ 2 / a) := by
  have heq (s : Set ℝ) : μ.real s = ∫ x in s, f x := by
    rw [Measure.real, hμ, withDensity_apply' _ s]
    change (∫⁻ x in s, ENNReal.ofReal (f x)).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint.restrict
      (ae_of_all _ (fun x ↦ (hf x).le))]
    exact ENNReal.toReal_ofReal (integral_nonneg (fun x ↦ (hf x).le))
  constructor
  · intro a ha
    rw [heq]
    calc
      _ ≤ ∫ _x in Ico (0 : ℝ) a, (2 : ℝ) :=
        setIntegral_mono_on hint.integrableOn
          (integrableOn_const (by simp [Real.volume_Ico])) measurableSet_Ico
          (fun x _ ↦ h0 x)
      _ = _ := by
        simp [integral_const, Measure.real, Real.volume_Ico, sub_zero, ha.le, smul_eq_mul, mul_comm]
  · intro a ha
    rw [heq]
    have hi := (integrableOn_Ioi_rpow_of_lt
      (show (-2 : ℝ) < -1 by norm_num) ha).const_mul (2 : ℝ)
    calc
      _ ≤ ∫ x : ℝ in Ioi a, 2 * x ^ (-2 : ℝ) :=
        setIntegral_mono_on hint.integrableOn hi measurableSet_Ioi
          (fun x hx ↦ hinf x (ha.trans hx))
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg ha.le, Real.rpow_one]
        ring

private theorem positive_Ici_of_positive_density {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity (ENNReal.ofReal ∘ f)) (hfmeas : AEMeasurable f volume)
    (hf : ∀ x, 0 < f x) : μ (Ici 0) ≠ 0 := by
  have hac : volume ≪ μ := by
    rw [hμ]
    exact withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp_aemeasurable hfmeas)
      (ae_of_all _ (fun x ↦ (ENNReal.ofReal_pos.mpr (hf x)).ne'))
  intro h
  have h' := hac h
  simp at h'

private theorem standardGaussian_density_bounds :
    (∀ x, gaussianPDFReal 0 1 x ≤ 2) ∧
    (∀ x > 0, gaussianPDFReal 0 1 x ≤ 2 * x ^ (-2 : ℝ)) := by
  have hp : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by linarith only [Real.one_le_pi_div_two] : 1 ≤ 2 * Real.pi)
  have hb (x : ℝ) : gaussianPDFReal 0 1 x ≤ Real.exp (-(x ^ 2 / 2)) := by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_div]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hp
  constructor
  · intro x
    exact (hb x).trans (by
      rw [show (2 : ℝ) = Real.exp 0 + 1 by norm_num]
      exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg x) (by norm_num)))).trans
        (le_add_of_nonneg_right zero_le_one))
  · intro x hx
    have h := Real.add_one_le_exp (x ^ 2 / 2)
    have h' : x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by linarith only [h]
    calc
      _ ≤ Real.exp (-(x ^ 2 / 2)) := hb x
      _ = (Real.exp (x ^ 2 / 2))⁻¹ := Real.exp_neg _
      _ ≤ (x ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) h'
      _ = _ := by
        rw [Real.rpow_neg hx.le, Real.rpow_two]
        field_simp

private theorem standardCauchy_density_bounds :
    (∀ x, cauchyPDFReal 0 1 x ≤ 2) ∧
    (∀ x > 0, cauchyPDFReal 0 1 x ≤ 2 * x ^ (-2 : ℝ)) := by
  have hp : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.one_le_pi_div_two])
  have hb (x : ℝ) : cauchyPDFReal 0 1 x ≤ (x ^ 2 + 1)⁻¹ := by
    simp only [cauchyPDFReal, sub_zero, NNReal.coe_one, mul_one, one_pow]
    exact mul_le_of_le_one_left (by positivity) hp
  constructor
  · intro x
    have h := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (sq_nonneg x) :
      1 ≤ x ^ 2 + 1)
    exact (hb x).trans (h.trans (by norm_num))
  · intro x hx
    rw [Real.rpow_neg hx.le, Real.rpow_two]
    calc
      _ ≤ (x ^ 2 + 1)⁻¹ := hb x
      _ ≤ (x ^ 2)⁻¹ := inv_anti₀ (by positivity) (le_add_of_nonneg_right zero_le_one)
      _ ≤ _ := by
        have h : 0 ≤ (x ^ 2)⁻¹ := by positivity
        linarith only [h]

/-- **Proposition 6.7.** Independent standard Gaussian coordinates,
conditioned jointly on nonnegativity, are all between `n⁻²` and `n²` with high probability. -/
theorem proposition_6_7 :
    let μ := gaussianReal 0 1
    let hμ : μ (Ici 0) ≠ 0 := positive_Ici_of_positive_density
      (gaussianReal_of_var_ne_zero 0 one_ne_zero)
      (measurable_gaussianPDFReal 0 1).aemeasurable
      (fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero)
    let : ∀ n, IsProbabilityMeasure (positiveCoordinateConditional μ n) :=
      positiveCoordinateConditional_probability hμ
    withHighProbability (positiveCoordinateConditional μ)
      (fun n ↦ {x | ∀ i, ((n : ℝ) ^ 2)⁻¹ ≤ x i ∧ x i ≤ (n : ℝ) ^ 2}) := by
  intro μ hμ hν
  obtain ⟨h0, h1⟩ := standardGaussian_density_bounds
  obtain ⟨hsmall, hbig⟩ := polynomialBounds_of_density
    (gaussianReal_of_var_ne_zero 0 one_ne_zero)
    (integrable_gaussianPDFReal 0 1) (fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero) h0 h1
  exact positiveCoordinateConditional_polynomial_bounds hμ 2 hsmall hbig

/-- **Proposition 6.8.** Independent standard Cauchy coordinates,
conditioned jointly on nonnegativity, satisfy the same polynomial bounds. -/
theorem proposition_6_8 :
    let μ := cauchyMeasure 0 1
    let hμ : μ (Ici 0) ≠ 0 := positive_Ici_of_positive_density
      (cauchyMeasure_of_scale_ne_zero 0 one_ne_zero)
      (measurable_cauchyPDFReal 0 1).aemeasurable
      (fun _ ↦ cauchyPDF_pos 0 one_ne_zero _)
    let : ∀ n, IsProbabilityMeasure (positiveCoordinateConditional μ n) :=
      positiveCoordinateConditional_probability hμ
    withHighProbability (positiveCoordinateConditional μ)
      (fun n ↦ {x | ∀ i, ((n : ℝ) ^ 2)⁻¹ ≤ x i ∧ x i ≤ (n : ℝ) ^ 2}) := by
  intro μ hμ hν
  obtain ⟨h0, h1⟩ := standardCauchy_density_bounds
  obtain ⟨hsmall, hbig⟩ := polynomialBounds_of_density
    (cauchyMeasure_of_scale_ne_zero 0 one_ne_zero)
    (integrable_cauchyPDFReal 0) (fun _ ↦ cauchyPDF_pos 0 one_ne_zero _) h0 h1
  exact positiveCoordinateConditional_polynomial_bounds hμ 2 hsmall hbig

end Ye
