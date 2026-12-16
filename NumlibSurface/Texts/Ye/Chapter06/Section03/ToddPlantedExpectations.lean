/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddDegenerateModel

/-!
# Ye, Section 6.3.2: Logarithmic integrability of the planted statistics in Todd's model

This module supports the proof of Theorem 6.23 of [ye1997interior]. The planted sum $\hat\rho$ and
the reciprocal of the truncated planted minimum $\min(1, \hat\xi)$ have logarithmic expectations
bounded by logarithms of $n$. The proofs use Gaussian small-ball and first-moment bounds, Jensen's
inequality for the logarithm, and Lemma 6.22.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Ye

/-- An exponential upper-tail estimate gives a logarithmic expectation
bound. The proof integrates the excess above $\log B$. -/
theorem integrable_and_integral_le_log_add_one_of_exp_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : AEMeasurable f μ) (hfn : 0 ≤ᵐ[μ] f)
    {B : ℝ} (hB : 1 ≤ B)
    (htail : ∀ t > 0, μ {x | t < f x} ≤ ENNReal.ofReal (B * Real.exp (-t))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ Real.log B + 1 := by
  let g (x : Ω) := max (f x - Real.log B) 0
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hgm : AEMeasurable g μ := (hf.sub aemeasurable_const).max aemeasurable_const
  have hgn : 0 ≤ᵐ[μ] g := ae_of_all _ fun _ ↦ le_max_right _ _
  have htailg (t : ℝ) (ht : 0 < t) : μ {x | t < g x} ≤ ENNReal.ofReal (Real.exp (-t)) := by
    have he : {x | t < g x} = {x | Real.log B + t < f x} := by
      ext x
      change t < max (f x - Real.log B) 0 ↔ _
      rw [lt_max_iff]
      constructor
      · rintro (h | h)
        · change Real.log B + t < f x
          linarith only [h]
        · exact (ht.not_gt h).elim
      · intro h
        left
        change Real.log B + t < f x at h
        linarith only [h]
    rw [he]
    refine (htail _ (add_pos_of_nonneg_of_pos hlog ht)).trans_eq ?_
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log B), Real.exp_log hB₀,
      ← mul_assoc, mul_inv_cancel₀ hB₀.ne', one_mul]
  have hlin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ 1 := by
    rw [lintegral_eq_lintegral_meas_lt μ hgn hgm]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact htailg t ht
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
          (ae_of_all _ (fun t ↦ (Real.exp_pos (-t)).le)), integral_exp_neg_Ioi_zero,
          ENNReal.ofReal_one]
  have hgi : Integrable g μ :=
    ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hgn).mpr
      (hlin.trans_lt (by simp))⟩
  have hgreal : (∫ x, g x ∂μ) ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hgn hgm.aestronglyMeasurable,
      ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by simp) hlin
  have hfg : f ≤ᵐ[μ] (fun x ↦ Real.log B + g x) := ae_of_all _ fun x ↦ by
    have h := le_max_left (f x - Real.log B) 0
    change f x ≤ Real.log B + max (f x - Real.log B) 0
    linarith only [h]
  have hg' : Integrable (fun x ↦ Real.log B + g x) μ := (integrable_const _).add hgi
  have hfi : Integrable f μ := hg'.mono' hf.aestronglyMeasurable (by
    filter_upwards [hfn, hfg] with x hnon hle
    rwa [Real.norm_of_nonneg hnon])
  refine ⟨hfi, (integral_mono_ae hfi hg' hfg).trans ?_⟩
  rw [integral_add (integrable_const _) hgi, integral_const, probReal_univ, one_smul]
  exact add_le_add_right hgreal (Real.log B)

private theorem standardGaussian_density_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  have hπ : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by linarith only [Real.one_le_pi_div_two] : 1 ≤ 2 * Real.pi)
  have he : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
  have hexp : 0 ≤ Real.exp (-x ^ 2 / 2) := (Real.exp_pos _).le
  simpa only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one] using
    (mul_le_of_le_one_left hexp hπ).trans he

/-- A scalar standard Gaussian has at most $2r$ probability of lying less
than $r$ from zero. -/
theorem standardGaussian_abs_lt_le (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | |x| < r} ≤ ENNReal.ofReal (2 * r) := by
  have hset : {x : ℝ | |x| < r} = Ioo (-r) r := by
    ext x
    change |x| < r ↔ -r < x ∧ x < r
    exact abs_lt
  rw [hset, gaussianReal_apply 0 one_ne_zero]
  calc
    _ ≤ ∫⁻ _ in Ioo (-r) r, (1 : ℝ≥0∞) := by
      apply lintegral_mono
      intro x
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (standardGaussian_density_le_one x)
    _ = ENNReal.ofReal (2 * r) := by simp [Real.volume_Ioo, sub_neg_eq_add, two_mul]

section FiniteGaussian

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- The logarithm of the reciprocal of a finite Gaussian minimum,
truncated at one as in the normalized Todd cutoff. Marginal standard
Gaussian laws suffice for the bound. -/
theorem gaussianMinimum_negLog_truncated_integrable (X : ι → Ω → ℝ)
    (hX : ∀ i, MeasurePreserving (X i) μ (gaussianReal 0 1)) :
    let Y (ω : Ω) := -Real.log (min 1 (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |X i ω|)))
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ Real.log (2 * (Fintype.card ι : ℝ)) + 1 := by
  classical
  intro Y
  let δ (ω : Ω) := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |X i ω|)
  have hδlt (ω : Ω) (r : ℝ) : δ ω < r ↔ ∃ i, |X i ω| < r := by
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (f := fun i ↦ |X i ω|)
        Finset.univ_nonempty
      exact ⟨i, hi ▸ h⟩
    · rintro ⟨i, hi⟩
      exact (Finset.inf'_le _ (Finset.mem_univ i)).trans_lt hi
  have hδm : Measurable δ := by
    apply measurable_of_Iio
    intro r
    have he : δ ⁻¹' Iio r = ⋃ i, {ω | |X i ω| < r} := by
      ext ω
      simpa only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq] using hδlt ω r
    rw [he]
    exact MeasurableSet.iUnion fun i ↦
      measurableSet_lt (continuous_abs.measurable.comp (hX i).measurable) measurable_const
  have hYm : Measurable Y := (Real.measurable_log.comp (measurable_const.min hδm)).neg
  have hδn (ω : Ω) : 0 ≤ δ ω := by
    apply Finset.le_inf'
    exact fun i _ ↦ abs_nonneg _
  have hnon : 0 ≤ᵐ[μ] Y := ae_of_all _ fun ω ↦
    neg_nonneg.mpr (Real.log_nonpos (le_min zero_le_one (hδn ω)) (min_le_left _ _))
  have hB : 1 ≤ 2 * (Fintype.card ι : ℝ) := by
    have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
    linarith only [hcard]
  apply integrable_and_integral_le_log_add_one_of_exp_tail hYm.aemeasurable hnon hB
  intro t ht
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hsub : {ω | t < Y ω} ⊆ ⋃ i, {ω | |X i ω| < r} := by
    intro ω hY
    change t < -Real.log (min 1 (δ ω)) at hY
    have hp : 0 < min 1 (δ ω) := by
      by_contra! h
      have he : min 1 (δ ω) = 0 := le_antisymm h (le_min zero_le_one (hδn ω))
      rw [he, Real.log_zero, neg_zero] at hY
      exact ht.not_gt hY
    have hlog : Real.log (min 1 (δ ω)) < -t := by linarith only [hY]
    have hmin : min 1 (δ ω) < r := by
      have he := Real.exp_lt_exp.mpr hlog
      rwa [Real.exp_log hp] at he
    have hδ : δ ω < r := (min_lt_iff.mp hmin).resolve_left (not_lt.mpr hr₁.le)
    exact mem_iUnion.mpr ((hδlt ω r).mp hδ)
  have hsingle (i : ι) : μ {ω | |X i ω| < r} ≤ ENNReal.ofReal (2 * r) := by
    change μ ((X i) ⁻¹' {x : ℝ | |x| < r}) ≤ _
    have hs : MeasurableSet {x : ℝ | |x| < r} :=
      measurableSet_lt ((continuous_abs : Continuous (abs : ℝ → ℝ)).measurable) measurable_const
    rw [(hX i).measure_preimage hs.nullMeasurableSet]
    exact standardGaussian_abs_lt_le r
  calc
    _ ≤ μ (⋃ i, {ω | |X i ω| < r}) := measure_mono hsub
    _ ≤ ∑ i, μ {ω | |X i ω| < r} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _ : ι, ENNReal.ofReal (2 * r) := Finset.sum_le_sum fun i _ ↦ hsingle i
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (by norm_num) hr.le)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      unfold r
      ring

end FiniteGaussian


/-- Jensen's upper bound for the logarithm of an integrable quantity
bounded below by one. -/
theorem log_integrable_and_integral_log_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (h₁ : ∀ᵐ x ∂μ, 1 ≤ f x)
    {M : ℝ} (hM : 0 < M) (hex : (∫ x, f x ∂μ) ≤ M) :
    Integrable (fun x ↦ Real.log (f x)) μ ∧
      (∫ x, Real.log (f x) ∂μ) ≤ Real.log M := by
  have hlogm := Real.measurable_log.comp_aemeasurable hf.aemeasurable
  have hlogi : Integrable (fun x ↦ Real.log (f x)) μ := hf.mono'
    hlogm.aestronglyMeasurable (by
      filter_upwards [h₁] with x hx
      rw [Real.norm_of_nonneg (Real.log_nonneg hx)]
      have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)
      linarith only [h])
  have hbound : (fun x ↦ Real.log (f x)) ≤ᵐ[μ] fun x ↦ Real.log M + f x / M - 1 := by
    filter_upwards [h₁] with x hx
    have hp := zero_lt_one.trans_le hx
    have h := Real.log_le_sub_one_of_pos (div_pos hp hM)
    rw [Real.log_div hp.ne' hM.ne'] at h
    linarith only [h]
  have hdiv : Integrable (fun x ↦ f x / M) μ := hf.div_const _
  have hconst : Integrable (fun _ : Ω ↦ Real.log M) μ := integrable_const _
  refine ⟨hlogi, (integral_mono_ae hlogi
    ((hconst.add hdiv).sub (integrable_const 1)) hbound).trans ?_⟩
  change (∫ x, Real.log M + f x / M - 1 ∂μ) ≤ Real.log M
  have hsum : Integrable (fun x ↦ Real.log M + f x / M) μ := hconst.add hdiv
  have hone : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const _
  rw [integral_sub hsum hone, integral_add hconst hdiv, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, integral_div]
  have hratio := (div_le_one hM).mpr hex
  linarith only [hratio]

/-- The standard Gaussian absolute first moment is finite and at most one. -/
theorem standardGaussian_integrable_abs_and_integral_le_one :
    Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) ∧
      (∫ x, |x| ∂gaussianReal 0 1) ≤ 1 := by
  have hi : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, id_eq] using
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)).norm
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, sq_abs, id_eq] using
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (by norm_num))
  have he : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h
  refine ⟨hi, (integral_mono hi ((hsq.add (integrable_const 1)).div_const 2) ?_).trans ?_⟩
  · intro x
    change |x| ≤ (x ^ 2 + 1) / 2
    nlinarith only [sq_nonneg (|x| - 1), sq_abs x]
  · change (∫ x : ℝ, (x ^ 2 + 1) / 2 ∂gaussianReal 0 1) ≤ 1
    rw [integral_div, integral_add hsq (integrable_const 1), he,
      integral_const, probReal_univ, one_smul]
    norm_num

section GaussianSums

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- The logarithm of one plus a finite sum of Gaussian magnitudes is
integrable, with mean at most $\log(1+n)$. -/
theorem gaussianAbsSum_log_integrable (X : ι → Ω → ℝ)
    (hX : ∀ i, MeasurePreserving (X i) μ (gaussianReal 0 1)) :
    let ρ (ω : Ω) := 1 + ∑ i, |X i ω|
    Integrable (fun ω ↦ Real.log (ρ ω)) μ ∧
      (∫ ω, Real.log (ρ ω) ∂μ) ≤ Real.log (1 + (Fintype.card ι : ℝ)) := by
  intro ρ
  have habs (i : ι) : Integrable (fun ω ↦ |X i ω|) μ :=
    (hX i).integrable_comp_of_integrable standardGaussian_integrable_abs_and_integral_le_one.1
  have hfi : Integrable ρ μ :=
    (integrable_const _).add (integrable_finsetSum _ fun i _ ↦ habs i)
  have h₁ : ∀ᵐ ω ∂μ, 1 ≤ ρ ω := ae_of_all _ fun _ ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  apply log_integrable_and_integral_log_le hfi h₁ (by positivity)
  have hsum : (∑ i : ι, ∫ ω, |X i ω| ∂μ) ≤ (Fintype.card ι : ℝ) := by
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have he : (∫ ω, |X i ω| ∂μ) = ∫ x, |x| ∂gaussianReal 0 1 := by
          rw [← (hX i).map_eq, integral_map (hX i).measurable.aemeasurable
            ((continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.aestronglyMeasurable)]
        exact he.le.trans standardGaussian_integrable_abs_and_integral_le_one.2
      _ = _ := by simp
  change (∫ ω, 1 + ∑ i, |X i ω| ∂μ) ≤ _
  rw [integral_add (integrable_const 1) (integrable_finsetSum _ fun i _ ↦ habs i),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ ↦ habs i]
  exact add_le_add_right hsum 1

end GaussianSums

section ToddModel

open Matrix

variable {m p z : Type*} [Fintype m] [Fintype p] [Fintype z]

local notation "Sample" => Matrix m (p ⊕ z) ℝ × ((p → ℝ) × (z → ℝ)) × (m → ℝ)

private def toddGaussianCoord (j : p ⊕ z) (a : Sample) : ℝ := Sum.elim a.2.1.1 a.2.1.2 j

private theorem toddGaussianCoord_measurePreserving (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (j : p ⊕ z) : MeasurePreserving (toddGaussianCoord (m := m) j)
      (toddDegenerateModel m p z ν) (gaussianReal 0 1) := by
  let μA := gaussianColumnMatrixLaw m (p ⊕ z)
  let μp := Measure.pi (fun _ : p ↦ gaussianReal 0 1)
  let μz := Measure.pi (fun _ : z ↦ gaussianReal 0 1)
  let μπ := Measure.pi (fun _ : m ↦ ν)
  have hpair : MeasurePreserving (fun a : Sample ↦ a.2.1)
      (toddDegenerateModel m p z ν) (μp.prod μz) :=
    (measurePreserving_fst (μ := μp.prod μz) (ν := μπ)).comp
      (measurePreserving_snd (μ := μA) (ν := (μp.prod μz).prod μπ))
  cases j with
  | inl i => exact (measurePreserving_eval _ i).comp ((measurePreserving_fst (ν := μz)).comp hpair)
  | inr i => exact (measurePreserving_eval _ i).comp ((measurePreserving_snd (μ := μp)).comp hpair)

/-- The truncated planted minimum in Todd's model has reciprocal-log
expectation at most $1+\log(2n)$. -/
theorem toddPlantedMinimum_expectedLog [Nonempty (p ⊕ z)] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let Y (a : Sample) := -Real.log (min 1
      (toddPlantedMinimum (toddPlantedPrimal a.2.1.1) (toddPlantedSlack a.2.1.2)))
    Integrable Y (toddDegenerateModel m p z ν) ∧
      (∫ a, Y a ∂toddDegenerateModel m p z ν) ≤ Real.log (2 * (Fintype.card (p ⊕ z) : ℝ)) + 1 := by
  intro Y
  have he : ∀ (a : Sample) (j : p ⊕ z),
      |toddGaussianCoord j a| = toddPlantedPrimal a.2.1.1 j + toddPlantedSlack a.2.1.2 j := by
    intro a j
    cases j <;> simp [toddGaussianCoord, toddPlantedPrimal, toddPlantedSlack]
  simpa only [Y, toddPlantedMinimum, he] using
    gaussianMinimum_negLog_truncated_integrable (toddGaussianCoord (m := m))
      (toddGaussianCoord_measurePreserving (m := m) (p := p) (z := z) ν)

/-- The planted sum in Todd's model has logarithmic expectation at most
$\log(1+n)$. -/
theorem toddPlantedSum_expectedLog (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let Y (a : Sample) :=
      Real.log (toddPlantedSum (toddPlantedPrimal a.2.1.1) (toddPlantedSlack a.2.1.2))
    Integrable Y (toddDegenerateModel m p z ν) ∧
      (∫ a, Y a ∂toddDegenerateModel m p z ν) ≤ Real.log (1 + (Fintype.card (p ⊕ z) : ℝ)) := by
  intro Y
  have he (a : Sample) :
      1 + (∑ j, |toddGaussianCoord j a|) =
        toddPlantedSum (toddPlantedPrimal a.2.1.1) (toddPlantedSlack a.2.1.2) := by
    simp only [toddGaussianCoord, toddPlantedSum, toddPlantedPrimal, toddPlantedSlack, dotProduct,
      Pi.one_apply, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Finset.sum_const_zero, add_zero, zero_add]
    abel
  simpa only [Y, he] using
    gaussianAbsSum_log_integrable (toddGaussianCoord (m := m))
      (toddGaussianCoord_measurePreserving (m := m) (p := p) (z := z) ν)

end ToddModel

end Ye
