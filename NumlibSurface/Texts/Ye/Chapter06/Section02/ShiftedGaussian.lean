/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Prod
import NumlibSurface.Texts.Ye.Chapter06.Section01

/-!
# Ye, Section 6.2.1: Polynomial bounds with a shared Gaussian coordinate

This module proves Propositions 6.9 and 6.10 and Exercise 6.4 of [ye1997interior]. Let
$\lambda_0, \dots, \lambda_m$ be independent standard Gaussian variables, conditioned on
$\lambda_i \le |\lambda_0|/\sqrt d$ for $i = 1, \dots, m$, where $d = n - m \ge 1$. Then with high
probability the slacks $|\lambda_0|/\sqrt d - \lambda_i$ lie in $[n^{-4}, n^4]$, the scaled slacks
$1 - \sqrt d\,\lambda_i/|\lambda_0|$ lie in $[n^{-7}, n^7]$, and $|\lambda_0|$ lies in
$[n^{-2}, n^2]$.

## Main results

* Proposition 6.9, `Ye.proposition_6_9`: the scaled slacks, with the exponent $7$ of the proof.
* Proposition 6.10, `Ye.proposition_6_10`: the shifted slacks.
* Exercise 6.4, `Ye.exercise_6_4`: the shared coordinate.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Ye

private noncomputable abbrev scalarGaussian := gaussianReal 0 1

private theorem scalarGaussian_neg_preimage (s : Set ℝ) (hs : MeasurableSet s) :
    scalarGaussian ((fun x : ℝ ↦ -x) ⁻¹' s) = scalarGaussian s := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  have hm : Measurable (fun x : ℝ ↦ -x) := measurable_neg
  change (scalarGaussian.map (fun x : ℝ ↦ -x)) = gaussianReal (-0) 1 at h
  rw [← Measure.map_apply hm hs, h, neg_zero]

private theorem scalarGaussian_Iic_zero : scalarGaussian (Iic 0) = 2⁻¹ := by
  let : NullSingletonClass scalarGaussian := nullSingletonClass_gaussianReal one_ne_zero
  have hneg := scalarGaussian_neg_preimage (Iic 0) measurableSet_Iic
  have hset : (fun x : ℝ ↦ -x) ⁻¹' Iic 0 = Ici 0 := by ext x; simp
  rw [hset] at hneg
  have he : scalarGaussian (Ici 0) = scalarGaussian (Ioi 0) := by
    rw [← Ioi_union_left, measure_union (by simp) (measurableSet_singleton 0), measure_singleton,
      add_zero]
  have hsum : scalarGaussian (Iic 0) + scalarGaussian (Iic 0) = 1 := by
    calc
      _ = scalarGaussian (Iic 0) + scalarGaussian (Ioi 0) := by rw [← he, hneg]
      _ = _ := by
        rw [← measure_union (by simp) measurableSet_Ioi, Iic_union_Ioi, measure_univ]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  norm_num at hreal ⊢
  linarith

private theorem scalarGaussian_pdf_le_one (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  have hp : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by linarith only [Real.one_le_pi_div_two] : 1 ≤ 2 * Real.pi)
  rw [gaussianPDF, ENNReal.ofReal_le_one]
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_div]
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
  simp only [one_mul, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

private theorem scalarGaussian_Icc_le {a b : ℝ} :
    scalarGaussian (Icc a b) ≤ ENNReal.ofReal (b - a) := by
  rw [gaussianReal_apply _ one_ne_zero]
  calc
    _ ≤ ∫⁻ _ in Icc a b, (1 : ℝ≥0∞) := lintegral_mono scalarGaussian_pdf_le_one
    _ = _ := by simp [Real.volume_Icc]

private theorem scalarGaussian_abs_tail_le (a : ℝ) :
    scalarGaussian.real {x | a < |x|} ≤ 2 * Real.exp (1 / 2 - a) := by
  have h := measure_ge_le_exp_mul_mgf (μ := scalarGaussian) (X := fun x : ℝ ↦ x)
    a (t := 1) zero_le_one (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at h
  have hIci : scalarGaussian.real (Ici a) ≤ Real.exp (1 / 2 - a) := by
    change scalarGaussian.real {x : ℝ | a ≤ x} ≤ _
    convert h using 2
    norm_num
    linarith
  have hIic : scalarGaussian.real (Iic (-a)) = scalarGaussian.real (Ici a) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici a = Iic (-a) := by
      ext x
      simp only [mem_preimage, mem_Ici, mem_Iic]
      constructor <;> intro h <;> linarith
    exact congrArg ENNReal.toReal ((hpre ▸ scalarGaussian_neg_preimage (Ici a) measurableSet_Ici))
  have hsub : {x : ℝ | a < |x|} ⊆ Ici a ∪ Iic (-a) := by
    intro x hx
    change a < |x| at hx
    rcases lt_abs.mp hx with h | h
    · exact Or.inl h.le
    · exact Or.inr (by change x ≤ -a; linarith)
  calc
    _ ≤ scalarGaussian.real (Ici a ∪ Iic (-a)) := measureReal_mono hsub
    _ ≤ scalarGaussian.real (Ici a) + scalarGaussian.real (Iic (-a)) := measureReal_union_le _ _
    _ ≤ _ := by rw [hIic]; linarith

/-- Independent standard Gaussian coordinates, indexed by a distinguished
coordinate and the finite family of constrained coordinates. -/
noncomputable def shiftedGaussianJoint (m : ℕ) : Measure (ℝ × (Fin m → ℝ)) :=
  scalarGaussian.prod (Measure.pi (fun _ : Fin m ↦ scalarGaussian))

/-- The independent Gaussian product is a probability measure. -/
instance shiftedGaussianJoint_probability (m : ℕ) :
    IsProbabilityMeasure (shiftedGaussianJoint m) := by
  unfold shiftedGaussianJoint
  infer_instance

/-- The Gaussian slack obtained by a shared nonnegative shift. -/
noncomputable def shiftedGaussianSlack {m : ℕ} (d : ℕ)
    (z : ℝ × (Fin m → ℝ)) (i : Fin m) : ℝ :=
  |z.1| / Real.sqrt d - z.2 i

/-- The conditioning event that all shifted Gaussian slacks are nonnegative. -/
def shiftedGaussianFeasible (m d : ℕ) : Set (ℝ × (Fin m → ℝ)) :=
  {z | ∀ i, 0 ≤ shiftedGaussianSlack d z i}

private theorem measurable_shiftedGaussianSlack {m : ℕ} (d : ℕ) (i : Fin m) :
    Measurable (fun z : ℝ × (Fin m → ℝ) ↦ shiftedGaussianSlack d z i) :=
  ((continuous_fst.abs.measurable).div_const _).sub ((measurable_pi_apply i).comp measurable_snd)

private theorem measurableSet_shiftedGaussianFeasible (m d : ℕ) :
    MeasurableSet (shiftedGaussianFeasible m d) := by
  have h : shiftedGaussianFeasible m d =
      ⋂ i : Fin m, (fun z ↦ shiftedGaussianSlack d z i) ⁻¹' Ici 0 := by
    ext z
    simp [shiftedGaussianFeasible]
  rw [h]
  exact MeasurableSet.iInter (fun i ↦ measurable_shiftedGaussianSlack d i measurableSet_Ici)

private theorem shiftedGaussianFeasible_mass (m d : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ m ≤ shiftedGaussianJoint m (shiftedGaussianFeasible m d) := by
  have hsub : (univ : Set ℝ) ×ˢ (univ.pi fun _ : Fin m ↦ Iic 0) ⊆
      shiftedGaussianFeasible m d := by
    intro z hz i
    have hzi : z.2 i ≤ 0 := hz.2 i (mem_univ i)
    exact sub_nonneg.mpr (hzi.trans (by positivity))
  refine le_trans ?_ (measure_mono hsub)
  rw [shiftedGaussianJoint, Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi]
  simp [scalarGaussian_Iic_zero]

/-- Condition the joint law on all the shifted Gaussian slacks being nonnegative. -/
noncomputable def shiftedGaussianConditional (m d : ℕ) : Measure (ℝ × (Fin m → ℝ)) :=
  cond (shiftedGaussianJoint m) (shiftedGaussianFeasible m d)

/-- The conditioning event has positive mass, so the conditional law is normalized. -/
instance shiftedGaussianConditional_probability (m d : ℕ) :
    IsProbabilityMeasure (shiftedGaussianConditional m d) := by
  apply cond_isProbabilityMeasure
  exact ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (by norm_num)))
    (shiftedGaussianFeasible_mass m d))

private theorem shiftedGaussianConditional_real (m d : ℕ) (s : Set (ℝ × (Fin m → ℝ))) :
    (shiftedGaussianConditional m d).real s =
      (shiftedGaussianJoint m).real (shiftedGaussianFeasible m d ∩ s) /
        (shiftedGaussianJoint m).real (shiftedGaussianFeasible m d) := by
  rw [shiftedGaussianConditional, Measure.real,
    cond_apply (measurableSet_shiftedGaussianFeasible m d),
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rfl

private theorem shiftedGaussianFeasible_real_mass (m d : ℕ) :
    (2⁻¹ : ℝ) ^ m ≤ (shiftedGaussianJoint m).real (shiftedGaussianFeasible m d) := by
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (shiftedGaussianFeasible_mass m d)
  simpa [Measure.real, ENNReal.toReal_pow, ENNReal.toReal_inv] using h

private theorem shiftedGaussianFeasible_real_pos (m d : ℕ) :
    0 < (shiftedGaussianJoint m).real (shiftedGaussianFeasible m d) :=
  (by positivity : 0 < (2⁻¹ : ℝ) ^ m).trans_le (shiftedGaussianFeasible_real_mass m d)

private theorem shiftedGaussianConditional_slack_lt {m : ℕ} (d : ℕ) (i : Fin m) {a : ℝ}
    (ha : 0 ≤ a) :
    (shiftedGaussianConditional m d).real {z | shiftedGaussianSlack d z i < a} ≤ 2 * a := by
  classical
  let S := shiftedGaussianFeasible m d
  let T := {z : ℝ × (Fin m → ℝ) | shiftedGaussianSlack d z i < a}
  have hT : MeasurableSet T := measurable_shiftedGaussianSlack d i measurableSet_Iio
  have hmass : shiftedGaussianJoint m (S ∩ T) ≤
      ENNReal.ofReal (2 * a) * shiftedGaussianJoint m S := by
    rw [shiftedGaussianJoint,
      Measure.prod_apply ((measurableSet_shiftedGaussianFeasible m d).inter hT),
      Measure.prod_apply (measurableSet_shiftedGaussianFeasible m d), ← lintegral_const_mul'
        _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    let t := |x| / Real.sqrt d
    let U : Fin m → Set ℝ := fun j ↦ if j = i then Icc (t - a) t else Iic t
    let V : Fin m → Set ℝ := fun _ ↦ Iic t
    have hS : Prod.mk x ⁻¹' S = univ.pi V := by
      ext y
      simp only [S, shiftedGaussianFeasible, mem_preimage, mem_ofPred_eq, mem_univ_pi, V, mem_Iic]
      exact forall_congr' (fun j ↦ sub_nonneg)
    have hST : Prod.mk x ⁻¹' (S ∩ T) ⊆ univ.pi U := by
      intro y hy j _
      have hyS : ∀ k, y k ≤ t := by
        intro k
        exact sub_nonneg.mp (hy.1 k)
      have hyi : t - y i < a := hy.2
      dsimp [U]
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl]
        exact ⟨by linarith, hyS i⟩
      · rw [ite_eq_right hji]
        exact hyS j
    apply (measure_mono hST).trans
    change (Measure.pi (fun _ : Fin m ↦ scalarGaussian)) (univ.pi U) ≤
      ENNReal.ofReal (2 * a) * (Measure.pi (fun _ : Fin m ↦ scalarGaussian)) (Prod.mk x ⁻¹' S)
    rw [hS, Measure.pi_pi, Measure.pi_pi,
      ← Finset.mul_prod_erase _ (fun j ↦ scalarGaussian (U j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j ↦ scalarGaussian (V j)) (Finset.mem_univ i), ← mul_assoc]
    have hrest : (∏ j ∈ Finset.univ.erase i, scalarGaussian (U j)) =
        ∏ j ∈ Finset.univ.erase i, scalarGaussian (V j) := by
      exact Finset.prod_congr rfl (fun j hj ↦ congrArg scalarGaussian
        (ite_eq_right (Finset.ne_of_mem_erase hj)))
    rw [hrest]
    gcongr
    simp only [U, V, ite_eq_left]
    have he : t - (t - a) = a := by ring
    apply (scalarGaussian_Icc_le (a := t - a) (b := t)).trans
    rw [he]
    have hz : scalarGaussian (Iic 0) ≤ scalarGaussian (Iic t) :=
      measure_mono (Iic_subset_Iic.mpr (by dsimp [t]; positivity))
    calc
      _ = ENNReal.ofReal (2 * a) * scalarGaussian (Iic 0) := by
        rw [scalarGaussian_Iic_zero]
        have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
          norm_num
        rw [hhalf, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) ha)]
        congr 1
        ring
      _ ≤ _ := by gcongr
  rw [shiftedGaussianConditional_real]
  apply (div_le_iff₀ (shiftedGaussianFeasible_real_pos m d)).2
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hmass
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr

private theorem shiftedGaussianConditional_abs_lt {m d : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) :
    (shiftedGaussianConditional m d).real {z | |z.1| < a} ≤ 4 * a := by
  let S := shiftedGaussianFeasible m d
  let T := {x : ℝ | |x| < a}
  let ν := Measure.pi (fun _ : Fin m ↦ scalarGaussian)
  let w (x : ℝ) := (scalarGaussian (Iic (|x| / Real.sqrt d))) ^ m
  have hT : MeasurableSet T := continuous_abs.measurable measurableSet_Iio
  have hprod (x : ℝ) : ν (Prod.mk x ⁻¹' S) = w x := by
    have he : Prod.mk x ⁻¹' S = univ.pi (fun _ : Fin m ↦ Iic (|x| / Real.sqrt d)) := by
      ext y
      simp only [S, shiftedGaussianFeasible, mem_preimage, mem_ofPred_eq, mem_univ_pi, mem_Iic]
      exact forall_congr' (fun j ↦ sub_nonneg)
    rw [he, Measure.pi_pi]
    simp [w]
  have hw (x y : ℝ) (hxy : |x| ≤ |y|) : w x ≤ w y :=
    pow_le_pow_left (measure_mono (Iic_subset_Iic.mpr
      (div_le_div_of_nonneg_right hxy (Real.sqrt_nonneg _)))) _
  have hle : scalarGaussian T ≤ ENNReal.ofReal (2 * a) := by
    have hsub : T ⊆ Icc (-a) a := by
      intro x hx
      have habs : |x| < a := hx
      exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
    have hh := (measure_mono hsub).trans (scalarGaussian_Icc_le (a := -a) (b := a))
    simpa only [sub_neg_eq_add, two_mul] using hh
  have hcom : (2⁻¹ : ℝ≥0∞) ≤ scalarGaussian Tᶜ := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    apply (ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    change _ ≤ scalarGaussian.real Tᶜ
    rw [probReal_compl_eq_one_sub hT]
    change scalarGaussian.real T ≤ _ at hr
    linarith
  have hfull : shiftedGaussianJoint m S = ∫⁻ x, w x ∂scalarGaussian := by
    rw [shiftedGaussianJoint, Measure.prod_apply (measurableSet_shiftedGaussianFeasible m d)]
    exact lintegral_congr hprod
  have hcut : shiftedGaussianJoint m (S ∩ Prod.fst ⁻¹' T) =
      ∫⁻ x in T, w x ∂scalarGaussian := by
    rw [shiftedGaussianJoint, Measure.prod_apply
      ((measurableSet_shiftedGaussianFeasible m d).inter (measurable_fst hT)),
      ← lintegral_indicator hT]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      rw [← hprod]
      congr 1
      ext y
      simp [hx, S]
    · rw [indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' T) = ∅ := by
        ext y
        simp [hx]
      rw [he, measure_empty]
  have hwlo : w a * (2⁻¹ : ℝ≥0∞) ≤ shiftedGaussianJoint m S := by
    calc
      _ ≤ w a * scalarGaussian Tᶜ := by gcongr
      _ = ∫⁻ _ in Tᶜ, w a ∂scalarGaussian := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Tᶜ, w x ∂scalarGaussian := by
        apply setLIntegral_mono_ae' hT.compl
        filter_upwards with x hx
        have hx' : a ≤ |x| := le_of_not_gt hx
        exact hw a x (by rwa [abs_of_nonneg ha])
      _ ≤ _ := by rw [hfull]; exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hwhi : shiftedGaussianJoint m (S ∩ Prod.fst ⁻¹' T) ≤ w a * ENNReal.ofReal (2 * a) := by
    rw [hcut]
    calc
      _ ≤ ∫⁻ _ in T, w a ∂scalarGaussian := by
        apply setLIntegral_mono_ae' hT
        filter_upwards with x hx
        have hx' : |x| < a := hx
        exact hw x a (by rw [abs_of_nonneg ha]; exact hx'.le)
      _ = w a * scalarGaussian T := setLIntegral_const _ _
      _ ≤ _ := by gcongr
  rw [shiftedGaussianConditional_real]
  apply (div_le_iff₀ (shiftedGaussianFeasible_real_pos m d)).2
  have hfin : w a ≠ ∞ := ENNReal.pow_ne_top (measure_ne_top _ _)
  have hlo := ENNReal.toReal_mono (measure_ne_top _ _) hwlo
  have hhi := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hwhi
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hlo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hhi
  have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 4 * a by positivity)
  change (shiftedGaussianJoint m).real (S ∩ Prod.fst ⁻¹' T) ≤ _ at hhi
  change _ ≤ (shiftedGaussianJoint m).real S at hlo
  change _ ≤ 4 * a * (shiftedGaussianJoint m).real S
  calc
    _ ≤ (w a).toReal * (2 * a) := hhi
    _ = 4 * a * ((w a).toReal * 2⁻¹) := by ring
    _ ≤ _ := hmul

private def shiftedGaussianTailEvent (m : ℕ) (b : ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {z | b < |z.1|} ∪ ⋃ i : Fin m, {z | b < |z.2 i|}

private theorem measurableSet_shiftedGaussianTailEvent (m : ℕ) (b : ℝ) :
    MeasurableSet (shiftedGaussianTailEvent m b) :=
  (continuous_fst.abs.measurable measurableSet_Ioi).union (MeasurableSet.iUnion (fun i ↦
    (continuous_abs.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
      measurableSet_Ioi))

private theorem shiftedGaussianConditional_tail_le (m d : ℕ) (b : ℝ) :
    (shiftedGaussianConditional m d).real (shiftedGaussianTailEvent m b) ≤
      ((2 : ℝ) ^ m) * ((m : ℝ) + 1) * (2 * Real.exp (1 / 2 - b)) := by
  let S := {x : ℝ | b < |x|}
  let ν := Measure.pi (fun _ : Fin m ↦ scalarGaussian)
  have hS : MeasurableSet S := continuous_abs.measurable measurableSet_Ioi
  have h₁ : MeasurePreserving (Prod.fst : ℝ × (Fin m → ℝ) → ℝ) (shiftedGaussianJoint m)
      scalarGaussian := measurePreserving_fst
  have h₂ (i : Fin m) : MeasurePreserving (fun z : ℝ × (Fin m → ℝ) ↦ z.2 i)
      (shiftedGaussianJoint m) scalarGaussian :=
    (measurePreserving_eval (fun _ : Fin m ↦ scalarGaussian) i).comp
      (measurePreserving_snd (μ := scalarGaussian) (ν := ν))
  have hsum : (shiftedGaussianJoint m).real (shiftedGaussianTailEvent m b) ≤
      ((m : ℝ) + 1) * (2 * Real.exp (1 / 2 - b)) := by
    let T (i : Fin m) : Set (ℝ × (Fin m → ℝ)) := {z | b < |z.2 i|}
    change (shiftedGaussianJoint m).real ((Prod.fst ⁻¹' S) ∪ ⋃ i, T i) ≤ _
    refine ((measureReal_union_le (Prod.fst ⁻¹' S) (⋃ i, T i)).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le T))).trans ?_
    have h₁' := congrArg ENNReal.toReal (h₁.measure_preimage hS.nullMeasurableSet)
    have h₂' (i : Fin m) := congrArg ENNReal.toReal ((h₂ i).measure_preimage hS.nullMeasurableSet)
    change (shiftedGaussianJoint m).real (Prod.fst ⁻¹' S) +
      ∑ i : Fin m, (shiftedGaussianJoint m).real ((fun z ↦ z.2 i) ⁻¹' S) ≤ _
    simp_rw [Measure.real, h₁', h₂']
    have hbound := scalarGaussian_abs_tail_le b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (scalarGaussian S).toReal ≤ 2 * Real.exp (1 / 2 - b) at hbound
    calc
      _ = ((m : ℝ) + 1) * (scalarGaussian S).toReal := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)
  rw [shiftedGaussianConditional_real, mul_assoc]
  have hsub : shiftedGaussianFeasible m d ∩ shiftedGaussianTailEvent m b ⊆
      shiftedGaussianTailEvent m b := inter_subset_right
  have hnum := (measureReal_mono (μ := shiftedGaussianJoint m) hsub).trans hsum
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
  have hmass := shiftedGaussianFeasible_real_mass m d
  have hpow : 0 < ((2 : ℝ)⁻¹)^m := by positivity
  have hdenom := shiftedGaussianFeasible_real_pos m d
  rw [div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hi := inv_anti₀ hpow hmass
  simpa [inv_pow] using hi

private def shiftedGaussianBadEvent (n m d : ℕ) : Set (ℝ × (Fin m → ℝ)) :=
  ({z | |z.1| < ((n : ℝ) ^ 2)⁻¹} ∪
    ⋃ i : Fin m, {z | shiftedGaussianSlack d z i < ((n : ℝ) ^ 4)⁻¹}) ∪
      shiftedGaussianTailEvent m ((n : ℝ) ^ 2)

private theorem measurableSet_shiftedGaussianBadEvent (n m d : ℕ) :
    MeasurableSet (shiftedGaussianBadEvent n m d) :=
  ((continuous_fst.abs.measurable measurableSet_Iio).union (MeasurableSet.iUnion (fun i ↦
    (measurable_shiftedGaussianSlack d i) measurableSet_Iio))).union
      (measurableSet_shiftedGaussianTailEvent _ _)

private theorem shiftedGaussianBadEvent_highProbability_compl (m d : ℕ → ℕ)
    (hm : ∀ n, m n ≤ n) :
    withHighProbability (fun n ↦ shiftedGaussianConditional (m n) (d n))
      (fun n ↦ (shiftedGaussianBadEvent n (m n) (d n))ᶜ) := by
  let ν (n : ℕ) := shiftedGaussianConditional (m n) (d n)
  let B (n : ℕ) := shiftedGaussianBadEvent n (m n) (d n)
  have htail (n : ℕ) (hn : 3 ≤ n) :
      (ν n).real (shiftedGaussianTailEvent (m n) ((n : ℝ) ^ 2)) ≤
        2 * Real.exp (2 - (n : ℝ)) := by
    have hnn : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      convert Real.add_one_le_exp (1 : ℝ) using 1
      norm_num
    have hp : (2 : ℝ) ^ m n ≤ Real.exp (n : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (hm n)
        _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 _
        _ = _ := by rw [← Real.exp_natCast_mul, mul_one]
    have hn' : (m n : ℝ) + 1 ≤ Real.exp (n : ℝ) :=
      (add_le_add (by exact_mod_cast hm n : (m n : ℝ) ≤ n) le_rfl).trans
        (Real.add_one_le_exp (n : ℝ))
    calc
      _ ≤ (2 : ℝ) ^ m n * ((m n : ℝ) + 1) * (2 * Real.exp (1 / 2 - (n : ℝ) ^ 2)) :=
        shiftedGaussianConditional_tail_le _ _ _
      _ ≤ Real.exp (n : ℝ) * Real.exp (n : ℝ) * (2 * Real.exp (1 / 2 - (n : ℝ) ^ 2)) := by
        gcongr
      _ = 2 * Real.exp ((n : ℝ) + n + (1 / 2 - (n : ℝ) ^ 2)) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := by gcongr; nlinarith only [mul_nonneg (sub_nonneg.mpr hnn) hn₀]
  have hbnd : ∀ᶠ n : ℕ in atTop,
      (ν n).real (B n) ≤ 6 / (n : ℝ) + 2 * Real.exp (2 - (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hn₃ : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn₀ : 0 < (n : ℝ) := by positivity
    let a := ((n : ℝ) ^ 2)⁻¹
    let c := ((n : ℝ) ^ 4)⁻¹
    have ha : a ≤ 1 / 4 := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      apply inv_anti₀ (by norm_num)
      nlinarith [sq_nonneg ((n : ℝ) - 3)]
    have hsmall : (ν n).real (⋃ i : Fin (m n), {z | shiftedGaussianSlack (d n) z i < c}) ≤
        (m n : ℝ) * (2 * c) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc
        _ ≤ ∑ _i : Fin (m n), (2 * c) := Finset.sum_le_sum (fun i _ ↦
          shiftedGaussianConditional_slack_lt (d n) i (by dsimp [c]; positivity))
        _ = _ := by simp [nsmul_eq_mul]
    have hm' : (m n : ℝ) ≤ n := by exact_mod_cast hm n
    have hc : (m n : ℝ) * (2 * c) ≤ 2 / (n : ℝ) := by
      calc
        _ ≤ (n : ℝ) * (2 * c) := by gcongr
        _ = 2 * (((n : ℝ) ^ 3)⁻¹) := by dsimp [c]; field_simp
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          gcongr
          nlinarith [mul_nonneg (sub_nonneg.mpr hn₃) (sq_nonneg (n : ℝ))]
    have ha' : 4 * a ≤ 4 / (n : ℝ) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hn₀ ?_) (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr hn₃) hn₀.le]
    have hcentral := shiftedGaussianConditional_abs_lt (m := m n) (d := d n)
      (show 0 ≤ a by dsimp [a]; positivity) ha
    have hu := (measureReal_union_le (μ := ν n)
      {z | |z.1| < a} (⋃ i : Fin (m n), {z | shiftedGaussianSlack (d n) z i < c})).trans
        (add_le_add (hcentral.trans ha') (hsmall.trans hc))
    have ht := (measureReal_union_le (μ := ν n) _
      (shiftedGaussianTailEvent (m n) ((n : ℝ) ^ 2))).trans (add_le_add hu (htail n hn))
    change (ν n).real (B n) ≤ _ at ht
    convert ht using 1
    ring
  have he : Tendsto (fun n : ℕ ↦ 2 * Real.exp (2 - (n : ℝ))) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ ↦ (2 : ℝ) - n) atTop atBot :=
      tendsto_atBot.2 (fun r ↦
        ((tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (2 - r)).mono
          (fun n hn ↦ by linarith))
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hs).const_mul 2
  have hsum : Tendsto (fun n : ℕ ↦ 6 / (n : ℝ) + 2 * Real.exp (2 - (n : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).add he
  have hfail : Tendsto (fun n ↦ (ν n).real (B n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall (fun _ ↦ measureReal_nonneg)) hbnd
  change Tendsto (fun n ↦ (ν n).real (B n)ᶜ) atTop (𝓝 1)
  have heq (n : ℕ) : (ν n).real (B n)ᶜ = 1 - (ν n).real (B n) :=
    probReal_compl_eq_one_sub (measurableSet_shiftedGaussianBadEvent _ _ _)
  simp_rw [heq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail

private theorem shiftedGaussianBadEvent_compl_mono {m d : ℕ → ℕ} (hm : ∀ n, m n ≤ n)
    (T : ∀ n, Set (ℝ × (Fin (m n) → ℝ)))
    (hT : ∀ᶠ n : ℕ in atTop, (shiftedGaussianBadEvent n (m n) (d n))ᶜ ⊆ T n) :
    withHighProbability (fun n ↦ shiftedGaussianConditional (m n) (d n)) T :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (shiftedGaussianBadEvent_highProbability_compl m d hm)
    tendsto_const_nhds (hT.mono (fun _ h ↦ measureReal_mono h))
    (Eventually.of_forall (fun _ ↦ by simp))

private theorem shiftedGaussian_good_slacks {n m d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {z : ℝ × (Fin m → ℝ)} (hz : z ∉ shiftedGaussianBadEvent n m d) (i : Fin m) :
    ((n : ℝ) ^ 4)⁻¹ ≤ shiftedGaussianSlack d z i ∧ shiftedGaussianSlack d z i ≤ (n : ℝ) ^ 4 := by
  have hsmall : ¬ shiftedGaussianSlack d z i < ((n : ℝ) ^ 4)⁻¹ := fun h ↦
    hz (Or.inl (Or.inr (mem_iUnion.2 ⟨i, h⟩)))
  have hfst : |z.1| ≤ (n : ℝ) ^ 2 := le_of_not_gt (fun h ↦ hz (Or.inr (Or.inl h)))
  have hsnd : |z.2 i| ≤ (n : ℝ) ^ 2 :=
    le_of_not_gt (fun h ↦ hz (Or.inr (Or.inr (mem_iUnion.2 ⟨i, h⟩))))
  have hroot : 1 ≤ Real.sqrt d := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hd : (1 : ℝ) ≤ d)
  have hshift : |z.1| / Real.sqrt d ≤ |z.1| := div_le_self (abs_nonneg _) hroot
  have hni : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (2 : ℝ) ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hsq : (2 : ℝ) * (n : ℝ)^2 ≤ (n : ℝ)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hnn (sq_nonneg (n : ℝ))]
  refine ⟨le_of_not_gt hsmall, ?_⟩
  unfold shiftedGaussianSlack
  linarith only [hfst, hsnd, hshift, hsq, neg_abs_le (z.2 i)]

/-- **Proposition 6.10.** The conditional shifted slacks are between
`n⁻⁴` and `n⁴` simultaneously with high probability. -/
theorem proposition_6_10 (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n)
    (hd : ∀ᶠ n : ℕ in atTop, 1 ≤ n - m n) :
    withHighProbability (fun n ↦ shiftedGaussianConditional (m n) (n - m n))
      (fun n ↦ {z | ∀ i, ((n : ℝ) ^ 4)⁻¹ ≤ shiftedGaussianSlack (n - m n) z i ∧
        shiftedGaussianSlack (n - m n) z i ≤ (n : ℝ) ^ 4}) := by
  apply shiftedGaussianBadEvent_compl_mono hm
  filter_upwards [eventually_ge_atTop (2 : ℕ), hd] with n hn hd
  exact fun _ hz i ↦ shiftedGaussian_good_slacks hn hd hz i

/-- **Exercise 6.4.** Under the same conditioning, the shared absolute
Gaussian coordinate is between `n⁻²` and `n²` with high probability. -/
theorem exercise_6_4 (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) :
    withHighProbability (fun n ↦ shiftedGaussianConditional (m n) (n - m n))
      (fun n ↦ {z | ((n : ℝ) ^ 2)⁻¹ ≤ |z.1| ∧ |z.1| ≤ (n : ℝ) ^ 2}) := by
  apply shiftedGaussianBadEvent_compl_mono hm
  exact Eventually.of_forall (fun _ _ hz ↦ ⟨le_of_not_gt (fun h ↦ hz (Or.inl (Or.inl h))),
    le_of_not_gt (fun h ↦ hz (Or.inr (Or.inl h)))⟩)

/-- **Proposition 6.9.** Dividing the shared-shift slacks by the shift
preserves simultaneous polynomial bounds. The printed exponent seven
works uniformly over the admissible dimensions. -/
theorem proposition_6_9 (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n)
    (hd : ∀ᶠ n : ℕ in atTop, 1 ≤ n - m n) :
    withHighProbability (fun n ↦ shiftedGaussianConditional (m n) (n - m n))
      (fun n ↦ {z | ∀ i, ((n : ℝ) ^ 7)⁻¹ ≤ 1 - Real.sqrt (n - m n : ℕ) * z.2 i / |z.1| ∧
        1 - Real.sqrt (n - m n : ℕ) * z.2 i / |z.1| ≤ (n : ℝ) ^ 7}) := by
  apply shiftedGaussianBadEvent_compl_mono hm
  filter_upwards [eventually_ge_atTop (2 : ℕ), hd] with n hn hd
  intro z hz i
  let r : ℝ := n
  let s := Real.sqrt (n - m n : ℕ)
  let t := |z.1|
  let u := shiftedGaussianSlack (n - m n) z i
  have hr₂ : 2 ≤ r := by change (2 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hr : 0 < r := by linarith
  have hu := shiftedGaussian_good_slacks hn hd hz i
  have htlo : (r ^ 2)⁻¹ ≤ t := le_of_not_gt (fun h ↦ hz (Or.inl (Or.inl h)))
  have hthi : t ≤ r ^ 2 := le_of_not_gt (fun h ↦ hz (Or.inr (Or.inl h)))
  have ht : 0 < t := lt_of_lt_of_le (by positivity) htlo
  have hslo : 1 ≤ s := by
    simpa [s] using Real.sqrt_le_sqrt (by exact_mod_cast hd : (1 : ℝ) ≤ ↑(n - m n))
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hslo
  have hshi : s ≤ r := by
    dsimp [s]
    apply (Real.sqrt_le_iff.mpr ⟨hr.le, ?_⟩)
    have hle : ((n - m n : ℕ) : ℝ) ≤ r := by
      change ((n - m n : ℕ) : ℝ) ≤ (n : ℝ)
      exact_mod_cast Nat.sub_le n (m n)
    exact hle.trans (by nlinarith only [mul_nonneg (show 0 ≤ r - 1 by linarith) hr.le])
  have heq : 1 - s * z.2 i / t = s / t * u := by
    change 1 - s * z.2 i / t = s / t * (t / s - z.2 i)
    field_simp [ht.ne', hs.ne']
  have hlo : (r ^ 3)⁻¹ ≤ s / t := by
    apply (le_div_iff₀ ht).2
    calc
      _ ≤ (r ^ 3)⁻¹ * r ^ 2 := mul_le_mul_of_nonneg_left hthi (by positivity)
      _ = r⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      _ ≤ _ := hslo
  have hhi : s / t ≤ r ^ 3 := by
    apply (div_le_iff₀ ht).2
    calc
      _ ≤ r := hshi
      _ = r ^ 3 * (r ^ 2)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left htlo (by positivity)
  change (r ^ 7)⁻¹ ≤ 1 - s * z.2 i / t ∧ 1 - s * z.2 i / t ≤ r ^ 7
  rw [heq]
  constructor
  · calc
      _ = (r ^ 3)⁻¹ * (r ^ 4)⁻¹ := by rw [← mul_inv, ← pow_add]
      _ ≤ _ := mul_le_mul hlo hu.1 (by positivity) (by positivity)
  · calc
      _ ≤ r ^ 3 * r ^ 4 := mul_le_mul hhi hu.2 ((by positivity : 0 ≤ (r ^ 4)⁻¹).trans hu.1)
        (by positivity)
      _ = _ := by ring

end Ye
