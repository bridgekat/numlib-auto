/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
/-
Adapted from Grunbaum/ProbabilityCore.lean in alphaXiv/feige-231f2e0b at
commit 50b0b2de0940b7f8ebc8c7c9fd628803f4283ba4. The probability lemmas have
been extracted and updated for the current Mathlib API.
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.CDF
import Mathlib.Topology.Order.IntermediateValue

/-!
# A concave CDF power at the mean

The probability integral transform for a continuous CDF and Jensen's
inequality bound a concave power of the CDF evaluated at the mean.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace ProbabilityTheory

section CDF

private lemma continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim,
    StieltjesFunction.rightLim_eq]
  apply le_antisymm
  · exact (monotone_cdf μ).leftLim_le le_rfl
  · have hzero : (cdf μ).measure {x} = 0 := by
      rw [measure_cdf μ]
      exact measure_singleton x
    rw [StieltjesFunction.measure_singleton] at hzero
    exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hzero)

private lemma measure_cdf_preimage_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    μ ((cdf μ) ⁻¹' Iic u) = ENNReal.ofReal u := by
  let F : ℝ → ℝ := cdf μ
  let S : Set ℝ := F ⁻¹' Iic u
  have hF_cont : Continuous F := by
    simpa [F] using continuous_cdf_of_noAtoms μ
  have hF_mono : Monotone F := by
    simpa [F] using monotone_cdf μ
  have hS_closed : IsClosed S := isClosed_Iic.preimage hF_cont
  obtain ⟨b, hb⟩ :=
    eventually_atTop.1 ((tendsto_cdf_atTop μ).eventually_const_lt hu1)
  have hS_bdd : BddAbove S := by
    refine ⟨b, ?_⟩
    intro x hx
    change F x ≤ u at hx
    apply le_of_not_gt
    intro hbx
    exact (not_lt_of_ge hx) (hb x hbx.le)
  by_cases hS_nonempty : S.Nonempty
  · let q := sSup S
    have hq : IsGreatest S q :=
      hS_closed.isGreatest_csSup hS_nonempty hS_bdd
    have hFq_le : F q ≤ u := hq.1
    have hFq : F q = u := by
      apply le_antisymm hFq_le
      rcases eq_or_lt_of_le hu0 with hu | hu
      · subst u
        simpa [F] using cdf_nonneg μ q
      · obtain ⟨y, hy⟩ : ∃ y, F y = u :=
          mem_range_of_exists_le_of_exists_ge hF_cont
            ⟨q, hFq_le⟩ ⟨b, (hb b le_rfl).le⟩
        have hyS : y ∈ S := by
          change F y ≤ u
          exact hy.le
        calc
          u = F y := hy.symm
          _ ≤ F q := hF_mono (hq.2 hyS)
    have hS : S = Iic q := by
      apply Subset.antisymm
      · exact hq.2
      · intro x hx
        change F x ≤ u
        exact (hF_mono hx).trans hFq_le
    change μ S = ENNReal.ofReal u
    rw [hS, ← ofReal_cdf μ q]
    simpa [F] using congrArg ENNReal.ofReal hFq
  · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS_nonempty
    have hu_not_pos : ¬ 0 < u := by
      intro hu
      have heventually : ∀ᶠ x in atBot, F x < u := by
        simpa [F] using (tendsto_cdf_atBot μ).eventually_lt_const hu
      obtain ⟨x, hx⟩ := heventually.exists
      apply hS_nonempty
      refine ⟨x, ?_⟩
      change F x ≤ u
      exact hx.le
    have hu : u = 0 := le_antisymm (not_lt.mp hu_not_pos) hu0
    change μ S = ENNReal.ofReal u
    simp [hS_empty, hu]

open _root_.unitInterval in
private def cdfToUnitInterval (μ : Measure ℝ) (x : ℝ) : I :=
  ⟨cdf μ x, cdf_nonneg μ x, cdf_le_one μ x⟩

open _root_.unitInterval in
private lemma measurable_cdfToUnitInterval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Measurable (cdfToUnitInterval μ) :=
  (continuous_cdf_of_noAtoms μ).measurable.subtype_mk

open _root_.unitInterval in
private theorem map_cdfToUnitInterval_apply_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (u : I) :
    μ.map (cdfToUnitInterval μ) (Iic u) = ENNReal.ofReal (u : ℝ) := by
  rw [Measure.map_apply (measurable_cdfToUnitInterval μ) measurableSet_Iic]
  by_cases hu : (u : ℝ) = 1
  · have hpre : cdfToUnitInterval μ ⁻¹' Iic u = Set.univ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      change cdf μ x ≤ (u : ℝ)
      simpa [hu] using cdf_le_one μ x
    simp [hpre, hu]
  · have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu
    have hpre :
        cdfToUnitInterval μ ⁻¹' Iic u = (cdf μ) ⁻¹' Iic (u : ℝ) := by
      ext x
      rfl
    rw [hpre]
    exact measure_cdf_preimage_Iic μ (u : ℝ) u.2.1 hu1

end CDF

section LayerCake

private lemma Integrable.integral_eq_integral_Ioc_meas_lt'
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {M : ℝ}
    (f_intble : Integrable f μ) (f_nn : 0 ≤ᵐ[μ] f)
    (f_bdd : f ≤ᵐ[μ] fun _ ↦ M) :
    ∫ ω, f ω ∂μ = ∫ t in Ioc 0 M, μ.real {a : α | t < f a} := by
  rw [f_intble.integral_eq_integral_meas_lt f_nn]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    nullMeasurableSet_Ioi Ioc_subset_Ioi_self ?_]
  apply Eventually.of_forall
  intro t ht
  have htM : M < t := by
    simp_all only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le]
  have obs : μ {a | M < f a} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [f_bdd] with a ha using not_lt.mpr ha
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  exact Or.inl <| measure_mono_null (fun a ha ↦ htM.trans ha) obs

private theorem integral_cdf_rpow_inv_natCast (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (hn : n ≠ 0) :
    (∫ x, (cdf μ x) ^ ((n : ℝ)⁻¹) ∂μ) = (n : ℝ) / (n + 1) := by
  let F : ℝ → ℝ := cdf μ
  let G : ℝ → ℝ := fun x ↦ F x ^ ((n : ℝ)⁻¹)
  have hp : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hF_cont : Continuous F := by
    simpa [F] using continuous_cdf_of_noAtoms μ
  have hG_cont : Continuous G :=
    (Real.continuous_rpow_const hp).comp hF_cont
  have hG_nonneg (x : ℝ) : 0 ≤ G x :=
    Real.rpow_nonneg (by simpa [F] using cdf_nonneg μ x) _
  have hG_le_one (x : ℝ) : G x ≤ 1 :=
    Real.rpow_le_one (by simpa [F] using cdf_nonneg μ x)
      (by simpa [F] using cdf_le_one μ x) hp
  have hG_int : Integrable G μ :=
    Integrable.of_bound hG_cont.aestronglyMeasurable 1 <|
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg x)]
        exact hG_le_one x
  change (∫ x, G x ∂μ) = _
  rw [Integrable.integral_eq_integral_Ioc_meas_lt' hG_int
    (Eventually.of_forall hG_nonneg) (Eventually.of_forall hG_le_one)]
  calc
    (∫ t in Ioc (0 : ℝ) 1, μ.real {x | t < G x}) =
        ∫ t in Ioc (0 : ℝ) 1, (1 - t ^ n) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hempty : {x | (1 : ℝ) < G x} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact (not_lt_of_ge (hG_le_one x)) hx
        simp [hempty]
      · have ht0 : 0 ≤ t := ht.1.le
        have hu0 : 0 ≤ t ^ n := pow_nonneg ht0 n
        have hu1 : t ^ n < 1 := pow_lt_one₀ ht0 ht1 hn
        have hsub :
            μ {x | F x ≤ t ^ n} = ENNReal.ofReal (t ^ n) := by
          change μ (F ⁻¹' Iic (t ^ n)) = ENNReal.ofReal (t ^ n)
          simpa [F] using measure_cdf_preimage_Iic μ (t ^ n) hu0 hu1
        have hsub_meas : MeasurableSet {x | F x ≤ t ^ n} :=
          measurableSet_Iic.preimage hF_cont.measurable
        have htail : {x | t < G x} = {x | F x ≤ t ^ n}ᶜ := by
          ext x
          simp only [mem_ofPred_eq, mem_compl_iff]
          rw [← pow_lt_pow_iff_left₀ ht0 (hG_nonneg x) hn,
            Real.rpow_inv_natCast_pow (by simpa [F] using cdf_nonneg μ x) hn]
          simp
        have hsub_real : μ.real {x | F x ≤ t ^ n} = t ^ n := by
          rw [measureReal_def, hsub, ENNReal.toReal_ofReal hu0]
        change μ.real {x | t < G x} = 1 - t ^ n
        rw [htail, probReal_compl_eq_one_sub hsub_meas, hsub_real]
    _ = ∫ t in (0 : ℝ)..1, (1 - t ^ n) :=
      (intervalIntegral.integral_of_le zero_le_one).symm
    _ = (n : ℝ) / (n + 1) := by
      have hlin :
          (∫ t : ℝ in (0 : ℝ)..1, (1 - t ^ n)) =
            (∫ _t : ℝ in (0 : ℝ)..1, (1 : ℝ)) -
              ∫ t : ℝ in (0 : ℝ)..1, t ^ n := by
        simpa only using
          (intervalIntegral.integral_sub
            (f := fun _ : ℝ ↦ 1) (g := fun t : ℝ ↦ t ^ n)
            intervalIntegrable_const
            ((continuous_id.pow n).intervalIntegrable 0 1))
      rw [hlin,
        integral_one, integral_pow]
      (norm_num [Nat.cast_add];
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity];
        ring)

end LayerCake

section Jensen

/-- If the $n$th root of a continuous CDF is concave on an interval containing
the support of its distribution, its value at the mean is at least $n/(n+1)$. -/
theorem cdf_rpow_inv_natCast_le_at_mean
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (hn : n ≠ 0) (m : ℝ)
    (hconc : ConcaveOn ℝ (Ici m)
      (fun x ↦ (cdf μ x) ^ ((n : ℝ)⁻¹)))
    (hsupport : ∀ᵐ x ∂μ, x ∈ Ici m)
    (hid : Integrable (fun x : ℝ ↦ x) μ) :
    (n : ℝ) / (n + 1) ≤
      (cdf μ (∫ x : ℝ, x ∂μ)) ^ ((n : ℝ)⁻¹) := by
  let G : ℝ → ℝ := fun x ↦ (cdf μ x) ^ ((n : ℝ)⁻¹)
  have hp : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hG_cont : Continuous G :=
    (Real.continuous_rpow_const hp).comp (continuous_cdf_of_noAtoms μ)
  have hG_nonneg (x : ℝ) : 0 ≤ G x :=
    Real.rpow_nonneg (cdf_nonneg μ x) _
  have hG_le_one (x : ℝ) : G x ≤ 1 :=
    Real.rpow_le_one (cdf_nonneg μ x) (cdf_le_one μ x) hp
  have hG_int : Integrable G μ :=
    Integrable.of_bound hG_cont.aestronglyMeasurable 1 <|
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg x)]
        exact hG_le_one x
  calc
    (n : ℝ) / (n + 1) = ∫ x, G x ∂μ := by
      simpa [G] using (integral_cdf_rpow_inv_natCast μ hn).symm
    _ ≤ G (∫ x : ℝ, x ∂μ) := by
      simpa [G, Function.comp_def] using
        hconc.le_map_integral hG_cont.continuousOn isClosed_Ici
          hsupport hid hG_int

end Jensen

end ProbabilityTheory
