/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Differentiation of parameter integrals over compact sets
-/

open Filter Function Set
open scoped Topology

namespace MeasureTheory

variable {X A Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace A] [T2Space A] [MeasurableSpace A] [OpensMeasurableSpace A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable {μ : Measure A} [IsLocallyFiniteMeasure μ] {K : Set A}
variable {F : X → A → Y} {D : X → A → X →L[ℝ] Y}

omit [T2Space A] [MeasurableSpace A] [OpensMeasurableSpace A] [FiniteDimensional ℝ Y] in
private theorem compact_parameter_bound (hK : IsCompact K) (hD : Continuous (uncurry D))
    (x : X) : ∃ C : ℝ, ∀ z ∈ Metric.closedBall x 1, ∀ a ∈ K, ‖D z a‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    hD.continuousOn
  exact ⟨C, fun z hz a ha ↦ hC (z, a) ⟨hz, ha⟩⟩

/-- A jointly continuous family with a jointly continuous derivative can be
differentiated under a set integral over a compact parameter set. -/
theorem hasFDerivAt_setIntegral_of_isCompact (hK : IsCompact K) (hKm : MeasurableSet K)
    (hF : Continuous (uncurry F)) (hD : Continuous (uncurry D))
    (hd : ∀ x, ∀ a ∈ K, HasFDerivAt (F · a) (D x a) x) (x : X) :
    HasFDerivAt (fun z ↦ ∫ a in K, F z a ∂μ) (∫ a in K, D x a ∂μ) x := by
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := compact_parameter_bound hK hD x
  have hf (z : X) : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)
  have hdx : Continuous (D x) := hD.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (.of_forall fun z ↦ (hf z).aestronglyMeasurable)
    ((hf x).continuousOn.integrableOn_compact hK) hdx.aestronglyMeasurable
    ((ae_restrict_mem hKm).mono fun a ha z hz ↦ hC z hz a ha)
    (integrable_const C) ((ae_restrict_mem hKm).mono fun a ha z _ ↦ hd z a ha)

/-- In the same setting, the parameter integral has a continuous Fréchet derivative. -/
theorem contDiff_one_setIntegral_of_isCompact (hK : IsCompact K) (hKm : MeasurableSet K)
    (hF : Continuous (uncurry F)) (hD : Continuous (uncurry D))
    (hd : ∀ x, ∀ a ∈ K, HasFDerivAt (F · a) (D x a) x) :
    ContDiff ℝ 1 (fun z ↦ ∫ a in K, F z a ∂μ) := by
  have hDeriv := hasFDerivAt_setIntegral_of_isCompact (μ := μ) hK hKm hF hD hd
  refine contDiff_one_iff_fderiv.2 ⟨fun x ↦ (hDeriv x).differentiableAt, ?_⟩
  have he : fderiv ℝ (fun z ↦ ∫ a in K, F z a ∂μ) =
      fun x ↦ ∫ a in K, D x a ∂μ := funext fun x ↦ (hDeriv x).fderiv
  rw [he]
  rw [continuous_iff_continuousAt]
  intro x
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := compact_parameter_bound hK hD x
  refine continuousAt_of_dominated
    (.of_forall fun z ↦ (hD.comp (continuous_const.prodMk continuous_id) :
      Continuous (D z)).aestronglyMeasurable) ?_ (integrable_const C) ?_
  · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with z hz
    exact (ae_restrict_mem hKm).mono fun a ha ↦ hC z hz a ha
  · exact .of_forall fun a ↦ (hD.comp (continuous_id.prodMk continuous_const) :
      Continuous fun z ↦ D z a).continuousAt

end MeasureTheory
