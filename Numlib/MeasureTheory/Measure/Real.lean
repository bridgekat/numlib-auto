/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Order.Basic

/-!
# Limits of probabilities of finite intersections

The finite union bound yields a limit theorem for the probability of an intersection of events
when the sum of the individual failure probabilities tends to zero. The probability space and
the finite index set can both vary along a filter.

## Main results

* `MeasureTheory.tendsto_measureReal_biInter_one_of_sum_compl_tendsto_zero` proves this limit
  for intersections over subsets of the finite index sets used to bound failure.
-/

open Filter Set Topology

namespace MeasureTheory

/-- If the sum of the failure probabilities over a finite family tends to zero, then the
probability of the intersection over any subfamily tends to one. Both families and their
probability spaces may vary along the indexing filter. -/
theorem tendsto_measureReal_biInter_one_of_sum_compl_tendsto_zero
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {J : Type*} (E : (i : ι) → J → Set (Ω i)) (s t : ι → Finset J)
    (hE : ∀ i j, j ∈ t i → MeasurableSet (E i j))
    (hst : ∀ i, s i ⊆ t i)
    (h : Tendsto (fun i => ∑ j ∈ t i, (μ i).real (E i j)ᶜ) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real (⋂ j ∈ s i, E i j)) l (𝓝 1) := by
  have hlower : Tendsto (fun i => 1 - ∑ j ∈ t i, (μ i).real (E i j)ᶜ) l (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds (fun i => ?_)
    (fun _ => measureReal_le_one)
  have hmeas : MeasurableSet (⋂ j ∈ s i, E i j) :=
    (s i).measurableSet_biInter (fun j hj => hE i j (hst i hj))
  have hsum : (μ i).real (⋃ j ∈ s i, (E i j)ᶜ) ≤ ∑ j ∈ t i, (μ i).real (E i j)ᶜ :=
    (measureReal_biUnion_finset_le (s i) (fun j => (E i j)ᶜ)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (hst i) (fun _ _ _ => measureReal_nonneg))
  rw [← compl_iInter₂, measureReal_compl hmeas] at hsum
  simp at hsum
  linarith

end MeasureTheory
