/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.MeasureTheory.Measure.Real

/-!
# Chapter 6.1. One-step analysis

This section introduces high-probability events for families indexed by dimension and treats
intersections of families whose summed failure probabilities vanish.

## Main definitions

* `Ye.withHighProbability` expresses that the probabilities tend to one.

## Main results

* `Ye.lemma_6_1` proves high probability for intersections using the union bound.

## Deviations from the source

* **Lemma 6.1** (Reading). Each event may depend on the dimension, as in the applications in
  this chapter.
-/

open Filter Set Topology MeasureTheory

namespace Ye

/-- An event in each dimension holds with high probability if its probability tends to one as
the dimension tends to infinity. -/
def withHighProbability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (E : (n : ℕ) → Set (Ω n)) : Prop :=
  Tendsto (fun n => (μ n).real (E n)) atTop (𝓝 1)

/-- **Lemma 6.1.** If the sum of the failure probabilities of $n$ events in dimension $n$
tends to zero, then the intersection of any initial $m(n)\le n$ of these events holds with
high probability. The dimension parameter on the events is implicit in the book. -/
theorem lemma_6_1 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (E : (n : ℕ) → ℕ → Set (Ω n)) (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n)
    (hE : ∀ n j, j < n → MeasurableSet (E n j))
    (h : Tendsto (fun n => ∑ j ∈ Finset.range n, (μ n).real (E n j)ᶜ) atTop (𝓝 0)) :
    withHighProbability μ (fun n => ⋂ j ∈ Finset.range (m n), E n j) :=
  tendsto_measureReal_biInter_one_of_sum_compl_tendsto_zero μ E
    (fun n => Finset.range (m n)) Finset.range
    (fun n j hj => hE n j (Finset.mem_range.1 hj)) (fun n => Finset.range_mono (hm n)) h

end Ye
