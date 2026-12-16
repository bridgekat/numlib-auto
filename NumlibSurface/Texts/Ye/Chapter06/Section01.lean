/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.MeasureTheory.Measure.Real

/-!
# Ye, Section 6.1: One-step analysis

This module begins Chapter 6 of [ye1997interior], the average-case analysis of interior-point
algorithms. An event, given for every dimension $n$, holds **with high probability** if its
probability tends to one as $n \to \infty$. Lemma 6.1 is the union bound in this language: if the
failure probabilities of the events $E_1, \dots, E_n$ sum to a quantity that tends to zero, then
their intersection holds with high probability. The proof specializes
`Numlib.MeasureTheory.Measure.Real`.

## Main definitions

* `Ye.withHighProbability`: the probability of the event in dimension $n$ tends to one.

## Main results

* Lemma 6.1, `Ye.lemma_6_1`: intersections of events with vanishing total failure probability hold
  with high probability.

## Deviations from the source

* **Lemma 6.1** (reading). The events $E_j$ may depend on the dimension $n$, as in the applications
  of the chapter. See `Ye.lemma_6_1`.
-/

open Filter Set Topology MeasureTheory

namespace Ye

/-- An event in each dimension holds with high probability if its probability tends to one as
the dimension tends to infinity. -/
def withHighProbability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (E : (n : ℕ) → Set (Ω n)) : Prop :=
  Tendsto (fun n => (μ n).real (E n)) atTop (𝓝 1)

/-- **Lemma 6.1** of [ye1997interior]. For each dimension $n$ let $\mu_n$ be a probability measure
and $E_{n,0}, E_{n,1}, \dots$ events, measurable for $j < n$, and let $m(n) \le n$. If
$\sum_{j<n} \Pr_{\mu_n}(\overline{E_{n,j}}) \to 0$, then the intersection
$\bigcap_{j < m(n)} E_{n,j}$ holds with high probability.

**Reading.** The source writes the events as $E_j$, without the dimension. The applications in
Chapter 6 use events that depend on $n$, so the events are indexed by $n$ and $j$. -/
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
