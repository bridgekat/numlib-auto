/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Eventual sequential lifts and lower hemicontinuity

Lower hemicontinuity at a first-countable point is equivalent to eventual
sequential lifting at every point of the fiber when the range is first countable.
Applied to the inverse correspondence of a single-valued map, this characterizes
openness.
-/

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Lower hemicontinuity is equivalent to the existence of convergent lifts that
belong to the respective fibers for all sufficiently large indices. -/
theorem lowerHemicontinuousAt_iff_exists_eventual_seq
    {Φ : X → Set Y} {x : X} [(𝓝 x).IsCountablyGenerated] [FirstCountableTopology Y] :
    LowerHemicontinuousAt Φ x ↔
      ∀ (u : ℕ → X), Tendsto u atTop (𝓝 x) → ∀ y ∈ Φ x,
        ∃ v : ℕ → Y, (∀ᶠ n in atTop, v n ∈ Φ (u n)) ∧ Tendsto v atTop (𝓝 y) := by
  constructor
  · intro h u hu y hy
    exact h.exists_seq_tendsto hu hy
  · intro hlift
    rw [lowerHemicontinuousAt_iff]
    intro U hU hhit
    obtain ⟨y, hy, hyU⟩ := hhit
    by_contra hbad
    rw [Filter.not_eventually] at hbad
    obtain ⟨u, hu, huU⟩ := exists_seq_forall_of_frequently hbad
    obtain ⟨v, hv, hlim⟩ := hlift u hu y hy
    obtain ⟨n, hn, hnU⟩ := (hv.and (hlim.eventually (hU.mem_nhds hyU))).exists
    exact huU n ⟨v n, hn, hnU⟩

/-- A map between first-countable spaces is open if and only if, at each point, every
sequence converging to its image has an eventual lift converging to that point. -/
theorem isOpenMap_iff_exists_eventual_seq_lift
    [FirstCountableTopology X] [FirstCountableTopology Y] {f : X → Y} :
    IsOpenMap f ↔ ∀ x (u : ℕ → Y), Tendsto u atTop (𝓝 (f x)) →
      ∃ v : ℕ → X, Tendsto v atTop (𝓝 x) ∧ ∀ᶠ n in atTop, f (v n) = u n := by
  rw [isOpenMap_iff_lowerHemicontinuous, lowerHemicontinuous_iff]
  constructor
  · intro h x u hu
    obtain ⟨v, hv, hlim⟩ :=
      (lowerHemicontinuousAt_iff_exists_eventual_seq.mp (h (f x))) u hu x (by simp)
    exact ⟨v, hlim, by simpa only [mem_preimage, mem_singleton_iff] using hv⟩
  · intro h y
    apply lowerHemicontinuousAt_iff_exists_eventual_seq.mpr
    intro u hu x hx
    have hxy : f x = y := hx
    obtain ⟨v, hlim, hv⟩ := h x u (by rwa [hxy])
    exact ⟨v, by simpa only [mem_preimage, mem_singleton_iff] using hv, hlim⟩
