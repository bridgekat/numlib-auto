/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Rademacher's theorem on open sets

A locally Lipschitz function between finite-dimensional real normed spaces is Fréchet
differentiable almost everywhere in its open domain. Countably many open sets on which the
function is Lipschitz suffice to apply Mathlib's Rademacher theorem on sets.
-/

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
  {s : Set E} {f : E → F}

/-- **Rademacher's theorem on an open domain.** Suppose $E$ and $F$ are finite-dimensional real
normed spaces, $s$ is an open subset of $E$, and $f:E\to F$ is locally Lipschitz on $s$. Then
$f$ is Fréchet differentiable at almost every point of $s$ for any additive Haar measure on $E$.
-/
theorem LocallyLipschitzOn.ae_differentiableAt_of_isOpen (hf : LocallyLipschitzOn s f)
    (hs : IsOpen s) : ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ f x := by
  classical
  have hcover (x : s) : ∃ K : NNReal, ∃ U : Set E,
      IsOpen U ∧ (x : E) ∈ U ∧ LipschitzOnWith K f U := by
    obtain ⟨K, t, ht, hL⟩ := hf x.property
    rw [hs.nhdsWithin_eq x.property] at ht
    exact ⟨K, interior t, isOpen_interior, mem_interior_iff_mem_nhds.2 ht,
      hL.mono interior_subset⟩
  choose K U hOpen hMem hL using hcover
  obtain ⟨T, hT, hUnion⟩ := TopologicalSpace.isOpen_iUnion_countable U hOpen
  let : Countable T := hT.to_subtype
  have hAE (i : T) : ∀ᵐ x ∂μ, x ∈ U i → DifferentiableAt ℝ f x := by
    filter_upwards [(hL i).ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxi
    exact (hx hxi).differentiableAt ((hOpen i).mem_nhds hxi)
  filter_upwards [ae_all_iff.2 hAE] with x hx hxs
  have hxU : x ∈ ⋃ i, U i := mem_iUnion.2 ⟨⟨x, hxs⟩, hMem ⟨x, hxs⟩⟩
  rw [← hUnion] at hxU
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxU
  exact hx ⟨i, hi⟩ hxi
