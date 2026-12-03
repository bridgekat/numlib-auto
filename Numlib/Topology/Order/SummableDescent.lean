/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence of nonnegative sequences with summable increases
-/

open Filter Set Topology

/-- A nonnegative sequence whose increases are bounded by a summable sequence
converges. Subtracting the partial error sums makes the sequence antitone. -/
theorem exists_tendsto_of_nonneg_of_le_add_summable {δ η : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hstep : ∀ k, δ (k + 1) ≤ δ k + η k)
    (hη : Summable η) : ∃ d, Tendsto δ atTop (𝓝 d) := by
  let S (k : ℕ) := ∑ j ∈ Finset.range k, η j
  let z (k : ℕ) := δ k - S k
  have hS : Tendsto S atTop (𝓝 (∑' k, η k)) := hη.hasSum.tendsto_sum_nat
  have hz : Antitone z := antitone_nat_of_succ_le fun k => by
    change δ (k + 1) - S (k + 1) ≤ δ k - S k
    have he : S (k + 1) = S k + η k := Finset.sum_range_succ _ _
    rw [he]
    linarith only [hstep k]
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hS).bddAbove
  have hbdd : BddBelow (range z) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hBS : S k ≤ B := hB (mem_range_self k)
    change -B ≤ δ k - S k
    linarith only [hBS, hδ k]
  refine ⟨(⨅ k, z k) + ∑' k, η k, (tendsto_atTop_ciInf hz hbdd).add hS |>.congr ?_⟩
  exact fun k => sub_add_cancel _ _
