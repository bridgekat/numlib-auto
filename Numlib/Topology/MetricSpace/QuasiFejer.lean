/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Numlib.Topology.MetricSpace.Fejer

/-!
# Fejér estimates with summable errors

Subtracting the partial sums of the errors restores monotonicity. This
gives limits for distances and permits squared descent with summable errors.
-/

open Filter Metric Set
open scoped Topology

/-- A distance-like sequence increasing by at most summable nonnegative
errors has a uniform upper bound and a finite limit when it is bounded below. -/
theorem bound_and_tendsto_of_succ_le_add_summable {D e : ℕ → ℝ}
    (he : Summable e) (hen : ∀ k, 0 ≤ e k) (hD : BddBelow (range D))
    (hstep : ∀ k, D (k + 1) ≤ D k + e k) :
    (∀ k, D k ≤ D 0 + ∑' j, e j) ∧ ∃ l, Tendsto D atTop (𝓝 l) := by
  let A (k : ℕ) := ∑ j ∈ Finset.range k, e j
  let B (k : ℕ) := D k - A k
  have hA (k : ℕ) : A k ≤ ∑' j, e j := he.sum_le_tsum _ (fun j _ ↦ hen j)
  have hant : Antitone B := by
    apply antitone_nat_of_succ_le
    intro k
    change D (k + 1) - A (k + 1) ≤ D k - A k
    rw [show A (k + 1) = A k + e k from Finset.sum_range_succ _ _]
    linarith only [hstep k]
  obtain ⟨m, hm⟩ := hD
  have hB : BddBelow (range B) := by
    refine ⟨m - ∑' j, e j, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact sub_le_sub (hm (mem_range_self k)) (hA k)
  constructor
  · intro k
    have h := hant (Nat.zero_le k)
    change D k - A k ≤ D 0 - A 0 at h
    have hzero : A 0 = 0 := Finset.sum_range_zero _
    linarith only [h, hA k, hzero]
  · refine ⟨(⨅ k, B k) + ∑' j, e j, ?_⟩
    have h := (tendsto_atTop_ciInf hant hB).add he.hasSum.tendsto_sum_nat
    convert h using 1
    ext k
    exact (sub_add_cancel (D k) (A k)).symm

/-- A quadratic decrease up to summable nonnegative errors forces the step sizes
to vanish if the distance-like sequence is bounded below. -/
theorem tendsto_zero_of_succ_le_sub_sq_add_summable {D e a : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (he : Summable e) (hen : ∀ k, 0 ≤ e k) (hD : BddBelow (range D))
    (ha : ∀ k, 0 ≤ a k) (hstep : ∀ k, D (k + 1) ≤ D k - c * a k ^ 2 + e k) :
    Tendsto a atTop (𝓝 0) := by
  let A (k : ℕ) := ∑ j ∈ Finset.range k, e j
  refine tendsto_zero_of_le_sub_sq (D := fun k ↦ D k - A k) hc ?_ ha fun k ↦ ?_
  · obtain ⟨m, hm⟩ := hD
    refine ⟨m - ∑' j, e j, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact sub_le_sub (hm (mem_range_self k)) (he.sum_le_tsum _ (fun j _ ↦ hen j))
  · rw [show A (k + 1) = A k + e k from Finset.sum_range_succ _ _]
    linarith only [hstep k]

/-- A sequence with summable Fejér errors converges if the solution set is nonempty
and all converging subsequences have limits in that set. -/
theorem tendsto_mem_of_dist_succ_le_add_summable_of_subseq_mem
    {X : Type*} [MetricSpace X] [ProperSpace X]
    {x : ℕ → X} {S : Set X} {e : ℕ → ℝ} (hne : S.Nonempty)
    (he : Summable e) (hen : ∀ k, 0 ≤ e k)
    (hstep : ∀ a ∈ S, ∀ k, dist (x (k + 1)) a ≤ dist (x k) a + e k)
    (hsub : ∀ (a : X) (φ : ℕ → ℕ),
      StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 a) → a ∈ S) :
    ∃ a ∈ S, Tendsto x atTop (𝓝 a) := by
  have hineq (a : X) (ha : a ∈ S) := by
    have hB : BddBelow (range (fun k ↦ dist (x k) a)) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact dist_nonneg⟩
    exact bound_and_tendsto_of_succ_le_add_summable he hen hB (hstep a ha)
  obtain ⟨a, ha⟩ := hne
  have hball (k : ℕ) : x k ∈ closedBall a (dist (x 0) a + ∑' j, e j) :=
    mem_closedBall.mpr ((hineq a ha).1 k)
  obtain ⟨b, -, φ, hφ, hb⟩ :=
    (isCompact_closedBall a _).tendsto_subseq hball
  have hbS := hsub b φ hφ hb
  obtain ⟨l, hl⟩ := (hineq b hbS).2
  have hz : l = 0 :=
    tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) (tendsto_iff_dist_tendsto_zero.mp hb)
  exact ⟨b, hbS, tendsto_iff_dist_tendsto_zero.mpr (hz ▸ hl)⟩
