/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence of Fejér-monotone sequences
-/

open Filter Metric Set
open scoped Topology

/-- If the distances to a subsequential limit are nonincreasing, the
full sequence converges to that limit. -/
theorem tendsto_of_dist_antitone_of_subseq {X : Type*} [MetricSpace X]
    {x : ℕ → X} {a : X} (hanti : Antitone (fun k => dist (x k) a))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hseq := tendsto_atTop_ciInf hanti
    ⟨0, fun r hr => by obtain ⟨k, rfl⟩ := hr; exact dist_nonneg⟩
  have hsub := tendsto_iff_dist_tendsto_zero.mp hlim
  have hzero : (⨅ k, dist (x k) a) = 0 := tendsto_nhds_unique (hseq.comp hφ.tendsto_atTop) hsub
  exact hzero ▸ hseq

/-- In a proper metric space, a sequence whose distances to each point of a
nonempty set are nonincreasing converges if all convergent subsequences have
their limits in the set. -/
theorem tendsto_mem_of_dist_antitone_of_subseq_mem {X : Type*} [MetricSpace X] [ProperSpace X]
    {x : ℕ → X} {S : Set X} (hne : S.Nonempty)
    (hFejer : ∀ a ∈ S, Antitone (fun k => dist (x k) a))
    (hsub : ∀ (a : X) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 a) → a ∈ S) :
    ∃ a ∈ S, Tendsto x atTop (𝓝 a) := by
  obtain ⟨a, ha⟩ := hne
  have hball (k : ℕ) : x k ∈ closedBall a (dist (x 0) a) :=
    mem_closedBall.mpr (hFejer a ha (Nat.zero_le k))
  obtain ⟨b, _, φ, hφ, hb⟩ := (isCompact_closedBall a (dist (x 0) a)).tendsto_subseq hball
  have hbS := hsub b φ hφ hb
  exact ⟨b, hbS, tendsto_of_dist_antitone_of_subseq (hFejer b hbS) hφ hb⟩

/-- A bounded-below distance estimate with a quadratic decrease makes the
nonnegative step sizes go to zero. -/
theorem tendsto_zero_of_le_sub_sq {D a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hD : BddBelow (range D)) (ha : ∀ n, 0 ≤ a n)
    (hstep : ∀ n, D (n + 1) ≤ D n - c * a n ^ 2) : Tendsto a atTop (𝓝 0) := by
  have hanti : Antitone D := by
    apply antitone_nat_of_succ_le
    intro n
    exact (hstep n).trans (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _)))
  have hlim := tendsto_atTop_ciInf hanti hD
  have hdiff : Tendsto (fun n => D n - D (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have hsq : Tendsto (fun n => a n ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => (D n - D (n + 1)) / c)
      (fun n => sq_nonneg _) (fun n => ?_) ?_
    · exact (le_div_iff₀ hc).mpr (by linarith only [hstep n])
    · simpa only [zero_div] using hdiff.div_const c
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (ha _), Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq
