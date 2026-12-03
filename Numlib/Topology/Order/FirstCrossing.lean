/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find

/-!
# First crossings by a sequence with vanishing increments
-/

open Filter
open scoped Topology

/-- If an increasing real sequence tends to infinity with vanishing step
sizes, it passes arbitrarily close to any sequence of thresholds tending
to infinity. The indices are the first crossings of the thresholds. -/
theorem exists_tendsto_sub_zero_of_small_steps {s b : ℕ → ℝ}
    (hmono : Monotone s) (hs : Tendsto s atTop atTop) (hb : Tendsto b atTop atTop)
    (hstep : Tendsto (fun k ↦ s (k + 1) - s k) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n ↦ s (j n) - b n) atTop (𝓝 0) := by
  classical
  have hex (n : ℕ) : ∃ k, b n ≤ s k :=
    (hs.eventually (eventually_ge_atTop (b n))).exists
  let j (n : ℕ) : ℕ := Nat.find (hex n)
  have hcross (n : ℕ) : b n ≤ s (j n) := Nat.find_spec (hex n)
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun m ↦ ?_
    filter_upwards [hb.eventually (eventually_gt_atTop (s m))] with n hn
    by_contra! hjn
    exact (not_lt_of_ge ((hcross n).trans (hmono hjn.le))) hn
  refine ⟨j, hj, ?_⟩
  have hpred : Tendsto (fun n ↦ j n - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun m ↦ ?_
    filter_upwards [hj.eventually (eventually_ge_atTop (m + 1))] with n hn
    omega
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sub_nonneg.mpr (hcross n))
    ?_ (hstep.comp hpred)
  filter_upwards [hj.eventually (eventually_ge_atTop 1)] with n hn
  have hbefore : s (j n - 1) < b n :=
    lt_of_not_ge (Nat.find_min (hex n) (by omega : j n - 1 < j n))
  change s (j n) - b n ≤ s ((j n - 1) + 1) - s (j n - 1)
  rw [Nat.sub_add_cancel hn]
  exact sub_le_sub_left hbefore.le _
