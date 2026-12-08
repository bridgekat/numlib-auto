/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field

/-!
# Convergence under a bound by successive decreases

A real objective that converges, with successive decreases dominating the step distances
of a sequence in a complete metric space, yields convergence of the whole sequence and
a bound on its remaining distance.
-/

open Filter Topology

/-- If each step distance of $u$ is at most $M$ times the corresponding decrease in a real
sequence converging to $L$, then $u$ converges and its distance to its limit is at most
$M(f_k-L)$ at every index $k$. -/
theorem exists_tendsto_of_dist_succ_le_sub {E : Type*} [MetricSpace E] [CompleteSpace E]
    {u : ℕ → E} {f : ℕ → ℝ} {M L : ℝ} (hM : 0 < M) (hf : Tendsto f atTop (𝓝 L))
    (hstep : ∀ k, dist (u k) (u (k + 1)) ≤ M * (f k - f (k + 1))) :
    ∃ uLim : E, Tendsto u atTop (𝓝 uLim) ∧ ∀ k, dist (u k) uLim ≤ M * (f k - L) := by
  have htel (k l : ℕ) (hkl : k ≤ l) : dist (u k) (u l) ≤ M * (f k - f l) := by
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hkl ih =>
        calc
          dist (u k) (u (l + 1)) ≤ dist (u k) (u l) + dist (u l) (u (l + 1)) :=
            dist_triangle _ _ _
          _ ≤ M * (f k - f l) + M * (f l - f (l + 1)) := add_le_add ih (hstep l)
          _ = M * (f k - f (l + 1)) := by ring
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    have hd : 0 < ε / (2 * M) := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf _ hd
    refine ⟨N, fun k hk => ?_⟩
    have hdiff : f N - f k < ε / (2 * M) + ε / (2 * M) := by
      have hleft := (abs_lt.mp (by simpa only [Real.dist_eq] using hN N le_rfl)).2
      have hright := (abs_lt.mp (by simpa only [Real.dist_eq] using hN k hk)).1
      linarith
    rw [dist_comm]
    refine (htel N k hk).trans_lt ((mul_lt_mul_of_pos_left hdiff hM).trans_eq ?_)
    field_simp [hM.ne']
    ring
  obtain ⟨uLim, hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨uLim, hu, fun k => ?_⟩
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hu)
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hf))
    ((eventually_ge_atTop k).mono fun l hl => htel k l hl)
