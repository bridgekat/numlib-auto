/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# R-linear convergence

R-linearity is an eventual geometric upper bound for the distances to the limit.
-/

open Filter Metric Set
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The sequence converges R-linearly to `a` if its distances to `a`
are eventually bounded by a geometric sequence of ratio between zero and one. -/
def IsRLinearConvergence (x : ℕ → X) (a : X) : Prop :=
  ∃ C > (0 : ℝ), ∃ q ∈ Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, dist (x (k + 1)) a ≤ C * q ^ k

/-- A uniform one-step contraction produces an R-linear convergence rate. -/
theorem isRLinearConvergence_of_dist_succ_le {x : ℕ → X} {a : X} {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hstep : ∀ k, dist (x (k + 1)) a ≤ q * dist (x k) a) :
    IsRLinearConvergence x a := by
  let C := dist (x 0) a + 1
  have hC : 0 < C := by have := dist_nonneg (x := x 0) (y := a); dsimp [C]; linarith
  have hpow (k : ℕ) : dist (x k) a ≤ C * q ^ k := by
    induction k with
    | zero => simp [C]
    | succ k hk =>
      exact (hstep k).trans ((mul_le_mul_of_nonneg_left hk hq.1.le).trans_eq (by
        rw [pow_succ]
        ring))
  refine ⟨C, hC, q, hq, Eventually.of_forall fun k => (hpow (k + 1)).trans ?_⟩
  rw [pow_succ, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg hC.le (pow_nonneg hq.1.le _)) hq.2.le

/-- An R-linear majorant implies convergence. -/
theorem IsRLinearConvergence.tendsto {x : ℕ → X} {a : X} (h : IsRLinearConvergence x a) :
    Tendsto x atTop (𝓝 a) := by
  obtain ⟨C, _, q, hq, hbound⟩ := h
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun k => C * q ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound hlim
