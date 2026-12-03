/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product

/-!
# Unilateral deviations in variational inequalities with shared constraints

A variational inequality on a finite product space controls the pairing
for each feasible unilateral deviation, even when the feasible set is coupled.
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- For a variational inequality over a shared feasible set, every unilateral replacement that
keeps the whole profile feasible has nonnegative pairing with the field in the replaced block. -/
theorem IsVariationalInequalitySolution.inner_nonneg_update
    {K : Set (PiLp 2 E)} {F : PiLp 2 E → PiLp 2 E} {x : PiLp 2 E}
    (hx : IsVariationalInequalitySolution F 0 0 K x) {i : ι} {y : E i}
    (hy : WithLp.toLp 2 (Function.update x.ofLp i y) ∈ K) :
    0 ≤ inner ℝ (F x i) (y - x i) := by
  have h := (isVariationalInequalitySolution_zero_zero_iff.mp hx).2 _ hy
  rw [PiLp.inner_apply, Finset.sum_eq_single i] at h
  · simpa only [PiLp.sub_apply, PiLp.toLp_apply, Function.update_self] using h
  · intro j _ hji
    simp only [PiLp.sub_apply, Function.update_of_ne hji, sub_self,
      inner_zero_right]
  · simp
