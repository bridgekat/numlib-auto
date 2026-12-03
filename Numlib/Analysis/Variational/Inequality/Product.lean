/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Variational inequalities on products

A variational inequality on a finite product of feasible sets holds exactly when it holds
for deviations in each factor separately. The underlying inner product is the sum of the
factor inner products.
-/

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- For a finite family of real inner product spaces, the standard variational inequality over
the product of feasible sets splits into the inequalities for each single-coordinate deviation.
The map $F$ can depend on the entire profile. -/
theorem isVariationalInequalitySolution_zero_zero_pi_iff
    {F : PiLp 2 E → PiLp 2 E} {K : ∀ i, Set (E i)} {x : PiLp 2 E} :
    IsVariationalInequalitySolution F 0 0 {y | ∀ i, y i ∈ K i} x ↔
      ∀ i, x i ∈ K i ∧ ∀ y ∈ K i, 0 ≤ inner ℝ (F x i) (y - x i) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · classical
    rintro ⟨hx, h⟩ i
    refine ⟨hx i, fun y hy => ?_⟩
    let z : PiLp 2 E := WithLp.toLp 2 (Function.update x.ofLp i y)
    have hz : z ∈ {w | ∀ j, w j ∈ K j} := by
      intro j
      by_cases hji : j = i
      · subst j
        simpa only [z, PiLp.toLp_apply, Function.update_self] using hy
      · simpa only [z, PiLp.toLp_apply, Function.update_of_ne hji] using hx j
    have hh := h z hz
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at hh
    · simpa only [PiLp.sub_apply, z, PiLp.toLp_apply, Function.update_self] using hh
    · intro j _ hji
      simp only [PiLp.sub_apply, z, Function.update_of_ne hji,
        sub_self, inner_zero_right]
    · simp
  · intro h
    refine ⟨fun i => (h i).1, fun y hy => ?_⟩
    simp only [PiLp.inner_apply, PiLp.sub_apply]
    exact Finset.sum_nonneg fun i _ => (h i).2 (y i) (hy i)
