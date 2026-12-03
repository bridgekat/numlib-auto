/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Recession

/-!
# Boundedness from small-shift solvability of monotone VIs
-/

open Bornology ConvexAnalysis Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → E}

/-- A nonempty solution set of a continuous monotone VI is bounded when
every sufficiently small constant shift has a solution. -/
theorem IsMonotoneOperatorOn.isBounded_solutions_of_exists_small_shifts
    (hmono : IsMonotoneOperatorOn F K) (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) (hne : {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty)
    (hshift : ∃ ε > (0 : ℝ), ∀ q : E, ‖q‖ < ε →
      ∃ x, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x) :
    IsBounded {x | IsVariationalInequalitySolution F 0 0 K x} := by
  have hneK : K.Nonempty :=
    hne.mono fun _ hx => (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  apply ((compact_nonempty_setOf_isVariationalInequalitySolution_iff_recession hneK hcl hK hF
    hmono.isPseudoMonotoneOn).mpr ?_).2.isBounded
  intro d hd hpair
  by_contra hd0
  obtain ⟨ε, hε, hshift⟩ := hshift
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  let t := (ε / 2) / ‖d‖
  have ht : 0 < t := div_pos (half_pos hε) hdn
  let q := -(t • d)
  have hq : ‖q‖ < ε := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change ε / 2 / ‖d‖ * ‖d‖ < ε
    rw [div_mul_cancel₀ _ hdn.ne']
    exact half_lt_self hε
  obtain ⟨x, hx⟩ := hshift q hq
  obtain ⟨hxK, hineq⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  have hxdir := hineq (x + d) (add_mem_of_mem_recessionCone hd hxK)
  rw [add_sub_cancel_left, inner_add_left] at hxdir
  change 0 ≤ inner ℝ (-(t • d)) d + inner ℝ (F x) d at hxdir
  rw [inner_neg_left, real_inner_smul_left] at hxdir
  have hneg := mul_pos ht (real_inner_self_pos.mpr hd0)
  linarith only [hxdir, hpair x hxK, hneg]
