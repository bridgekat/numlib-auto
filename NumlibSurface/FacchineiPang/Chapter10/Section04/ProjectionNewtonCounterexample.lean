/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Mul
import Numlib.Analysis.InnerProductSpace.Projection.SchurModel

/-!
# The model-existence issue with the printed CRCQ definition
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

private def squareConstraint : Fin 1 → ℝ → ℝ := fun _ t => t ^ 2

private theorem squareConstraint_smooth (j : Fin 1) : ContDiff ℝ 2 (squareConstraint j) :=
  contDiff_id.pow 2

private theorem squareConstraint_convex (j : Fin 1) : ConvexOn ℝ univ (squareConstraint j) :=
  Even.convexOn_pow (by decide : Even (2 : ℕ))

private theorem squareConstraint_feasible : inequalityFeasible squareConstraint = {0} := by
  ext t
  constructor
  · intro ht
    have h : t ^ 2 ≤ 0 := ht 0
    exact mem_singleton_iff.mpr ((sq_eq_zero_iff).mp (le_antisymm h (sq_nonneg _)))
  · rintro (rfl : t = 0)
    intro j
    simp [squareConstraint]

private theorem squareConstraint_projection (x : ℝ) :
    bestApprox (inequalityFeasible squareConstraint) x = 0 := by
  rw [squareConstraint_feasible]
  exact (bestApprox_eq_iff (singleton_nonempty 0) isClosed_singleton
    (convex_singleton 0)).mpr ⟨mem_singleton 0, by
      intro y hy
      rw [mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩

private theorem squareConstraint_gradient (j : Fin 1) :
    gradient (squareConstraint j) 0 = 0 := by
  rw [gradient_eq_deriv']
  change deriv (fun t : ℝ => t ^ 2) 0 = 0
  rw [(hasDerivAt_pow 2 (0 : ℝ)).deriv]
  norm_num

/-- For the feasible-neighborhood CRCQ definition in [facchinei2003finite],
the constraint $t^2 \leq 0$ satisfies CRCQ at the projection of every input.
The projector's Newton-model family in Proposition 10.4.2 is empty at every
nonzero input, since the sole constraint gradient is zero. -/
theorem projectionNewtonOperators_empty_under_source_crcq :
    ∃ (g : Fin 1 → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
      (hcv : ∀ j, ConvexOn ℝ univ (g j)), ∀ x ≠ 0,
      IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x) ∧
        projectionNewtonOperators hg hcv x = ∅ := by
  refine ⟨squareConstraint, squareConstraint_smooth, squareConstraint_convex, ?_⟩
  intro x hx
  have hp := squareConstraint_projection x
  constructor
  · rw [hp]
    refine ⟨by rw [squareConstraint_feasible]; exact mem_singleton 0, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin (s := inequalityFeasible squareConstraint) (a := 0)]
      with q hq
    rw [squareConstraint_feasible, mem_singleton_iff] at hq
    subst q
    exact fun _ _ => rfl
  · apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨J, l, _, hl, _⟩ := hA
    have h := hl.2.2
    rw [hp, supportedGradientMap_apply, sub_zero] at h
    exact hx (by simpa [squareConstraint_gradient] using h.symm)

end FacchineiPang.Chapter10
