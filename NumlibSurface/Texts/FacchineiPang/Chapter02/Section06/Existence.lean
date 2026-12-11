/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Alternative
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Existence for nonlinear complementarity problems

Section 2.6 of [facchinei2003finite] gives a positive-regularization alternative
and an existence criterion based on bounded sublevels of the natural residual.
-/

open Bornology Filter Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Corollary 2.6.2** of [facchinei2003finite]. A continuous conic complementarity
problem is solvable or an unbounded sequence solves positive identity regularizations. -/
theorem corollary_2_6_2 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (F : E → E)
    (hF : ContinuousOn F (K : Set E)) :
    (∃ x, definition_1_1_2 (K : Set E) F x) ∨
      ∃ (x : ℕ → E) (τ : ℕ → ℝ), ¬ IsBounded (Set.range x) ∧
        ∀ k, 0 < τ k ∧ definition_1_1_2 (K : Set E) (fun y => F y + τ k • y) (x k) := by
  refine (Complementarity.exists_isSolution_or_regularized_sequence K hcl hF).imp id ?_
  rintro ⟨x, τ, hx, hτ⟩
  refine ⟨x, τ, fun hb => ?_, hτ⟩
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E)
  obtain ⟨k, hk⟩ := (hx.eventually_gt_atTop R).exists
  exact hk.not_ge (mem_closedBall_zero_iff.mp (hR (mem_range_self k)))

/-- **Corollary 2.6.4** of [facchinei2003finite]. Norm coercivity of the natural map,
expressed by bounded norm sublevels on the cone, and radial copositivity give a
nonempty compact solution set for every constant shift. -/
theorem corollary_2_6_4 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (F : E → E)
    (hF : ContinuousOn F (K : Set E))
    (hB : ∀ η : ℝ, IsBounded {x ∈ (K : Set E) | ‖variationalInequalityNaturalMap K F x‖ ≤ η})
    (hRad : ∀ x ∈ (K : Set E), 0 ≤ inner ℝ (F x - F 0) x) (q : E) :
    {x | definition_1_1_2 (K : Set E) (fun y => q + F y) x}.Nonempty ∧
      IsCompact {x | definition_1_1_2 (K : Set E) (fun y => q + F y) x} :=
  Complementarity.compact_nonempty_solutions_add_of_bounded_naturalMap_sublevels K hcl hF hRad hB q

end FacchineiPang.Chapter02
