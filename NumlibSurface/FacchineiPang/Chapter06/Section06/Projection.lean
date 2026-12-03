/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.DistanceGraph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Metric description of the projector

The proof of Lemma 6.6.2 of [facchinei2003finite] identifies the graph as the
intersection of a feasible cylinder and a scalar zero set.
-/

open Metric Set

namespace FacchineiPang.Chapter06

/-- The metric graph identity used in the proof of Lemma 6.6.2. -/
theorem lemma_6_6_2_graph {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hS : Convex ℝ S) :
    range (fun x ↦ (x, bestApprox S x)) =
      (univ ×ˢ S) ∩ {z | dist z.1 z.2 ^ 2 - infDist z.1 S ^ 2 = 0} := by
  rw [graph_bestApprox_eq_setOf_sq_dist_eq_sq_infDist hne hcl hS]
  ext z
  simp [sub_eq_zero]

end FacchineiPang.Chapter06
