/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.DistanceGraph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Analytic.FiberCardinality
import Numlib.Analysis.Analytic.SubanalyticComplement
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.ProjectionComplement

/-!
# Metric description of the projector

The proof of Lemma 6.6.2 of [facchinei2003finite] identifies the graph as the
intersection of a feasible cylinder and a scalar zero set.
-/

open Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

/-- The metric graph identity used in the proof of Lemma 6.6.2. -/
theorem lemma_6_6_2_graph {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hS : Convex ℝ S) :
    range (fun x ↦ (x, bestApprox S x)) =
      (univ ×ˢ S) ∩ {z | dist z.1 z.2 ^ 2 - infDist z.1 S ^ 2 = 0} := by
  rw [graph_bestApprox_eq_setOf_sq_dist_eq_sq_infDist hne hcl hS]
  ext z
  simp [sub_eq_zero]

section

/-- **Lemma 6.6.2** of [facchinei2003finite]. The Euclidean projector
of a closed convex subanalytic set has a subanalytic graph.
The total projector for the empty set is the identity. -/
theorem lemma_6_6_2 {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hcl : IsClosed S) (hcv : Convex ℝ S) (hS : definition_6_6_1_set S) :
    definition_6_6_1_function univ (bestApprox S) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hid (x : E) : bestApprox (∅ : Set E) x = x := by
      classical
      simp [bestApprox, IsBestApprox]
    have hDiag : IsSemianalytic {z : E × E | z.1 = z.2} :=
      isSemianalytic_setOf_eq_finiteDimensional analyticOnNhd_fst analyticOnNhd_snd
    have hG : IsSemianalytic ((univ : Set E).graphOn (bestApprox ∅)) := by
      convert hDiag using 1
      ext z
      simp [mem_graphOn, hid]
    exact fun z _ => hG.isSubanalytic z
  · exact lemma_6_6_2_of_bounded_subanalytic_complement hne hcl hcv hS
      (hasBoundedSubanalyticComplement (E × E))

end

end FacchineiPang.Chapter06
