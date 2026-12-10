/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.LocallyAnalyticConvexProjection
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.Subanalytic

/-!
# Subanalytic projector graphs from local analytic convex descriptions
-/

open Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

/-- **Lemma 6.6.2** of [facchinei2003finite] for a nonempty closed convex
set locally given by finitely many analytic convex inequalities. This
includes lower dimensional sets and descriptions with affine equalities. -/
theorem lemma_6_6_2_of_local_analytic_convex_descriptions {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hcv : Convex ℝ S)
    (hlocal : ∀ p ∈ S, ∃ R > (0 : ℝ), ∃ k : ℕ, ∃ g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, AnalyticOnNhd ℝ (g i) (ball p R)) ∧
      (∀ i, ConvexOn ℝ (ball p R) (g i)) ∧
      ∀ y ∈ ball p R, y ∈ S ↔ ∀ i, g i y ≤ 0) :
    definition_6_6_1_function univ (bestApprox S) := by
  have h := isSubanalytic_graph_bestApprox_of_local_analytic_convex_descriptions hne hcl hcv hlocal
  simpa only [definition_6_6_1_function, image_univ] using
    fun z (_ : z ∈ range (fun x ↦ (x, bestApprox S x))) ↦ h z

end FacchineiPang.Chapter06
