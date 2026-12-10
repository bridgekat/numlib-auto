/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AffineConvexProjection
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.Subanalytic

/-!
# Projector graphs for nonempty convex analytic systems
-/

open Constrained Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

/-- **Lemma 6.6.2** of [facchinei2003finite] for a nonempty set given
by finitely many convex analytic inequalities, including sets of lower
affine dimension. -/
theorem lemma_6_6_2_of_nonempty_analytic_inequalities {n : ℕ} {ι : Type*} [Finite ι]
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ i, AnalyticOnNhd ℝ (g i) univ)
    (hcv : ∀ i, ConvexOn ℝ univ (g i)) (hne : (inequalityFeasible g).Nonempty) :
    definition_6_6_1_function univ (bestApprox (inequalityFeasible g)) := by
  have h := isSubanalytic_graph_bestApprox_of_nonempty_analytic_inequalities hg hcv hne
  simpa only [definition_6_6_1_function, image_univ] using
    fun z (_ : z ∈ range (fun x ↦ (x, bestApprox (inequalityFeasible g) x))) ↦ h z

end FacchineiPang.Chapter06
