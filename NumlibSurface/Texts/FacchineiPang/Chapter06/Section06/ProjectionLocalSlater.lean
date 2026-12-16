/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.LocalConvexProjection
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.Subanalytic

/-!
# Subanalytic projector graphs from local Slater descriptions
-/

open Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

/-- **Lemma 6.6.2** of [facchinei2003finite] for a nonempty closed convex
set with local analytic convex inequality descriptions satisfying Slater.
The constraint family and its domain may vary with the base point. -/
theorem lemma_6_6_2_of_local_analytic_inequalities {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hne : S.Nonempty) (hcl : IsClosed S) (hcv : Convex ℝ S)
    (hlocal : ∀ p ∈ S, ∃ R > (0 : ℝ), ∃ k : ℕ, ∃ g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, AnalyticOnNhd ℝ (g i) (ball p R)) ∧
      (∀ i, ConvexOn ℝ (ball p R) (g i)) ∧
      (∀ y ∈ ball p R, y ∈ S ↔ ∀ i, g i y ≤ 0) ∧
      ∃ w ∈ ball p R, ∀ i, g i w < 0) :
    definition_6_6_1_function univ (bestApprox S) := by
  rw [definition_6_6_1_function, image_univ]
  dsimp only
  rintro _ ⟨z, rfl⟩
  obtain ⟨R, _, k, g, hg, hc, hd, hs⟩ := hlocal _ (bestApprox_mem hne hcl hcv z)
  exact isSubanalyticAt_graph_bestApprox_of_local_analytic_inequalities
    hne hcl hcv hg hc hd hs

end FacchineiPang.Chapter06
