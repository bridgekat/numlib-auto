/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticCellDecomposition

/-!
# Local finiteness of components of semianalytic sets
-/

open Filter Metric Polynomial Set SignType Topology

namespace RealAnalyticGeometry

universe u

/-- Finitely many semianalytic sets in a finite-dimensional real normed
space admit finite preconnected covers in a common open neighborhood of
any point. The neighborhood can be chosen inside any prescribed neighborhood. -/
theorem exists_finite_preconnected_covers_near
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Finset (Set E)) (hF : ∀ S ∈ F, IsSemianalytic S)
    (x : E) {V : Set E} (hV : V ∈ 𝓝 x) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ ∀ S ∈ F, (S ∩ W).HasFinitePreconnectedCover := by
  obtain ⟨W, hW, hxW, hWV, hCover⟩ :=
    exists_finite_embedded_analytic_covers_near F hF x hV
  exact ⟨W, hW, hxW, hWV, fun S hS => (hCover S hS).hasFinitePreconnectedCover⟩

/-- A semianalytic set locally has finitely many preconnected pieces. -/
theorem IsSemianalytic.hasFinitePreconnectedCoverAt
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSemianalytic S) (x : E) : S.HasFinitePreconnectedCoverAt x := by
  classical
  obtain ⟨W, hW, hxW, _, h⟩ :=
    exists_finite_preconnected_covers_near {S} (by simpa using hS) x univ_mem
  exact ⟨W, hW, hxW, h S (Finset.mem_singleton_self S)⟩

end RealAnalyticGeometry
