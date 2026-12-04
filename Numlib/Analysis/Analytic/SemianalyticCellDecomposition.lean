/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PreparedEmbeddedAnalytic
import Numlib.Analysis.Analytic.RegularSemianalyticDecomposition

/-!
# Local embedded analytic decompositions of semianalytic sets
-/

open Filter Set Topology

namespace RealAnalyticGeometry

universe u

/-- Finitely many semianalytic sets in a finite-dimensional real normed
space admit finite embedded analytic covers in a common open neighborhood of
any point. The neighborhood can be chosen inside any prescribed neighborhood. -/
theorem exists_finite_embedded_analytic_covers_near
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Finset (Set E)) (hF : ∀ S ∈ F, IsSemianalytic S)
    (x : E) {V : Set E} (hV : V ∈ 𝓝 x) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ ∀ S ∈ F, (S ∩ W).HasFiniteEmbeddedAnalyticCover := by
  obtain ⟨W, ho, hx, hs, hc⟩ := exists_finite_regular_analytic_covers_near F hF x hV
  exact ⟨W, ho, hx, hs, fun S hS => (hc S hS).hasFiniteEmbeddedAnalyticCover⟩

/-- A semianalytic set with compact closure is a finite union of
preconnected semianalytic sets with embedded analytic charts. -/
theorem IsSemianalytic.hasFiniteEmbeddedAnalyticCover_of_isCompact_closure
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSemianalytic S) (hc : IsCompact (closure S)) :
    S.HasFiniteEmbeddedAnalyticCover :=
  (hS.hasFiniteRegularAnalyticCover_of_isCompact_closure hc).hasFiniteEmbeddedAnalyticCover

end RealAnalyticGeometry
