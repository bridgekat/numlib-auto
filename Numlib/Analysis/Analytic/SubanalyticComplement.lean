/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticFiberCutting
import Numlib.Analysis.Analytic.SubanalyticComplementInduction

/-!
# The theorem of the complement for subanalytic sets
-/

open Metric Set

namespace RealAnalyticGeometry

/-- Bounded subanalytic sets in finite-dimensional real normed spaces
have subanalytic complements. -/
theorem hasBoundedSubanalyticComplement (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasBoundedSubanalyticComplement E :=
  hasBoundedSubanalyticComplement_of_finiteImmersedSemianalyticImageCovers
    hasFiniteImmersedSemianalyticImageCovers

/-- Gabrielov's theorem of the complement for finite-dimensional real
normed spaces. -/
theorem IsSubanalytic.compl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSubanalytic S) : IsSubanalytic Sᶜ :=
  hS.compl_of_hasBoundedSubanalyticComplement (hasBoundedSubanalyticComplement E)

/-- Distance to a subanalytic set in a finite-dimensional real inner product space has
an ambient subanalytic graph. Mathlib defines distance to the empty set to be zero. -/
theorem isSubanalytic_graph_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : IsSubanalytic S) :
    IsSubanalytic (univ.graphOn (fun x ↦ infDist x S)) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa only [infDist_empty] using
      (isSemianalytic_graph_real_analytic (f := fun _ : E ↦ (0 : ℝ))
        analyticOnNhd_const).isSubanalytic
  · rw [graphOn_univ_eq_range]
    simpa only [infDist_closure] using
      isSubanalytic_graph_infDist_of_bounded_complement hne.closure isClosed_closure
        hS.closure (hasBoundedSubanalyticComplement (E × ℝ))

end RealAnalyticGeometry
