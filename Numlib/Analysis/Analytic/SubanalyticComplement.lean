/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticFiberCutting
import Numlib.Analysis.Analytic.SubanalyticComplementInduction

/-!
# The theorem of the complement for subanalytic sets
-/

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

end RealAnalyticGeometry
