/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Algebra.MvPolynomial.SignElimination
import Numlib.Analysis.Analytic.QuadraticProjection
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Semianalytic projections with several polynomial auxiliary variables
-/

open Set SignType

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Projection of arbitrary finite polynomial sign conditions in a
finite tuple of real auxiliary variables is semianalytic when the
coefficient functions are analytic on a neighborhood of every point
of a closed semianalytic base. -/
theorem isSemianalytic_multivariate_polynomial_projection
    {T : Set E} {κ ι : Type*} [Finite κ] [Finite ι] (hT : IsClosed T)
    (hs : IsSemianalytic T) (q : ι → MvPolynomial κ (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) :
    IsSemianalytic (T ∩ {x | ∃ y : κ → ℝ,
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) y))}) := by
  classical
  obtain ⟨F, hF⟩ := MvPolynomial.exists_finset_sign_tests q
  refine isSemianalytic_closed_set_of_sign_tests (ι := F)
    (q := fun c x => c.val.val x) hT hs (fun c => c.val.property) ?_
  intro x _ y _ hxy
  exact hF (evalAnalyticOnNhdSubring T x) (evalAnalyticOnNhdSubring T y)
    (fun c hc => hxy ⟨c, hc⟩) P

/-- The complement of an analytic-coefficient polynomial sign projection
with finitely many auxiliary variables is subanalytic. -/
theorem isSubanalytic_compl_multivariate_polynomial_projection [FiniteDimensional ℝ E]
    {T : Set E} {κ ι : Type*} [Finite κ] [Finite ι] (hT : IsClosed T)
    (hs : IsSemianalytic T) (q : ι → MvPolynomial κ (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) :
    IsSubanalytic (T ∩ {x | ∃ y : κ → ℝ,
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) y))})ᶜ :=
  (isSemianalytic_multivariate_polynomial_projection hT hs q P).compl.isSubanalytic

end RealAnalyticGeometry
