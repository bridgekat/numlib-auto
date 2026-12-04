/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Algebra.Polynomial.UnivariateSignElimination
import Numlib.Analysis.Analytic.PolynomialProjection

/-!
# Semianalytic projection of univariate polynomial sign conditions
-/

open Set SignType

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded vertical projection of finitely many polynomial sign
conditions is semianalytic when their coefficients are analytic near
each point of a closed semianalytic base. -/
theorem isSemianalytic_bounded_polynomial_projection
    {T : Set E} {ι : Type*} [Finite ι] (hT : IsClosed T) (hs : IsSemianalytic T)
    (a b : analyticOnNhdSubring T) (q : ι → Polynomial (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) :
    IsSemianalytic (T ∩ {x | ∃ y ∈ Ioo (a.val x) (b.val x),
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) y))}) :=
  isSemianalytic_bounded_polynomial_projection_of_hasFinsetRootSignTests
    hT hs Polynomial.hasFinsetRootSignTests a b q P

/-- A vertical projection of arbitrary finite polynomial sign conditions
is semianalytic when the coefficients are analytic near each point of a
closed semianalytic base. The quantified real variable is unrestricted. -/
theorem isSemianalytic_polynomial_projection
    {T : Set E} {ι : Type*} [Finite ι] (hT : IsClosed T) (hs : IsSemianalytic T)
    (q : ι → Polynomial (analyticOnNhdSubring T)) (P : (ι → SignType) → Prop) :
    IsSemianalytic (T ∩ {x | ∃ y : ℝ,
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) y))}) := by
  classical
  obtain ⟨F, hF⟩ := Polynomial.exists_finset_sign_tests q
  refine isSemianalytic_closed_set_of_sign_tests (ι := F)
    (q := fun c x => c.val.val x) hT hs (fun c => c.val.property) ?_
  intro x _ y _ hxy
  exact hF (evalAnalyticOnNhdSubring T x) (evalAnalyticOnNhdSubring T y)
    (fun c hc => hxy ⟨c, hc⟩) P

end RealAnalyticGeometry
