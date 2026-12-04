/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Algebra.Polynomial.BoundedSignElimination
import Numlib.Analysis.Analytic.QuadraticProjection

/-!
# Bounded analytic polynomial projection from signed root queries
-/

open Set SignType

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite coefficient sign tests for signed real-root queries imply
semianalyticity of bounded vertical projections of analytic polynomial
sign conditions. The interval ends may themselves depend analytically
on the base point. -/
theorem isSemianalytic_bounded_polynomial_projection_of_hasFinsetRootSignTests
    {T : Set E} {ι : Type*} [Finite ι] (hT : IsClosed T) (hs : IsSemianalytic T)
    (hquery : Polynomial.HasFinsetRootSignTests (analyticOnNhdSubring T))
    (a b : analyticOnNhdSubring T) (q : ι → Polynomial (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) :
    IsSemianalytic (T ∩ {x | ∃ y ∈ Ioo (a.val x) (b.val x),
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) y))}) := by
  classical
  obtain ⟨F, hF⟩ := Polynomial.exists_finset_sign_tests_Ioo_of_hasFinsetRootSignTests hquery a b q
  refine isSemianalytic_closed_set_of_sign_tests (ι := F)
    (q := fun c x => c.val.val x) hT hs (fun c => c.val.property) ?_
  intro x _ y _ hxy
  exact hF (evalAnalyticOnNhdSubring T x) (evalAnalyticOnNhdSubring T y)
    (fun c hc => hxy ⟨c, hc⟩) P

end RealAnalyticGeometry
