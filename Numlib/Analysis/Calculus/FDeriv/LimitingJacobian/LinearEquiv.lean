/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.LinearMap

/-!
# Changing the codomain of a limiting Jacobian
-/

open Filter Set Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Postcomposing by a continuous linear equivalence sends a limiting Jacobian of
the original map to a limiting Jacobian of the transformed map. -/
theorem ContinuousLinearEquiv.comp_mem_limitingJacobianWithin (e : F ≃L[ℝ] G)
    {f : E → F} {U : Set E} {a : E} {A : E →L[ℝ] F}
    (hA : A ∈ limitingJacobianWithin f U a) :
    e.toContinuousLinearMap.comp A ∈ limitingJacobianWithin (e ∘ f) U a :=
  e.toContinuousLinearMap.comp_mem_limitingJacobianWithin hA
