/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian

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
    e.toContinuousLinearMap.comp A ∈ limitingJacobianWithin (e ∘ f) U a := by
  obtain ⟨x, hx, hxl, hAl⟩ := hA
  have hD (k : ℕ) : HasFDerivAt (e ∘ f)
      (e.toContinuousLinearMap.comp (fderiv ℝ f (x k))) (x k) :=
    e.toContinuousLinearMap.hasFDerivAt.comp (x k) (hx k).2.hasFDerivAt
  refine ⟨x, fun k => ⟨(hx k).1, (hD k).differentiableAt⟩, hxl, ?_⟩
  let C := ContinuousLinearMap.compL ℝ E F G e.toContinuousLinearMap
  exact (C.continuous.tendsto A).comp hAl |>.congr fun k => ((hD k).fderiv).symm
