/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke

/-!
# Linear images of generalized Jacobians
-/

open Filter Set Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : E → F} {U : Set E} {a : E}

/-- A continuous linear image of a limiting Jacobian is a limiting Jacobian
of the composed function. -/
theorem ContinuousLinearMap.comp_mem_limitingJacobianWithin (L : F →L[ℝ] G)
    {A : E →L[ℝ] F} (hA : A ∈ limitingJacobianWithin f U a) :
    L.comp A ∈ limitingJacobianWithin (L ∘ f) U a := by
  obtain ⟨x, hx, hxl, hAl⟩ := hA
  have hD (k : ℕ) : HasFDerivAt (L ∘ f) (L.comp (fderiv ℝ f (x k))) (x k) :=
    L.hasFDerivAt.comp (x k) (hx k).2.hasFDerivAt
  refine ⟨x, fun k => ⟨(hx k).1, (hD k).differentiableAt⟩, hxl, ?_⟩
  let C := ContinuousLinearMap.compL ℝ E F G L
  exact (C.continuous.tendsto A).comp hAl |>.congr fun k => ((hD k).fderiv).symm

/-- A continuous linear image of a Clarke Jacobian is a Clarke Jacobian
of the composed function. -/
theorem ContinuousLinearMap.comp_mem_clarkeJacobianWithin (L : F →L[ℝ] G)
    {A : E →L[ℝ] F} (hA : A ∈ clarkeJacobianWithin f U a) :
    L.comp A ∈ clarkeJacobianWithin (L ∘ f) U a := by
  let C := (ContinuousLinearMap.compL ℝ E F G L).toLinearMap
  have h := mem_image_of_mem C hA
  change C A ∈ C '' convexHull ℝ (limitingJacobianWithin f U a) at h
  rw [LinearMap.image_convexHull] at h
  have hsub : C '' limitingJacobianWithin f U a ⊆ limitingJacobianWithin (L ∘ f) U a := by
    rintro _ ⟨B, hB, rfl⟩
    exact L.comp_mem_limitingJacobianWithin hB
  exact convexHull_mono hsub h
