/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic
import Numlib.Analysis.Analytic.EmbeddedAnalyticCharts

/-!
# Rank-zero images of embedded analytic sets
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map with zero derivative at the points of an embedded analytic set
is locally constant on the set. -/
theorem IsEmbeddedAnalytic.isLocallyConstant_restrict_of_fderiv_eq_zero
    {S : Set E} (hS : IsEmbeddedAnalytic S) {f : E → F}
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hzero : ∀ x ∈ S, fderiv ℝ f x = 0) :
    IsLocallyConstant (fun x : S => f x.val) := by
  apply (IsLocallyConstant.iff_eventually_eq (fun x : S => f x.val)).mpr
  intro x
  rw [eventually_nhds_subtype_iff S x (fun y => f y = f x.val)]
  obtain ⟨_, π, g, hg, hπ, hchart⟩ := hS x.val x.property
  have hg₀ : g (π x.val) = x.val := hchart.self_of_nhds.mp x.property
  have hT : Tendsto g (𝓝 (π x.val)) (𝓝 x.val) := by
    have h := hg.continuousAt.tendsto
    rwa [hg₀] at h
  have hNear : ∀ᶠ u in 𝓝 (π x.val), g u ∈ S := by
    filter_upwards [hπ, hT.eventually hchart] with u hu h
    exact h.mpr (congrArg g hu)
  have hDer : ∀ᶠ u in 𝓝 (π x.val), HasFDerivAt (f ∘ g) (0 : _ →L[ℝ] F) u := by
    filter_upwards [hg.eventually_analyticAt, hNear] with u hga hu
    have hd := (hf (g u) hu).hasFDerivAt.comp u hga.differentiableAt.hasFDerivAt
    simpa only [hzero (g u) hu, ContinuousLinearMap.zero_comp] using hd
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hDer
  let B := ball (π x.val) r
  have hDiff : DifferentiableOn ℝ (f ∘ g) B :=
    fun u hu => (hball hu).differentiableAt.differentiableWithinAt
  have hD : ∀ u ∈ B, fderivWithin ℝ (f ∘ g) B u = 0 := fun u hu =>
    (hball hu).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hu)
  have hConst : ∀ᶠ u in 𝓝 (π x.val), f (g u) = f x.val := by
    filter_upwards [ball_mem_nhds (π x.val) hr] with u hu
    have he := (convex_ball (π x.val) r).is_const_of_fderivWithin_eq_zero
      (f := f ∘ g) hDiff hD hu (mem_ball_self hr)
    simpa only [Function.comp_apply, hg₀] using he
  have hπc : Tendsto π (𝓝[S] x.val) (𝓝 (π x.val)) :=
    π.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hπc.eventually hConst, hchart.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hchart' hyS
  rwa [hchart'.mp hyS] at hy

/-- A map whose derivative vanishes on a preconnected embedded analytic
piece has a subsingleton image on that piece. -/
theorem IsEmbeddedAnalytic.image_subsingleton_of_fderiv_eq_zero
    {S : Set E} (hS : IsEmbeddedAnalytic S) (hp : IsPreconnected S) {f : E → F}
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hzero : ∀ x ∈ S, fderiv ℝ f x = 0) :
    (f '' S).Subsingleton := by
  have hlocal := hS.isLocallyConstant_restrict_of_fderiv_eq_zero hf hzero
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hp
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hlocal.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end RealAnalyticGeometry
