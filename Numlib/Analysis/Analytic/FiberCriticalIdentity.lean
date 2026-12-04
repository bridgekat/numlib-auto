/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Numlib.Analysis.Analytic.AnalyticFiberCriticalSet
import Numlib.Analysis.Analytic.EmbeddedAnalyticIdentity

/-!
# Analytic constancy when fiber critical points contain a neighborhood
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- If a connected component of a fiber contains a neighborhood of critical
points, the analytic function is constant on the component. -/
theorem IsEmbeddedAnalytic.eqOn_const_of_eventually_analyticFiberCritical
    {S T : Set E} (hS : IsEmbeddedAnalytic S) (hconn : IsPreconnected S)
    {G : E → F} (hG : AnalyticOnNhd ℝ G S) (L : E →L[ℝ] H)
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g S)
    {x : E} (hx : x ∈ S) (hGlevel : EqOn G (fun _ => G x) S)
    (hLlevel : EqOn L (fun _ => L x) S)
    (hcrit : ∀ᶠ y in 𝓝[S] x, y ∈ analyticFiberCriticalSet T G L g) :
    EqOn g (fun _ => g x) S := by
  apply hS.eqOn_const_of_eventuallyEq hconn hg hx
  obtain ⟨n, π, a, ha, hπ, hgraph⟩ := hS x hx
  let u := π x
  have ha₀ : a u = x := hgraph.self_of_nhds.mp hx
  have ht : Tendsto a (𝓝 u) (𝓝 x) := ha₀ ▸ ha.continuousAt.tendsto
  have hAs : ∀ᶠ y in 𝓝 u, a y ∈ S := by
    filter_upwards [ht.eventually hgraph, hπ] with y hy hπy
    exact hy.mpr (by rw [hπy])
  have htS : Tendsto a (𝓝 u) (𝓝[S] x) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨ht, tendsto_principal.mpr hAs⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hAs.and (ha.eventually_analyticAt.and (htS.eventually hcrit)))
  let B := ball u r
  have hBopen : IsOpen B := isOpen_ball
  have huB : u ∈ B := mem_ball_self hr
  have hDiff : DifferentiableOn ℝ (g ∘ a) B := by
    intro y hy
    exact ((hg (a y) (hball hy).1).comp (hball hy).2.1).differentiableAt.differentiableWithinAt
  have hZero : ∀ y ∈ B, fderivWithin ℝ (g ∘ a) B y = 0 := by
    intro y hy
    obtain ⟨hyS, hay, hyCrit⟩ := hball hy
    have hyA : HasFDerivAt a (fderiv ℝ a y) y := hay.differentiableAt.hasFDerivAt
    have hevent : ∀ᶠ w in 𝓝 y, a w ∈ S :=
      Filter.mem_of_superset (hBopen.mem_nhds hy) fun w hw => (hball hw).1
    have hGD := (hG (a y) hyS).differentiableAt.hasFDerivAt.comp y hyA
    have hLD := L.hasFDerivAt.comp y hyA
    have hGD0 : (fderiv ℝ G (a y)).comp (fderiv ℝ a y) = 0 :=
      (hGD.congr_of_eventuallyEq (hevent.mono fun w hw => (hGlevel hw).symm)).unique
        (hasFDerivAt_const _ _)
    have hLD0 : L.comp (fderiv ℝ a y) = 0 :=
      (hLD.congr_of_eventuallyEq (hevent.mono fun w hw => (hLlevel hw).symm)).unique
        (hasFDerivAt_const _ _)
    have hder := ((hg (a y) hyS).differentiableAt.hasFDerivAt.comp y hyA)
    rw [hder.hasFDerivWithinAt.fderivWithin (hBopen.uniqueDiffWithinAt hy)]
    ext v
    exact hyCrit.2 _ (congrArg (fun D : EuclideanSpace ℝ (Fin n) →L[ℝ] F => D v) hGD0)
      (congrArg (fun D : EuclideanSpace ℝ (Fin n) →L[ℝ] H => D v) hLD0)
  have heq (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ B) :
      (g ∘ a) y = g x := by
    have h := (convex_ball u r).is_const_of_fderivWithin_eq_zero hDiff hZero hy huB
    simpa only [Function.comp_apply, ha₀] using h
  have hproj : Tendsto π (𝓝 x) (𝓝 u) := π.continuous.continuousAt
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [hgraph, hproj.eventually (ball_mem_nhds u hr)] with y hy hby hys
  simpa only [Function.comp_apply, hy.mp hys] using heq (π y) hby

end RealAnalyticGeometry
