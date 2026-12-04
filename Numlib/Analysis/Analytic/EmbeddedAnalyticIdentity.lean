/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Clopen
import Numlib.Analysis.Analytic.EmbeddedAnalyticCharts

/-!
# The analytic identity principle on embedded sets
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An analytic function constant near a point of a preconnected embedded
analytic set is constant on the set. -/
theorem IsEmbeddedAnalytic.eqOn_const_of_eventuallyEq
    {S : Set E} (hS : IsEmbeddedAnalytic S) (hc : IsPreconnected S)
    {f : E → F} (hf : AnalyticOnNhd ℝ f S) {a : F}
    {x : E} (hx : x ∈ S) (he : ∀ᶠ y in 𝓝[S] x, f y = a) :
    EqOn f (fun _ => a) S := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hc
  let U : Set S := interior {z : S | f (z : E) = a}
  have hUo : IsOpen U := isOpen_interior
  have hxU : (⟨x, hx⟩ : S) ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    have ht : Tendsto (Subtype.val : S → E) (𝓝 (⟨x, hx⟩ : S)) (𝓝[S] x) :=
      (map_nhds_subtype_val (⟨x, hx⟩ : S)).le
    exact ht.eventually he
  have hUc : IsClosed U := by
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨n, π, g, hg, hπ, hgraph⟩ := hS y y.property
    let u := π (y : E)
    have hgy : g u = (y : E) := hgraph.self_of_nhds.mp y.property
    have ht : Tendsto g (𝓝 u) (𝓝 (y : E)) :=
      hgy ▸ hg.continuousAt.tendsto
    have hG : ∀ᶠ z in 𝓝 u, g z ∈ S := by
      filter_upwards [hπ, ht.eventually hgraph] with z hzπ hzG
      exact hzG.mpr (by rw [hzπ])
    have hA : AnalyticAt ℝ (f ∘ g) u :=
      (hf y y.property).comp_of_eq hg hgy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (hG.and (hA.eventually_analyticAt.and hg.eventually_analyticAt))
    let B := ball u r
    have hB : B ∈ 𝓝 u := ball_mem_nhds _ hr
    have hBG : MapsTo g B S := fun z hz => (hball hz).1
    have hBA : AnalyticOnNhd ℝ (f ∘ g) B := fun z hz => (hball hz).2.1
    have hπT : Tendsto (fun z : S => π (z : E)) (𝓝 y) (𝓝 u) :=
      (π.continuous.comp continuous_subtype_val).continuousAt
    have hYT : Tendsto (Subtype.val : S → E) (𝓝 y) (𝓝 (y : E)) :=
      continuous_subtype_val.continuousAt
    have hmeet : ∀ᶠ z : S in 𝓝 y, π (z : E) ∈ B ∧ g (π (z : E)) = (z : E) := by
      filter_upwards [hπT.eventually hB, hYT.eventually hgraph] with z hz hgz
      exact ⟨hz, hgz.mp z.property⟩
    obtain ⟨z, hz, hzU⟩ := mem_closure_iff_nhds.mp hy _ hmeet
    let z₀ := π (z : E)
    have hzB : z₀ ∈ B := hz.1
    have hgz : g z₀ = (z : E) := hz.2
    have hzEvent : ∀ᶠ w in 𝓝[S] (z : E), f w = a := by
      rw [← map_nhds_subtype_val z]
      exact mem_interior_iff_mem_nhds.mp hzU
    have hGT : Tendsto g (𝓝 z₀) (𝓝[S] (z : E)) := by
      rw [nhdsWithin, tendsto_inf]
      refine ⟨?_, ?_⟩
      · exact hgz ▸ (hball hzB).2.2.continuousAt.tendsto
      · exact tendsto_principal.mpr (Filter.mem_of_superset (isOpen_ball.mem_nhds hzB) hBG)
    have hEq : EqOn (f ∘ g) (fun _ => a) B :=
      hBA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected hzB (hGT.eventually hzEvent)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hmeet] with z hz
    simpa only [Function.comp_apply, hz.2] using hEq hz.1
  have hall := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨⟨x, hx⟩, hxU⟩
  intro y hy
  have h : (⟨y, hy⟩ : S) ∈ U := hall.symm ▸ mem_univ _
  exact interior_subset h

end RealAnalyticGeometry
