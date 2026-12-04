/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.LocallyConstant.Basic
import Numlib.Analysis.Analytic.EmbeddedAnalyticCharts
import Numlib.Analysis.Analytic.EmbeddedAnalyticChords

/-!
# Tangent dimension from limiting scaled chords
-/

open Filter Set Topology

namespace RealAnalyticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The subspace spanned by the limiting scaled-chord directions. At an
embedded analytic point the directions already form a subspace. -/
def scaledChordTangentSpace (S : Set E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ {v | (x, v) ∈ scaledChordTangentGraph S}

/-- The tangent space is the range of the section derivative in a chart. -/
theorem scaledChordTangentSpace_eq_range_chart_fderiv
    {S : Set E} {x : E} (hx : x ∈ S) {π : E →L[ℝ] H} {g : H → E}
    (hg : AnalyticAt ℝ g (π x))
    (hπ : ∀ᶠ y in 𝓝 (π x), π (g y) = y)
    (hchart : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z) :
    scaledChordTangentSpace S x = (fderiv ℝ g (π x)).range := by
  have he : {v | (x, v) ∈ scaledChordTangentGraph S} = ((fderiv ℝ g (π x)).range : Set E) := by
    ext v
    exact mem_closure_scaledChordSet_iff_mem_range_chart_fderiv hx hg hπ hchart
  rw [scaledChordTangentSpace, he, Submodule.span_eq]

/-- At a point of an embedded analytic set the limiting chord directions and
the subspace they span have the same elements. -/
theorem mem_scaledChordTangentGraph_iff_mem_space
    {S : Set E} (hS : IsEmbeddedAnalytic S) {x v : E} (hx : x ∈ S) :
    (x, v) ∈ scaledChordTangentGraph S ↔ v ∈ scaledChordTangentSpace S x := by
  obtain ⟨_, π, g, hg, hπ, hchart⟩ := hS x hx
  rw [scaledChordTangentSpace_eq_range_chart_fderiv hx hg hπ hchart]
  exact mem_closure_scaledChordSet_iff_mem_range_chart_fderiv hx hg hπ hchart

/-- The dimension of the chord tangent space equals the dimension of
the coordinate space in an analytic section chart. -/
theorem finrank_scaledChordTangentSpace_eq_chart
    {S : Set E} {x : E} (hx : x ∈ S) {π : E →L[ℝ] H} {g : H → E}
    (hg : AnalyticAt ℝ g (π x))
    (hπ : ∀ᶠ y in 𝓝 (π x), π (g y) = y)
    (hchart : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z) :
    Module.finrank ℝ (scaledChordTangentSpace S x) = Module.finrank ℝ H := by
  let D := fderiv ℝ g (π x)
  have hder : HasFDerivAt (fun y => π (g y)) (π.comp D) (π x) :=
    π.hasFDerivAt.comp (π x) hg.differentiableAt.hasFDerivAt
  have hid : HasFDerivAt (id : H → H) (π.comp D) (π x) :=
    hder.congr_of_eventuallyEq (hπ.mono fun _ h => h.symm)
  have he : π.comp D = ContinuousLinearMap.id ℝ H :=
    hid.unique (hasFDerivAt_id (π x))
  have hinj : Function.Injective D := by
    have hleft : Function.LeftInverse π D := fun y =>
      congrArg (fun F : H →L[ℝ] H => F y) he
    exact hleft.injective
  rw [scaledChordTangentSpace_eq_range_chart_fderiv hx hg hπ hchart]
  exact LinearMap.finrank_range_of_inj hinj

/-- Tangent dimension is locally constant on an embedded analytic set. -/
theorem IsEmbeddedAnalytic.eventually_finrank_scaledChordTangentSpace_eq [CompleteSpace E]
    {S : Set E} (hS : IsEmbeddedAnalytic S) {x : E} (hx : x ∈ S) :
    ∀ᶠ y in 𝓝[S] x, Module.finrank ℝ (scaledChordTangentSpace S y) =
      Module.finrank ℝ (scaledChordTangentSpace S x) := by
  obtain ⟨_, π, g, hg, hπ, hchart⟩ := hS x hx
  have hπc : Tendsto π (𝓝[S] x) (𝓝 (π x)) :=
    π.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hπc.eventually hg.eventually_analyticAt, hπc.eventually hπ.eventually_nhds,
    hchart.eventually_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
    y hgy hπy hcharty hy
  rw [finrank_scaledChordTangentSpace_eq_chart hy hgy hπy hcharty,
    finrank_scaledChordTangentSpace_eq_chart hx hg hπ hchart]

/-- A preconnected embedded analytic set has one tangent dimension. -/
theorem IsEmbeddedAnalytic.exists_finrank_scaledChordTangentSpace_eq [CompleteSpace E]
    {S : Set E} (hS : IsEmbeddedAnalytic S) (hp : IsPreconnected S) :
    ∃ n : ℕ, ∀ x ∈ S, Module.finrank ℝ (scaledChordTangentSpace S x) = n := by
  classical
  let f (x : S) := Module.finrank ℝ (scaledChordTangentSpace S x.val)
  have hlocal : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    change ∀ᶠ y : S in 𝓝 x, Module.finrank ℝ (scaledChordTangentSpace S y.val) =
      Module.finrank ℝ (scaledChordTangentSpace S x.val)
    rw [eventually_nhds_subtype_iff S x (fun y =>
      Module.finrank ℝ (scaledChordTangentSpace S y) =
        Module.finrank ℝ (scaledChordTangentSpace S x.val))]
    exact hS.eventually_finrank_scaledChordTangentSpace_eq x.property
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hp
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact ⟨0, by simp [h]⟩
  · exact ⟨f ⟨x, hx⟩, fun y hy => hlocal.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩⟩

end RealAnalyticGeometry
