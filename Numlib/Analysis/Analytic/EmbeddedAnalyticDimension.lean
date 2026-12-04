/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.LocallyConstant.Basic
import Numlib.Analysis.Analytic.EmbeddedAnalyticCharts

/-!
# The dimension of an embedded analytic chart
-/

open Filter Set
open scoped Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An embedded analytic chart through the set germ with a specified coordinate dimension. -/
def HasEmbeddedAnalyticChartAtWithDimension (S : Set E) (x : E) (n : ℕ) : Prop :=
  ∃ (π : E →L[ℝ] Coordinates n) (g : Coordinates n → E),
    AnalyticAt ℝ g (π x) ∧ (∀ᶠ y in 𝓝 (π x), π (g y) = y) ∧
      ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z

/-- An embedded analytic chart has some coordinate dimension. -/
theorem hasEmbeddedAnalyticChartAt_iff_exists_dimension {S : Set E} {x : E} :
    HasEmbeddedAnalyticChartAt S x ↔ ∃ n, HasEmbeddedAnalyticChartAtWithDimension S x n :=
  Iff.rfl

private theorem chart_dimension_le {S : Set E} {x : E} (hx : x ∈ S) {m n : ℕ}
    (hm : HasEmbeddedAnalyticChartAtWithDimension S x m)
    (hn : HasEmbeddedAnalyticChartAtWithDimension S x n) : m ≤ n := by
  obtain ⟨π, g, hg, hπ, hS⟩ := hm
  obtain ⟨τ, k, hk, _, hT⟩ := hn
  have h₀ : g (π x) = x := hS.self_of_nhds.mp hx
  have hgT : Tendsto g (𝓝 (π x)) (𝓝 x) := by
    simpa only [h₀] using hg.continuousAt.tendsto
  let F (y : Coordinates m) := τ (g y)
  let G (z : Coordinates n) := π (k z)
  have hFG : (G ∘ F) =ᶠ[𝓝 (π x)] id := by
    filter_upwards [hπ, hgT.eventually hS, hgT.eventually hT] with y hy hSy hTy
    have hmem : g y ∈ S := hSy.mpr (by rw [hy])
    change π (k (τ (g y))) = y
    rw [hTy.mp hmem, hy]
  have hF₀ : F (π x) = τ x := congrArg τ h₀
  have hF : AnalyticAt ℝ F (π x) := (τ.analyticAt _).fun_comp hg
  have hG : AnalyticAt ℝ G (τ x) := (π.analyticAt _).fun_comp hk
  let DF := fderiv ℝ F (π x)
  let DG := fderiv ℝ G (τ x)
  have hG' : HasFDerivAt G DG (F (π x)) := by
    rw [hF₀]
    exact hG.differentiableAt.hasFDerivAt
  have hD : HasFDerivAt (G ∘ F) (DG.comp DF) (π x) :=
    hG'.comp (π x) hF.differentiableAt.hasFDerivAt
  have hid := (hD.congr_of_eventuallyEq hFG.symm).unique (hasFDerivAt_id (π x))
  have hInv : Function.LeftInverse DG DF := fun y =>
    congrArg (fun L : Coordinates m →L[ℝ] Coordinates m => L y) hid
  simpa [Coordinates] using LinearMap.finrank_le_finrank_of_injective
    (f := DF.toLinearMap) hInv.injective

/-- Any two embedded analytic charts at a point of the set have the same dimension. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.unique {S : Set E} {x : E} {m n : ℕ}
    (hm : HasEmbeddedAnalyticChartAtWithDimension S x m)
    (hn : HasEmbeddedAnalyticChartAtWithDimension S x n) (hx : x ∈ S) : m = n :=
  le_antisymm (chart_dimension_le hx hm hn) (chart_dimension_le hx hn hm)

/-- The same coordinate dimension is available in a neighborhood of a chart. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.eventually [CompleteSpace E]
    {S : Set E} {x : E} {n : ℕ} (h : HasEmbeddedAnalyticChartAtWithDimension S x n) :
    ∀ᶠ y in 𝓝 x, HasEmbeddedAnalyticChartAtWithDimension S y n := by
  obtain ⟨π, g, hg, hπ, hS⟩ := h
  have hπT : Tendsto π (𝓝 x) (𝓝 (π x)) := π.continuous.continuousAt
  filter_upwards [hπT.eventually hg.eventually_analyticAt, hπT.eventually hπ.eventually_nhds,
    hS.eventually_nhds] with y hgy hπy hSy
  exact ⟨π, g, hgy, hπy, hSy⟩

/-- The unique coordinate dimension of an embedded analytic set at one of its points. -/
noncomputable def IsEmbeddedAnalytic.chartDimension {S : Set E}
    (hS : IsEmbeddedAnalytic S) (x : S) : ℕ :=
  (hasEmbeddedAnalyticChartAt_iff_exists_dimension.mp (hS x x.property)).choose

/-- The chart dimension admits an embedded analytic chart at the specified point. -/
theorem IsEmbeddedAnalytic.chartDimension_spec {S : Set E}
    (hS : IsEmbeddedAnalytic S) (x : S) :
    HasEmbeddedAnalyticChartAtWithDimension S x (hS.chartDimension x) :=
  (hasEmbeddedAnalyticChartAt_iff_exists_dimension.mp (hS x x.property)).choose_spec

/-- The chart dimension is locally constant on the embedded analytic set. -/
theorem IsEmbeddedAnalytic.isLocallyConstant_chartDimension [CompleteSpace E] {S : Set E}
    (hS : IsEmbeddedAnalytic S) : IsLocallyConstant hS.chartDimension := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h : Tendsto (Subtype.val : S → E) (𝓝 x) (𝓝 (x : E)) :=
    continuous_subtype_val.continuousAt
  exact (h.eventually (hS.chartDimension_spec x).eventually).mono fun y hy =>
    (hS.chartDimension_spec y).unique hy y.property

/-- A preconnected embedded analytic set has a single dimension for all its local
embedded analytic charts. -/
theorem IsEmbeddedAnalytic.exists_chart_dimension_of_isPreconnected [CompleteSpace E] {S : Set E}
    (hS : IsEmbeddedAnalytic S) (hconnected : IsPreconnected S) :
    ∃ n, ∀ x ∈ S, HasEmbeddedAnalyticChartAtWithDimension S x n := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconnected
  obtain ⟨n, hn⟩ := hS.isLocallyConstant_chartDimension.exists_eq_const
  refine ⟨n, fun x hx => ?_⟩
  have he : hS.chartDimension ⟨x, hx⟩ = n := congrFun hn ⟨x, hx⟩
  exact he ▸ hS.chartDimension_spec ⟨x, hx⟩

end RealAnalyticGeometry
