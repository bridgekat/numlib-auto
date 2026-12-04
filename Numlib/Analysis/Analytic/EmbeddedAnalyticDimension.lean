/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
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

/-- An embedded analytic chart has some coordinate dimension. -/
theorem hasEmbeddedAnalyticChartAt_iff_exists_dimension {S : Set E} {x : E} :
    HasEmbeddedAnalyticChartAt S x ↔ ∃ n, HasEmbeddedAnalyticChartAtWithDimension S x n :=
  Iff.rfl

private theorem chart_transition_of_eventually_imp
    {S T : Set E} {x : E} {m n : ℕ}
    {π : E →L[ℝ] Coordinates m} {g : Coordinates m → E}
    {τ : E →L[ℝ] Coordinates n} {q : Coordinates n → E}
    (hg : AnalyticAt ℝ g (π x)) (hq : AnalyticAt ℝ q (τ x))
    (hπ : ∀ᶠ y in 𝓝 (π x), π (g y) = y)
    (hS : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z)
    (hT : ∀ᶠ z in 𝓝 x, z ∈ T ↔ q (τ z) = z)
    (hx : x ∈ S) (hST : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T) :
    Function.Injective (fderiv ℝ (τ ∘ g) (π x)) ∧
      (∀ᶠ y in 𝓝 (π x), q (τ (g y)) ∈ S) := by
  have h₀ : g (π x) = x := hS.self_of_nhds.mp hx
  have hgT : Tendsto g (𝓝 (π x)) (𝓝 x) := by
    simpa only [h₀] using hg.continuousAt.tendsto
  have hNear : ∀ᶠ y in 𝓝 (π x), g y ∈ S ∧ q (τ (g y)) = g y := by
    filter_upwards [hπ, hgT.eventually hS, hgT.eventually hT, hgT.eventually hST]
      with y hy hSy hTy hsub
    have hmem : g y ∈ S := hSy.mpr (by rw [hy])
    exact ⟨hmem, hTy.mp (hsub hmem)⟩
  refine ⟨?_, hNear.mono fun _ hy => hy.2.symm ▸ hy.1⟩
  let F : Coordinates m → Coordinates n := τ ∘ g
  let G : Coordinates n → Coordinates m := π ∘ q
  have hFG : (G ∘ F) =ᶠ[𝓝 (π x)] id := by
    filter_upwards [hπ, hNear] with y hy hgy
    change π (q (τ (g y))) = y
    rw [hgy.2, hy]
  have hF₀ : F (π x) = τ x := congrArg τ h₀
  have hF : AnalyticAt ℝ F (π x) := (τ.analyticAt _).fun_comp hg
  have hG : AnalyticAt ℝ G (τ x) := (π.analyticAt _).fun_comp hq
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
  exact hInv.injective

/-- Inclusion of embedded analytic set germs bounds their chart dimensions. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.dimension_le_of_eventually_imp
    {S T : Set E} {x : E} {m n : ℕ}
    (hm : HasEmbeddedAnalyticChartAtWithDimension S x m)
    (hn : HasEmbeddedAnalyticChartAtWithDimension T x n) (hx : x ∈ S)
    (hST : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T) : m ≤ n := by
  obtain ⟨π, g, hg, hπ, hS⟩ := hm
  obtain ⟨τ, q, hq, _, hT⟩ := hn
  have hinj := (chart_transition_of_eventually_imp hg hq hπ hS hT hx hST).1
  simpa [Coordinates] using LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℝ (τ ∘ g) (π x)).toLinearMap) hinj

/-- An included embedded analytic germ of equal dimension is a relative
neighborhood in the containing set. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.mem_nhdsWithin_of_eventually_imp
    {S T : Set E} {x : E} {k : ℕ}
    (hs : HasEmbeddedAnalyticChartAtWithDimension S x k)
    (ht : HasEmbeddedAnalyticChartAtWithDimension T x k) (hx : x ∈ S)
    (hST : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T) : S ∈ 𝓝[T] x := by
  obtain ⟨π, g, hg, hπ, hS⟩ := hs
  obtain ⟨τ, q, hq, _, hT⟩ := ht
  obtain ⟨hinj, hNear⟩ := chart_transition_of_eventually_imp hg hq hπ hS hT hx hST
  let F : Coordinates k → Coordinates k := τ ∘ g
  let DF := fderiv ℝ F (π x)
  have hD : Function.Bijective DF :=
    ⟨hinj, LinearMap.surjective_of_injective (f := DF.toLinearMap) hinj⟩
  let e : Coordinates k ≃L[ℝ] Coordinates k := ContinuousLinearEquiv.ofBijective DF
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hF : AnalyticAt ℝ F (π x) := (τ.analyticAt _).fun_comp hg
  have hd : HasStrictFDerivAt F (e : Coordinates k →L[ℝ] Coordinates k) (π x) := by
    simpa only [e, ContinuousLinearEquiv.coe_ofBijective, DF] using hF.hasStrictFDerivAt
  have hF₀ : F (π x) = τ x := congrArg τ (hS.self_of_nhds.mp hx)
  have hqNear : ∀ᶠ z in 𝓝 (τ x), q z ∈ S := by
    rw [← hF₀, ← hd.map_nhds_eq_of_equiv]
    exact hNear
  apply mem_nhdsWithin_iff_eventually.mpr
  filter_upwards [τ.continuous.continuousAt.tendsto.eventually hqNear, hT] with y hy hyT hyMem
  rwa [hyT.mp hyMem] at hy

/-- A chart of an embedded analytic subset has at most the dimension of
a chart of the containing set at the same point. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.dimension_le_of_subset
    {S T : Set E} {x : E} {m n : ℕ}
    (hm : HasEmbeddedAnalyticChartAtWithDimension S x m)
    (hn : HasEmbeddedAnalyticChartAtWithDimension T x n) (hx : x ∈ S) (hST : S ⊆ T) : m ≤ n :=
  hm.dimension_le_of_eventually_imp hn hx (Eventually.of_forall fun _ hy => hST hy)

/-- Any two embedded analytic charts at a point of the set have the same dimension. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.unique {S : Set E} {x : E} {m n : ℕ}
    (hm : HasEmbeddedAnalyticChartAtWithDimension S x m)
    (hn : HasEmbeddedAnalyticChartAtWithDimension S x n) (hx : x ∈ S) : m = n :=
  le_antisymm (hm.dimension_le_of_subset hn hx subset_rfl)
    (hn.dimension_le_of_subset hm hx subset_rfl)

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
