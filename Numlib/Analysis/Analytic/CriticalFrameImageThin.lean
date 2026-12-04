/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Lindelof
import Numlib.Analysis.Analytic.AnalyticRankOneValues
import Numlib.Analysis.Analytic.EmbeddedAnalyticChords
import Numlib.Analysis.Analytic.PlanarCriticalFrames
import Numlib.Analysis.Analytic.SemianalyticCellDecomposition
import Numlib.Analysis.Analytic.SemianalyticSetClosure

/-!
# Critical frames and the rank bound on their analytic charts
-/

open Bornology Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- The derivative of a map into a set supplies a limiting scaled-chord
direction in that set. -/
theorem mem_scaledChordTangentGraph_of_fderiv_of_eventually_mem
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set E}
    {f : X → E} {x : X} {D : X →L[ℝ] E}
    (hd : HasFDerivAt f D x) (hm : ∀ᶠ z in 𝓝 x, f z ∈ S) (u : X) :
    (f x, D u) ∈ scaledChordTangentGraph S := by
  let y (t : ℝ) := x + t • u
  have hyt : Tendsto y (𝓝 (0 : ℝ)) (𝓝 x) := by
    have hy : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
    simpa [y] using hy.continuousAt.tendsto (x := (0 : ℝ))
  let v (t : ℝ) := t⁻¹ • (f (y t) - f x)
  have hvt : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (D u)) :=
    (hd.hasLineDerivAt u).tendsto_slope_zero_right
  let q (t : ℝ) : E × E × ℝ := (f x, v t, t)
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (f x, D u, 0)) :=
    tendsto_const_nhds.prodMk_nhds (hvt.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  change (f x, D u, 0) ∈ closure (scaledChordSet S)
  refine mem_closure_of_tendsto hq ?_
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos, (hyt.eventually hm).filter_mono nhdsWithin_le_nhds] with t ht hyS
  change f x ∈ S ∧ 0 < t ∧ f x + t • v t ∈ S
  refine ⟨hm.self_of_nhds, ht, ?_⟩
  have he : f x + t • v t = f (y t) := by
    change f x + t • (t⁻¹ • (f (y t) - f x)) = _
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    abel
  exact he.symm ▸ hyS

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem isMeagre_image_of_low_rank_section_charts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f : X →L[ℝ] ℝ × ℝ) {W : Set X} (hW : IsEmbeddedAnalytic W)
    (hr : ∀ (n : ℕ) {V : Set (Coordinates n)} (g : Coordinates n → X),
      IsOpen V → AnalyticOnNhd ℝ g V → MapsTo g V W →
      ∀ y ∈ V, Module.finrank ℝ (f.comp (fderiv ℝ g y)).toLinearMap.range ≤ 1) :
    IsMeagre (f '' W) := by
  classical
  have hloc (x : W) : ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ IsMeagre (f '' (W ∩ U)) := by
    obtain ⟨n, π, g, hg, hπ, hchart⟩ := hW x.val x.property
    have he : g (π x.val) = x.val := hchart.self_of_nhds.mp x.property
    have hgt : Tendsto g (𝓝 (π x.val)) (𝓝 x.val) := by
      have ht := hg.continuousAt.tendsto
      rwa [he] at ht
    have hmem : ∀ᶠ y in 𝓝 (π x.val), g y ∈ W := by
      filter_upwards [hπ, hgt.eventually hchart] with y hy hgy
      exact hgy.mpr (congrArg g hy)
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (hmem.and hg.eventually_analyticAt)
    have hgm : MapsTo g V W := fun y hy => (hV hy).1
    have hga : AnalyticOnNhd ℝ g V := fun y hy => (hV hy).2
    have hp : AnalyticOnNhd ℝ (f ∘ g) V :=
      (f.analyticOnNhd univ).comp hga (mapsTo_univ _ _)
    have hpr y (hy : y ∈ V) :
        Module.finrank ℝ (fderiv ℝ (f ∘ g) y).toLinearMap.range ≤ 1 := by
      have hd := f.hasFDerivAt.comp y (hga y hy).differentiableAt.hasFDerivAt
      rw [hd.fderiv]
      exact hr n g hVo hga hgm y hy
    have hmeagre := isMeagre_image_of_analyticOnNhd_range_finrank_le_one hVo hp hpr
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.mp
      (hchart.and (π.continuous.continuousAt.eventually_mem (hVo.mem_nhds hxV)))
    refine ⟨U, hUo, hxU, hmeagre.mono ?_⟩
    rintro _ ⟨w, ⟨hw, hwU⟩, rfl⟩
    exact ⟨π w, (hU hwU).2, congrArg f ((hU hwU).1.mp hw)⟩
  choose U hU hxU hUm using hloc
  have hcover : W ⊆ ⋃ x : W, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have hL := HereditarilyLindelofSpace.isLindelof W
  obtain ⟨I, hI, hIU⟩ := hL.elim_countable_subcover U hU hcover
  apply (isMeagre_biUnion hI fun x _ => hUm x).mono
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨x, hx, hwU⟩ := mem_iUnion₂.mp (hIU hw)
  exact mem_iUnion₂.mpr ⟨x, hx, mem_image_of_mem _ ⟨hw, hwU⟩⟩

/-- The planar critical values of a bounded preconnected semianalytic
embedded analytic piece form a meagre set. -/
theorem isMeagre_image_planarCriticalPoints
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] ℝ × ℝ) {S : Set E} (hSb : IsBounded S) (hS : IsSemianalytic S)
    (hconn : IsPreconnected S) (hE : IsEmbeddedAnalytic S) :
    IsMeagre (L '' planarCriticalPoints L S) := by
  classical
  obtain ⟨n, hN⟩ := hE.exists_chart_dimension_of_isPreconnected hconn
  let T := scaledChordTangentGraph S
  let W := planarCriticalFrameWitness L S T n
  have hT : IsSemianalytic T := isSemianalytic_scaledChordTangentGraph_of_closure
    hS.scaledChordSet.closure
  have hW : IsSemianalytic W := isSemianalytic_planarCriticalFrameWitness L hS hT n
  have hWb : IsBounded W := isBounded_planarCriticalFrameWitness L hSb T n
  obtain ⟨F, hF, hFcover⟩ := hW.hasFiniteEmbeddedAnalyticCover_of_isCompact_closure
    hWb.isCompact_closure
  let f : (E × (Fin n → E)) →L[ℝ] ℝ × ℝ := L.comp (ContinuousLinearMap.fst ℝ E (Fin n → E))
  have hsub (V : Set (E × (Fin n → E))) (hV : V ∈ F) : V ⊆ W := by
    rw [hFcover]
    exact subset_iUnion₂_of_subset V hV subset_rfl
  have hRank (m : ℕ) {U : Set (Coordinates m)} (g : Coordinates m → E × (Fin n → E))
      (hU : IsOpen U) (hg : AnalyticOnNhd ℝ g U) (hgm : MapsTo g U W)
      (y : Coordinates m) (hy : y ∈ U) :
      Module.finrank ℝ (f.comp (fderiv ℝ g y)).toLinearMap.range ≤ 1 := by
    let x := (g y).1
    have hw : g y ∈ W := hgm hy
    have hx : x ∈ S := hw.1
    obtain ⟨π, s, hs, hπ, hch⟩ := hN x hx
    have htangent (v : E) : (x, v) ∈ T ↔ v ∈ (fderiv ℝ s (π x)).range :=
      mem_closure_scaledChordSet_iff_mem_range_chart_fderiv hx hs hπ hch
    have hcrit := (exists_planarCriticalFrameWitness_iff L hx hs hπ htangent).mp ⟨(g y).2, hw⟩
    let fst : (E × (Fin n → E)) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (Fin n → E)
    have hD : HasFDerivAt (fun z => (g z).1) (fst.comp (fderiv ℝ g y)) y :=
      fst.hasFDerivAt.comp y (hg y hy).differentiableAt.hasFDerivAt
    have hUn : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hy
    have hm : ∀ᶠ z in 𝓝 y, (g z).1 ∈ S := hUn.mono fun z hz => (hgm hz).1
    apply (Submodule.finrank_mono
      (t := (L.comp (fderiv ℝ s (π x))).toLinearMap.range) ?_).trans hcrit
    rintro _ ⟨u, rfl⟩
    have htan := mem_scaledChordTangentGraph_of_fderiv_of_eventually_mem hD hm u
    obtain ⟨v, hv⟩ := (htangent _).mp htan
    exact ⟨v, congrArg L hv⟩
  have hpieces (V : Set (E × (Fin n → E))) (hV : V ∈ F) : IsMeagre (f '' V) :=
    isMeagre_image_of_low_rank_section_charts f (hF V hV).2.2
      (fun m {U} g hU hg hgm =>
        hRank m g hU hg (fun _ hy => hsub V hV (hgm hy)))
  have hmeagre : IsMeagre (f '' W) := by
    rw [hFcover, image_iUnion₂]
    exact isMeagre_biUnion F.finite_toSet.countable hpieces
  refine hmeagre.mono ?_
  rintro _ ⟨x, ⟨hx, m, π, g, hg, hπ, hch, hr⟩, rfl⟩
  have hdim : HasEmbeddedAnalyticChartAtWithDimension S x m := ⟨π, g, hg, hπ, hch⟩
  have he := hdim.unique (hN x hx) hx
  subst m
  obtain ⟨w, hw⟩ := (exists_planarCriticalFrameWitness_iff (T := T) L hx hg hπ
    (fun v => mem_closure_scaledChordSet_iff_mem_range_chart_fderiv hx hg hπ hch)).mpr hr
  exact ⟨(x, w), hw, rfl⟩

end RealAnalyticGeometry
