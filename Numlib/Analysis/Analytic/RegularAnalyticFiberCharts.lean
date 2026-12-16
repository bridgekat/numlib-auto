/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticCoordinatePatches
import Numlib.Analysis.Analytic.AnalyticSubmersionCharts
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimension
import Numlib.Analysis.Analytic.EmbeddedAnalyticLocalHomeomorph

/-!
# Fixed analytic coordinates on fibers of regular equations
-/

open Filter Module Set Topology

namespace RealAnalyticGeometry

variable {E F H U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If two fixed coordinate maps complete the equations to an invertible
derivative, together they give an analytic chart on the regular level. -/
theorem RegularAnalyticEquationsOn.exists_section_chart_of_bijective_stack
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    {x : E} (hx : x ∈ S) (P : E →L[ℝ] U) (Q : E →L[ℝ] V)
    (hD : Function.Bijective (((fderiv ℝ G x).prod P).prod Q)) :
    ∃ g : U × V → E, AnalyticAt ℝ g (P x, Q x) ∧
      (∀ᶠ u in 𝓝 (P x, Q x), (P (g u), Q (g u)) = u) ∧
      ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (P z, Q z) = z := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ := FiniteDimensional.completeSpace ℝ ((F × U) × V)
  let Φ (z : E) := ((G z, P z), Q z)
  let D := ((fderiv ℝ G x).prod P).prod Q
  let d : E ≃L[ℝ] (F × U) × V := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hGa : AnalyticAt ℝ G x := hG.analyticOnNhd_closure x (subset_closure hx)
  have hΦa : AnalyticAt ℝ Φ x := (hGa.prod (P.analyticAt x)).prod (Q.analyticAt x)
  have hd : HasStrictFDerivAt Φ (d : E →L[ℝ] (F × U) × V) x := by
    simpa only [d, ContinuousLinearEquiv.coe_ofBijective] using
      (hGa.hasStrictFDerivAt.prodMk P.hasStrictFDerivAt).prodMk Q.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph Φ
  have hxe : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have he : AnalyticAt ℝ e x := hΦa
  have hei : AnalyticAt ℝ e.symm (e x) := e.analyticAt_symm' hxe he hd.hasFDerivAt.fderiv
  let j (u : U × V) : (F × U) × V := ((0, u.1), u.2)
  have hj : AnalyticAt ℝ j (P x, Q x) :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have hJ : j (P x, Q x) = e x := by
    change ((0, P x), Q x) = ((G x, P x), Q x)
    rw [hG.zero x hx]
  let g := e.symm ∘ j
  have hg : AnalyticAt ℝ g (P x, Q x) := hei.fun_comp_of_eq hj hJ
  have hjT : Tendsto j (𝓝 (P x, Q x)) (𝓝 (e x)) := by
    simpa only [hJ] using hj.continuousAt.tendsto
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [hjT.eventually (e.open_target.mem_nhds (e.map_source hxe))] with u hu
    have heq : e (g u) = j u := e.right_inv hu
    exact Prod.ext (congrArg (fun p : (F × U) × V => p.1.2) heq)
      (congrArg (fun p : (F × U) × V => p.2) heq)
  · have hN : ∀ᶠ y in 𝓝 x, j (P y, Q y) ∈ e.target := by
      have ht : Tendsto (fun y => (P y, Q y)) (𝓝 x) (𝓝 (P x, Q x)) :=
        (P.continuous.prodMk Q.continuous).continuousAt
      exact (hjT.comp ht).eventually (e.open_target.mem_nhds (e.map_source hxe))
    filter_upwards [hG.eventually_mem_iff x hx, e.open_source.mem_nhds hxe, hN] with z hz hs ht
    constructor
    · intro h
      have heq : j (P z, Q z) = e z := by
        change ((0, P z), Q z) = ((G z, P z), Q z)
        rw [hz.mp h]
      change e.symm (j (P z, Q z)) = z
      rw [heq, e.left_inv hs]
    · intro heq
      apply hz.mpr
      have ht' : j (P z, Q z) = e z := (e.right_inv ht).symm.trans (congrArg e heq)
      exact (congrArg (fun p : (F × U) × V => p.1.1) ht').symm

/-- When the fixed projection is injective on the nearby tangent images,
the true fiber agrees locally with the reduced coordinate fiber. The remaining
coordinates give an analytic section chart of the actual fiber. -/
theorem RegularAnalyticEquationsOn.exists_section_chart_on_fiber
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    {x : E} (hx : x ∈ S) (L : E →L[ℝ] H) (P : H →L[ℝ] U) (Q : E →L[ℝ] V)
    (hD : Function.Bijective (((fderiv ℝ G x).prod (P.comp L)).prod Q))
    (hP : ∀ᶠ z in 𝓝 x, z ∈ S →
      InjOn P (L.toLinearMap.domRestrict (fderiv ℝ G z).ker).range) :
    ∃ a : V → E, AnalyticAt ℝ a (Q x) ∧
      (∀ᶠ v in 𝓝 (Q x), Q (a v) = v) ∧
      (∀ᶠ z in 𝓝 x, z ∈ S ∩ L ⁻¹' {L x} ↔ a (Q z) = z) ∧
      ∀ᶠ z in 𝓝 x, z ∈ S → (L z = L x ↔ P (L z) = P (L x)) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ := FiniteDimensional.completeSpace ℝ H
  let _ := FiniteDimensional.completeSpace ℝ (U × V)
  obtain ⟨g, hg, hcoord, hchart⟩ :=
    hG.exists_section_chart_of_bijective_stack hx (P.comp L) Q hD
  let π (z : E) : U × V := (P (L z), Q z)
  have hπ : Continuous π := (P.continuous.comp L.continuous).prodMk Q.continuous
  have hg₀ : g (π x) = x := hchart.self_of_nhds.mp hx
  have ht : Tendsto g (𝓝 (π x)) (𝓝 x) := by
    have ht := hg.continuousAt.tendsto
    change Tendsto g (𝓝 (π x)) (𝓝 (g (π x))) at ht
    rwa [hg₀] at ht
  have hSg : ∀ᶠ u in 𝓝 (π x), g u ∈ S := by
    filter_upwards [ht.eventually hchart, hcoord] with u hu hc
    exact hu.mpr (congrArg g hc)
  let f : U × V → H := L ∘ g
  have hf : AnalyticAt ℝ f (π x) := (L.analyticAt _).comp hg
  have hfst : (P ∘ f) =ᶠ[𝓝 (π x)] (Prod.fst : U × V → U) :=
    hcoord.mono fun u hu => congrArg Prod.fst hu
  have hDfst : fderiv ℝ (P ∘ f) (π x) = ContinuousLinearMap.fst ℝ U V :=
    ((hasFDerivAt_fst (p := π x)).congr_of_eventuallyEq hfst).fderiv
  have hs : Function.Surjective (fderiv ℝ (P ∘ f) (π x)) := by
    rw [hDfst]
    exact fun u => ⟨(u, 0), rfl⟩
  have hZero : (G ∘ g) =ᶠ[𝓝 (π x)] fun _ => 0 := hSg.mono fun _ hu => hG.zero _ hu
  have hZnear : ∀ᶠ u in 𝓝 (π x), (G ∘ g) =ᶠ[𝓝 u] fun _ => 0 := hZero.eventually_nhds
  have hPinj : ∀ᶠ u in 𝓝 (π x), InjOn P (fderiv ℝ f u).range := by
    filter_upwards [ht.eventually hP, hSg, hg.eventually_analyticAt, hZnear]
      with u hu huS hgu huZ
    have hGa := hG.analyticOnNhd_closure (g u) (subset_closure huS)
    have hGg := (hGa.differentiableAt.hasFDerivAt.comp u hgu.differentiableAt.hasFDerivAt)
    have hker := (hGg.congr_of_eventuallyEq huZ.symm).unique (hasFDerivAt_const _ _)
    apply (hu huS).mono
    rintro w ⟨v, rfl⟩
    rw [(L.hasFDerivAt.comp u hgu.differentiableAt.hasFDerivAt).fderiv]
    refine ⟨⟨fderiv ℝ g u v, ?_⟩, rfl⟩
    exact congrArg (fun D : U × V →L[ℝ] F => D v) hker
  obtain ⟨b, _, hb, _⟩ := exists_analytic_factor_through_of_injOn_derivative_range P hf hs hPinj
  have hbx : b (P (L x)) = L x := by
    have hb₀ := hb.self_of_nhds
    change b (P (L (g (π x)))) = L (g (π x)) at hb₀
    rwa [hg₀] at hb₀
  have hred : ∀ᶠ z in 𝓝 x, z ∈ S → (L z = L x ↔ P (L z) = P (L x)) := by
    filter_upwards [hπ.continuousAt.tendsto.eventually hb, hchart] with z hz hzS
    intro hz'
    have hgz : g (π z) = z := hzS.mp hz'
    change b (P (L (g (π z)))) = L (g (π z)) at hz
    rw [hgz] at hz
    exact ⟨congrArg P, fun heq => hz.symm.trans ((congrArg b heq).trans hbx)⟩
  let i (v : V) : U × V := (P (L x), v)
  let a := g ∘ i
  have hi : AnalyticAt ℝ i (Q x) := analyticAt_const.prod analyticAt_id
  have hiT : Tendsto i (𝓝 (Q x)) (𝓝 (π x)) := hi.continuousAt
  have ha : AnalyticAt ℝ a (Q x) := hg.fun_comp_of_eq hi rfl
  have haQ : ∀ᶠ v in 𝓝 (Q x), Q (a v) = v :=
    (hiT.eventually hcoord).mono fun _ hv => congrArg Prod.snd hv
  have haP : ∀ᶠ v in 𝓝 (Q x), P (L (a v)) = P (L x) :=
    (hiT.eventually hcoord).mono fun _ hv => congrArg Prod.fst hv
  have haS : ∀ᶠ v in 𝓝 (Q x), a v ∈ S := hiT.eventually hSg
  have hQT : Tendsto Q (𝓝 x) (𝓝 (Q x)) := Q.continuous.continuousAt
  refine ⟨a, ha, haQ, ?_, hred⟩
  filter_upwards [hchart, hred, hQT.eventually haP, hQT.eventually haS] with z hc hr hp hzS
  change (z ∈ S ∧ L z = L x) ↔ a (Q z) = z
  constructor
  · rintro ⟨hz, hL⟩
    change g (P (L x), Q z) = z
    rw [← congrArg P hL]
    exact hc.mp hz
  · intro heq
    rw [heq] at hp hzS
    exact ⟨hzS, (hr hzS).mpr hp⟩

omit [FiniteDimensional ℝ H] in
/-- On the nearby restricted-rank stratum, a bijective stack at the base
point fixes a projection that is injective on the tangent images. -/
theorem RegularAnalyticEquationsOn.eventually_injOn_restricted_range_of_bijective_stack
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    {x : E} (hx : x ∈ S) (L : E →L[ℝ] H) (P : H →L[ℝ] U) (Q : E →L[ℝ] V)
    (hD : Function.Bijective (((fderiv ℝ G x).prod (P.comp L)).prod Q))
    (hr : ∀ᶠ z in 𝓝 x, z ∈ S →
      finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G z).ker).range = finrank ℝ U) :
    ∀ᶠ z in 𝓝 x, z ∈ S →
      InjOn P (L.toLinearMap.domRestrict (fderiv ℝ G z).ker).range := by
  let _ := FiniteDimensional.completeSpace ℝ F
  let D (z : E) := ((fderiv ℝ G z).prod (P.comp L)).prod Q
  have hDa : AnalyticOnNhd ℝ D (closure S) :=
    analyticOnNhd_stacked_linearMaps hG.analyticOnNhd_closure.fderiv (P.comp L) Q
  have hOpen : IsOpen {M : E →L[ℝ] (F × U) × V | Function.Bijective M} :=
    isOpen_setOf_bijective_continuousLinearMap
  have hNear : ∀ᶠ z in 𝓝 x, Function.Bijective (D z) :=
    (hDa x (subset_closure hx)).continuousAt.preimage_mem_nhds (hOpen.mem_nhds hD)
  filter_upwards [hNear, hr] with z hz hzr
  intro hzS
  apply injOn_restricted_range_of_surjective_stack (fderiv ℝ G z) L P ?_ (hzr hzS)
  intro u
  obtain ⟨w, hw⟩ := hz.2 (u, 0)
  exact ⟨w, congrArg (fun q : (F × U) × V => q.1) hw⟩

/-- Complementary coordinates of dimension `m` give an `m`-dimensional
embedded chart of the actual fiber. -/
theorem RegularAnalyticEquationsOn.hasEmbeddedAnalyticChartAtWithDimension_fiber
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    {x : E} (hx : x ∈ S) (L : E →L[ℝ] H) (P : H →L[ℝ] U)
    {m : ℕ} (Q : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hD : Function.Bijective (((fderiv ℝ G x).prod (P.comp L)).prod Q))
    (hr : ∀ᶠ z in 𝓝 x, z ∈ S →
      finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G z).ker).range = finrank ℝ U) :
    HasEmbeddedAnalyticChartAtWithDimension (S ∩ L ⁻¹' {L x}) x m := by
  have hp := hG.eventually_injOn_restricted_range_of_bijective_stack hx L P Q hD hr
  obtain ⟨a, ha, haq, hchart, _⟩ := hG.exists_section_chart_on_fiber hx L P Q hD hp
  exact ⟨Q, a, ha, haq, hchart⟩

/-- Fixed complementary coordinates are a local homeomorphism on each actual
fiber of a regular piece of constant restricted rank. -/
theorem RegularAnalyticEquationsOn.isLocalHomeomorph_domRestrict_fiber
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (L : E →L[ℝ] H) (P : H →L[ℝ] U) (Q : E →L[ℝ] V)
    (hD : ∀ x ∈ S, Function.Bijective (((fderiv ℝ G x).prod (P.comp L)).prod Q))
    (hr : ∀ z ∈ S,
      finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G z).ker).range = finrank ℝ U)
    (y : H) : IsLocalHomeomorph ((S ∩ L ⁻¹' {y}).domRestrict Q) := by
  let _ := FiniteDimensional.completeSpace ℝ V
  rintro ⟨x, hx⟩
  have hxy : L x = y := hx.2
  subst y
  have hp := hG.eventually_injOn_restricted_range_of_bijective_stack hx.1 L P Q
    (hD x hx.1) (Eventually.of_forall hr)
  obtain ⟨a, ha, haq, hchart, _⟩ := hG.exists_section_chart_on_fiber hx.1 L P Q (hD x hx.1) hp
  have hqa : (Q ∘ a) =ᶠ[𝓝 (Q x)] id := haq
  have hd : HasStrictFDerivAt (Q ∘ a) (ContinuousLinearMap.id ℝ V) (Q x) :=
    (hasStrictFDerivAt_id (Q x)).congr_of_eventuallyEq hqa.symm
  exact exists_openPartialHomeomorph_domRestrict_of_bijective_chart_derivative hx
    ha haq hchart Q.continuous hd Function.bijective_id

/-- A vector in both the equation and projection kernels is realized by the
velocity of an analytic arc in the actual fiber. -/
theorem RegularAnalyticEquationsOn.exists_analytic_arc_in_fiber_of_mem_kernels
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    {x v : E} (hx : x ∈ S) (L : E →L[ℝ] H) (P : H →L[ℝ] U) (Q : E →L[ℝ] V)
    (hD : Function.Bijective (((fderiv ℝ G x).prod (P.comp L)).prod Q))
    (hr : ∀ᶠ z in 𝓝 x, z ∈ S →
      finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G z).ker).range = finrank ℝ U)
    (hvG : fderiv ℝ G x v = 0) (hvL : L v = 0) :
    ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S ∩ L ⁻¹' {L x} := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hp := hG.eventually_injOn_restricted_range_of_bijective_stack hx L P Q hD hr
  obtain ⟨_, _, _, _, hred⟩ := hG.exists_section_chart_on_fiber hx L P Q hD hp
  let f (z : E) := (G z, P (L z))
  have hGa := hG.analyticOnNhd_closure x (subset_closure hx)
  have hf : AnalyticAt ℝ f x := hGa.prod ((P.comp L).analyticAt x)
  have hDf : fderiv ℝ f x = (fderiv ℝ G x).prod (P.comp L) :=
    (hGa.differentiableAt.hasFDerivAt.prodMk (P.comp L).hasFDerivAt).fderiv
  have hfSurj : Function.Surjective (fderiv ℝ f x) := by
    rw [hDf]
    intro y
    obtain ⟨z, hz⟩ := hD.2 (y, 0)
    exact ⟨z, congrArg (fun q : (F × U) × V => q.1) hz⟩
  have hfv : fderiv ℝ f x v = 0 := by
    rw [hDf]
    exact Prod.ext hvG (by change P (L v) = 0; rw [hvL, map_zero])
  obtain ⟨γ, hγa, hγ₀, hγd, hγf⟩ :=
    hf.exists_analytic_arc_in_level_of_mem_fderiv_ker hfSurj hfv
  have hγT : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa only [hγ₀] using hγd.continuousAt.tendsto
  refine ⟨γ, hγa, hγ₀, hγd, ?_⟩
  filter_upwards [hγf, hγT.eventually (hG.eventually_mem_iff x hx), hγT.eventually hred]
    with t ht hts htr
  have hts' : γ t ∈ S := hts.mpr ((congrArg Prod.fst ht).trans (hG.zero x hx))
  exact ⟨hts', (htr hts').mpr (congrArg Prod.snd ht)⟩

end RealAnalyticGeometry
