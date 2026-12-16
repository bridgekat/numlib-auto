/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic charts of submersions
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {H U : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- A surjective derivative gives local analytic coordinates in which the
map is the first projection and the second coordinate lies in the derivative kernel. -/
theorem _root_.AnalyticAt.exists_submersion_chart {f : H → U} {x : H}
    (hf : AnalyticAt ℝ f x) (hD : Function.Surjective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph H (U × (fderiv ℝ f x).ker),
      x ∈ e.source ∧ (∀ y, (e y).1 = f y) ∧ AnalyticAt ℝ e x ∧
        AnalyticAt ℝ e.symm (e x) := by
  let D := fderiv ℝ f x
  obtain ⟨R, hR⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hRight : Function.RightInverse R D := fun u => congrArg (fun L : U →L[ℝ] U => L u) hR
  let d := ContinuousLinearEquiv.equivOfRightInverse D R hRight
  let P : H →L[ℝ] D.ker := (ContinuousLinearMap.snd ℝ U D.ker).comp d.toContinuousLinearMap
  let Φ (y : H) := (f y, P y)
  have hΦ : AnalyticAt ℝ Φ x := hf.prod (P.analyticAt x)
  have hLin : D.prod P = d.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun _ => Prod.ext rfl rfl
  have hd : HasStrictFDerivAt Φ (d : H →L[ℝ] U × D.ker) x :=
    hLin ▸ (hf.hasStrictFDerivAt.prodMk P.hasStrictFDerivAt)
  let e := hd.toOpenPartialHomeomorph Φ
  have hx : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hCa : AnalyticAt ℝ e x := hΦ
  have hi : AnalyticAt ℝ e.symm (e x) := e.analyticAt_symm' hx hCa hd.hasFDerivAt.fderiv
  exact ⟨e, hx, fun _ => rfl, hCa, hi⟩

/-- Each vector in the derivative kernel at a regular analytic level is
the velocity of a local analytic arc in that level. -/
theorem _root_.AnalyticAt.exists_analytic_arc_in_level_of_mem_fderiv_ker
    {f : H → U} {x v : H} (hf : AnalyticAt ℝ f x)
    (hsurj : Function.Surjective (fderiv ℝ f x)) (hv : (fderiv ℝ f x) v = 0) :
    ∃ γ : ℝ → H, AnalyticAt ℝ γ 0 ∧ γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f x := by
  obtain ⟨e, hx, hcoord, he, hi⟩ := hf.exists_submersion_chart hsurj
  let K := (fderiv ℝ f x).ker
  let w : U × K := fderiv ℝ e x v
  let p (t : ℝ) : U × K := e x + t • w
  let γ (t : ℝ) := e.symm (p t)
  have hp₀ : p 0 = e x := by simp [p]
  have hp : AnalyticAt ℝ p 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hpD : HasDerivAt p w 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (e x)
  have heD := he.differentiableAt.hasFDerivAt
  have hiD := hi.differentiableAt.hasFDerivAt
  have hId : (e.symm ∘ e) =ᶠ[𝓝 x] (id : H → H) := by
    have hN : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hx
    exact hN.mono fun y hy => e.left_inv hy
  have hcomp := ((hiD.comp x heD).congr_of_eventuallyEq hId.symm).unique (hasFDerivAt_id x)
  have hInv : fderiv ℝ e.symm (e x) w = v :=
    congrArg (fun D : H →L[ℝ] H => D v) hcomp
  have hFst := (hasFDerivAt_fst.comp x heD).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (hcoord y).symm)
  have hw : w.1 = 0 :=
    (congrArg (fun D : H →L[ℝ] U => D v) (hFst.unique hf.differentiableAt.hasFDerivAt)).trans hv
  refine ⟨γ, hi.fun_comp_of_eq hp hp₀, ?_, ?_, ?_⟩
  · change e.symm (p 0) = x
    rw [hp₀, e.left_inv hx]
  · have hd := hiD.comp_hasDerivAt_of_eq 0 hpD hp₀.symm
    rw [hInv] at hd
    exact hd
  · have hN : ∀ᶠ y in 𝓝 (e x), y ∈ e.target := e.open_target.mem_nhds (e.map_source hx)
    have hpT : Tendsto p (𝓝 0) (𝓝 (e x)) := by
      simpa only [hp₀] using hp.continuousAt.tendsto
    filter_upwards [hpT.eventually hN] with t ht
    change f (e.symm (p t)) = f x
    rw [← hcoord (e.symm (p t)), e.right_inv ht, ← hcoord x]
    change (e x).1 + t • w.1 = (e x).1
    rw [hw, smul_zero, add_zero]

/-- If a fixed linear coordinate map is locally injective on the derivative
ranges and the coordinate derivative is surjective, the map locally factors
through an analytic section of those coordinates. -/
theorem exists_analytic_factor_through_of_injOn_derivative_range
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : H → F} {x : H} (L : F →L[ℝ] U) (hf : AnalyticAt ℝ f x)
    (hsurj : Function.Surjective (fderiv ℝ (L ∘ f) x))
    (hinj : ∀ᶠ t in 𝓝 x, InjOn L (fderiv ℝ f t).range) :
    ∃ a : U → F, AnalyticAt ℝ a (L (f x)) ∧
      (∀ᶠ t in 𝓝 x, a (L (f t)) = f t) ∧ ∀ᶠ u in 𝓝 (L (f x)), L (a u) = u := by
  let _ := FiniteDimensional.completeSpace ℝ U
  have hLf : AnalyticAt ℝ (L ∘ f) x := (L.analyticAt _).comp hf
  obtain ⟨e, hx, he, hea, hi⟩ := hLf.exists_submersion_chart hsurj
  let K := (fderiv ℝ (L ∘ f) x).ker
  let P : U × K → F := f ∘ e.symm
  have he₀ : e.symm (e x) = x := e.left_inv hx
  have hx' : e x ∈ e.target := e.map_source hx
  have hPa : AnalyticAt ℝ P (e x) := hf.fun_comp_of_eq hi he₀
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [he₀] using hi.continuousAt.tendsto
  have hcoord : ∀ w ∈ e.target, L (P w) = w.1 := by
    intro w hw
    exact (he (e.symm w)).symm.trans (congrArg Prod.fst (e.right_inv hw))
  have hTargets : ∀ᶠ w in 𝓝 (e x), w ∈ e.target := e.open_target.mem_nhds hx'
  have hE : ∀ᶠ w in 𝓝 (e x), w ∈ e.target ∧ AnalyticAt ℝ e.symm w ∧
      AnalyticAt ℝ f (e.symm w) ∧ InjOn L (fderiv ℝ f (e.symm w)).range :=
    hTargets.and (hi.eventually_analyticAt.and
      (ht.eventually (hf.eventually_analyticAt.and hinj)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hE
  let V := ball (e x).1 r
  let W := ball (e x).2 r
  have hbox : V ×ˢ W = ball (e x) r := by
    rw [← Prod.eta (e x), ← ball_prod_same]
  have hzero {w : U × K} (hw : w ∈ V ×ˢ W) (v : K) : fderiv ℝ P w (0, v) = 0 := by
    obtain ⟨hwT, hwI, hwF, hwinj⟩ := hball (hbox ▸ hw)
    have hD := hwF.differentiableAt.hasFDerivAt.comp w hwI.differentiableAt.hasFDerivAt
    have hD' : HasFDerivAt P
        ((fderiv ℝ f (e.symm w)).comp (fderiv ℝ e.symm w)) w := hD
    have hDP : HasFDerivAt (L ∘ P) (L.comp (fderiv ℝ P w)) w :=
      L.hasFDerivAt.comp w hD'.differentiableAt.hasFDerivAt
    have hwN : ∀ᶠ y in 𝓝 w, y ∈ e.target := e.open_target.mem_nhds hwT
    have hh : (L ∘ P) =ᶠ[𝓝 w] (Prod.fst : U × K → U) :=
      hwN.mono fun y hy => hcoord y hy
    have hfst := (hDP.congr_of_eventuallyEq hh.symm).unique hasFDerivAt_fst
    refine hwinj ?_ (Submodule.zero_mem _) ?_
    · rw [hD'.fderiv]
      exact ⟨fderiv ℝ e.symm w (0, v), rfl⟩
    · have hv := congrArg (fun D : U × K →L[ℝ] U => D (0, v)) hfst
      change L ((fderiv ℝ P w) (0, v)) = (0 : U) at hv
      rw [map_zero]
      exact hv
  let a (u : U) := P (u, (e x).2)
  have hW₀ : (e x).2 ∈ W := mem_ball_self hr
  have hconst (u : U) (hu : u ∈ V) (v : K) (hv : v ∈ W) : P (u, v) = a u := by
    let G (w : K) := P (u, w)
    have hDer (w : K) (hw : w ∈ W) : HasFDerivAt G (0 : K →L[ℝ] F) w := by
      obtain ⟨_, hwI, hwF, _⟩ := hball (hbox ▸ (show (u, w) ∈ V ×ˢ W from ⟨hu, hw⟩))
      have hPa' : AnalyticAt ℝ P (u, w) := hwF.comp hwI
      have hline : HasFDerivAt (fun v : K => (u, v)) (ContinuousLinearMap.inr ℝ U K) w :=
        (hasFDerivAt_const u w).prodMk (hasFDerivAt_id w)
      have hd := hPa'.differentiableAt.hasFDerivAt.comp w hline
      have hDz : (fderiv ℝ P (u, w)).comp (ContinuousLinearMap.inr ℝ U K) = 0 :=
        ContinuousLinearMap.ext fun z => hzero ⟨hu, hw⟩ z
      rwa [hDz] at hd
    have hDiff : DifferentiableOn ℝ G W :=
      fun w hw => (hDer w hw).differentiableAt.differentiableWithinAt
    have hWd : ∀ w ∈ W, fderivWithin ℝ G W w = 0 := fun w hw =>
      (hDer w hw).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw)
    exact (convex_ball _ _).is_const_of_fderivWithin_eq_zero (f := G) hDiff hWd hv hW₀
  have he' (y : H) : (e y).1 = L (f y) := he y
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [← he' x]
    exact hPa.fun_comp_of_eq (analyticAt_id.prod analyticAt_const) (Prod.eta _)
  · have hVW : V ×ˢ W ∈ 𝓝 (e x) := hbox.symm ▸ ball_mem_nhds _ hr
    filter_upwards [e.open_source.mem_nhds hx, hea.continuousAt.tendsto.eventually hVW]
      with y hy hyVW
    rw [← he' y, ← hconst (e y).1 hyVW.1 (e y).2 hyVW.2]
    change f (e.symm (e y)) = f y
    rw [e.left_inv hy]
  · rw [← he' x]
    filter_upwards [ball_mem_nhds (e x).1 hr] with u hu
    have huVW : (u, (e x).2) ∈ V ×ˢ W := ⟨hu, hW₀⟩
    exact hcoord _ (hball (hbox ▸ huVW)).1

end RealAnalyticGeometry
