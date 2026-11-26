/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Numlib.Analysis.Normed.Lp.PiLpDual
import Numlib.Nonlinear.SchauderFixedPoint
import Numlib.Variational.QuadraticBranch
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter08.ContinuousSmallData
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityHeatMaximumPrinciple

/-!
# Steady flow in a laterally heated cavity

For positive Prandtl and Rayleigh numbers, the stationary Boussinesq equations admit a weak
solution with nonzero velocity, no slip, hot and cold vertical walls, and insulated horizontal
walls. The fixed-point argument uses the heat maximum principle and compactness of convection
in the wind. For sufficiently small Rayleigh numbers the $H^1$ velocity and thermal departure
from the affine conductive profile are bounded by constants times $\sqrt{\mathrm{Ra}}$ and
$\mathrm{Ra}$, respectively.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter11

open Chapter03 Chapter08 ContinuousLinearMap Filter MeasureTheory Set SobolevMultiIndex
open TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section LateralSteadyConstruction

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "G" => rectangularCavity L H
local notation "X" => StokesVelocity G
local notation "Y" => BoussinesqTemperature G
local notation "W" => cavityVelocityTests hL hH
local notation "S" => cavityTemperatureTests hL hH CavityHeating.lateral
local notation "K" => solenoidalVelocitySpace G (cavityVelocityTrace hL hH)
local notation "Z" => (K × S)
local notation "E" => cavityL4Embedding hL hH
local notation "Au" => stokesVelocityForm G
local notation "At" => Elliptic.dirichletForm G
local notation "Cu" => navierStokesConvection G E
local notation "Ct" => boussinesqTemperatureConvection G E
local notation "Bu" => boussinesqBuoyancy G (planeVector 0 1)
local notation "Dual[" V "]" => (V →L[ℝ] ℝ)
local notation "Loads" => (Dual[K] × Dual[S])

/-- The affine lateral conduction temperature, viewed as an $H^1$ field. -/
def cavityLateralProfileH1 : Y :=
  SobolevMultiIndex.toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    2 G volume (by decide : (1 : ℕ) ≤ 2) (cavityLateralProfileH2 hL hH)

local notation "Θ" => cavityLateralProfileH1 hL hH

/-- The affine lateral temperature has the prescribed wall trace and zero weak diffusion
against homogeneous thermal tests. -/
theorem cavityLateralProfileH1_isWeak : IsWeakLateralCavityConductive hL hH Θ :=
  cavityLateralProfile_isWeak hL hH

private def restrictTrilinear {U V W' P Q R : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (c : U →L[ℝ] V →L[ℝ] Dual[W']) (f : P →L[ℝ] U)
    (g : Q →L[ℝ] V) (h : R →L[ℝ] W') :
    P →L[ℝ] Q →L[ℝ] Dual[R] :=
  (compL ℝ Q Dual[W'] Dual[R] ((compL ℝ R W' ℝ).flip h)).comp (c.bilinearComp f g)

private def thermalConvectionL : X →L[ℝ] Y →L[ℝ] Dual[Y] :=
  let single : Y →L[ℝ] X := @PiLp.singleL (Fin 2) _ (fun _ => Y) _ _ 2 1
  restrictTrilinear (navierStokesConvection G E) (ContinuousLinearMap.id ℝ X) single single

@[simp] private theorem thermalConvectionL_apply (u : X) (θ s : Y) :
    thermalConvectionL hL hH u θ s = Ct u θ s := by
  simpa only [thermalConvectionL, restrictTrilinear, comp_apply, compL_apply, flip_apply,
    bilinearComp_apply, id_apply, PiLp.singleL_apply, ite_true]
    using boussinesqVelocityConvection_single E u 1 1 θ s

private def lateralVelocityProjection : Z →L[ℝ] X := (K).subtypeL.comp (fst ℝ K S)

private def lateralTemperatureProjection : Z →L[ℝ] Y := (S).subtypeL.comp (snd ℝ K S)

private def lateralVelocityDiffusion (ν : ℝ) : K →L[ℝ] Dual[K] :=
  ν • (Au).bilinearComp (K).subtypeL (K).subtypeL

private def lateralTemperatureDiffusion (ε : ℝ) : S →L[ℝ] Dual[S] :=
  ε • (Elliptic.dirichletForm G).bilinearComp (S).subtypeL (S).subtypeL

private def lateralConductiveTransport : K →L[ℝ] Dual[S] :=
  (restrictTrilinear (thermalConvectionL hL hH) (K).subtypeL
    (ContinuousLinearMap.id ℝ Y) (S).subtypeL).flip Θ

private def lateralSteadyLinear (ν ε : ℝ) : Z →L[ℝ] Loads :=
  (lateralVelocityDiffusion hL hH ν).prodMap (lateralTemperatureDiffusion hL hH ε) +
    (0 : Z →L[ℝ] Dual[K]).prod ((lateralConductiveTransport hL hH).comp (fst ℝ K S))

private def lateralSteadyBuoyancy : Z →L[ℝ] Loads :=
  (-((Bu).bilinearComp (lateralTemperatureProjection hL hH) (K).subtypeL)).prod 0

set_option maxHeartbeats 1000000 in
-- Elaborating the product of the two convection operators synthesizes the Sobolev space instances.
private def lateralSteadyConvection : Z →L[ℝ] Z →L[ℝ] Loads :=
  let u := lateralVelocityProjection hL hH
  let t := lateralTemperatureProjection hL hH
  let c := restrictTrilinear Cu u u (K).subtypeL
  let d := restrictTrilinear (thermalConvectionL hL hH) u t (S).subtypeL
  let pair : ((Z →L[ℝ] Dual[K]) × (Z →L[ℝ] Dual[S])) ≃L[ℝ] (Z →L[ℝ] Loads) :=
    prodL ℝ
  pair.toContinuousLinearMap.comp (c.prod d)

private def lateralSteadyLoad : Loads :=
  ((Bu Θ).comp (K).subtypeL, 0)

private theorem scaledCoercivity {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : SesqForm ℝ U} {C k : ℝ} (hC : 0 < C) (hk : 0 < k)
    (ha : ∀ u, 0 ≤ a u u) (hP : ∀ u, ‖u‖ ≤ C * Real.sqrt (a u u)) :
    (k • a).IsCoerciveWith (k / C ^ 2) := by
  refine ((k • a).isCoerciveWith_real_iff _).2 fun u => ?_
  have hs := pow_le_pow_left₀ (norm_nonneg _) (hP u) 2
  rw [mul_pow, Real.sq_sqrt (ha u)] at hs
  calc
    k / C ^ 2 * ‖u‖ ^ 2 ≤ k / C ^ 2 * (C ^ 2 * a u u) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (k • a) u u := by
      simp only [smul_apply, smul_eq_mul]
      field_simp [hC.ne']

private theorem coercive_bijective {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (a : SesqForm ℝ U) {c : ℝ}
    (hc : 0 < c) (ha : a.IsCoerciveWith c) : Function.Bijective a := by
  have h (f : Dual[U]) := a.laxMilgram f hc ha
  constructor
  · intro u v huv
    obtain ⟨w, _, hw⟩ := h (a v)
    exact (hw u fun t => DFunLike.congr_fun huv t).trans (hw v fun _ => rfl).symm
  · intro f
    obtain ⟨u, hu, _⟩ := h f
    exact ⟨u, ContinuousLinearMap.ext hu⟩

private theorem triangularOperator_invertible {U V F G' : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    (a : U →L[ℝ] F) (b : V →L[ℝ] G') (c : U →L[ℝ] G')
    (ha : Function.Bijective a) (hb : Function.Bijective b) :
    (a.prodMap b + (0 : U × V →L[ℝ] F).prod (c.comp (fst ℝ U V))).IsInvertible := by
  let A := a.prodMap b + (0 : U × V →L[ℝ] F).prod (c.comp (fst ℝ U V))
  have hA (x : U × V) : A x = (a x.1, b x.2 + c x.1) := by
    simp [A, Prod.map, Prod.mk_add_mk]
  have hi : Function.Injective A := by
    intro x y h
    rw [hA, hA] at h
    have hx := ha.injective (congrArg Prod.fst h)
    have hy := congrArg Prod.snd h
    dsimp only at hy
    rw [hx] at hy
    exact Prod.ext hx (hb.injective (add_right_cancel hy))
  have hs : Function.Surjective A := by
    intro f
    obtain ⟨u, hu⟩ := ha.surjective f.1
    obtain ⟨s, hs⟩ := hb.surjective (f.2 - c u)
    refine ⟨(u, s), ?_⟩
    rw [hA]
    exact Prod.ext hu (by rw [hs, sub_add_cancel])
  exact ⟨ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩

set_option maxHeartbeats 1000000 in
-- The two diagonal forms use the coercivity estimates on their respective trace kernels.
private theorem lateralSteadyLinear_invertible
    [CompleteSpace K] [CompleteSpace S] {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    (lateralSteadyLinear hL hH ν ε).IsInvertible := by
  obtain ⟨C, hC, hu, ht⟩ := rectangularCavity_H1Poincare hL hH .lateral
  have ha : Function.Bijective (lateralVelocityDiffusion hL hH ν) :=
    coercive_bijective _ (div_pos hν (sq_pos_of_pos hC)) (scaledCoercivity hC hν
      (fun u : K => stokesVelocityForm_self_nonneg G u) fun u => hu u u.property.1)
  have hb : Function.Bijective (lateralTemperatureDiffusion hL hH ε) :=
    coercive_bijective _ (div_pos hε (sq_pos_of_pos hC)) (scaledCoercivity hC hε
      (fun s : S => Elliptic.dirichletForm_self_nonneg G s) fun s => ht s s.property)
  exact triangularOperator_invertible _ _ _ ha hb

private theorem exists_boundedQuadraticBranch {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A D : U →L[ℝ] V) (N : U →L[ℝ] U →L[ℝ] V) (f : V) (hA : A.IsInvertible) :
    ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∃ w : U, ‖w‖ ≤ C ∧ A w + r • (D w + N w w) = f := by
  obtain ⟨z₀, hz₀⟩ := hA.surjective f
  have hroot : NonlinearGalerkin.parameterizedQuadraticResidual A D N f 0 (0, z₀) = 0 := by
    simp [NonlinearGalerkin.parameterizedQuadraticResidual, hz₀]
  obtain ⟨z, hz, hc, he, _⟩ := NonlinearGalerkin.parameterizedQuadraticResidual_exists_contDiff
    A D N f 0 hroot (by simpa only [zero_smul, add_zero] using hA)
  let C := ‖z₀‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ᶠ r in 𝓝 0, ‖z r‖ < C :=
    hc.continuousAt.norm.eventually_lt continuousAt_const (by rw [hz]; dsimp [C]; linarith)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (he.and hbound)
  refine ⟨C, hC, δ, hδ, fun r hr hrδ => ?_⟩
  obtain ⟨hres, hn⟩ := hnear (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr])
  refine ⟨z r, hn.le, ?_⟩
  simpa only [NonlinearGalerkin.parameterizedQuadraticResidual, Prod.fst, Prod.snd,
    smul_zero, add_zero, sub_eq_zero] using hres

set_option maxHeartbeats 1800000 in
-- The residual is evaluated on the physical velocity and temperature test subspaces.
private theorem lateralSteadyReduced_exists {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∃ u : K, ∃ t : S, ‖u‖ ≤ C ∧ ‖t‖ ≤ C ∧
        (∀ v : K, ν * Au u v + r * Cu u u v = Bu (Θ + r • (t : Y)) v) ∧
        (∀ s : S, ε * At t s + Ct u (Θ + r • (t : Y)) s = 0) := by
  have hK := (cavityVelocityTrace hL hH).isClosed_ker.inter (stokesDivergence G).isClosed_ker
  let : CompleteSpace K := hK.completeSpace_coe
  let : CompleteSpace S := (cavityTemperatureTrace hL hH .lateral).isClosed_ker.completeSpace_coe
  let A := lateralSteadyLinear hL hH ν ε
  let D := lateralSteadyBuoyancy hL hH
  let N := lateralSteadyConvection hL hH
  let f := lateralSteadyLoad hL hH
  obtain ⟨C, hC, δ, hδ, h⟩ := exists_boundedQuadraticBranch A D N f
    (lateralSteadyLinear_invertible hL hH hν hε)
  refine ⟨C, hC, δ, hδ, fun r hr hrδ => ?_⟩
  obtain ⟨w, hn, heq⟩ := h r hr hrδ
  have hn' : max ‖w.1‖ ‖w.2‖ ≤ C := hn
  refine ⟨w.1, w.2, (le_max_left ..).trans hn', (le_max_right ..).trans hn', ?_, ?_⟩
  · intro v
    have hv : ν * Au w.1 v + r * (-Bu (w.2 : Y) v + Cu w.1 w.1 v) = Bu Θ v := by
      have h := congrArg (fun q : Loads => q.1 v) heq
      change (ν * Au w.1 v + 0) + r * (-Bu (w.2 : Y) v + Cu w.1 w.1 v) = Bu Θ v at h
      simpa only [add_zero] using h
    have hbu : Bu (Θ + r • (w.2 : Y)) v = Bu Θ v + r * Bu (w.2 : Y) v := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hbu]
    linarith only [hv]
  · intro s
    have hs := congrArg (fun q : Loads => q.2 s) heq
    change (ε * At w.2 s + thermalConvectionL hL hH w.1 Θ s) +
      r * (0 + thermalConvectionL hL hH w.1 w.2 s) = 0 at hs
    simp only [zero_add, thermalConvectionL_apply] at hs
    have hct : Ct w.1 (Θ + r • (w.2 : Y)) s = Ct w.1 Θ s + r * Ct w.1 w.2 s := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hct]
    linarith only [hs]

include hL hH in
private theorem lateralCavity_midpoint_mem :
    planeVector (L / 2) (H / 2) ∈ (G : Set (FlowSpace 2)) := by
  change (planeVector (L / 2) (H / 2)) 0 ∈ Ioo 0 L ∧
    (planeVector (L / 2) (H / 2)) 1 ∈ Ioo 0 H
  simp only [planeVector_zero_coord, planeVector_one_coord, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem lateralSteady_pressure (F : W →L[ℝ] ℝ)
    (hF : ∀ v : W, stokesDivergence G v = 0 → F v = 0) :
    ∃ p : StokesPressure G, (∫ x in (G : Set (FlowSpace 2)), p x) = 0 ∧
      ∀ v : W, stokesPressureForm G p v = F v := by
  let B := rectangularCavityBoundaryData hL hH
  let := B.isFiniteMeasure_volume_restrict
  let T := rectangularCavity_traceFamily hL hH
  let Q := stokesMeanZeroPressure G
  have hQ : IsClosed (Q : Set (StokesPressure G)) :=
    (innerSL ℝ (stokesConstantPressure G)).isClosed_ker
  have hdiv (v : W) : stokesDivergence G v ∈ Q :=
    (mem_stokesMeanZeroPressure G _).2
      (stokesDivergence_integral_eq_zero_of_fullTrace G T v.property)
  have hconvex : Convex ℝ (G : Set (FlowSpace 2)) :=
    ((convex_Ioo 0 L).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hc := lateralCavity_midpoint_mem hL hH
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp ((G).isOpen.mem_nhds hc)
  obtain ⟨γ, _, hγ⟩ := continuousStokesInfSup_starShapedBall T hρ hball
    (fun y hy => hconvex.starConvex (hball hy))
  obtain ⟨p, hp, _⟩ := exists_unique_pressure_of_solenoidal_annihilator
    G (cavityVelocityTrace hL hH) hQ hdiv hγ F hF
  exact ⟨p, (mem_stokesMeanZeroPressure G _).1 p.property, hp⟩

/-- A weak stationary Boussinesq state with no slip, the limiting lateral wall
temperatures, zero natural heat flux on the horizontal walls, and mean-zero pressure.
The momentum equation uses unit buoyancy in the upward direction. -/
structure IsWeakLateralCavitySteady (ν ε : ℝ) (u : X)
    (p : StokesPressure G) (θ : Y) : Prop where
  /-- The velocity has zero trace on all four walls. -/
  noSlip : u ∈ W
  /-- The weak divergence vanishes. -/
  divergence : stokesDivergence G u = 0
  /-- The pressure has zero volume mean. -/
  meanZero : (∫ x in (G : Set (FlowSpace 2)), p x) = 0
  /-- The temperature has trace $1/2$ on the left wall and $-1/2$ on the right wall. -/
  temperatureTrace :
    θ ∈ cavityTemperatureTrial hL hH (heating := .lateral) (cavityLateralDatum hL hH)
  /-- The weak momentum balance on all no-slip tests. -/
  momentum : ∀ v : W, ν * Au u v + Cu u u v - stokesPressureForm G p v = Bu θ v
  /-- The weak heat balance on tests vanishing on the two vertical walls. -/
  heat : ∀ s : S, ε * At θ s + Ct u θ s = 0

set_option maxHeartbeats 1000000 in
-- The two compactly supported derivatives are transferred to physical Sobolev tests.
private theorem lateralConductiveBuoyancy_ne_zero :
    ∃ v : K, Bu Θ v ≠ 0 := by
  let c := planeVector (L / 2) (H / 2)
  have hc : c ∈ (G : Set (FlowSpace 2)) := lateralCavity_midpoint_mem hL hH
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp ((G).isOpen.mem_nhds hc)
  let β : ContDiffBump c := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let φ : 𝓓(G, ℝ) := ⟨β, β.contDiff, β.hasCompactSupport, by
    rw [β.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [β]; linarith)).trans hball⟩
  have hφ : 0 < ∫ x in (G : Set (FlowSpace 2)), φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => φ.eq_zero_of_notMem hx)]
    exact β.integral_pos
  let e₀ : FlowSpace 2 := EuclideanSpace.single 0 1
  let e₁ : FlowSpace 2 := EuclideanSpace.single 1 1
  let ψ₀ := -(φ.fderivApply e₁)
  let ψ₁ := φ.fderivApply e₀
  obtain ⟨a, ha₀, ha⟩ := ψ₀.exists_mem_sobolevMultiIndex_testFunctions
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) (k := 1) (p := 2) (μ := volume)
  obtain ⟨b, hb₀, hb⟩ := ψ₁.exists_mem_sobolevMultiIndex_testFunctions
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) (k := 1) (p := 2) (μ := volume)
  let v : X := WithLp.toLp 2 ![a, b]
  have h0 : v 0 = a := rfl
  have h1 : v 1 = b := rfl
  have htrace : v ∈ W := by
    apply cavityVelocity_mem_tests_of_components_mem_zero hL hH
    intro i
    fin_cases i
    · exact SobolevMultiIndexZero.testFunctions_le ha₀
    · exact SobolevMultiIndexZero.testFunctions_le hb₀
  have hdiv : stokesDivergence G v = 0 := by
    rw [stokesDivergence_apply, Fin.sum_univ_two, h0, h1]
    apply Lp.eq_zero_iff_ae_eq_zero.2
    filter_upwards [Lp.coeFn_add (weakDeriv a (MultiIndexLE.single 0))
      (weakDeriv b (MultiIndexLE.single 1)),
      SobolevMultiIndexZero.weakDeriv_single_ae_eq_testFunction ha 0,
      SobolevMultiIndexZero.weakDeriv_single_ae_eq_testFunction hb 1] with x hadd ha' hb'
    rw [hadd, Pi.add_apply, ha', hb']
    simp only [ψ₀, ψ₁, FunLike.coe_neg, TestFunction.fderivApply_coe, fderiv_neg,
      neg_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    have hm := congrFun (φ.contDiff.fderiv_fderiv_comm e₁ e₀) x
    change -fderiv ℝ (fun y => fderiv ℝ φ y e₁) x e₀ +
      fderiv ℝ (fun y => fderiv ℝ φ y e₀) x e₁ = 0
    rw [hm, neg_add_cancel]
  refine ⟨⟨v, htrace, hdiv⟩, ?_⟩
  let T := conductiveTemperature 0 L
  have hT : fn Θ =ᵐ[volume.restrict (G : Set (FlowSpace 2))] T :=
    cavityLateralProfileH2_ae_eq hL hH
  have hforce : Bu Θ v = ∫ x in (G : Set (FlowSpace 2)), fderiv ℝ φ x e₀ * T x := by
    rw [boussinesqBuoyancy_apply, Fin.sum_univ_two, planeVector_zero_coord,
      planeVector_one_coord, zero_mul, one_mul, zero_add, h1]
    apply integral_congr_ae
    filter_upwards [hT, hb] with x hx hbx
    rw [hx, hbx, mul_comm]
    rfl
  have hTc : ContDiff ℝ 1 T := by
    let coord : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    change ContDiff ℝ 1 (fun x => (1 / 2 : ℝ) - coord x * L⁻¹)
    exact contDiff_const.sub (coord.contDiff.mul contDiff_const)
  have hTd (x : FlowSpace 2) : fderiv ℝ T x e₀ = -L⁻¹ := by
    let coord : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hd := (hasFDerivAt_const (1 / 2 : ℝ) x).sub (coord.hasFDerivAt.mul_const L⁻¹)
    change HasFDerivAt T _ x at hd
    rw [hd.fderiv]
    simp [coord, e₀, EuclideanSpace.single]
  have hparts := TestFunction.setIntegral_mul_fderiv_eq_neg hTc φ e₀
  simp_rw [hTd, mul_comm (φ _) (-L⁻¹), integral_const_mul] at hparts
  change Bu Θ v ≠ 0
  rw [hforce]
  have hp := mul_pos (inv_pos.2 hL) hφ
  have hpos : 0 < ∫ x in (G : Set (FlowSpace 2)), fderiv ℝ φ x e₀ * T x := by
    linarith only [hparts, hp]
  exact hpos.ne'

set_option maxHeartbeats 1000000 in
-- The no-motion heat equation is the weak mixed-boundary conduction problem.
/-- A weak lateral steady state with positive thermal diffusivity has nonzero velocity.
If the velocity vanished, the temperature would be the affine conduction profile, whose
vertical buoyancy pairs nontrivially with a compactly supported solenoidal velocity. -/
theorem IsWeakLateralCavitySteady.velocity_ne_zero {ν ε : ℝ} {u : X}
    {p : StokesPressure G} {θ : Y} (h : IsWeakLateralCavitySteady hL hH ν ε u p θ)
    (hε : 0 < ε) : u ≠ 0 := by
  intro hu
  have hc : IsWeakLateralCavityConductive hL hH θ := by
    apply (isWeakLateralCavityConductive_iff hL hH θ).2
    refine ⟨h.temperatureTrace, fun s => ?_⟩
    have hh := h.heat s
    rw [hu, ← thermalConvectionL_apply hL hH] at hh
    simp only [map_zero, zero_apply, add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hε.ne'
  obtain ⟨θ₀, _, huniq⟩ := cavity_lateral_conductive_weak_unique hL hH
  have hθ : θ = Θ := (huniq θ hc).trans (huniq Θ (cavityLateralProfileH1_isWeak hL hH)).symm
  obtain ⟨v, hv⟩ := lateralConductiveBuoyancy_ne_zero hL hH
  have hd : stokesDivergence G (v : X) = 0 := v.property.2
  have hp : stokesPressureForm G p (v : X) = 0 := by
    change ⟪p, stokesDivergence G (v : X)⟫_ℝ = 0
    rw [hd, inner_zero_right]
  have hm := h.momentum ⟨v, v.property.1⟩
  rw [hu, hθ] at hm
  exact hv (by simpa only [map_zero, zero_apply, mul_zero, add_zero, hp, sub_zero] using hm.symm)

set_option maxHeartbeats 1200000 in
-- The mixed rows retain the rectangular Sobolev and trace instances during rescaling.
/-- At fixed positive Prandtl number, the lateral cavity of [elman2014finite], Example 11.1.2,
admits a weak stationary solution for sufficiently small positive Rayleigh number.
The coefficients are those of (11.13). The velocity is nonzero and is
$O(\sqrt{\mathrm{Ra}})$ in $H^1$. The temperature differs from the affine conductive profile
by $O(\mathrm{Ra})$ in $H^1$. -/
theorem rectangularCavity_lateral_steady_exists_smallRayleigh {Pr : ℝ} (hPr : 0 < Pr) :
    ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∃ (u : X) (p : StokesPressure G) (θ : Y),
        IsWeakLateralCavitySteady hL hH (equation_11_13 r Pr).1 (equation_11_13 r Pr).2 u p θ ∧
        u ≠ 0 ∧ ‖u‖ ≤ C * Real.sqrt r ∧ ‖θ - Θ‖ ≤ C * r := by
  obtain ⟨C, hC, δ, hδ, h⟩ := lateralSteadyReduced_exists hL hH
    (Real.sqrt_pos.2 hPr) (inv_pos.2 (Real.sqrt_pos.2 hPr))
  refine ⟨C, hC, δ, hδ, fun r hr hrδ => ?_⟩
  obtain ⟨U, t, hU, ht, hm, hh⟩ := h r hr hrδ
  let θ : Y := Θ + r • (t : Y)
  let u : X := (Real.sqrt r)⁻¹ • (r • (U : X))
  have hscale : u = Real.sqrt r • (U : X) := by
    have he : (Real.sqrt r)⁻¹ * r = Real.sqrt r := by
      rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.2 hr).ne']
      nlinarith only [Real.sq_sqrt hr.le]
    simp only [u, smul_smul, he]
  have hν : (equation_11_13 r Pr).1 * Real.sqrt r = Real.sqrt Pr := by
    dsimp only [equation_11_13]
    rw [Real.sqrt_div hPr.le, div_mul_cancel₀ _ (Real.sqrt_pos.2 hr).ne']
  have hε : (equation_11_13 r Pr).2 * r = Real.sqrt r * (Real.sqrt Pr)⁻¹ := by
    dsimp only [equation_11_13]
    rw [Real.sqrt_mul hPr.le]
    field_simp [(Real.sqrt_pos.2 hPr).ne', (Real.sqrt_pos.2 hr).ne']
    exact (Real.sq_sqrt hr.le).symm
  let F : W →L[ℝ] ℝ :=
    ((Real.sqrt Pr • Au U + r • Cu U U - Bu θ)).comp (W).subtypeL
  have hF (v : W) (hv : stokesDivergence G v = 0) : F v = 0 := by
    have he := hm ⟨v, v.property, hv⟩
    simpa only [F, θ, comp_apply, Submodule.subtypeL_apply, sub_apply, add_apply, smul_apply,
      smul_eq_mul, sub_eq_zero] using he
  -- The momentum defect before the change to unit buoyancy is r times F.
  obtain ⟨P, hP, hPF⟩ := lateralSteady_pressure hL hH (r • F) (fun v hv => by
    rw [smul_apply, hF v hv, smul_zero])
  let p : StokesPressure G := r⁻¹ • P
  have hp : (∫ x in (G : Set (FlowSpace 2)), p x) = 0 := by
    calc
      _ = ∫ x in (G : Set (FlowSpace 2)), r⁻¹ * P x := integral_congr_ae (Lp.coeFn_smul _ _)
      _ = 0 := by rw [integral_const_mul, hP, mul_zero]
  have hpF (v : W) : stokesPressureForm G p v = F v := by
    simp only [p, map_smul, smul_apply, smul_eq_mul, hPF]
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  obtain ⟨htrace, hdiff⟩ := (isWeakLateralCavityConductive_iff hL hH Θ).1
    (cavityLateralProfileH1_isWeak hL hH)
  have hsteady : IsWeakLateralCavitySteady hL hH
      (equation_11_13 r Pr).1 (equation_11_13 r Pr).2 u p θ := by
    have hu : u ∈ W := hscale.symm ▸ (W).smul_mem _ U.property.1
    refine ⟨hu, ?_, hp, ?_, ?_, ?_⟩
    · have hu : stokesDivergence G (U : X) = 0 := U.property.2
      rw [hscale, map_smul, hu, smul_zero]
    · let T := Chapter01.poissonBoundaryTrace (rectangularCavity_traceFamily hL hH)
        (CavityHeating.lateral.dirichletFaces L H)
      change T Θ = cavityLateralDatum hL hH at htrace
      change T (Θ + r • (t : Y)) = cavityLateralDatum hL hH
      have hz : T (t : Y) = 0 := t.property
      rw [map_add, map_smul, hz, smul_zero, add_zero, htrace]
    · intro v
      have he := hpF v
      simp only [F, comp_apply, Submodule.subtypeL_apply, sub_apply, add_apply, smul_apply,
        smul_eq_mul] at he
      simp only [hscale, map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, hν]
      have hs := Real.sq_sqrt hr.le
      linear_combination -he + (Cu U U v) * hs
    · intro s
      have he := hh s
      change (Real.sqrt Pr)⁻¹ * At t s + Ct U θ s = 0 at he
      have hconv : Ct u θ s = Real.sqrt r * Ct U θ s := by
        rw [← thermalConvectionL_apply hL hH, ← thermalConvectionL_apply hL hH]
        simp only [hscale, map_smul, smul_apply, smul_eq_mul]
      have hcond : At θ s = r * At t s := by
        simp only [θ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hdiff s, zero_add]
      rw [hconv, hcond, ← mul_assoc, hε, mul_assoc, ← mul_add, he, mul_zero]
  have hnonzero := hsteady.velocity_ne_zero hL hH (equation_11_13_pos hr hPr).2
  refine ⟨u, p, θ, hsteady, hnonzero, ?_, ?_⟩
  · rw [hscale, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm C]
    exact mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg _)
  · dsimp only [θ]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mul_comm C]
    exact mul_le_mul_of_nonneg_left ht hr.le

section ArbitraryRayleigh

open scoped Chapter08

local notation "T" => rectangularCavity_traceFamily hL hH
local notation "Transport" => (X →L[ℝ] Dual[X])

private theorem inverseSolve_continuousOn {Q U : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] {D : Set Q}
    {a : Q → U →L[ℝ] Dual[U]} {f : Q → Dual[U]}
    (ha : ContinuousOn a D) (hf : ContinuousOn f D)
    (hA : ∀ q ∈ D, (a q).IsInvertible) :
    ContinuousOn (fun q ↦ (a q).inverse (f q)) D := by
  refine ContinuousOn.clm_apply (fun q hq ↦ ?_) hf
  exact ((hA q hq).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt (ha q hq)

private theorem invertible_of_coercive {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (a : SesqForm ℝ U) {c : ℝ}
    (hc : 0 < c) (ha : a.IsCoerciveWith c) : a.IsInvertible := by
  have h := coercive_bijective a hc ha
  exact ⟨ContinuousLinearEquiv.ofBijective a (LinearMap.ker_eq_bot.mpr h.injective)
    (LinearMap.range_eq_top.mpr h.surjective), rfl⟩

private theorem lateralBuoyancyLoad_bounded :
    ∃ M ≥ (0 : ℝ), ∀ θ : Y,
      (∀ᵐ x ∂volume.restrict (G : Set (FlowSpace 2)), fn θ x ∈ Icc (-(1 / 2)) (1 / 2)) →
        ‖(Bu θ).comp (K).subtypeL‖ ≤ M := by
  let B := rectangularCavityBoundaryData hL hH
  let μ := volume.restrict (G : Set (FlowSpace 2))
  let := B.isFiniteMeasure_volume_restrict
  let W₁ := Chapter10.velocityL2Component G 1
  let half : FlowSpace 2 → ℝ := fun _ ↦ 1 / 2
  have hhalf : MemLp half 2 μ := memLp_const _
  let m := hhalf.toLp half
  refine ⟨‖m‖ * ‖W₁‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun θ hθ ↦ ?_⟩
  have hθ₂ : ‖temperatureToL2 G θ‖ ≤ ‖m‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hθ, hhalf.coeFn_toLp] with x hx hm
    change ‖fn θ x‖ ≤ ‖m x‖
    change m x = 1 / 2 at hm
    rw [hm, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact abs_le.mpr hx
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  change ‖cavityVerticalBuoyancy θ (v : X)‖ ≤ _
  rw [Real.norm_eq_abs, cavityVerticalBuoyancy_eq_inner]
  calc
    _ ≤ ‖temperatureToL2 G θ‖ * ‖W₁ (v : X)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖m‖ * (‖W₁‖ * ‖v‖) :=
      mul_le_mul hθ₂ (W₁.le_opNorm (v : X)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

set_option maxHeartbeats 3000000 in
-- The two resolvents are continuous in the operator norm of the common transport form.
private theorem lateralSteady_frozen_exists {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ (u : K) (θ : Y),
      θ ∈ cavityTemperatureTrial hL hH (heating := .lateral) (cavityLateralDatum hL hH) ∧
      (∀ s : S, ε * At θ s + Ct u θ s = 0) ∧
      (∀ v : K, ν * Au u v + Cu u u v = Bu θ v) := by
  have hK := (cavityVelocityTrace hL hH).isClosed_ker.inter (stokesDivergence G).isClosed_ker
  let : CompleteSpace K := hK.completeSpace_coe
  let : CompleteSpace S := (cavityTemperatureTrace hL hH .lateral).isClosed_ker.completeSpace_coe
  obtain ⟨C, hC, hu, ht⟩ := rectangularCavity_H1Poincare hL hH .lateral
  let α := ν / C ^ 2
  let β := ε / C ^ 2
  have hα : 0 < α := div_pos hν (sq_pos_of_pos hC)
  have hβ : 0 < β := div_pos hε (sq_pos_of_pos hC)
  let du : K →L[ℝ] Dual[K] := lateralVelocityDiffusion hL hH ν
  let dt : S →L[ℝ] Dual[S] := lateralTemperatureDiffusion hL hH ε
  have hdu : SesqForm.IsCoerciveWith du α := scaledCoercivity
    (a := (Au).bilinearComp (K).subtypeL (K).subtypeL) hC hν
    (fun u : K ↦ stokesVelocityForm_self_nonneg G u) fun u ↦ hu u u.property.1
  have hdt : SesqForm.IsCoerciveWith dt β := scaledCoercivity
    (a := (At).bilinearComp (S).subtypeL (S).subtypeL) hC hε
    (fun s : S ↦ Elliptic.dirichletForm_self_nonneg G s) fun s ↦ ht s s.property
  let single : Y →L[ℝ] X := @PiLp.singleL (Fin 2) _ (fun _ ↦ Y) _ _ 2 1
  let insert := single.comp (S).subtypeL
  let idQ := ContinuousLinearMap.id ℝ Transport
  let cu := restrictTrilinear idQ idQ (K).subtypeL (K).subtypeL
  let ct := restrictTrilinear idQ idQ insert insert
  let lift := (restrictTrilinear idQ idQ single insert).flip Θ
  let heatForm (q : Transport) : S →L[ℝ] Dual[S] := dt + ct q
  let momentumForm (q : Transport) : K →L[ℝ] Dual[K] := du + cu q
  let D : Set Transport := ⋂ v : X, {q | q v v = 0}
  have hD : IsClosed D := isClosed_iInter fun v ↦
    isClosed_eq ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
      continuous_const
  have hdiagonal {q : Transport} (hq : q ∈ D) (v : X) : q v v = 0 :=
    mem_iInter.mp hq v
  have hheatCoer (q : Transport) (hq : q ∈ D) : SesqForm.IsCoerciveWith (heatForm q) β := by
    refine (SesqForm.isCoerciveWith_real_iff (heatForm q) _).2 fun s ↦ ?_
    change β * ‖s‖ ^ 2 ≤ dt s s + q (insert s) (insert s)
    rw [hdiagonal hq, add_zero]
    exact hdt s
  have hmomCoer (q : Transport) (hq : q ∈ D) : SesqForm.IsCoerciveWith (momentumForm q) α := by
    refine (SesqForm.isCoerciveWith_real_iff (momentumForm q) _).2 fun v ↦ ?_
    change α * ‖v‖ ^ 2 ≤ du v v + q v v
    rw [hdiagonal hq, add_zero]
    exact hdu v
  have hheatInv (q : Transport) (hq : q ∈ D) : (heatForm q).IsInvertible :=
    invertible_of_coercive _ hβ (hheatCoer q hq)
  have hmomInv (q : Transport) (hq : q ∈ D) : (momentumForm q).IsInvertible :=
    invertible_of_coercive _ hα (hmomCoer q hq)
  let correction (q : Transport) : S := (heatForm q).inverse (-lift q)
  let temperature (q : Transport) : Y := Θ + (correction q : Y)
  let load (q : Transport) : Dual[K] := (Bu (temperature q)).comp (K).subtypeL
  let velocity (q : Transport) : K := (momentumForm q).inverse (load q)
  have hc : ContinuousOn correction D :=
    inverseSolve_continuousOn (continuous_const.add ct.continuous).continuousOn
      lift.continuous.neg.continuousOn hheatInv
  have hθc : ContinuousOn temperature D :=
    continuousOn_const.add ((S).subtypeL.continuous.comp_continuousOn hc)
  have hlc : ContinuousOn load D :=
    ((Bu).bilinearComp (ContinuousLinearMap.id ℝ Y) (K).subtypeL).continuous.comp_continuousOn hθc
  have hvc : ContinuousOn velocity D :=
    inverseSolve_continuousOn (continuous_const.add cu.continuous).continuousOn hlc hmomInv
  -- Actual winds give transport forms with zero energy diagonal.
  let wind : K →L[ℝ] Transport := (Cu).comp (K).subtypeL
  have hwD (w : K) : wind w ∈ D := by
    refine mem_iInter.mpr fun v ↦ ?_
    exact cavityVelocityConvectionDiagonal_zero T E (rectangularCavity_hasSmoothDensity hL hH)
      w v w.property.2 w.property.1
  have hbase := (isWeakLateralCavityConductive_iff hL hH Θ).1 (cavityLateralProfileH1_isWeak hL hH)
  have htrace (q : Transport) :
      temperature q ∈ cavityTemperatureTrial hL hH (heating := .lateral)
        (cavityLateralDatum hL hH) := by
    change cavityTemperatureTrace hL hH .lateral (temperature q) = _
    have hz : cavityTemperatureTrace hL hH .lateral (correction q) = 0 := (correction q).property
    have hdatum : cavityTemperatureTrace hL hH .lateral Θ = _ := hbase.1
    rw [show temperature q = Θ + (correction q : Y) from rfl, map_add, hz, add_zero]
    exact hdatum
  have htransport (w : K) (θ s : Y) :
      wind w (single θ) (single s) = Ct w θ s := by
    simpa only [wind, comp_apply, Submodule.subtypeL_apply, single, PiLp.singleL_apply, ite_true]
      using boussinesqVelocityConvection_single E (w : X) 1 1 θ s
  have hheat (w : K) (s : S) :
      ε * At (temperature (wind w)) s + Ct w (temperature (wind w)) s = 0 := by
    have hinv := (hheatInv (wind w) (hwD w)).self_apply_inverse (-lift (wind w))
    have hh := DFunLike.congr_fun hinv s
    change ε * At (correction (wind w)) s +
      wind w (single (correction (wind w))) (single s) = -wind w (single Θ) (single s) at hh
    simp only [htransport] at hh
    dsimp only [temperature]
    simp only [map_add, add_apply, hbase.2 s, zero_add]
    linarith only [hh]
  have hmom (w : K) (v : K) :
      momentumForm (wind w) (velocity (wind w)) v = load (wind w) v :=
    DFunLike.congr_fun ((hmomInv (wind w) (hwD w)).self_apply_inverse (load (wind w))) v
  -- The heat maximum principle bounds the momentum load uniformly in the wind.
  obtain ⟨M, hM, hload⟩ := lateralBuoyancyLoad_bounded hL hH
  let R := M / α
  have hR : 0 ≤ R := div_nonneg hM hα.le
  let ball := Metric.closedBall (0 : K) R
  let F (w : K) := velocity (wind w)
  have hmaps : MapsTo F ball ball := by
    intro w _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmax := rectangularCavity_lateralTemperature_bounds hL hH hε
      w.property.1 w.property.2 (htrace (wind w)) (hheat w)
    have hb : ‖load (wind w)‖ ≤ M := hload _ hmax
    exact (SesqForm.norm_le_of_forall_apply_eq (momentumForm (wind w)) (load (wind w)) hα
      (hmomCoer (wind w) (hwD w)) (hmom w)).trans (div_le_div_of_nonneg_right hb hα.le)
  have hE := (E).isCompactOperator_two (rectangularCavity_isSobolevExtensionDomainAll hL hH)
    (rectangularCavityBoundaryData hL hH).isBounded.measure_lt_top.ne
  have hwind : IsCompactOperator wind :=
    (navierStokesConvection_wind_isCompactOperator G E hE).comp_clm (K).subtypeL
  have hcompact : IsCompact (closure (wind '' ball)) := hwind.isCompact_closure_image_closedBall R
  have hsub : closure (wind '' ball) ⊆ D :=
    closure_minimal (by rintro _ ⟨w, _, rfl⟩; exact hwD w) hD
  have hF : ContinuousOn F ball :=
    hvc.comp wind.continuous.continuousOn (fun w _ ↦ hwD w)
  have hFc : IsCompact (closure (F '' ball)) := by
    apply (hcompact.image_of_continuousOn (hvc.mono hsub)).closure_of_subset
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨wind w, subset_closure (mem_image_of_mem wind hw), rfl⟩
  obtain ⟨u, _, hfix⟩ := exists_fixedPoint_of_isCompact_closure_image
    (convex_closedBall _ _) Metric.isClosed_closedBall ⟨0, Metric.mem_closedBall_self hR⟩
    hF hmaps hFc
  refine ⟨u, temperature (wind u), htrace _, hheat u, fun v ↦ ?_⟩
  have hm := hmom u v
  change velocity (wind u) = u at hfix
  rw [hfix] at hm
  exact hm

set_option maxHeartbeats 1000000 in
-- The mixed equations use coercions from both Sobolev test spaces.
/-- At every positive viscosity and thermal diffusivity the laterally heated rectangle
admits a stationary weak Boussinesq solution. The pressure has zero mean and the velocity
is nonzero. -/
theorem rectangularCavity_lateral_steady_exists_of_pos {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ (u : X) (p : StokesPressure G) (θ : Y),
      IsWeakLateralCavitySteady hL hH ν ε u p θ ∧ u ≠ 0 := by
  obtain ⟨u, θ, htrace, hheat, hmomentum⟩ := lateralSteady_frozen_exists hL hH hν hε
  let F : Dual[W] := (ν • Au u + Cu u u - Bu θ).comp (W).subtypeL
  have hF (v : W) (hv : stokesDivergence G (v : X) = 0) : F v = 0 := by
    change ν * Au u v + Cu u u v - Bu θ v = 0
    exact sub_eq_zero.mpr (hmomentum ⟨v, v.property, hv⟩)
  obtain ⟨p, hmean, hp⟩ := lateralSteady_pressure hL hH F hF
  have hs : IsWeakLateralCavitySteady hL hH ν ε u p θ := by
    refine ⟨u.property.1, u.property.2, hmean, htrace, fun v ↦ ?_, hheat⟩
    have hv := hp v
    change stokesPressureForm G p v = ν * Au u v + Cu u u v - Bu θ v at hv
    rw [hv]
    ring
  exact ⟨u, p, θ, hs, hs.velocity_ne_zero hL hH hε⟩

/-- The laterally heated cavity has a nonzero weak steady flow for every
positive Rayleigh and Prandtl number with the diffusivities of (11.13).
See the discussion immediately following (11.13) in [elman2014finite, §11.1]. -/
theorem lateralCavity_nonzeroSteady_positiveRayleigh {Pr Ra : ℝ} (hPr : 0 < Pr) (hRa : 0 < Ra) :
    ∃ (u : X) (p : StokesPressure G) (θ : Y),
      IsWeakLateralCavitySteady hL hH (equation_11_13 Ra Pr).1 (equation_11_13 Ra Pr).2 u p θ ∧
        u ≠ 0 :=
  let ⟨hν, hε⟩ := equation_11_13_pos hRa hPr
  rectangularCavity_lateral_steady_exists_of_pos hL hH hν hε

end ArbitraryRayleigh

end LateralSteadyConstruction

/-- At a fixed positive Prandtl number, the small-Rayleigh lateral cavity has a
nonzero steady state with exponential decay of the energy of every regular
homogeneous perturbation. -/
theorem rectangularCavity_lateral_steady_exists_exponentialDecay {L H Pr : ℝ}
    (hL : 0 < L) (hH : 0 < H) (hPr : 0 < Pr) :
    let G := rectangularCavity L H
    let T := rectangularCavity_traceFamily hL hH
    let Γ := cavityThermalDirichlet L H .lateral
    let E := cavityL4Embedding hL hH
    ∃ δ > 0, ∀ Ra : ℝ, 0 < Ra → Ra < δ →
      let νε := equation_11_13 Ra Pr
      ∃ (U : StokesVelocity G) (P : StokesPressure G) (Θ : BoussinesqTemperature G),
        IsWeakLateralCavitySteady hL hH νε.1 νε.2 U P Θ ∧ U ≠ 0 ∧
        ∃ γ > 0, ∀ {t : ℝ} {e : ℝ → StokesVelocity G} {θ : ℝ → BoussinesqTemperature G}
          {a : ℝ → Fin 2 → StokesPressure G} {b p : ℝ → StokesPressure G},
          0 ≤ t →
          ContinuousOn (fun s => verticalCavityPerturbationEnergy 1 (e s) (θ s)) (Icc 0 t) →
          (∀ s ∈ Ioo 0 t,
            IsCavityPerturbation T Γ E νε.1 νε.2 U (e s) Θ (θ s) (a s) (b s) (p s)) →
          (∀ s ∈ Ioo 0 t, ∀ j,
            HasDerivAt (fun r => Chapter10.velocityL2Component G j (e r)) (a s j) s) →
          (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 G (θ r)) (b s) s) →
          verticalCavityPerturbationEnergy 1 (e t) (θ t) ≤
            verticalCavityPerturbationEnergy 1 (e 0) (θ 0) * Real.exp (-γ * t) := by
  intro G T Γ E
  obtain ⟨K, hK, δ₀, hδ₀, hsteady⟩ :=
    rectangularCavity_lateral_steady_exists_smallRayleigh hL hH hPr
  obtain ⟨δ₁, hδ₁, hdecay⟩ :=
    rectangularCavity_lateral_steadyDecay_smallRayleigh hL hH hPr hK.le
      (cavityLateralProfileH1 hL hH)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro Ra hRa hRaδ νε
  obtain ⟨U, P, Θ, hs, hn, hvel, htemp⟩ :=
    hsteady Ra hRa (hRaδ.trans_le (min_le_left _ _))
  refine ⟨U, P, Θ, hs, hn, ?_⟩
  exact hdecay Ra hRa (hRaδ.trans_le (min_le_right _ _)) hs.noSlip hs.divergence hvel htemp

end ElmanSilvesterWathen.Chapter11
