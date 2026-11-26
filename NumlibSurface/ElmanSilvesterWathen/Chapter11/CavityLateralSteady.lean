/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Numlib.Analysis.Normed.Lp.PiLpDual
import Numlib.Variational.QuadraticBranch
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter08.ContinuousSmallData
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy

/-!
# Small-Rayleigh steady flow in a laterally heated cavity

For fixed positive Prandtl number and sufficiently small positive Rayleigh number, the
stationary Boussinesq equations admit a weak solution with nonzero velocity, no slip,
hot and cold vertical walls, and insulated horizontal walls. The $H^1$ velocity and
thermal departure from the affine conductive profile are bounded by constants times
$\sqrt{\mathrm{Ra}}$ and $\mathrm{Ra}$, respectively.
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
