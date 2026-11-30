/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedKernelCoercivity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.OpenNaturalOutletFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesMixedLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepInletLift

/-!
# Elman, Silvester and Wathen, Chapter 3: Weak Stokes solution for the physical backward-facing step

This module accompanies Chapter 3 of [elman2014finite]. The physical step with homogeneous essential
velocity data and a zero natural traction admits a unique full-pressure weak solution for any
bounded momentum load.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 ContinuousLinearMap MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "B" => stokesStepBoundaryData
local notation "T" => stokesStepTraceFamily
local notation "Γ[" A "]" => StokesReferenceData.essentialBoundary (example_3_1_2 A)
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
private abbrev stepHomogeneousVelocity (a : ℝ) := (stokesBoundaryTrace Ω T Γ[a]).ker
local notation "X[" A "]" => stepHomogeneousVelocity A

private theorem step_fullDivergenceLift (A : ℝ) :
    ∃ R : P →L[ℝ] X[A], ∀ p : P, stokesDivergence Ω (R p) = p := by
  let := (B).isFiniteMeasure_volume_restrict
  obtain ⟨O, hO, hΓO, hne⟩ := stokesStep_exists_openNaturalOutlet A
  have hσ : 0 < (B).σ O :=
    stokesStepDomain_isLipschitzDomain.boundaryData_σ_pos_of_isOpen stokesStepDomain_bounded hO hne
  obtain ⟨u, f, hu, hfc, hzero, _, hflux⟩ :=
    exists_stokesSmoothNaturalOutletFlux_of_open T hO hΓO hσ.ne'
  let w := navierStokesVelocityToH1 Ω (by decide : 1 ≤ 3) (WithLp.toLp 2 u)
  have hw : w ∈ X[A] :=
    stokesVelocityOfH3_trace_eq_zero_of_eqOn T (measurableSet_stokesStepEssential A) u f
      hu hfc hzero
  have hpair := stokesPressureForm_one_eq_boundaryFlux Ω B T (stokesConstantPressure Ω)
    (memLp_const (1 : ℝ)).coeFn_toLp w
  change ⟪stokesConstantPressure Ω, stokesDivergence Ω w⟫_ℝ = _ at hpair
  rw [stokesConstantPressure_inner] at hpair
  exact exists_mixed_stokesDivergenceRightInverse_lipschitzDomain T Γ[A]
    stokesStepDomain_isLipschitzDomain stokesStepDomain_isConnected ⟨w, hw⟩
    (hpair.trans_gt hflux).ne'

set_option maxHeartbeats 7400000 in
-- Both continuum rows use the same affine velocity lift and full pressure space.
private theorem step_existsUnique_weakSolution_of_lift (a : ℝ) (w : U) (F : U →L[ℝ] ℝ) :
    ∃! s : U × P,
      stokesBoundaryTrace Ω T Γ[a] s.1 = stokesBoundaryTrace Ω T Γ[a] w ∧
      stokesDivergence Ω s.1 = 0 ∧
      ∀ v : X[a], stokesVelocityForm Ω s.1 v - stokesPressureForm Ω s.2 v = F v := by
  let traceD := stokesBoundaryTrace Ω T Γ[a]
  let X := X[a]
  let : CompleteSpace X := traceD.isClosed_ker.completeSpace_coe
  obtain ⟨α, hα, hcoer⟩ := stokesMixedVelocity_coercive T stokesStepDomain_isLipschitzDomain
    stokesStepDomain_isConnected.isPreconnected (stokesStepEssential_measure_pos a).ne'
  obtain ⟨R, hR⟩ := step_fullDivergenceLift a
  let D : X →L[ℝ] P := (stokesDivergence Ω).comp X.subtypeL
  let A : X →L[ℝ] X →L[ℝ] ℝ :=
    (stokesVelocityForm Ω).bilinearComp X.subtypeL X.subtypeL
  let C : P →L[ℝ] X →L[ℝ] ℝ :=
    (stokesPressureForm Ω).bilinearComp (ContinuousLinearMap.id ℝ P) X.subtypeL
  let π₁ := ContinuousLinearMap.fst ℝ X P
  let π₂ := ContinuousLinearMap.snd ℝ X P
  let J := (A.comp π₁ - C.comp π₂).prod ((innerSL ℝ).comp (D.comp π₁))
  have h₁ (s : X × P) (v : X) :
      (J s).1 v = stokesVelocityForm Ω s.1 v - stokesPressureForm Ω s.2 v := rfl
  have h₂ (s : X × P) (q : P) : (J s).2 q = ⟪D s.1, q⟫_ℝ := rfl
  obtain ⟨S, hS, _⟩ := ContinuousLinearMap.exists_equiv_of_mixed_kernel_coercive A D R J
    hα (le_refl ‖A‖) (le_refl ‖R‖) (fun v => hcoer v.1) hR h₁ h₂
  let y : (X →L[ℝ] ℝ) × (P →L[ℝ] ℝ) :=
    (F.comp X.subtypeL - (stokesVelocityForm Ω w).comp X.subtypeL,
      -(innerSL ℝ (stokesDivergence Ω w)))
  let z := S.symm y
  have hz : J z = y := by
    rw [← hS]
    exact S.apply_symm_apply y
  let u := w + (z.1 : U)
  have hzu : traceD (z.1 : U) = 0 := z.1.property
  have htrace : traceD u = traceD w := by
    rw [show u = w + (z.1 : U) from rfl, map_add, hzu, add_zero]
  have hd (q : P) : ⟪stokesDivergence Ω u, q⟫_ℝ = 0 := by
    have he := h₂ z q
    rw [hz] at he
    change -⟪stokesDivergence Ω w, q⟫_ℝ = ⟪D z.1, q⟫_ℝ at he
    change ⟪stokesDivergence Ω (w + (z.1 : U)), q⟫_ℝ = 0
    rw [map_add, inner_add_left]
    change ⟪stokesDivergence Ω w, q⟫_ℝ + ⟪D z.1, q⟫_ℝ = 0
    linarith only [he]
  have hdiv : stokesDivergence Ω u = 0 := inner_self_eq_zero.mp (hd (stokesDivergence Ω u))
  have hvel (v : X) : stokesVelocityForm Ω u v - stokesPressureForm Ω z.2 v = F v := by
    have he := h₁ z v
    rw [hz] at he
    change F v - stokesVelocityForm Ω w v =
      stokesVelocityForm Ω z.1 v - stokesPressureForm Ω z.2 v at he
    change stokesVelocityForm Ω (w + (z.1 : U)) v - stokesPressureForm Ω z.2 v = F v
    rw [map_add, add_apply]
    linarith only [he]
  refine ⟨(u, z.2), ⟨htrace, hdiv, hvel⟩, ?_⟩
  rintro ⟨v, p⟩ ⟨hv, hdv, hp⟩
  change traceD v = traceD w at hv
  let v₀ : X := ⟨v - w, by change traceD (v - w) = 0; rw [map_sub, hv, sub_self]⟩
  have he : w + (v₀ : U) = v := by change w + (v - w) = v; abel
  have hJ : J (v₀, p) = y := by
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro t
      rw [h₁]
      have ht : stokesVelocityForm Ω (w + (v₀ : U)) t - stokesPressureForm Ω p t = F t :=
        he.symm ▸ hp t
      rw [map_add, add_apply] at ht
      change stokesVelocityForm Ω v₀ t - stokesPressureForm Ω p t =
        F t - stokesVelocityForm Ω w t
      linarith only [ht]
    · apply ContinuousLinearMap.ext
      intro q
      rw [h₂]
      have hD : stokesDivergence Ω w + D v₀ = 0 := by
        change stokesDivergence Ω w + stokesDivergence Ω (v₀ : U) = 0
        rw [← map_add, he]
        exact hdv
      have hq := congrArg (fun t : P => ⟪t, q⟫_ℝ) hD
      rw [inner_add_left, inner_zero_left] at hq
      change ⟪D v₀, q⟫_ℝ = -⟪stokesDivergence Ω w, q⟫_ℝ
      linarith only [hq]
  have hs : (v₀, p) = z := S.injective (by rw [← hS] at hJ hz; exact hJ.trans hz.symm)
  apply Prod.ext
  · change v = w + (z.1 : U)
    rw [← hs]
    exact he.symm
  · exact congrArg (fun t : X × P => t.2) hs

/-- The physical step with homogeneous essential velocity data and a zero
natural traction admits a unique full-pressure weak solution for any
bounded momentum load. -/
theorem stokesStep_existsUnique_homogeneousTrace_forcedSolution (a : ℝ) (F : U →L[ℝ] ℝ) :
    ∃! s : U × P,
      stokesBoundaryTrace Ω T Γ[a] s.1 = 0 ∧
      stokesDivergence Ω s.1 = 0 ∧
      ∀ v : X[a], stokesVelocityForm Ω s.1 v - stokesPressureForm Ω s.2 v = F v := by
  simpa only [map_zero] using step_existsUnique_weakSolution_of_lift a 0 F

set_option maxHeartbeats 4300000 in
-- Identify the prescribed boundary velocity in the actual restricted surface measure.
/-- **Example 3.1.2** of [elman2014finite] has a unique physical weak
Stokes solution for each inlet amplitude. Its essential Sobolev trace
is the prescribed parabolic inlet and stationary walls. The zero weak
load is the stated zero outlet traction with zero body forcing. The
pressure is in the full volume space. -/
theorem example_3_1_2_existsUnique_weakSolution (a : ℝ) :
    ∃! s : U × P,
      (∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] s.1) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
        fun x => (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω s.1 = 0 ∧
      ∀ v : X[a], stokesVelocityForm Ω s.1 v - stokesPressureForm Ω s.2 v = 0 := by
  obtain ⟨w, hw⟩ := exists_stokesStep_inletLift a
  obtain ⟨s, ⟨hs, hd, hm⟩, hu⟩ := step_existsUnique_weakSolution_of_lift a w 0
  refine ⟨s, ⟨fun i => hs.symm ▸ hw i, hd, ?_⟩, ?_⟩
  · simpa only [zero_apply] using hm
  · intro t ht
    apply hu
    refine ⟨?_, ht.2.1, ?_⟩
    · apply PiLp.ext
      intro i
      exact Lp.ext ((ht.1 i).trans (hw i).symm)
    · simpa only [zero_apply] using ht.2.2

end

end ElmanSilvesterWathen.Chapter03
