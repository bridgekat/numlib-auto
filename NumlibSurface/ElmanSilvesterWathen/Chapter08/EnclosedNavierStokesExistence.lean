/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionSmallData
import NumlibSurface.ElmanSilvesterWathen.Chapter08.OptimalConstants
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesCompactNonlinearity
import Numlib.Variational.CompactEquations

/-! # Weak enclosed Navier–Stokes existence for arbitrary loads -/

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)}
variable (T : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)

local notation "V" => solenoidalVelocitySpace Ω T
local notation "A" => stokesVelocityForm Ω
local notation "G" => navierStokesGradientNorm Ω

set_option maxHeartbeats 2100000 in
-- The compact quadratic load is restricted to the closed solenoidal velocity space.
/-- The solenoidal equation (8.13) has a solution for arbitrary forcing when
the L⁴ embedding is compact. Testing with the solution gives the energy
bound used in §8.2. -/
theorem exists_solenoidal_navierStokes_of_compactEmbedding (E : NavierStokesL4Embedding Ω)
    (hE : IsCompactOperator E.toL4) (hzero : T.ker ≤ stokesZeroBoundaryVelocity Ω)
    {ν α F : ℝ} (hν : 0 < ν) (hα : 0 < α) (hF : 0 ≤ F)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ha : ∀ v : V, α * ‖v‖ ^ 2 ≤ A v v)
    (hℓ : ∀ v : V, |ℓ v| ≤ F * G v) :
    ∃ u : V, (∀ v : V, ν * A u v + navierStokesConvection Ω E u u v = ℓ v) ∧
      G u ≤ F / ν := by
  let _ : CompleteSpace V :=
    (T.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
  let a : SesqForm ℝ V := ν • ((A).bilinearComp (V).subtypeL (V).subtypeL)
  let N := navierStokesSolenoidalNonlinearity T E
  have hc : a.IsCoerciveWith (ν * α) :=
    (a.isCoerciveWith_real_iff _).2 fun v => by
      change (ν * α) * ‖v‖ ^ 2 ≤ ν * A v v
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (ha v) hν.le
  have hN := navierStokesSolenoidalNonlinearity_continuous_compact T E hE hzero
  have hcancel (v : V) : N v v = 0 :=
    navierStokesConvection_self_eq_zero_of_zeroTrace E (v : StokesVelocity Ω)
      ⟨v, hzero v.property.1⟩ v.property.2
  obtain ⟨u, hu, _⟩ := a.exists_solution_of_compact_energy_cancellation (mul_pos hν hα) hc
    N hN.1 hN.2 hcancel (ℓ.comp (V).subtypeL)
  refine ⟨u, fun v => hu v, ?_⟩
  have hU := hu u
  rw [hcancel u, add_zero] at hU
  have hU' : ν * A u u = ℓ u := hU
  have hd : (G u) ^ 2 = A u u :=
    Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω u)
  have hineq : ν * (G u) ^ 2 ≤ F * G u :=
    (congrArg (ν * ·) hd).le.trans (hU'.le.trans ((le_abs_self _).trans (hℓ u)))
  by_cases hu0 : G u = 0
  · rw [hu0]
    exact div_nonneg hF hν.le
  · have hpos : 0 < G u := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hu0)
    apply (le_div_iff₀ hν).2
    apply le_of_mul_le_mul_right _ hpos
    convert hineq using 1
    ring

set_option maxHeartbeats 2500000 in
-- The pressure recovery uses the ambient velocity, its trace kernel, and the mean-zero gauge.
/-- Arbitrary-data weak existence in §8.2 with a bounded domain, full
homogeneous velocity trace, compact L⁴ inclusion and the physical
continuous divergence inf–sup bound. -/
theorem exists_weakNavierStokes_enclosed_of_compactEmbedding
    {Q : Submodule ℝ (StokesPressure Ω)} (E : NavierStokesL4Embedding Ω)
    (hE : IsCompactOperator E.toL4)
    (hzero : T.ker ≤ stokesZeroBoundaryVelocity Ω)
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : T.ker, stokesDivergence Ω v ∈ Q)
    {γ ν α F : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    (hν : 0 < ν) (hα : 0 < α) (hF : 0 ≤ F)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (ha : ∀ v : T.ker, α * ‖v‖ ^ 2 ≤ A v v) (hℓ : ∀ v : V, |ℓ v| ≤ F * G v) :
    ∃ u : T.ker, ∃ p : Q,
      IsWeakNavierStokesForLoad Ω E T 0 ν ℓ u p ∧ G u ≤ F / ν := by
  let toX (v : V) : T.ker := ⟨v, v.property.1⟩
  obtain ⟨uk, huk, huG⟩ := exists_solenoidal_navierStokes_of_compactEmbedding T E hE hzero
    hν hα hF ℓ (fun v => ha (toX v)) hℓ
  let u := toX uk
  let L : T.ker →L[ℝ] ℝ :=
    (ν • (A u) + navierStokesConvection Ω E u u - ℓ).comp T.ker.subtypeL
  have hL (v : T.ker) (hv : stokesDivergence Ω v = 0) : L v = 0 := by
    change ν * A u v + navierStokesConvection Ω E u u v - ℓ v = 0
    exact sub_eq_zero.mpr (huk ⟨v, v.property, hv⟩)
  obtain ⟨p, hp, _⟩ := exists_unique_pressure_of_solenoidal_annihilator Ω T hQ hdiv hinf L hL
  have hu : IsEnclosedNavierStokesSolution Ω E ν ℓ u p := by
    refine ⟨fun v => ?_, (fun q => (navierStokes_continuity_iff Ω u).2 uk.property.2 q)⟩
    have hv := hp v
    change stokesPressureForm Ω p v =
      ν * A u v + navierStokesConvection Ω E u u v - ℓ v at hv
    linarith only [hv]
  exact ⟨u, p, (isEnclosedNavierStokesSolution_iff_weakForLoad Ω T E hdiv ν ℓ u p).1 hu, huG⟩

set_option maxHeartbeats 3000000 in
-- The full trace kernel and mean-zero pressure subspace carry their physical measures.
/-- The homogeneous enclosed Navier–Stokes problem has a mean-zero weak
solution for every continuous force on a domain with a compact L⁴ embedding
and a bounded divergence lift. The source gradient estimate holds for this
solution. -/
theorem enclosedNavierStokes_exists_of_divergenceLift
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (O : Set (FlowSpace (d + 1))))]
    {B : BoundaryData O} (tr : B.TraceFamily) (E : NavierStokesL4Embedding O)
    (hE : IsCompactOperator E.toL4)
    (hO : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (hzero : (stokesBoundaryTrace O tr univ).ker ≤ stokesZeroBoundaryVelocity O)
    {L : ℝ} (hL : 0 < L)
    (hlift : ∀ q : stokesMeanZeroPressure O, ∃ v : stokesZeroBoundaryVelocity O,
      stokesDivergence O v = q ∧ ‖v‖ ≤ L * ‖q‖)
    {ν : ℝ} (hν : 0 < ν) (ℓ : StokesVelocity O →L[ℝ] ℝ) :
    let S := stokesBoundaryTrace O tr univ
    ∃ u : S.ker, ∃ p : stokesMeanZeroPressure O,
      IsWeakNavierStokesForLoad O E S 0 ν ℓ u p ∧
      navierStokesGradientNorm O u ≤ solenoidalForceNorm O S ℓ / ν ∧
      (∫ x in (O : Set (FlowSpace (d + 1))), (p : StokesPressure O) x) = 0 := by
  let S := stokesBoundaryTrace O tr univ
  have hsub : stokesZeroBoundaryVelocity O ≤ S.ker :=
    stokesZeroBoundaryVelocity_le_ker_trace O tr univ
  have hinf : continuousStokesInfSup O S (stokesMeanZeroPressure O) (1 / L) :=
    continuousStokesInfSup_of_divergenceLift O S _ hL (fun q => by
      obtain ⟨v, hv, hnorm⟩ := hlift q
      exact ⟨Submodule.inclusion hsub v, hv, hnorm⟩)
  have hQ : IsClosed (stokesMeanZeroPressure O : Set (StokesPressure O)) := by
    unfold stokesMeanZeroPressure
    exact ContinuousLinearMap.isClosed_ker _
  have hdiv (v : S.ker) : stokesDivergence O v ∈ stokesMeanZeroPressure O :=
    (mem_stokesMeanZeroPressure O _).2
      (stokesDivergence_integral_eq_zero_of_fullTrace O tr v.property)
  obtain ⟨α, hα, ha⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hO S.ker
    (fun v => hzero v.property)
  have hF := (solenoidalForceNorm_isLeast O S ℓ hα (fun v => ha ⟨v, v.property.1⟩)).1
  obtain ⟨u, p, hu, hbound⟩ := exists_weakNavierStokes_enclosed_of_compactEmbedding
    S E hE hzero hQ hdiv hinf hν hα hF.1 ℓ ha hF.2
  exact ⟨u, p, hu, hbound, (mem_stokesMeanZeroPressure O _).1 p.property⟩


end
end ElmanSilvesterWathen.Chapter08
