/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.ContDiffLipschitz
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesExistence

/-!
# Enclosed weak Navier–Stokes flow on bounded connected planar C¹ domains

The physical Sobolev inclusion is compact by the extension and Rellich
theorems. The C¹ homogeneous trace kernel and the connected-domain divergence
right inverse give the velocity and pressure spaces of the weak problem.
The solenoidal fixed-point theorem therefore supplies a normalized weak solution
for any continuous momentum load, including every L² body force.
-/

namespace ElmanSilvesterWathen.Chapter08

open Bornology Chapter03 MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "V" => FlowSpace 2

variable {Ω : Opens V}
variable (hΩ : IsContDiffDomain 1 (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "T" => IsContDiffDomain.traceFamily hΩ hb
local notation "T₀" => stokesBoundaryTrace Ω T univ

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The physical scalar $H^1$ to $L^4$ inclusion on a bounded planar $C^1$ domain. -/
def NavierStokesL4Embedding.ofBoundedC1Planar : NavierStokesL4Embedding Ω :=
  NavierStokesL4Embedding.ofExtensionTwo
    (IsSobolevExtensionDomain.of_isContDiffDomain hΩ (hb.closure.subset frontier_subset_closure))

local notation "E" => NavierStokesL4Embedding.ofBoundedC1Planar hΩ hb

set_option synthInstance.maxHeartbeats 130000 in
-- The Sobolev and restricted-volume Lp instances are synthesized here.
/-- Rellich compactness for the actual scalar $L^4$ inclusion on a bounded
planar $C^1$ enclosure. -/
theorem NavierStokesL4Embedding.isCompactOperator_ofBoundedC1Planar :
    IsCompactOperator (E).toL4 :=
  (E).isCompactOperator_two
    (IsSobolevExtensionDomainAll.of_isContDiffChartDomain hΩ.isContDiffChartDomain
      (hb.closure.subset frontier_subset_closure)) hb.measure_lt_top.ne

include hΩ hb in
private theorem boundedDivergenceLift_C1Planar
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] (hc : IsConnected (Ω : Set V)) :
    ∃ L > 0, ∀ q : Q, ∃ v : stokesZeroBoundaryVelocity Ω,
      stokesDivergence Ω v = (q : P) ∧ ‖v‖ ≤ L * ‖q‖ := by
  obtain ⟨L, hL, G, hG, hright⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hΩ.isLipschitzDomain hb hc
  refine ⟨L, hL, fun q => ⟨G q, congrArg Subtype.val (hright q), ?_⟩⟩
  exact (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))

set_option synthInstance.maxHeartbeats 250000 in
-- The physical trace kernel and pressure gauge carry the Sobolev norm instances.
set_option maxHeartbeats 4900000 in
-- Specialize the compact fixed-point and pressure recovery theorem to the C¹ trace.
/-- The closed, homogeneous weak equations admit a mean-zero-pressure
solution for every continuous momentum load on a bounded connected planar
$C^1$ domain. The velocity satisfies the solenoidal force-norm estimate. -/
theorem exists_weakNavierStokes_enclosed_C1_planar_forLoad
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (ℓ : U →L[ℝ] ℝ) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ u : (T₀).ker, ∃ p : Q,
      IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p ∧
      navierStokesGradientNorm Ω u ≤ solenoidalForceNorm Ω T₀ ℓ / ν ∧
      (∫ x in (Ω : Set V), (p : P) x) = 0 := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  have hzero : (T₀).ker ≤ stokesZeroBoundaryVelocity Ω :=
    fun _ hv => (stokesC1FullTrace_eq_zero_iff hΩ hb _).1 hv
  obtain ⟨L, hL, hlift⟩ := boundedDivergenceLift_C1Planar hΩ hb hc
  exact enclosedNavierStokes_exists_of_divergenceLift T E
    (NavierStokesL4Embedding.isCompactOperator_ofBoundedC1Planar hΩ hb)
    hb hzero hL hlift hν ℓ

set_option synthInstance.maxHeartbeats 220000 in
-- Infer the pressure on the physical finite volume measure.
/-- **Equations (8.10)–(8.13)** of [elman2014finite]. For arbitrary planar
$L^2$ body force and positive viscosity, enclosed flow on a bounded connected
$C^1$ domain has a physical weak solution with zero-mean pressure. -/
theorem exists_weakNavierStokes_enclosed_C1_planar
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (f : Fin 2 → P) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ u : (T₀).ker, ∃ p : Q,
      IsWeakNavierStokes Ω E T₀ 0 ν f u p ∧
      navierStokesGradientNorm Ω u ≤ solenoidalForceNorm Ω T₀ (navierStokesLoad Ω f) / ν ∧
      (∫ x in (Ω : Set V), (p : P) x) = 0 :=
  exists_weakNavierStokes_enclosed_C1_planar_forLoad hΩ hb hc hν (navierStokesLoad Ω f)

set_option synthInstance.maxHeartbeats 250000 in
-- Coercivity, divergence stability, and normalization use the full physical trace.
set_option maxHeartbeats 6000000 in
-- Apply the source uniqueness argument and fix the additive pressure constant.
/-- **Equation (8.17)** of [elman2014finite]. On a bounded connected planar
$C^1$ enclosure, the source small-force condition gives a unique physical weak
solution in the mean-zero pressure gauge. The non-strict threshold is allowed. -/
theorem existsUnique_weakNavierStokes_enclosed_C1_planar_of_smallData
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (f : Fin 2 → P)
    (hsmall : optimalConvectionConstant Ω T₀ E *
      solenoidalForceNorm Ω T₀ (navierStokesLoad Ω f) ≤ ν ^ 2) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃! x : (T₀).ker × Q, IsWeakNavierStokes Ω E T₀ 0 ν f x.1 x.2 := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨u, p, hu, _, _⟩ := exists_weakNavierStokes_enclosed_C1_planar hΩ hb hc hν f
  obtain ⟨α, hα, hA⟩ := stokesC1FullTrace_coercive hΩ hb
  obtain ⟨L, hL, hlift⟩ := boundedDivergenceLift_C1Planar hΩ hb hc
  have hinf : continuousStokesInfSup Ω T₀ Q (1 / L) :=
    continuousStokesInfSup_of_divergenceLift Ω T₀ Q hL (fun q => by
      obtain ⟨v, hv, hn⟩ := hlift q
      exact ⟨Submodule.inclusion (stokesZeroBoundaryVelocity_le_ker_trace Ω T univ) v, hv, hn⟩)
  have hcancel (z v : solenoidalVelocitySpace Ω T₀) :
      navierStokesConvection Ω E z v v = 0 :=
    navierStokesConvection_self_eq_zero_of_zeroTrace E (z : U)
      ⟨v, (stokesC1FullTrace_eq_zero_iff hΩ hb v).1 v.property.1⟩ z.property.2
  refine ⟨(u, p), hu, ?_⟩
  intro x hx
  obtain ⟨he, hconst⟩ := equation_8_17 Ω E T (navierStokesLoad Ω f) hα hν
    hA hcancel hinf hsmall hx hu
  have hproj (q : Q) : stokesPressureMeanZeroProjection Ω (q : P) = q := by
    have hq := (mem_stokesMeanZeroPressure_iff_inner Ω (q : P)).1 q.property
    dsimp only [stokesPressureMeanZeroProjection]
    rw [hq, zero_div, zero_smul, sub_zero]
  have hpressure := (stokesPressureMeanZeroProjection_eq_iff Ω (x.2 : P) (p : P)).2 hconst
  rw [hproj x.2, hproj p] at hpressure
  exact Prod.ext (Subtype.ext he) (Subtype.ext hpressure)

end
end ElmanSilvesterWathen.Chapter08
