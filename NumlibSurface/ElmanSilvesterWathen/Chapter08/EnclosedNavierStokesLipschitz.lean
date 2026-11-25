/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesExistence
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PlanarCompactVelocityEmbedding

/-! # Enclosed weak Navier–Stokes flow on bounded connected planar Lipschitz domains -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "V" => FlowSpace 2

variable {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
  (hb : Bornology.IsBounded (Ω : Set V))

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "T" => IsLipschitzDomain.traceFamily hΩ hb
local notation "T₀" => stokesBoundaryTrace Ω T univ

set_option synthInstance.maxHeartbeats 250000 in
-- Infer the mixed Sobolev spaces for the physical full trace.
set_option maxHeartbeats 4900000 in
-- Apply the fixed-point and pressure-recovery theorem to the canonical Lipschitz trace.
/-- On a bounded connected planar Lipschitz domain, the enclosed physical
weak problem has a normalized solution for every continuous momentum load
and positive viscosity. The velocity satisfies the solenoidal force estimate. -/
theorem exists_weakNavierStokes_enclosed_lipschitzPlanar_forLoad
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (ℓ : U →L[ℝ] ℝ) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 ∧
      ∃ u : (T₀).ker, ∃ p : Q,
        IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p ∧
        navierStokesGradientNorm Ω u ≤ solenoidalForceNorm Ω T₀ ℓ / ν ∧
        (∫ x in (Ω : Set V), (p : P) x) = 0 := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨E, hE⟩ := NavierStokesL4Embedding.exists_compact_ofExtensionTwo
    (IsLipschitzDomain.isSobolevExtensionDomain_two (d := 1) hΩ hb) hb
  obtain ⟨L, hL, G, hG, hright⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hΩ hb hc
  refine ⟨E, hE, enclosedNavierStokes_exists_of_divergenceLift T E hE hb
    (le_of_eq (stokesLipschitzFullTrace_ker_eq_zeroBoundary hΩ hb)) hL ?_ hν ℓ⟩
  intro q
  refine ⟨G q, congrArg Subtype.val (hright q), ?_⟩
  exact (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))

set_option synthInstance.maxHeartbeats 220000 in
-- Infer the pressure gauge with the physical finite volume measure.
/-- **Equations (8.10)–(8.13)** of [elman2014finite]. Every planar
L² body force and positive viscosity have a physical enclosed weak solution
with mean-zero pressure on a bounded connected Lipschitz domain. -/
theorem exists_weakNavierStokes_enclosed_lipschitzPlanar
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (f : Fin 2 → P) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 ∧
      ∃ u : (T₀).ker, ∃ p : Q,
        IsWeakNavierStokes Ω E T₀ 0 ν f u p ∧
        navierStokesGradientNorm Ω u ≤ solenoidalForceNorm Ω T₀ (navierStokesLoad Ω f) / ν ∧
        (∫ x in (Ω : Set V), (p : P) x) = 0 :=
  exists_weakNavierStokes_enclosed_lipschitzPlanar_forLoad hΩ hb hc hν (navierStokesLoad Ω f)

set_option synthInstance.maxHeartbeats 250000 in
-- Infer stability on the physical finite-volume spaces.
set_option maxHeartbeats 6000000 in
-- Recover the full physical pressure from the quotient uniqueness conclusion.
/-- **Equation (8.17)** on a bounded connected planar Lipschitz enclosure.
The compact physical embedding admits a unique normalized weak solution
whenever the source's non-strict small-data inequality holds. -/
theorem existsUnique_weakNavierStokes_enclosed_lipschitzPlanar_of_smallData
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (f : Fin 2 → P) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 ∧
      (optimalConvectionConstant Ω T₀ E *
        solenoidalForceNorm Ω T₀ (navierStokesLoad Ω f) ≤ ν ^ 2 →
        ∃! x : (T₀).ker × Q, IsWeakNavierStokes Ω E T₀ 0 ν f x.1 x.2) := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨E, hE, u, p, hu, _, _⟩ :=
    exists_weakNavierStokes_enclosed_lipschitzPlanar hΩ hb hc hν f
  refine ⟨E, hE, fun hsmall => ⟨(u, p), hu, ?_⟩⟩
  intro x hx
  obtain ⟨α, hα, hA⟩ := stokesLipschitzFullTrace_coercive hΩ hb
  obtain ⟨_, _, hinf⟩ := continuousStokesInfSup_lipschitzDomain hΩ hb hc
  have hkernel := le_of_eq (stokesLipschitzFullTrace_ker_eq_zeroBoundary hΩ hb)
  have hcancel (z v : solenoidalVelocitySpace Ω T₀) :
      navierStokesConvection Ω E z v v = 0 :=
    navierStokesConvection_self_eq_zero_of_zeroTrace E (z : U)
      ⟨v, hkernel v.property.1⟩ z.property.2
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
