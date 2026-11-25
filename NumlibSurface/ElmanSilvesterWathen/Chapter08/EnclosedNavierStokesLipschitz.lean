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

end
end ElmanSilvesterWathen.Chapter08
