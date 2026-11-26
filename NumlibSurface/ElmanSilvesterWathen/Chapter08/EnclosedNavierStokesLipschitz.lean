/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesExistence
import NumlibSurface.ElmanSilvesterWathen.Chapter08.LipschitzCompactVelocityEmbedding

/-!
# Elman, Silvester and Wathen, Section 8.2: Enclosed flow on Lipschitz domains

On bounded connected planar and three-dimensional Lipschitz domains, the steady
Navier–Stokes equations (8.10)–(8.11) of [elman2014finite] have a weak solution with
zero boundary velocity and mean-zero pressure for each continuous load and positive viscosity.
Compactness of the physical $H^1$ inclusion into $L^4$ gives a solenoidal fixed point.
The bounded divergence lift recovers the pressure, and the non-strict small-data condition
(8.17) gives uniqueness of the normalized pair.

## Main results

* Equations (8.10)–(8.11),
  `ElmanSilvesterWathen.Chapter08.exists_weakNavierStokes_enclosed_lipschitzThree`:
  the steady enclosed system has a normalized weak solution for every spatial $L^2$ body force.
* Equation (8.17) gives uniqueness including at equality, as in
`ElmanSilvesterWathen.Chapter08.existsUnique_weakNavierStokes_enclosed_lipschitzThree_of_smallData`.
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

section PhysicalTrace

variable {d : ℕ} {Ω : Opens (FlowSpace (d + 2))}
  (hΩ : IsLipschitzDomain (Ω : Set (FlowSpace (d + 2))))
  (hb : Bornology.IsBounded (Ω : Set (FlowSpace (d + 2))))

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "T" => IsLipschitzDomain.traceFamily hΩ hb
local notation "T₀" => stokesBoundaryTrace Ω T univ

set_option synthInstance.maxHeartbeats 250000 in
-- Synthesize the full-trace Sobolev and mean-zero pressure spaces.
set_option maxHeartbeats 1500000 in
-- Match the physical divergence lift to the fixed-point theorem.
private theorem exists_enclosed_of_compactEmbedding
    (hc : IsConnected (Ω : Set (FlowSpace (d + 2))))
    (E : NavierStokesL4Embedding Ω) (hE : IsCompactOperator E.toL4)
    {ν : ℝ} (hν : 0 < ν) (ℓ : U →L[ℝ] ℝ) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ u : (T₀).ker, ∃ p : Q,
      IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p ∧
      navierStokesGradientNorm Ω u ≤ solenoidalForceNorm Ω T₀ ℓ / ν ∧
      (∫ x in (Ω : Set (FlowSpace (d + 2))), (p : P) x) = 0 := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨L, hL, G, hG, hright⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hΩ hb hc
  refine enclosedNavierStokes_exists_of_divergenceLift T E hE hb
    (le_of_eq (stokesLipschitzFullTrace_ker_eq_zeroBoundary hΩ hb)) hL ?_ hν ℓ
  intro q
  exact ⟨G q, congrArg Subtype.val (hright q),
    (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))⟩

set_option synthInstance.maxHeartbeats 250000 in
-- Synthesize the mixed Sobolev instances for the energy and pressure estimates.
set_option maxHeartbeats 1500000 in
-- Compare the mean-zero pressure representatives after applying (8.17).
private theorem enclosed_eq_of_smallData
    (hc : IsConnected (Ω : Set (FlowSpace (d + 2))))
    (E : NavierStokesL4Embedding Ω) {ν : ℝ} (hν : 0 < ν) (ℓ : U →L[ℝ] ℝ) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    optimalConvectionConstant Ω T₀ E * solenoidalForceNorm Ω T₀ ℓ ≤ ν ^ 2 →
    ∀ {x y : (T₀).ker × Q},
      IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ x.1 x.2 →
      IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ y.1 y.2 → x = y := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  intro hsmall x y hx hy
  obtain ⟨α, hα, hA⟩ := stokesLipschitzFullTrace_coercive hΩ hb
  obtain ⟨_, _, hinf⟩ := continuousStokesInfSup_lipschitzDomain hΩ hb hc
  have hkernel := le_of_eq (stokesLipschitzFullTrace_ker_eq_zeroBoundary hΩ hb)
  have hcancel (z v : solenoidalVelocitySpace Ω T₀) :
      navierStokesConvection Ω E z v v = 0 :=
    navierStokesConvection_self_eq_zero_of_zeroTrace E (z : U)
      ⟨v, hkernel v.property.1⟩ z.property.2
  obtain ⟨he, hconst⟩ := equation_8_17 Ω E T ℓ hα hν hA hcancel hinf hsmall hx hy
  have hproj (q : Q) : stokesPressureMeanZeroProjection Ω (q : P) = q := by
    rw [stokesPressureMeanZeroProjection_eq_sub_average,
      (mem_stokesMeanZeroPressure Ω _).1 q.property, zero_div, zero_smul, sub_zero]
  have hpressure := (stokesPressureMeanZeroProjection_eq_iff Ω (x.2 : P) (y.2 : P)).2 hconst
  rw [hproj x.2, hproj y.2] at hpressure
  exact Prod.ext (Subtype.ext he) (Subtype.ext hpressure)

end PhysicalTrace

section Planar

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
  obtain ⟨E, hE⟩ := NavierStokesL4Embedding.exists_compact_ofLipschitzDomain hΩ hb
  exact ⟨E, hE, exists_enclosed_of_compactEmbedding hΩ hb hc E hE hν ℓ⟩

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
  exact ⟨E, hE, fun hsmall ↦
    ⟨(u, p), hu, fun _ hx ↦ enclosed_eq_of_smallData hΩ hb hc E hν
      (navierStokesLoad Ω f) hsmall hx hu⟩⟩

end Planar

section ThreeDimensional

local notation "V" => FlowSpace 3

variable {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
  (hb : Bornology.IsBounded (Ω : Set V))

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "T" => IsLipschitzDomain.traceFamily hΩ hb
local notation "T₀" => stokesBoundaryTrace Ω T univ

set_option synthInstance.maxHeartbeats 250000 in
-- Infer the mixed Sobolev spaces for the physical full trace.
/-- On a bounded connected three-dimensional Lipschitz domain, every continuous momentum load
$ℓ$ and every positive viscosity $ν$ admit a steady weak solution with zero trace and
mean-zero pressure. The velocity satisfies $\|\nabla u\|_{L^2} \leq \|ℓ\|_*/ν$. -/
theorem exists_weakNavierStokes_enclosed_lipschitzThree_forLoad
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (ℓ : U →L[ℝ] ℝ) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 ∧
      ∃ u : (T₀).ker, ∃ p : Q,
        IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p ∧
        navierStokesGradientNorm Ω u ≤ solenoidalForceNorm Ω T₀ ℓ / ν ∧
        (∫ x in (Ω : Set V), (p : P) x) = 0 := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨E, hE⟩ := NavierStokesL4Embedding.exists_compact_ofLipschitzDomain_three hΩ hb
  exact ⟨E, hE, exists_enclosed_of_compactEmbedding hΩ hb hc E hE hν ℓ⟩

set_option synthInstance.maxHeartbeats 220000 in
-- Infer the pressure gauge with the physical finite volume measure.
/-- **Equations (8.10)–(8.11)** of [elman2014finite]. On a bounded connected three-dimensional
Lipschitz domain, every $L^2$ body force and every positive viscosity admit a steady weak
solution with zero trace, mean-zero pressure and the solenoidal gradient estimate. -/
theorem exists_weakNavierStokes_enclosed_lipschitzThree
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (f : Fin 3 → P) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 ∧
      ∃ u : (T₀).ker, ∃ p : Q,
        IsWeakNavierStokes Ω E T₀ 0 ν f u p ∧
        navierStokesGradientNorm Ω u ≤ solenoidalForceNorm Ω T₀ (navierStokesLoad Ω f) / ν ∧
        (∫ x in (Ω : Set V), (p : P) x) = 0 :=
  exists_weakNavierStokes_enclosed_lipschitzThree_forLoad hΩ hb hc hν (navierStokesLoad Ω f)

set_option synthInstance.maxHeartbeats 250000 in
-- Infer stability on the physical finite-volume spaces.
/-- **Equation (8.17)** on a bounded connected three-dimensional Lipschitz enclosure.
A continuous load $ℓ$ admits a unique steady weak solution with zero trace and mean-zero
pressure if $\Gamma_* \|ℓ\|_* \leq ν^2$. The gradient-norm convection constant $\Gamma_*$
is optimized over all homogeneous velocity triples. The dual load norm $\|ℓ\|_*$
is taken over homogeneous solenoidal tests. -/
theorem existsUnique_weakNavierStokes_enclosed_lipschitzThree_forLoad_of_smallData
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (ℓ : U →L[ℝ] ℝ) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 ∧
      (optimalConvectionConstant Ω T₀ E *
        solenoidalForceNorm Ω T₀ ℓ ≤ ν ^ 2 →
        ∃! x : (T₀).ker × Q, IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ x.1 x.2) := by
  let := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
  obtain ⟨E, hE, u, p, hu, _, _⟩ :=
    exists_weakNavierStokes_enclosed_lipschitzThree_forLoad hΩ hb hc hν ℓ
  exact ⟨E, hE, fun hsmall ↦
    ⟨(u, p), hu, fun _ hx ↦ enclosed_eq_of_smallData hΩ hb hc E hν ℓ hsmall hx hu⟩⟩

set_option synthInstance.maxHeartbeats 220000 in
-- Infer the normalized pressure and trace spaces for the body-force load.
/-- The non-strict threshold of **Equation (8.17)** gives a unique normalized
physical weak solution for an L² body force in a bounded connected
three-dimensional Lipschitz enclosure. -/
theorem existsUnique_weakNavierStokes_enclosed_lipschitzThree_of_smallData
    (hc : IsConnected (Ω : Set V)) {ν : ℝ} (hν : 0 < ν) (f : Fin 3 → P) :
    letI := (hΩ.boundaryData hb).isFiniteMeasure_volume_restrict
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 ∧
      (optimalConvectionConstant Ω T₀ E *
        solenoidalForceNorm Ω T₀ (navierStokesLoad Ω f) ≤ ν ^ 2 →
        ∃! x : (T₀).ker × Q, IsWeakNavierStokes Ω E T₀ 0 ν f x.1 x.2) :=
  existsUnique_weakNavierStokes_enclosed_lipschitzThree_forLoad_of_smallData hΩ hb hc hν
    (navierStokesLoad Ω f)

end ThreeDimensional

end
end ElmanSilvesterWathen.Chapter08
