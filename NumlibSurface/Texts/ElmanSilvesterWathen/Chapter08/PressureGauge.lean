/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section02
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Elman, Silvester and Wathen, Chapter 8: Physical pressure gauges for nonsingular steady branches

For enclosed flow the (L^2) quotient by constants is isometric to the mean-zero pressure space. The
physical divergence theorem makes the mean-zero tests sufficient for the continuity equation in
(8.29) of [elman2014finite]. The full-pressure realization gives the same linearized equations on
mixed essential and natural boundary parts.
-/

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

variable {n : ℕ} (Ω : Opens (FlowSpace n))

section Quotient

variable [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))]

/-- Mean-zero pressure is the orthogonal complement of the constants. -/
theorem stokesMeanZeroPressure_eq_orthogonal :
    stokesMeanZeroPressure Ω = (ℝ ∙ stokesConstantPressure Ω)ᗮ := by
  ext p
  rw [mem_stokesMeanZeroPressure_iff_inner, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Pressure modulo constants is linearly isometric to the mean-zero pressure space. -/
noncomputable def stokesPressureQuotientEquivMeanZero :
    (StokesPressure Ω ⧸ (ℝ ∙ stokesConstantPressure Ω)) ≃ₗᵢ[ℝ] stokesMeanZeroPressure Ω := by
  rw [stokesMeanZeroPressure_eq_orthogonal]
  exact (ℝ ∙ stokesConstantPressure Ω).quotientEquivOrthogonal

end Quotient

section LinearProblem

set_option synthInstance.maxSize 512
variable (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace n)}
  (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)

local notation "V₀" => homogeneousVelocitySpace Ω traceD

/-- The physical linearized problem (8.29) with the full continuity
test space, for a continuous homogeneous-velocity load. -/
def IsNavierStokesLinearizedForLoad (ν : ℝ) (u : StokesVelocity Ω)
    (f : V₀ →L[ℝ] ℝ) (w : V₀) (p : StokesPressure Ω) : Prop :=
  (∀ v : V₀, ν * stokesVelocityForm Ω w v + navierStokesConvection Ω E u w v +
    navierStokesConvection Ω E w u v - stokesPressureForm Ω p v = f v) ∧
  ∀ q : StokesPressure Ω, stokesPressureForm Ω q w = 0

set_option maxHeartbeats 1000000 in
-- The proof composes the bounded mixed isomorphism with the two physical test rows.
private theorem nonsingularBranch_fullContinuity (Q : Submodule ℝ (StokesPressure Ω))
    (hQ : ∀ v : V₀, stokesDivergence Ω v ∈ Q)
    {w : StokesBoundaryValues σD} {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {I : Set ℝ}
    {u : ℝ → StokesVelocity Ω} {p : ℝ → StokesPressure Ω}
    (h : IsNonsingularNavierStokesBranch Ω E traceD Q w ℓ I u p)
    (R : ℝ) (hR : R ∈ I) (f : V₀ →L[ℝ] ℝ) :
    ∃! x : V₀ × Q, IsNavierStokesLinearizedForLoad Ω E traceD R⁻¹ (u R) f x.1 x.2 := by
  obtain ⟨J, hJ⟩ := (h R hR).2.2.2
  let rhs : (V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) := (f, 0)
  have hiff (x : V₀ × Q) :
      J x = rhs ↔ IsNavierStokesLinearizedForLoad Ω E traceD R⁻¹ (u R) f x.1 x.2 := by
    change (J : (V₀ × Q) →L[ℝ] _) x = rhs ↔ _
    rw [hJ]
    constructor
    · intro hx
      refine ⟨fun v => ?_, ?_⟩
      · have hv := congrArg (fun r : (V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) => r.1 v) hx
        simpa only [navierStokesWeakJacobian_momentum, rhs] using hv
      · have hc := congrArg (fun r : (V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) =>
          r.2 (⟨stokesDivergence Ω x.1, hQ x.1⟩ : Q)) hx
        have hz : stokesDivergence Ω x.1 = 0 := by
          apply (inner_self_eq_zero (𝕜 := ℝ)).mp
          change stokesPressureForm Ω (stokesDivergence Ω x.1) x.1 = 0
          simpa only [navierStokesWeakJacobian_continuity, rhs, zero_apply] using hc
        exact (navierStokes_continuity_iff Ω x.1).mpr hz
    · rintro ⟨hm, hc⟩
      apply Prod.ext
      · ext v
        simpa only [navierStokesWeakJacobian_momentum, rhs] using hm v
      · ext q
        simpa only [navierStokesWeakJacobian_continuity, rhs, zero_apply] using hc q
  simpa only [hiff] using J.bijective.existsUnique rhs

/-- For an enclosed branch the mean-zero pressure coordinates give the full
continuity equations of (8.29). The flux identity places the divergence of
every homogeneous velocity in the mean-zero space. -/
theorem nonsingularNavierStokesBranch_physical_gauge
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] {B : BoundaryData Ω}
    (T : B.TraceFamily) {w : StokesBoundaryValues (B.σ.restrict Set.univ)}
    {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {I : Set ℝ}
    {u : ℝ → StokesVelocity Ω} {p : ℝ → StokesPressure Ω}
    (h : IsNonsingularNavierStokesBranch Ω E (stokesBoundaryTrace Ω T Set.univ)
      (stokesMeanZeroPressure Ω) w ℓ I u p)
    (R : ℝ) (hR : R ∈ I)
    (f : homogeneousVelocitySpace Ω (stokesBoundaryTrace Ω T Set.univ) →L[ℝ] ℝ) :
    ∃! x : homogeneousVelocitySpace Ω (stokesBoundaryTrace Ω T Set.univ) × stokesMeanZeroPressure Ω,
      IsNavierStokesLinearizedForLoad Ω E (stokesBoundaryTrace Ω T Set.univ) R⁻¹
        (u R) f x.1 x.2 :=
  nonsingularBranch_fullContinuity Ω E (stokesBoundaryTrace Ω T Set.univ)
    (stokesMeanZeroPressure Ω) (fun v =>
      (mem_stokesMeanZeroPressure Ω _).mpr (stokesDivergence_integral_eq_zero_of_fullTrace Ω T v.2))
    h R hR f

/-- With full pressure coordinates a nonsingular mixed-boundary branch has
a unique solution of (8.29) with all pressure tests. -/
theorem nonsingularNavierStokesBranch_fullPressure
    {w : StokesBoundaryValues σD} {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {I : Set ℝ}
    {u : ℝ → StokesVelocity Ω} {p : ℝ → StokesPressure Ω}
    (h : IsNonsingularNavierStokesBranch Ω E traceD ⊤ w ℓ I u p)
    (R : ℝ) (hR : R ∈ I) (f : V₀ →L[ℝ] ℝ) :
    ∃! x : V₀ × (⊤ : Submodule ℝ (StokesPressure Ω)),
      IsNavierStokesLinearizedForLoad Ω E traceD R⁻¹ (u R) f x.1 x.2 :=
  nonsingularBranch_fullContinuity Ω E traceD ⊤ (fun _ => Submodule.mem_top) h R hR f

end LinearProblem

end ElmanSilvesterWathen.Chapter08
