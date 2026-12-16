/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Numlib.Analysis.Sobolev.Boundary.Polygon.Trace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section02

/-!
# Elman, Silvester and Wathen, Chapter 10 opening and §10.1

The unsteady momentum equation reuses the steady spatial operators with the time derivative moved
into the load. Classical solutions have continuous spatial traces and a time derivative within the
integration interval. The weak formulation here uses an $L^2$ time derivative and tests in the
spatial Sobolev spaces.

The reference problems prescribe time ramps and geometric face data. In the hot-wall problem the two
Dirichlet jumps occur at the corners. The obstacle channel is open and has an interior hole given by
the closed obstacle.

The step domain has a conforming auxiliary polygon triangulation and an associated Sobolev trace
family. The inlet and outlet use vertical arclength and oppositely directed horizontal normals.
`ObstacleChannelSurface` gives the physical boundary geometry and Sobolev trace family for the
obstacle channel. This material accompanies Chapter 10 of [elman2014finite].

## Not formalized

* Existence in the energy solution class and the steady and periodic benchmark limits.
* A solution class for the discontinuous hot-wall data, and regularity at reentrant corners.
* The classical-to-weak implication uses compatible $H^2$ velocity and $H^1$ pressure
  representatives and actual componentwise $L^2$ time regularity. Sup-norm regularity gives a
  sufficient time condition. Spatial Sobolev regularity at corners remains a separate geometric
  problem.

* **Section 10.1, Sobolev regularity of the unsteady reference problems.** The prescribed problems
  require boundary regularity at reentrant corners and the obstacle surface.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter10

open Chapter03 Chapter08 Filter MeasureTheory Set TopologicalSpace VectorField
open scoped ENNReal Gradient InnerProductSpace Laplacian Topology

variable {n : ℕ}

/-- **Equation (10.1)** of [elman2014finite], in physical units. The field $a$
represents the time derivative and is linked to the velocity in the solution predicate. -/
def equation_10_1 (Ω : Set (FlowSpace n)) (I : Set ℝ) (ρ μ : ℝ)
    (u a f : ℝ → FlowSpace n → FlowSpace n) (p : ℝ → FlowSpace n → ℝ) : Prop :=
  0 < ρ ∧ 0 < μ ∧ ∀ t ∈ I, ∀ x ∈ Ω,
    ρ • (a t x + transportDeriv (u t) (u t) x) - μ • Δ (u t) x + ∇ (p t) x =
      ρ • f t x ∧ EuclideanSpace.div (u t) x = 0

/-- The kinematic viscosity and Reynolds number for physical density and viscosity. -/
def kinematicViscosity_reynolds (ρ μ U L : ℝ) : ℝ × ℝ :=
  (μ / ρ, reynoldsNumber U L (μ / ρ))

/-- Pull back a time-dependent field by $x=Lξ$ and $t=(L/U)s$,
then multiply the result by the supplied amplitude. -/
def rescaleTransientField {F : Type*} [SMul ℝ F] (b L U : ℝ)
    (f : ℝ → FlowSpace n → F) (s : ℝ) : FlowSpace n → F :=
  rescaleField b L (f ((L / U) * s))

/-- The prescribed acceleration in the scaled interior is the time derivative
of the scaled velocity whenever the original time derivative exists. -/
theorem rescaleTransientField_hasDerivAt {U L : ℝ} (hU : U ≠ 0)
    {u a : ℝ → FlowSpace n → FlowSpace n} {s : ℝ} {ξ : FlowSpace n}
    (h : HasDerivAt (fun t => u t (L • ξ)) (a ((L / U) * s) (L • ξ)) ((L / U) * s)) :
    HasDerivAt (fun t => rescaleTransientField U⁻¹ L U u t ξ)
      (rescaleTransientField (L / U ^ 2) L U a s ξ) s := by
  have hclock : HasDerivAt (fun t : ℝ => (L / U) * t) (L / U) s := by
    simpa using (hasDerivAt_id s).const_mul (L / U)
  have hcomp := (h.scomp s hclock).const_smul U⁻¹
  change HasDerivAt (fun t => U⁻¹ • u ((L / U) * t) (L • ξ))
    (U⁻¹ • ((L / U) • a ((L / U) * s) (L • ξ))) s at hcomp
  have hcoef : U⁻¹ * (L / U) = L / U ^ 2 := by field_simp
  simpa only [smul_smul, hcoef, rescaleTransientField, rescaleField,
    Pi.smul_apply] using hcomp

private theorem density_scaled_slice_iff {Ω : Set (FlowSpace n)} {ρ μ : ℝ} (hρ : ρ ≠ 0)
    (u a f : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) :
    (∀ x ∈ Ω,
      ρ • (a x + transportDeriv u u x) - μ • Δ u x + ∇ p x = ρ • f x ∧
        EuclideanSpace.div u x = 0) ↔
      SteadyNavierStokesEquations Ω (μ / ρ) u (ρ⁻¹ • p) (f - a) := by
  have hg (x : FlowSpace n) : ∇ (ρ⁻¹ • p) x = ρ⁻¹ • ∇ p x := by
    simp [gradient, fderiv_const_smul_field]
  have he (x : FlowSpace n) :
      -((μ / ρ) • Δ u x) + transportDeriv u u x + ∇ (ρ⁻¹ • p) x = (f - a) x ↔
        ρ • (a x + transportDeriv u u x) - μ • Δ u x + ∇ p x = ρ • f x := by
    rw [hg, Pi.sub_apply, ← (smul_right_injective (FlowSpace n) hρ).eq_iff]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hρ, one_smul]
    rw [show ρ * (μ / ρ) = μ by field_simp]
    constructor <;> intro h
    · calc
        _ = (-(μ • Δ u x) + ρ • transportDeriv u u x + ∇ p x) + ρ • a x := by abel
        _ = _ := by rw [h, sub_add_cancel]
    · apply eq_sub_of_add_eq
      calc
        _ = ρ • a x + ρ • transportDeriv u u x - μ • Δ u x + ∇ p x := by abel
        _ = _ := h
  exact ⟨fun h x hx => ⟨(he x).2 (h x hx).1, (h x hx).2⟩,
    fun h x hx => ⟨(he x).1 (h x hx).1, (h x hx).2⟩⟩

/-- **Equation (10.2)** of [elman2014finite]. The physical momentum and divergence
equations are equivalent to the dimensionless equations with inverse Reynolds
viscosity. The scaled acceleration is the derivative with respect to
dimensionless time by `rescaleTransientField_hasDerivAt`. -/
theorem equation_10_2 (Ω : Opens (FlowSpace n)) (I : Set ℝ) {ρ μ U L : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hU : 0 < U) (hL : 0 < L)
    {u a f : ℝ → FlowSpace n → FlowSpace n} {p : ℝ → FlowSpace n → ℝ}
    (hu : ∀ t ∈ I, ContDiffOn ℝ 2 (u t) (Ω : Set (FlowSpace n))) :
    equation_10_1 Ω I ρ μ u a f p ↔
      ∀ s : ℝ, (L / U) * s ∈ I →
        DimensionlessFlowEquations (dimensionlessDomain L Ω)
          (kinematicViscosity_reynolds ρ μ U L).2⁻¹ 1
          (rescaleTransientField U⁻¹ L U u s)
          (rescaleTransientField (ρ * U ^ 2)⁻¹ L U p s)
          (rescaleTransientField (L / U ^ 2) L U f s -
            rescaleTransientField (L / U ^ 2) L U a s) := by
  have hν : 0 < μ / ρ := div_pos hμ hρ
  have hs (s : ℝ) (ht : (L / U) * s ∈ I) :
      SteadyNavierStokesEquations Ω (μ / ρ) (u ((L / U) * s))
        (ρ⁻¹ • p ((L / U) * s)) (f ((L / U) * s) - a ((L / U) * s)) ↔
      DimensionlessFlowEquations (dimensionlessDomain L Ω)
        (kinematicViscosity_reynolds ρ μ U L).2⁻¹ 1
        (rescaleTransientField U⁻¹ L U u s)
        (rescaleTransientField (ρ * U ^ 2)⁻¹ L U p s)
        (rescaleTransientField (L / U ^ 2) L U f s -
          rescaleTransientField (L / U ^ 2) L U a s) := by
    have h := equation_8_3 Ω hν hU hL (f := f ((L / U) * s) - a ((L / U) * s))
      (p := ρ⁻¹ • p ((L / U) * s)) (hu _ ht)
    have hp' : rescaleField (U ^ 2)⁻¹ L (ρ⁻¹ • p ((L / U) * s)) =
        rescaleTransientField (ρ * U ^ 2)⁻¹ L U p s := by
      funext ξ
      simp [rescaleField, rescaleTransientField]
      ring
    have hf' : rescaleField (L / U ^ 2) L (f ((L / U) * s) - a ((L / U) * s)) =
        rescaleTransientField (L / U ^ 2) L U f s -
          rescaleTransientField (L / U ^ 2) L U a s := by
      funext ξ
      simp [rescaleTransientField, rescaleField, smul_sub]
    rw [hp', hf'] at h
    exact h
  constructor
  · intro h s hsI
    exact (hs s hsI).mp ((density_scaled_slice_iff hρ.ne' _ _ _ _).mp (h.2.2 _ hsI))
  · intro h
    refine ⟨hρ, hμ, fun t ht => ?_⟩
    let s := (L / U)⁻¹ * t
    have he : (L / U) * s = t := by
      rw [show s = (L / U)⁻¹ * t from rfl, ← mul_assoc,
        mul_inv_cancel₀ (div_ne_zero hL.ne' hU.ne'), one_mul]
    have hsI : (L / U) * s ∈ I := he.symm ▸ ht
    apply (density_scaled_slice_iff hρ.ne' _ _ _ _).mpr
    simpa only [he] using (hs s hsI).mpr (h s hsI)

/-- **Equation (10.3)** of [elman2014finite]. The initial state is at rest on
the closure, including the boundary. -/
def equation_10_3 (Ω : Set (FlowSpace n)) (u : ℝ → FlowSpace n → FlowSpace n) : Prop :=
  EqOn (u 0) 0 (closure Ω)

/-- **Equation (10.4)** of [elman2014finite]. The spatial traces satisfy the
essential datum and zero natural traction for every positive time up to (	au).
The traction uses a continuously extended derivative of the interior velocity. -/
def equation_10_4 {Ω : Opens (FlowSpace n)} (S : StokesSurface Ω)
    (ΓN : Set (FlowSpace n)) (ν τ : ℝ)
    (g u : ℝ → FlowSpace n → FlowSpace n) (p : ℝ → FlowSpace n → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 τ, (u t =ᵐ[S.σ.restrict ΓNᶜ] g t) ∧
    ∃ D : FlowSpace n → FlowSpace n →L[ℝ] FlowSpace n,
      ContinuousOn D (closure (Ω : Set (FlowSpace n))) ∧
      EqOn D (fderiv ℝ (u t)) (Ω : Set (FlowSpace n)) ∧
      ∀ᵐ x ∂S.σ.restrict ΓN, ν • D x (S.ν x) - p t x • S.ν x = 0

/-- A classical solution after dividing momentum and pressure by density.
On each time slice the effective body force is (f-u_t). -/
structure IsClassicalUnsteadyNavierStokes {Ω : Opens (FlowSpace n)} (S : StokesSurface Ω)
    (ΓN : Set (FlowSpace n)) (ν τ : ℝ)
    (g u a f : ℝ → FlowSpace n → FlowSpace n) (p : ℝ → FlowSpace n → ℝ) : Prop where
  /-- The integration interval has positive length. -/
  finalTime_pos : 0 < τ
  /-- The velocity starts at rest. -/
  initial : equation_10_3 (Ω : Set (FlowSpace n)) u
  /-- The pointwise temporal trajectory is continuous through the initial time. -/
  time_continuous : ∀ x ∈ closure (Ω : Set (FlowSpace n)),
    ContinuousOn (fun t => u t x) (Icc 0 τ)
  /-- The supplied acceleration is the one-sided time derivative at the final time
  and the usual derivative at an interior time. -/
  time_derivative : ∀ t ∈ Ioc 0 τ, ∀ x ∈ (Ω : Set (FlowSpace n)),
    HasDerivWithinAt (fun s => u s x) (a t x) (Icc 0 τ) t
  /-- The trace-linked spatial equations with the acceleration moved to the load. -/
  slices : ∀ t ∈ Ioc 0 τ,
    IsSteadyNavierStokes S ΓN ν (g t) (u t) (p t) (fun x => f t x - a t x)

/-- The trace-linked classical solution satisfies the mixed boundary equations. -/
theorem IsClassicalUnsteadyNavierStokes.boundary {Ω : Opens (FlowSpace n)}
    {S : StokesSurface Ω} {ΓN : Set (FlowSpace n)} {ν τ : ℝ}
    {g u a f : ℝ → FlowSpace n → FlowSpace n} {p : ℝ → FlowSpace n → ℝ}
    (h : IsClassicalUnsteadyNavierStokes S ΓN ν τ g u a f p) :
    equation_10_4 S ΓN ν τ g u p :=
  fun t ht => ⟨(h.slices t ht).essential, (h.slices t ht).natural⟩

/-- The classical time slices satisfy the interior momentum equation in
density-scaled variables, with (
ho=1) and (mu=
u). -/
theorem IsClassicalUnsteadyNavierStokes.equations {Ω : Opens (FlowSpace n)}
    {S : StokesSurface Ω} {ΓN : Set (FlowSpace n)} {ν τ : ℝ}
    {g u a f : ℝ → FlowSpace n → FlowSpace n} {p : ℝ → FlowSpace n → ℝ}
    (h : IsClassicalUnsteadyNavierStokes S ΓN ν τ g u a f p) :
    equation_10_1 (Ω : Set (FlowSpace n)) (Ioc 0 τ) 1 ν u a f p := by
  refine ⟨zero_lt_one, (h.slices τ ⟨h.finalTime_pos, le_rfl⟩).viscosity_pos, ?_⟩
  intro t ht x hx
  obtain ⟨hm, hd⟩ := (h.slices t ht).equations x hx
  refine ⟨?_, hd⟩
  simp only [one_smul]
  rw [show a t x + transportDeriv (u t) (u t) x - ν • Δ (u t) x + ∇ (p t) x =
    (-(ν • Δ (u t) x) + transportDeriv (u t) (u t) x + ∇ (p t) x) + a t x by abel]
  rw [hm, sub_add_cancel]

/-- At each time two pressures for the same velocity, acceleration and forcing
differ by a spatial constant. A natural boundary part fixes that constant. -/
theorem pressure_gauge {Ω : Opens (FlowSpace n)}
    {S : StokesSurface Ω} {ΓN : Set (FlowSpace n)} {ν τ : ℝ}
    {g u a f : ℝ → FlowSpace n → FlowSpace n}
    {p q : ℝ → FlowSpace n → ℝ}
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (h : IsClassicalUnsteadyNavierStokes S ΓN ν τ g u a f p)
    (hq : IsClassicalUnsteadyNavierStokes S ΓN ν τ g u a f q) {t : ℝ} (ht : t ∈ Ioc 0 τ) :
    (∃ c : ℝ, EqOn (q t) (fun x => p t x + c) (closure (Ω : Set (FlowSpace n)))) ∧
      (ΓN.Nonempty → EqOn (q t) (p t) (closure (Ω : Set (FlowSpace n)))) :=
  ⟨(h.slices t ht).pressure_eq_add_const hΩ (hq.slices t ht),
    fun hN => (h.slices t ht).pressure_eq_of_natural_nonempty hN hΩ (hq.slices t ht)⟩

/-- At every time in the all-essential problem, one may add a spatial constant
to the pressure. The constant can vary with time. -/
theorem IsClassicalUnsteadyNavierStokes.add_pressure_gauge {Ω : Opens (FlowSpace n)}
    {S : StokesSurface Ω} {ν τ : ℝ} {g u a f : ℝ → FlowSpace n → FlowSpace n}
    {p : ℝ → FlowSpace n → ℝ}
    (h : IsClassicalUnsteadyNavierStokes S ∅ ν τ g u a f p) (c : ℝ → ℝ) :
    IsClassicalUnsteadyNavierStokes S ∅ ν τ g u a f (fun t x => p t x + c t) :=
  ⟨h.finalTime_pos, h.initial, h.time_continuous, h.time_derivative,
    fun t ht => steadyNavierStokes_add_pressure_const (c t) (h.slices t ht)⟩

/-- For Gauss–Green boundary data, an all-essential classical solution has
zero total flux in its imposed boundary data at every positive time. -/
theorem IsClassicalUnsteadyNavierStokes.allEssential_flux {Ω : Opens (FlowSpace n)}
    (B : BoundaryData Ω) {ν τ : ℝ} {g u a f : ℝ → FlowSpace n → FlowSpace n}
    {p : ℝ → FlowSpace n → ℝ}
    (h : IsClassicalUnsteadyNavierStokes (StokesSurface.ofBoundaryData B) ∅ ν τ g u a f p)
    {t : ℝ} (ht : t ∈ Ioc 0 τ) :
    (∫ x, ⟪g t x, B.ν x⟫_ℝ ∂B.σ) = 0 := by
  have hslice := h.slices t ht
  obtain ⟨D, hDc, hDu, _⟩ := hslice.natural
  have hreg : ContDiffOnClosure ℝ 1 (u t) (Ω : Set (FlowSpace n)) := by
    exact contDiffOnClosure_one_iff.mpr
      ⟨hslice.velocity_regular.of_le (by decide),
        ⟨u t, hslice.velocity_continuous, fun _ _ => rfl⟩, D, hDc, hDu⟩
  have he : u t =ᵐ[B.σ] g t := by
    simpa [StokesSurface.ofBoundaryData] using hslice.essential
  calc
    _ = ∫ x, ⟪u t x, B.ν x⟫_ℝ ∂B.σ :=
      integral_congr_ae (he.symm.mono fun x hx => congrArg (fun z => ⟪z, B.ν x⟫_ℝ) hx)
    _ = ∫ x in (Ω : Set (FlowSpace n)), EuclideanSpace.div (u t) x :=
      (B.integral_div_eq (u t) hslice.velocity_continuous hreg).symm
    _ = 0 := by
      rw [setIntegral_congr_fun Ω.isOpen.measurableSet (fun x hx => (hslice.equations x hx).2),
        integral_zero]

/-- The $i$-th component of a Sobolev velocity as a spatial $L^2$ class. -/
def velocityL2Component (Ω : Opens (FlowSpace n)) (i : Fin n) :
    StokesVelocity Ω →L[ℝ] StokesPressure Ω :=
  (SobolevMultiIndex.fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume).comp
    (PiLp.proj 2 (fun _ : Fin n => SobolevEuclidean n 1 2 Ω) i)

/-- The time-differentiable version of the spatial weak equations (10.9)–(10.10).
The acceleration is an $L^2$ derivative. Moving its volume pairing to the
right gives the Chapter 8 weak equations with effective force (f-u_t). -/
structure IsTimeDifferentiableWeakNavierStokes (Ω : Opens (FlowSpace n))
    (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (ν τ : ℝ) (g : ℝ → StokesBoundaryValues σD) (u : ℝ → StokesVelocity Ω)
    (a f : ℝ → Fin n → StokesPressure Ω) (p : ℝ → StokesPressure Ω) : Prop where
  /-- The integration interval has positive length. -/
  finalTime_pos : 0 < τ
  /-- The kinematic viscosity is positive. -/
  viscosity_pos : 0 < ν
  /-- Each component starts at rest in $L^2$. -/
  initial : ∀ i, velocityL2Component Ω i (u 0) = 0
  /-- Each component is continuous in $L^2$ on the integration interval. -/
  time_continuous : ∀ i, ContinuousOn (fun s => velocityL2Component Ω i (u s)) (Icc 0 τ)
  /-- The supplied acceleration is the temporal derivative of each $L^2$ component. -/
  time_derivative : ∀ t ∈ Ioo 0 τ, ∀ i,
    HasDerivAt (fun s => velocityL2Component Ω i (u s)) (a t i) t
  /-- The spatial weak equations use the body force minus the acceleration. -/
  slices : ∀ t ∈ Ioo 0 τ,
    IsWeakNavierStokes Ω E traceD (g t) ν (f t - a t) (u t) (p t)

/-- The unsteady weak velocity is weakly divergence-free at each interior time. -/
theorem IsTimeDifferentiableWeakNavierStokes.divergence_eq_zero {Ω : Opens (FlowSpace n)}
    {E : NavierStokesL4Embedding Ω} {σD : Measure (FlowSpace n)}
    {traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD} {ν τ : ℝ}
    {g : ℝ → StokesBoundaryValues σD} {u : ℝ → StokesVelocity Ω}
    {a f : ℝ → Fin n → StokesPressure Ω} {p : ℝ → StokesPressure Ω}
    (h : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g u a f p)
    {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    stokesDivergence Ω (u t) = 0 :=
  (navierStokes_continuity_iff Ω (u t)).mp (h.slices t ht).2.2


/-- The time and volume terms in the weak equation use the same spatial (L^2) pairing. -/
theorem IsTimeDifferentiableWeakNavierStokes.momentum
    {Ω : Opens (FlowSpace n)} {E : NavierStokesL4Embedding Ω} {σD : Measure (FlowSpace n)}
    {traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD} {ν τ : ℝ}
    {g : ℝ → StokesBoundaryValues σD} {u : ℝ → StokesVelocity Ω}
    {a f : ℝ → Fin n → StokesPressure Ω} {p : ℝ → StokesPressure Ω}
    (h : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g u a f p)
    {t : ℝ} (ht : t ∈ Ioo 0 τ) (v : homogeneousVelocitySpace Ω traceD) :
    navierStokesLoad Ω (a t) v + ν * stokesVelocityForm Ω (u t) v +
      navierStokesConvection Ω E (u t) (u t) v - stokesPressureForm Ω (p t) v =
        navierStokesLoad Ω (f t) v := by
  have he : navierStokesLoad Ω (f t - a t) v =
      navierStokesLoad Ω (f t) v - navierStokesLoad Ω (a t) v := by
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply, Pi.sub_apply,
      Elliptic.load_apply_inner, inner_sub_left, Finset.sum_sub_distrib]
  have hv := (h.slices t ht).2.1 v
  rw [he] at hv
  linarith

section UnsteadyStrongToWeak

open SobolevMultiIndex
open scoped NNReal ElmanSilvesterWathen.Chapter08

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
private instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩

variable (Ω : Opens (FlowSpace n))
local notation "μ[" Ω "]" => volume.restrict (Ω : Set (FlowSpace n))

private abbrev velocityH2Partial (u : SobolevEuclidean n 2 2 Ω) (j : Fin n) :
    SobolevEuclidean n 1 2 Ω :=
  partialDerivL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 Ω volume j u

private def velocityH2TransportProduct (E : NavierStokesL4Embedding Ω)
    (w : StokesVelocity Ω) (u : Fin n → SobolevEuclidean n 2 2 Ω) (i j : Fin n) :
    StokesPressure Ω :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ[Ω] 4 4 2 (E.toL4 (w j))
    (E.toL4 (velocityH2Partial Ω (u i) j))

/-- The componentwise $L^2$ convection of an $H^2$ transported velocity.
Both factors are in $L^4$ through the same $H^1$ embedding as the weak form. -/
def navierStokesH2Transport (E : NavierStokesL4Embedding Ω)
    (w : StokesVelocity Ω) (u : Fin n → SobolevEuclidean n 2 2 Ω) :
    Fin n → StokesPressure Ω :=
  fun i => ∑ j, velocityH2TransportProduct Ω E w u i j

private theorem velocityH2TransportProduct_ae_eq (E : NavierStokesL4Embedding Ω)
    (w : StokesVelocity Ω) (u : Fin n → SobolevEuclidean n 2 2 Ω) (i j : Fin n) :
    (velocityH2TransportProduct Ω E w u i j : FlowSpace n → ℝ) =ᵐ[μ[Ω]]
      fun x => fn (w j) x * weakDeriv (stokesVelocityOfH2 Ω u i) (MultiIndexLE.single j) x := by
  let v := velocityH2Partial Ω (u i) j
  have hd : fn v = (weakDeriv (stokesVelocityOfH2 Ω u i) (MultiIndexLE.single j) :
      FlowSpace n → ℝ) := by
    dsimp only [v, velocityH2Partial]
    rw [partialDerivL_apply, fn_partialDeriv]
    exact congrArg (fun z : StokesPressure Ω => (z : FlowSpace n → ℝ))
      (weakDeriv_toLowerOrderL_single j (u i)).symm
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (E.toL4 (w j)) (E.toL4 v), E.ae_eq (w j), E.ae_eq v] with x hprod hw hu
  change velocityH2TransportProduct Ω E w u i j x = E.toL4 (w j) x * E.toL4 v x at hprod
  rw [hprod, hw, hu, hd]

/-- The $L^2$ transport load is the same as the Chapter 8 trilinear form. -/
theorem navierStokesH2Transport_load (E : NavierStokesL4Embedding Ω)
    (w v : StokesVelocity Ω) (u : Fin n → SobolevEuclidean n 2 2 Ω) :
    navierStokesLoad Ω (navierStokesH2Transport Ω E w u) v =
      navierStokesConvection Ω E w (stokesVelocityOfH2 Ω u) v := by
  rw [navierStokesConvection_apply]
  simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply]
  change (∑ i, Elliptic.load Ω (navierStokesH2Transport Ω E w u i) (v i)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [navierStokesH2Transport, Elliptic.load_apply_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae ((velocityH2TransportProduct_ae_eq Ω E w u i j).mono
    fun x hx => congrArg (· * fn (v i) x) hx)

set_option maxHeartbeats 1200000 in
-- The right-hand side combines the volume force and the mixed-boundary trace load.
/-- The strong momentum equations in spatial $L^2$ imply the mixed weak
unsteady equations at a time slice. The effective volume load is force
minus acceleration, with the physical traction added on the natural part. -/
theorem unsteadyNavierStokesStrongSliceImpliesWeak {B : BoundaryData Ω} (T : B.TraceFamily)
    {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD) (E : NavierStokesL4Embedding Ω)
    (ν : ℝ) (u : Fin n → SobolevEuclidean n 2 2 Ω) (p : SobolevEuclidean n 1 2 Ω)
    (acc f : Fin n → StokesPressure Ω)
    {w : StokesBoundaryValues (B.σ.restrict ΓD)} {s : StokesBoundaryValues (B.σ.restrict ΓDᶜ)}
    (hm : ∀ i, acc i + navierStokesH2Transport Ω E (stokesVelocityOfH2 Ω u) u i +
      (ν • (-sobolevLaplacianL Ω (u i)) + weakDeriv p (MultiIndexLE.single i)) = f i)
    (hdiv : stokesDivergence Ω (stokesVelocityOfH2 Ω u) = 0)
    (hw : stokesBoundaryTrace Ω T ΓD (stokesVelocityOfH2 Ω u) = w)
    (hs : ∀ i, (stokesViscousTractionOfH2 Ω T ν u p i : FlowSpace n → ℝ)
      =ᵐ[B.σ.restrict ΓDᶜ] s i) :
    IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω T ΓD) w ν
      (navierStokesLoad Ω (f - acc) + stokesWeakLoad Ω (stokesBoundaryTrace Ω T ΓDᶜ) s)
      (stokesVelocityOfH2 Ω u) (weakDeriv p 0) := by
  refine ⟨hw, ?_, (navierStokes_continuity_iff Ω (stokesVelocityOfH2 Ω u)).2 hdiv⟩
  intro v
  let V : StokesVelocity Ω := v
  let c := navierStokesH2Transport Ω E (stokesVelocityOfH2 Ω u) u
  let F := stokesWeakLoad Ω (stokesBoundaryTrace Ω T ΓDᶜ) s
  have hgreen := stokesViscousMomentumGreen Ω T hΓD ν u p hs v
  have hload : (∑ i, Elliptic.load Ω
      (ν • (-sobolevLaplacianL Ω (u i)) + weakDeriv p (MultiIndexLE.single i)) (V i)) =
      navierStokesLoad Ω (f - acc) V - navierStokesLoad Ω c V := by
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply]
    change _ = (∑ i, Elliptic.load Ω ((f - acc) i) (V i)) -
      ∑ i, Elliptic.load Ω (c i) (V i)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Elliptic.load_sub]
    apply congrArg (fun q : StokesPressure Ω => Elliptic.load Ω q (V i))
    change _ = f i - acc i - c i
    dsimp only [c]
    rw [← hm i]
    abel
  have hconv : navierStokesLoad Ω c V =
      navierStokesConvection Ω E (stokesVelocityOfH2 Ω u) (stokesVelocityOfH2 Ω u) V :=
    navierStokesH2Transport_load Ω E _ V u
  rw [hload, hconv] at hgreen
  change ν * stokesVelocityForm Ω (stokesVelocityOfH2 Ω u) V +
    navierStokesConvection Ω E (stokesVelocityOfH2 Ω u) (stokesVelocityOfH2 Ω u) V -
    stokesPressureForm Ω (weakDeriv p 0) V = navierStokesLoad Ω (f - acc) V + F V
  linarith only [hgreen]

set_option maxHeartbeats 1200000 in
-- Identify the coordinate weak derivatives and the $L^2$ products simultaneously.
/-- On a classically differentiable velocity representative, the $L^2$
transport is represented by the classical convective derivative. -/
theorem navierStokesH2Transport_ae_eq_classical (E : NavierStokesL4Embedding Ω)
    {z u : FlowSpace n → FlowSpace n} {Z : StokesVelocity Ω}
    {U : Fin n → SobolevEuclidean n 2 2 Ω}
    (hu : ContDiffOn ℝ 1 u (Ω : Set (FlowSpace n)))
    (hZ : ∀ j, fn (Z j) =ᵐ[μ[Ω]] fun x => z x j)
    (hU : ∀ i, fn (U i) =ᵐ[μ[Ω]] fun x => u x i) (i : Fin n) :
    (navierStokesH2Transport Ω E Z U i : FlowSpace n → ℝ) =ᵐ[μ[Ω]]
      fun x => transportDeriv z u x i := by
  let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hderiv (j : Fin n) :=
    Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
      (proj.contDiff.comp_contDiffOn hu) (U := stokesVelocityOfH2 Ω U i) (hU i) j
  change (↑(∑ j, velocityH2TransportProduct Ω E Z U i j) : FlowSpace n → ℝ) =ᵐ[μ[Ω]] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => velocityH2TransportProduct Ω E Z U i j,
    ae_all_iff.2 (velocityH2TransportProduct_ae_eq Ω E Z U i), ae_all_iff.2 hderiv,
    ae_all_iff.2 hZ, ae_restrict_mem Ω.isOpen.measurableSet] with x hsum hprod hd hz hx
  rw [hsum, Finset.sum_apply, transportDeriv_component]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hprod j, hz j, hd j]
  have hcoord := (proj.hasFDerivAt.comp x
    ((hu.differentiableOn (by decide)).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt).fderiv
  change fderiv ℝ (proj ∘ u) x = _ at hcoord
  rw [hcoord]
  rfl

set_option maxHeartbeats 1400000 in
-- Match the scalar normal traces with the component projections of the extended differential.
/-- The mixed classical natural condition gives zero viscous traction on the
natural part. The Sobolev trace is identified using the same continuous
extension as in the classical boundary condition. -/
theorem unsteadyViscousTraction_zero_of_classical {B : BoundaryData Ω} (T : B.TraceFamily)
    {ΓN : Set (FlowSpace n)} {ν : ℝ} {g u f : FlowSpace n → FlowSpace n}
    {p : FlowSpace n → ℝ} (h : IsSteadyNavierStokes (StokesSurface.ofBoundaryData B) ΓN
      ν g u p f)
    (U : Fin n → SobolevEuclidean n 2 2 Ω) (P : SobolevEuclidean n 1 2 Ω)
    (hU : ∀ i, fn (U i) =ᵐ[μ[Ω]] fun x => u x i)
    (hP : fn P =ᵐ[μ[Ω]] p) (i : Fin n) :
    (stokesViscousTractionOfH2 Ω T ν U P i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓN]
      (0 : FlowSpace n → ℝ) := by
  obtain ⟨D, hD, hDu, hzero⟩ := h.natural
  let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hreg : ContDiffOn ℝ 1 (fun x => u x i) (Ω : Set (FlowSpace n)) :=
    proj.contDiff.comp_contDiffOn (h.velocity_regular.of_le (by decide))
  have hD' : ContinuousOn (fun x => proj.comp (D x)) (closure (Ω : Set (FlowSpace n))) :=
    (ContinuousLinearMap.compL ℝ (FlowSpace n) (FlowSpace n) ℝ
      proj).continuous.comp_continuousOn hD
  have hDu' : EqOn (fun x => proj.comp (D x)) (fderiv ℝ (fun x => u x i)) (Ω : Set (FlowSpace
    n)) := by
    intro x hx
    change proj.comp (D x) = fderiv ℝ (proj ∘ u) x
    rw [hDu hx]
    exact (proj.hasFDerivAt.comp x ((h.velocity_regular.differentiableOn (by
      decide)).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt).fderiv.symm
  have hn := Chapter01.poissonNormalTrace_ae_eq T hreg (hU i) hD' hDu'
  have hp := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top P p hP h.pressure_continuous
  filter_upwards [ae_mono Measure.restrict_le_self (stokesViscousTractionOfH2_ae_eq Ω T ν U P i),
    ae_mono Measure.restrict_le_self hn, ae_mono Measure.restrict_le_self hp, hzero]
    with x hx hn' hp' hz
  rw [hx, hn', hp']
  have hzi := congrArg (fun y : FlowSpace n => y i) hz
  change ν * (D x (B.ν x)) i - p x * B.ν x i = 0 at hzi
  change ν * (D x (B.ν x)) i - B.ν x i * p x = 0
  rwa [mul_comm (B.ν x i)]

set_option maxHeartbeats 2000000 in
-- The momentum relation is obtained by taking representatives of each $L^2$ term.
/-- A classical momentum slice with specified $H^2$ and $H^1$
representatives gives the unsteady weak slice, with force minus acceleration.
The natural traction vanishes with the same viscosity as in the PDE. -/
theorem classicalUnsteadySlice_implies_weak {B : BoundaryData Ω} (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω)
    {ΓN : Set (FlowSpace n)} {ν : ℝ} {g u f acc : FlowSpace n → FlowSpace n}
    {p : FlowSpace n → ℝ}
    (h : IsSteadyNavierStokes (StokesSurface.ofBoundaryData B) ΓN ν g u p (fun x => f x - acc x))
    (U : Fin n → SobolevEuclidean n 2 2 Ω) (P : SobolevEuclidean n 1 2 Ω)
    (A F : Fin n → StokesPressure Ω)
    (W : StokesBoundaryValues (B.σ.restrict ΓNᶜ))
    (hU : ∀ i, fn (U i) =ᵐ[μ[Ω]] fun x => u x i)
    (hP : fn P =ᵐ[μ[Ω]] p)
    (hA : ∀ i, (A i : FlowSpace n → ℝ) =ᵐ[μ[Ω]] fun x => acc x i)
    (hF : ∀ i, (F i : FlowSpace n → ℝ) =ᵐ[μ[Ω]] fun x => f x i)
    (hW : ∀ i, (W i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓNᶜ] fun x => g x i) :
    IsWeakNavierStokes Ω E (stokesBoundaryTrace Ω T ΓNᶜ) W ν (F - A)
      (stokesVelocityOfH2 Ω U) (weakDeriv P 0) := by
  have hu₁ := h.velocity_regular.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  let V := stokesVelocityOfH2 Ω U
  have hV (i : Fin n) : fn (V i) =ᵐ[μ[Ω]] (fun x => u x i) := hU i
  have hdiv := stokesClassicalDivergence Ω hu₁ (fun x hx => (h.equations x hx).2) hV
  have hw : stokesBoundaryTrace Ω T ΓNᶜ V = W := by
    apply PiLp.ext
    intro i
    rw [stokesBoundaryTrace_apply]
    have hreg := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      h.velocity_continuous
    have htrace : (T.traceL 2 ENNReal.ofNat_ne_top (V i) : FlowSpace n → ℝ)
        =ᵐ[B.σ.restrict ΓNᶜ] fun x => u x i :=
      ae_mono Measure.restrict_le_self
        (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (V i) _ (hV i) hreg)
    have hg : (fun x => u x i) =ᵐ[B.σ.restrict ΓNᶜ] fun x => g x i :=
      h.essential.mono fun _ hx => congrArg (fun z : FlowSpace n => z i) hx
    exact Lp.ext ((Chapter01.poissonBoundaryTrace_ae_eq T ΓNᶜ (V i)).trans
      (htrace.trans (hg.trans (hW i).symm)))
  have hs (i : Fin n) : (stokesViscousTractionOfH2 Ω T ν U P i : FlowSpace n → ℝ)
      =ᵐ[B.σ.restrict (ΓNᶜ)ᶜ] (0 : StokesBoundaryValues (B.σ.restrict (ΓNᶜ)ᶜ)) i := by
    have hzero := unsteadyViscousTraction_zero_of_classical Ω T h U P hU hP i
    have hzero' : (stokesViscousTractionOfH2 Ω T ν U P i : FlowSpace n → ℝ)
        =ᵐ[B.σ.restrict (ΓNᶜ)ᶜ] (0 : FlowSpace n → ℝ) := by
      simpa only [compl_compl] using hzero
    exact hzero'.trans (Lp.coeFn_zero ℝ 2 _).symm
  let C := navierStokesH2Transport Ω E V U
  have hm (i : Fin n) :
      A i + C i + (ν • (-sobolevLaplacianL Ω (U i)) + weakDeriv P (MultiIndexLE.single i)) = F i
        := by
    let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
    let Δi := sobolevLaplacianL Ω (U i)
    let pi := weakDeriv P (MultiIndexLE.single i)
    have hLap := Chapter01.poissonLaplacian_ae_eq
      (proj.contDiff.comp_contDiffOn h.velocity_regular) (hU i)
    have hCP := navierStokesH2Transport_ae_eq_classical Ω E hu₁ hV hU i
    have hgrad := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω h.pressure_regular hP i
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (A i + C i) (ν • (-Δi) + pi), Lp.coeFn_add (A i) (C i),
      Lp.coeFn_add (ν • (-Δi)) pi, Lp.coeFn_smul ν (-Δi), Lp.coeFn_neg Δi,
      hA i, hCP, hLap, hgrad, hF i, ae_restrict_mem Ω.isOpen.measurableSet]
      with x h₁ h₂ h₃ h₄ h₅ ha hc hΔ hp hf hx
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.add_apply, Pi.add_apply, h₄, Pi.smul_apply, smul_eq_mul,
      h₅, Pi.neg_apply, ha, hc, hΔ, hp, hf, ← EuclideanSpace.gradient_apply]
    change acc x i + transportDeriv u u x i + (ν * (-Δ (proj ∘ u) x) + gradient p x i) = f x i
    rw [(h.velocity_regular.contDiffAt (Ω.isOpen.mem_nhds hx)).laplacian_CLM_comp_left (l :=
      proj)]
    have hxi := congrArg (fun z : FlowSpace n => z i) (h.equations x hx).1
    change -(ν * (Δ u x) i) + transportDeriv u u x i + gradient p x i = f x i - acc x i at hxi
    change acc x i + transportDeriv u u x i + (ν * (-(Δ u x) i) + gradient p x i) = f x i
    linarith only [hxi]
  simpa only [IsWeakNavierStokes, stokesWeakLoad_zero, add_zero] using
    unsteadyNavierStokesStrongSliceImpliesWeak Ω T h.natural_measurable.compl E ν U P A F
      hm hdiv hw hs

set_option maxHeartbeats 1800000 in
-- The time-slice witnesses live in different Sobolev orders and in the two trace spaces.
/-- **Equations (10.1), (10.3)–(10.4), and (10.9)–(10.10)** of [elman2014finite].
The density-scaled classical solution gives the time-differentiable weak
solution for componentwise $H^2$ velocity and $H^1$ pressure representatives.
The acceleration represents the classical time derivative and is required to
be the actual derivative of the $L^2$ velocity curve at interior times. -/
theorem classicalUnsteady_implies_weak {B : BoundaryData Ω} (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω)
    {ΓN : Set (FlowSpace n)} {ν τ : ℝ} {g u acc f : ℝ → FlowSpace n → FlowSpace n}
    {p : ℝ → FlowSpace n → ℝ}
    (h : IsClassicalUnsteadyNavierStokes (StokesSurface.ofBoundaryData B) ΓN ν τ g u acc f p)
    (U : ℝ → Fin n → SobolevEuclidean n 2 2 Ω) (P : ℝ → SobolevEuclidean n 1 2 Ω)
    (A F : ℝ → Fin n → StokesPressure Ω) (W : ℝ → StokesBoundaryValues (B.σ.restrict ΓNᶜ))
    (hU : ∀ t ∈ Icc 0 τ, ∀ i, fn (U t i) =ᵐ[μ[Ω]] fun x => u t x i)
    (hP : ∀ t ∈ Ioo 0 τ, fn (P t) =ᵐ[μ[Ω]] p t)
    (hA : ∀ t ∈ Ioo 0 τ, ∀ i, (A t i : FlowSpace n → ℝ) =ᵐ[μ[Ω]] fun x => acc t x i)
    (hF : ∀ t ∈ Ioo 0 τ, ∀ i, (F t i : FlowSpace n → ℝ) =ᵐ[μ[Ω]] fun x => f t x i)
    (hW : ∀ t ∈ Ioo 0 τ, ∀ i,
      (W t i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓNᶜ] fun x => g t x i)
    (hcont : ∀ i, ContinuousOn (fun s => velocityL2Component Ω i (stokesVelocityOfH2 Ω (U s)))
      (Icc 0 τ))
    (hderiv : ∀ t ∈ Ioo 0 τ, ∀ i,
      HasDerivAt (fun s => velocityL2Component Ω i (stokesVelocityOfH2 Ω (U s))) (A t i) t) :
    IsTimeDifferentiableWeakNavierStokes Ω E (stokesBoundaryTrace Ω T ΓNᶜ) ν τ W
      (fun t => stokesVelocityOfH2 Ω (U t)) A F (fun t => weakDeriv (P t) 0) := by
  refine ⟨h.finalTime_pos, (h.slices τ ⟨h.finalTime_pos, le_rfl⟩).viscosity_pos,
    ?_, hcont, hderiv, ?_⟩
  · intro i
    have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, h.finalTime_pos.le⟩
    apply Lp.ext
    change fn (U 0 i) =ᵐ[μ[Ω]] ((0 : StokesPressure Ω) : FlowSpace n → ℝ)
    filter_upwards [hU 0 h0 i, ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_zero ℝ 2 μ[Ω]] with x hu hx hz
    rw [hu, h.initial (subset_closure hx), hz]
    rfl
  · intro t ht
    exact classicalUnsteadySlice_implies_weak Ω T E (h.slices t ⟨ht.1, ht.2.le⟩)
      (U t) (P t) (A t) (F t) (W t) (hU t ⟨ht.1.le, ht.2.le⟩)
      (hP t ht) (hA t ht) (hF t ht) (hW t ht)

set_option maxHeartbeats 1200000 in
-- The evaluation and finite-measure embeddings have different normed targets.
/-- Uniform-in-space differentiability of bounded continuous component
representatives supplies a genuine $L^2$ time derivative. Pointwise temporal
differentiation identifies that derivative with the supplied acceleration. -/
theorem velocityL2Component_hasDerivAt_of_uniformRepresentative
    [IsFiniteMeasure (μ[Ω])]
    {z : ℝ → StokesVelocity Ω} (i : Fin n)
    {u : ℝ → FlowSpace n → ℝ} {a : FlowSpace n → ℝ}
    {U : ℝ → (BoundedContinuousFunction (FlowSpace n) ℝ)} {dU : BoundedContinuousFunction
      (FlowSpace n) ℝ}
    {A : StokesPressure Ω} {t : ℝ}
    (hvol : ∀ᶠ s in 𝓝 t, fn (z s i) =ᵐ[μ[Ω]] U s)
    (hrep : ∀ᶠ s in 𝓝 t, ∀ x ∈ (Ω : Set (FlowSpace n)), U s x = u s x)
    (hA : (A : FlowSpace n → ℝ) =ᵐ[μ[Ω]] a)
    (hpoint : ∀ x ∈ (Ω : Set (FlowSpace n)), HasDerivAt (fun s => u s x) (a x) t)
    (hU : HasDerivAt U dU t) :
    HasDerivAt (fun s => velocityL2Component Ω i (z s)) A t := by
  let L : (BoundedContinuousFunction (FlowSpace n) ℝ) →L[ℝ] StokesPressure Ω :=
    BoundedContinuousFunction.toLp 2 μ[Ω] ℝ
  have hacc : L dU = A := by
    apply Lp.ext
    refine (BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ[Ω]) (𝕜 := ℝ) dU).trans
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => ?_)
      |>.trans hA.symm
    let ev : (BoundedContinuousFunction (FlowSpace n) ℝ) →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ x
    have heval := ev.hasFDerivAt.comp_hasDerivAt t hU
    have heq : (fun s => u s x) =ᶠ[𝓝 t] (fun s => ev (U s)) :=
      hrep.mono fun s hs => (hs x hx).symm
    exact (heval.congr_of_eventuallyEq heq).unique (hpoint x hx)
  rw [← hacc]
  apply (L.hasFDerivAt.comp_hasDerivAt t hU).congr_of_eventuallyEq
  filter_upwards [hvol] with s hs
  apply Lp.ext
  change fn (z s i) =ᵐ[μ[Ω]] (L (U s) : FlowSpace n → ℝ)
  exact hs.trans (BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ[Ω])
    (𝕜 := ℝ) (U s)).symm

/-- The finite-measure embedding sends sup-norm continuous velocity
representatives to continuous spatial $L^2$ curves, including at endpoints. -/
theorem velocityL2Component_continuousOn_of_uniformRepresentative
    [IsFiniteMeasure (μ[Ω])]
    {z : ℝ → StokesVelocity Ω} (i : Fin n) {J : Set ℝ}
    {U : ℝ → (BoundedContinuousFunction (FlowSpace n) ℝ)}
    (hvol : ∀ s ∈ J, fn (z s i) =ᵐ[μ[Ω]] U s) (hU : ContinuousOn U J) :
    ContinuousOn (fun s => velocityL2Component Ω i (z s)) J := by
  let L : (BoundedContinuousFunction (FlowSpace n) ℝ) →L[ℝ] StokesPressure Ω :=
    BoundedContinuousFunction.toLp 2 μ[Ω] ℝ
  apply (L.continuous.comp_continuousOn hU).congr
  intro s hs
  apply Lp.ext
  change fn (z s i) =ᵐ[μ[Ω]] (L (U s) : FlowSpace n → ℝ)
  exact (hvol s hs).trans (BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ[Ω])
    (𝕜 := ℝ) (U s)).symm

set_option maxHeartbeats 1700000 in
-- The finite-measure component embeddings preserve both endpoint continuity
-- and the derivatives at interior times.
/-- Uniformly regular time curves for the classical components supply the two
$L^2$ time hypotheses of the classical-to-weak theorem. The value of the
derivative is recovered from the pointwise classical derivative. -/
theorem classicalUnsteadyL2_timeRegularity_of_uniform {B : BoundaryData Ω}
    {ΓN : Set (FlowSpace n)} {ν τ : ℝ} {g u acc f : ℝ → FlowSpace n → FlowSpace n}
    {p : ℝ → FlowSpace n → ℝ}
    (h : IsClassicalUnsteadyNavierStokes (StokesSurface.ofBoundaryData B) ΓN ν τ g u acc f p)
    (Z : ℝ → StokesVelocity Ω) (A : ℝ → Fin n → StokesPressure Ω)
    (X : Fin n → ℝ → BoundedContinuousFunction (FlowSpace n) ℝ)
    (hZ : ∀ t ∈ Icc 0 τ, ∀ i, fn (Z t i) =ᵐ[μ[Ω]] fun x => u t x i)
    (hA : ∀ t ∈ Ioo 0 τ, ∀ i, (A t i : FlowSpace n → ℝ) =ᵐ[μ[Ω]] fun x => acc t x i)
    (hX : ∀ t ∈ Icc 0 τ, ∀ i, ∀ x ∈ (Ω : Set (FlowSpace n)), X i t x = u t x i)
    (hXcont : ∀ i, ContinuousOn (X i) (Icc 0 τ))
    (hXderiv : ∀ t ∈ Ioo 0 τ, ∀ i, DifferentiableAt ℝ (X i) t) :
    (∀ i, ContinuousOn (fun t => velocityL2Component Ω i (Z t)) (Icc 0 τ)) ∧
      ∀ t ∈ Ioo 0 τ, ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (Z s)) (A t i) t := by
  let _ : IsFiniteMeasure (μ[Ω]) := B.isFiniteMeasure_volume_restrict
  have hvol (t : ℝ) (ht : t ∈ Icc 0 τ) (i : Fin n) :
      fn (Z t i) =ᵐ[μ[Ω]] X i t :=
    (hZ t ht i).trans ((ae_restrict_mem Ω.isOpen.measurableSet).mono
      fun x hx => (hX t ht i x hx).symm)
  refine ⟨fun i => velocityL2Component_continuousOn_of_uniformRepresentative Ω i
    (fun t ht => hvol t ht i) (hXcont i), ?_⟩
  intro t ht i
  have ht' : Icc 0 τ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  refine velocityL2Component_hasDerivAt_of_uniformRepresentative Ω i
    (U := X i) (z := Z) (u := fun s x => u s x i) (a := fun x => acc t x i)
    ?_ ?_ (hA t ht i) ?_ (hXderiv t ht i).hasDerivAt
  · filter_upwards [ht'] with s hs
    exact hvol s hs i
  · filter_upwards [ht'] with s hs
    exact hX s hs i
  · intro x hx
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      ((h.time_derivative t ⟨ht.1, ht.2.le⟩ x hx).hasDerivAt ht')

end UnsteadyStrongToWeak

/-- The nonimpulsive ramp used for the scalar and vector boundary data. -/
def boundaryRamp (β t : ℝ) : ℝ := 1 - Real.exp (-β * t)

/-- At time zero, the boundary ramp has value zero for every rate $β$. -/
@[simp] theorem boundaryRamp_zero (β : ℝ) : boundaryRamp β 0 = 0 := by
  simp [boundaryRamp]

/-- The temporal derivative of the ramp. -/
theorem hasDerivAt_boundaryRamp (β t : ℝ) :
    HasDerivAt (boundaryRamp β) (β * Real.exp (-β * t)) t := by
  have h := ((hasDerivAt_id t).const_mul (-β)).exp.const_sub 1
  change HasDerivAt (fun x => 1 - Real.exp (-β * x)) (β * Real.exp (-β * t)) t
  simpa [mul_comm] using h

/-- The ramp stays between zero and its limiting value at nonnegative times. -/
theorem boundaryRamp_mem_Ico {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    boundaryRamp β t ∈ Ico (0 : ℝ) 1 := by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) ht))
  · exact sub_lt_self _ (Real.exp_pos _)

/-- For a positive rate the boundary ramp tends to one. -/
theorem boundaryRamp_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (boundaryRamp β) atTop (𝓝 1) := by
  have hβt : Tendsto (fun t : ℝ => -β * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hβ)).mpr tendsto_id
  have h := Real.tendsto_exp_atBot.comp hβt
  change Tendsto (fun t => 1 - Real.exp (-β * t)) atTop (𝓝 1)
  simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- **Equation (10.7)** of [elman2014finite]. Multiply the steady essential
velocity by the ramp of rate five. The natural traction in (10.4) stays zero. -/
def equation_10_7 (w : FlowSpace n → FlowSpace n) (t : ℝ) : FlowSpace n → FlowSpace n :=
  boundaryRamp 5 t • w

/-- At time zero, the ramped boundary lifting vanishes for every spatial field $w$. -/
@[simp] theorem equation_10_7_zero (w : FlowSpace n → FlowSpace n) :
    equation_10_7 w 0 = 0 := by simp [equation_10_7]

/-- The ramped lifting of a steady trace leaves a homogeneous Sobolev remainder. -/
theorem rampedLifting_trace_iff {Ω : Opens (FlowSpace n)} {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) {w : StokesBoundaryValues σD}
    {lift : StokesVelocity Ω} (hlift : traceD lift = w) (β t : ℝ) (v : StokesVelocity Ω) :
    traceD (boundaryRamp β t • lift + v) = boundaryRamp β t • w ↔
      v ∈ homogeneousVelocitySpace Ω traceD := by
  change _ ↔ traceD v = 0
  simp [map_add, map_smul, hlift]

/-- The time derivative of a ramped Sobolev lifting, which contributes to the weak load. -/
theorem hasDerivAt_rampedLifting {Ω : Opens (FlowSpace n)} (lift : StokesVelocity Ω) (β t : ℝ) :
    HasDerivAt (fun s => boundaryRamp β s • lift)
      ((β * Real.exp (-β * t)) • lift) t :=
  (hasDerivAt_boundaryRamp β t).smul_const lift

/-- **Equation (10.5)** of [elman2014finite]. The scalar prototype has a fixed
divergence-free wind, zero forcing, and zero initial value. -/
def equation_10_5 (Ω : Set (FlowSpace n)) (τ ε : ℝ)
    (w : FlowSpace n → FlowSpace n) (u a : ℝ → FlowSpace n → ℝ) : Prop :=
  0 < τ ∧ 0 < ε ∧ (∀ x ∈ Ω, EuclideanSpace.div w x = 0) ∧
    EqOn (u 0) 0 (closure Ω) ∧
    (∀ x ∈ closure Ω, ContinuousOn (fun t => u t x) (Icc 0 τ)) ∧
    ∀ t ∈ Ioc 0 τ, ContDiffOn ℝ 2 (u t) Ω ∧ ∀ x ∈ Ω,
      HasDerivWithinAt (fun s => u s x) (a t x) (Icc 0 τ) t ∧
      a t x - ε * Δ (u t) x + transportDeriv w (u t) x = 0

/-- **Equation (10.6)** of [elman2014finite]. Essential and normal derivative
traces are taken from inside the domain at surface-almost every point. This
formulation permits separate face data at the hot-wall corners. -/
def equation_10_6 {Ω : Opens (FlowSpace n)} (S : StokesSurface Ω)
    (ΓN : Set (FlowSpace n)) (τ : ℝ) (g : FlowSpace n → ℝ) (u : ℝ → FlowSpace n → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 τ,
    (∀ᵐ x ∂S.σ.restrict ΓNᶜ,
      ContinuousWithinAt (u t) (insert x (Ω : Set (FlowSpace n))) x ∧
        u t x = boundaryRamp 5 t * g x) ∧
    ∃ D : FlowSpace n → FlowSpace n →L[ℝ] ℝ,
      EqOn D (fderiv ℝ (u t)) (Ω : Set (FlowSpace n)) ∧
      ∀ᵐ x ∂S.σ.restrict ΓN,
        ContinuousWithinAt D (insert x (Ω : Set (FlowSpace n))) x ∧ D x (S.ν x) = 0

/-- The Courant number for a time step $k$, local wind and positive cell width $h$. -/
def localCourantNumber (k h : ℝ) (w : FlowSpace n) : ℝ := k * ‖w‖ / h

/-- The data of a planar scalar convection–diffusion reference problem.
The essential profile is prescribed on the indicated open faces. -/
structure ScalarTransientReferenceData where
  domain : Opens (FlowSpace 2)
  wind : FlowSpace 2 → FlowSpace 2
  essentialFaces : Set (FlowSpace 2)
  naturalFace : Set (FlowSpace 2)
  steadyBoundary : FlowSpace 2 → ℝ
  diffusivity : ℝ

/-- The scalar benchmark datum at time $t$; its initial value is zero. -/
def ScalarTransientReferenceData.boundary (D : ScalarTransientReferenceData) (t : ℝ)
    (x : FlowSpace 2) : ℝ := boundaryRamp 5 t * D.steadyBoundary x

/-- The scalar transient reference boundary data vanish at time zero. -/
@[simp] theorem ScalarTransientReferenceData.boundary_zero (D : ScalarTransientReferenceData) :
    D.boundary 0 = 0 := by ext x; simp [ScalarTransientReferenceData.boundary]

/-- The open edge of the reference square with fixed coordinate $i$ equal to $a$. -/
def squareOpenFace (i : Fin 2) (a : ℝ) : Set (FlowSpace 2) :=
  {x | x i = a ∧ x (1 - i) ∈ Ioo (-1 : ℝ) 1}

/-- **Example 10.1.1** of [elman2014finite]. The side data use powers of the
normalized height remaining to the top. The quadratic right and cubic left
profiles join the bottom datum one and vanish at the top. -/
def example_10_1_1 : ScalarTransientReferenceData where
  domain := squareStokesDomain
  wind := fun x => planeVector 0 (1 + (x 0 + 1) ^ 2 / 4)
  essentialFaces := squareOpenFace 1 (-1) ∪ squareOpenFace 0 (-1) ∪ squareOpenFace 0 1
  naturalFace := squareOpenFace 1 1
  steadyBoundary := by
    classical
    exact fun x =>
      if x ∈ squareOpenFace 1 (-1) then 1
      else if x ∈ squareOpenFace 0 1 then ((1 - x 1) / 2) ^ 2
      else if x ∈ squareOpenFace 0 (-1) then ((1 - x 1) / 2) ^ 3
      else 0
  diffusivity := 1 / 200

/-- **Example 10.1.2** of [elman2014finite]. The right wall is hot and the
three remaining open faces are cold. The endpoints of the hot face are
excluded from the face data. -/
def example_10_1_2 : ScalarTransientReferenceData where
  domain := squareStokesDomain
  wind := fun x => planeVector (2 * x 1 * (1 - x 0 ^ 2)) (-2 * x 0 * (1 - x 1 ^ 2))
  essentialFaces := squareOpenFace 1 (-1) ∪ squareOpenFace 1 1 ∪
    squareOpenFace 0 (-1) ∪ squareOpenFace 0 1
  naturalFace := ∅
  steadyBoundary := (squareOpenFace 0 1).indicator (fun _ => 1)
  diffusivity := 1 / 200

/-- Both scalar benchmark winds satisfy the incompressibility hypothesis in (10.5). -/
theorem scalarReferenceWinds_div (x : FlowSpace 2) :
    EuclideanSpace.div example_10_1_1.wind x = 0 ∧
      EuclideanSpace.div example_10_1_2.wind x = 0 := by
  let X : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hX := X.hasFDerivAt (x := x)
  have hY := Y.hasFDerivAt (x := x)
  have c (z : ℝ) : HasFDerivAt (fun _ : FlowSpace 2 => z) (0 : FlowSpace 2 →L[ℝ] ℝ) x :=
    hasFDerivAt_const z x
  have hV := (c 1).add (((hX.add (c 1)).pow 2).mul_const ((4 : ℝ)⁻¹))
  have hA := ((c 2).mul hY).mul ((c 1).sub (hX.pow 2))
  have hB := ((c (-2)).mul hX).mul ((c 1).sub (hY.pow 2))
  change HasFDerivAt (fun y => 1 + (X y + 1) ^ 2 * 4⁻¹) _ x at hV
  change HasFDerivAt (fun y => 2 * Y y * (1 - X y ^ 2)) _ x at hA
  change HasFDerivAt (fun y => -2 * X y * (1 - Y y ^ 2)) _ x at hB
  constructor
  · rw [planarDivergence_eq (by unfold example_10_1_1 planeVector; fun_prop)]
    simp only [example_10_1_1, planeVector_zero_coord, planeVector_one_coord, planarPartial]
    rw [(c 0).fderiv, zero_apply, zero_add]
    change fderiv ℝ (fun y => 1 + (X y + 1) ^ 2 / 4) x (EuclideanSpace.single 1 1) = 0
    simp only [div_eq_mul_inv]
    rw [hV.fderiv]
    simp [X]
  · rw [planarDivergence_eq (by unfold example_10_1_2 planeVector; fun_prop)]
    simp only [example_10_1_2, planeVector_zero_coord, planeVector_one_coord, planarPartial]
    change fderiv ℝ (fun y => 2 * Y y * (1 - X y ^ 2)) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y => -2 * X y * (1 - Y y ^ 2)) x (EuclideanSpace.single 1 1) = 0
    rw [hA.fderiv, hB.fderiv]
    simp [X, Y]
    ring

/-- The ramped data of a planar unsteady flow reference problem. The boundary
geometry and time-independent profiles come from the corresponding stationary data. -/
structure TransientFlowReferenceData where
  spatial : StokesReferenceData
  viscosity : ℝ

/-- The ramped essential velocity; homogeneous traction is prescribed separately. -/
def TransientFlowReferenceData.boundary (D : TransientFlowReferenceData)
    (t : ℝ) : FlowSpace 2 → FlowSpace 2 :=
  equation_10_7 D.spatial.wallVelocity t

/-- The transient flow reference boundary data vanish at time zero. -/
@[simp] theorem TransientFlowReferenceData.boundary_zero (D : TransientFlowReferenceData) :
    D.boundary 0 = 0 := equation_10_7_zero _

/-- **Example 10.1.3** of [elman2014finite]. Ramp up the inlet of the
Chapter 8 backward-facing step, with outflow at (x=5). -/
def example_10_1_3 : TransientFlowReferenceData :=
  ⟨backwardFacingStepData.1, 1 / 50⟩

/-- The open channel with a closed square obstacle removed. -/
def obstacleChannelDomain : Set (FlowSpace 2) :=
  {x | x 0 ∈ Ioo (0 : ℝ) 8 ∧ x 1 ∈ Ioo (-1 : ℝ) 1} \
    {x | x 0 ∈ Icc (7 / 4 : ℝ) (9 / 4) ∧ x 1 ∈ Icc (-1 / 4 : ℝ) (1 / 4)}

/-- The open rectangular channel with its closed square obstacle removed is an open set. -/
theorem isOpen_obstacleChannelDomain : IsOpen obstacleChannelDomain :=
  ((isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)).sdiff
    ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous))

/-- The open right face of the obstacle channel. -/
def obstacleChannelOutlet : Set (FlowSpace 2) :=
  {x | x 0 = 8 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}

/-- The closed-obstacle channel uses a Poiseuille inlet of the supplied peak speed,
no slip elsewhere on the essential boundary, and zero outlet traction. -/
def obstacleChannelData (peak : ℝ) : StokesReferenceData where
  domain := obstacleChannelDomain
  essentialBoundary := frontier obstacleChannelDomain \ obstacleChannelOutlet
  naturalBoundary := obstacleChannelOutlet
  outletNormal := fun _ => EuclideanSpace.single 0 1
  wallVelocity := fun x =>
    if x 0 = 0 ∧ x 1 ∈ Icc (-1 : ℝ) 1 then planeVector (peak * (1 - x 1 ^ 2)) 0 else 0
  traction := 0

/-- **Example 10.1.4** of [elman2014finite]. The obstacle flow data at the reported
vortex-shedding viscosity, with unit peak inlet speed. -/
def example_10_1_4 : TransientFlowReferenceData :=
  ⟨obstacleChannelData 1, 1 / 300⟩

/-- The obstacle comparison run uses the same data with viscosity $1/150$. -/
def obstacleSteadyComparison : TransientFlowReferenceData :=
  ⟨example_10_1_4.spatial, 1 / 150⟩

/-- Integrated planar vorticity with the positive boundary orientation.
The textbook's mean vorticity has no area normalization. -/
def meanVorticity (Ω : Set (FlowSpace 2)) (u : FlowSpace 2 → FlowSpace 2) : ℝ :=
  ∫ x in Ω, planarPartial 0 (fun y => u y 1) x - planarPartial 1 (fun y => u y 0) x

/-- Integrated weak vorticity, with the same orientation as the classical definition. -/
def weakMeanVorticity (Ω : Opens (FlowSpace 2)) (u : StokesVelocity Ω) : ℝ :=
  ∫ x in (Ω : Set (FlowSpace 2)),
    SobolevMultiIndex.weakDeriv (u 1) (MultiIndexLE.single 0) x -
      SobolevMultiIndex.weakDeriv (u 0) (MultiIndexLE.single 1) x

private theorem integral_weakPartial_eq_boundary {Ω : Opens (FlowSpace 2)} {B : BoundaryData Ω}
    (T : B.TraceFamily) (u : SobolevEuclidean 2 1 2 Ω) (i : Fin 2) :
    (∫ x in (Ω : Set (FlowSpace 2)), SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i) x) =
      ∫ x, T.traceL 2 ENNReal.ofNat_ne_top u x * B.ν x i ∂B.σ := by
  let one : FlowSpace 2 → ℝ := fun _ => 1
  have hc : ContDiff ℝ 1 one := contDiff_const
  obtain ⟨c, hcEq⟩ := ((hc.contDiffOn.contDiffOnClosure Ω.isOpen).memSobolevMultiIndex_of_isBounded
    Ω B.isBounded 2).exists_sobolevMultiIndex
  have hg := T.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top u c i
  have hcD := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hc.contDiffOn hcEq i
  have hcT := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top c one hcEq continuousOn_const
  have hv : (∫ x in (Ω : Set (FlowSpace 2)),
      SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i) x * SobolevMultiIndex.fn c x) =
      ∫ x in (Ω : Set (FlowSpace 2)), SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i) x := by
    apply integral_congr_ae
    filter_upwards [hcEq] with x hx
    simp [hx, one]
  have hd : (∫ x in (Ω : Set (FlowSpace 2)),
      SobolevMultiIndex.fn u x * SobolevMultiIndex.weakDeriv c (MultiIndexLE.single i) x) = 0 := by
    rw [← integral_zero (G := ℝ) (μ := volume.restrict (Ω : Set (FlowSpace 2)))]
    apply integral_congr_ae
    filter_upwards [hcD] with x hx
    simp [hx, one]
  have hb : (∫ x, T.traceL 2 ENNReal.ofNat_ne_top u x * T.traceL 2 ENNReal.ofNat_ne_top c x *
      B.ν x i ∂B.σ) = ∫ x, T.traceL 2 ENNReal.ofNat_ne_top u x * B.ν x i ∂B.σ := by
    apply integral_congr_ae
    filter_upwards [hcT] with x hx
    simp [hx, one]
  simpa only [hv, hd, hb, add_zero] using hg

private theorem trace_mul_normal_integrable {Ω : Opens (FlowSpace 2)} {B : BoundaryData Ω}
    (T : B.TraceFamily) (u : SobolevEuclidean 2 1 2 Ω) (j : Fin 2) :
    Integrable (fun x => T.traceL 2 ENNReal.ofNat_ne_top u x * B.ν x j) B.σ := by
  let := B.isFiniteMeasure
  apply ((Lp.memLp (T.traceL 2 ENNReal.ofNat_ne_top u)).integrable (by norm_num)).mul_bdd
    (c := 1) ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable B.aestronglyMeasurable_ν)
  filter_upwards [B.ae_norm_ν] with x hx
  rw [← hx]
  exact PiLp.norm_apply_le (B.ν x) j

/-- The weak circulation identity. Rotation of the outward normal by (+90°)
gives the positively oriented tangent ((-n_y,n_x)). -/
theorem weakMeanVorticity_eq_circulation {Ω : Opens (FlowSpace 2)} {B : BoundaryData Ω}
    (T : B.TraceFamily) (u : StokesVelocity Ω) :
    weakMeanVorticity Ω u = ∫ x,
      T.traceL 2 ENNReal.ofNat_ne_top (u 1) x * B.ν x 0 -
        T.traceL 2 ENNReal.ofNat_ne_top (u 0) x * B.ν x 1 ∂B.σ := by
  let := B.isFiniteMeasure_volume_restrict
  have hvol (i j : Fin 2) : IntegrableOn
      (SobolevMultiIndex.weakDeriv (u i) (MultiIndexLE.single j) : FlowSpace 2 → ℝ)
      (Ω : Set (FlowSpace 2)) :=
    (Lp.memLp _).integrable (by norm_num)
  unfold weakMeanVorticity
  rw [integral_sub (hvol 1 0) (hvol 0 1),
    integral_sub (trace_mul_normal_integrable T (u 1) 0)
      (trace_mul_normal_integrable T (u 0) 1)]
  rw [integral_weakPartial_eq_boundary T, integral_weakPartial_eq_boundary T]

/-- The step domain as an open set for Sobolev velocities. -/
def stepReferenceDomain : Opens (FlowSpace 2) := ⟨stepDomain, isOpen_stepDomain⟩

section StepPolygon

open EuclideanSpace

local notation "V" => FlowSpace 2

private theorem stepPlane_ext {x y : V} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j
  · exact h₀
  · exact h₁

private def stepRay : Fin 5 → V :=
  ![planeVector (-1) 0, planeVector (-1) 1, planeVector 5 1,
    planeVector 5 (-1), planeVector 0 (-1)]

private def stepTriangle (i : Fin 4) : Fin 3 → V :=
  ![0, stepRay i.castSucc, stepRay i.succ]

private def stepWeights (i : Fin 4) (x : V) : ℝ × ℝ :=
  ![(-x 0 - x 1, x 1), ((5 * x 1 - x 0) / 6, (x 0 + x 1) / 6),
    ((x 0 + 5 * x 1) / 10, (x 0 - 5 * x 1) / 10),
    (x 0 / 5, -x 1 - x 0 / 5)] i

private theorem stepWeights_add_smul (i : Fin 4) (s t : ℝ) :
    stepWeights i (s • stepTriangle i 1 + t • stepTriangle i 2) = (s, t) := by
  fin_cases i <;> apply Prod.ext <;>
    norm_num [stepWeights, stepTriangle, stepRay, PiLp.add_apply, PiLp.smul_apply,
      planeVector_zero_coord, planeVector_one_coord] <;> ring

private theorem stepWeights_reconstruct (i : Fin 4) (x : V) :
    (stepWeights i x).1 • stepTriangle i 1 + (stepWeights i x).2 • stepTriangle i 2 = x := by
  fin_cases i <;> apply stepPlane_ext <;>
    norm_num [stepWeights, stepTriangle, stepRay, PiLp.add_apply, PiLp.smul_apply,
      planeVector_zero_coord, planeVector_one_coord] <;> ring

private theorem step_mem_closedTriangle (i : Fin 4) (x : V) :
    x ∈ closedTriangle (stepTriangle i 0) (stepTriangle i 1) (stepTriangle i 2) ↔
      0 ≤ (stepWeights i x).1 ∧ 0 ≤ (stepWeights i x).2 ∧
        (stepWeights i x).1 + (stepWeights i x).2 ≤ 1 := by
  have hzero : stepTriangle i 0 = 0 := rfl
  rw [mem_closedTriangle, hzero]
  simp only [sub_zero, zero_add]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    rw [stepWeights_add_smul]
    exact ⟨hs, ht, hst⟩
  · rintro ⟨hs, ht, hst⟩
    exact ⟨_, _, hs, ht, hst, (stepWeights_reconstruct i x).symm⟩

private theorem step_mem_openTriangle (i : Fin 4) (x : V) :
    x ∈ openTriangle (stepTriangle i 0) (stepTriangle i 1) (stepTriangle i 2) ↔
      0 < (stepWeights i x).1 ∧ 0 < (stepWeights i x).2 ∧
        (stepWeights i x).1 + (stepWeights i x).2 < 1 := by
  rw [openTriangle_eq_image_triangleAffine]
  have hzero : stepTriangle i 0 = 0 := rfl
  rw [hzero]
  simp only [Set.mem_image, triangleAffine, sub_zero, zero_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [stepWeights_add_smul]
    exact hz
  · intro h
    exact ⟨planeVector (stepWeights i x).1 (stepWeights i x).2,
      by
        change (0 < planeVector _ _ 0 ∧ 0 < planeVector _ _ 1 ∧
          planeVector _ _ 0 + planeVector _ _ 1 < 1)
        simpa only [planeVector_zero_coord, planeVector_one_coord] using h,
      by simpa only [planeVector_zero_coord, planeVector_one_coord] using
        stepWeights_reconstruct i x⟩

private theorem stepTriangle_li (i : Fin 4) :
    LinearIndependent ℝ ![stepTriangle i 1 - stepTriangle i 0,
      stepTriangle i 2 - stepTriangle i 0] := by
  rw [linearIndependent_pair_iff_inner_perp_ne_zero, inner_perp_eq]
  fin_cases i <;>
    norm_num [stepTriangle, stepRay, PiLp.sub_apply, planeVector_zero_coord, planeVector_one_coord]

private theorem stepTriangle_subset (i : Fin 4) (x : V)
    (hx : x ∈ openTriangle (stepTriangle i 0) (stepTriangle i 1) (stepTriangle i 2)) :
    x ∈ stepReferenceDomain := by
  rw [step_mem_openTriangle] at hx
  change ((-1 < x 0 ∧ x 0 < 5) ∧ (-1 < x 1 ∧ x 1 < 1)) ∧ ¬ (x 0 ≤ 0 ∧ x 1 ≤ 0)
  fin_cases i <;> dsimp [stepWeights] at hx <;> rcases hx with ⟨h1, h2, h3⟩ <;>
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩ <;>
    rintro ⟨hx, hy⟩ <;> linarith

private theorem stepTriangle_cover (x : V) (hx : x ∈ stepReferenceDomain) :
    ∃ i : Fin 4, x ∈ closedTriangle (stepTriangle i 0) (stepTriangle i 1) (stepTriangle i 2) := by
  change ((-1 < x 0 ∧ x 0 < 5) ∧ (-1 < x 1 ∧ x 1 < 1)) ∧ ¬ (x 0 ≤ 0 ∧ x 1 ≤ 0) at hx
  rcases hx with ⟨⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, h⟩
  by_cases h₀ : x 0 + x 1 ≤ 0 ∧ 0 ≤ x 1
  · use 0
    rw [step_mem_closedTriangle]
    simp only [stepWeights, Matrix.cons_val_zero]
    exact ⟨by linarith [h₀.1], h₀.2, by linarith⟩
  by_cases h₁ : x 0 ≤ 5 * x 1
  · have hy : 0 ≤ x 1 := by
      by_contra! he
      exact h ⟨by linarith, he.le⟩
    have hxy := fun he : x 0 + x 1 ≤ 0 => h₀ ⟨he, hy⟩
    use 1
    rw [step_mem_closedTriangle]
    norm_num [stepWeights]
    exact ⟨by linarith, by linarith [lt_of_not_ge hxy], by linarith⟩
  by_cases h₂ : -x 0 ≤ 5 * x 1
  · use 2
    rw [step_mem_closedTriangle]
    norm_num [stepWeights]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hxpos : 0 ≤ x 0 := by
      by_contra! he
      exact h ⟨he.le, by linarith⟩
    use 3
    rw [step_mem_closedTriangle]
    norm_num [stepWeights]
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem stepTriangle_disjoint (i j : Fin 4) (hne : i ≠ j) :
    Disjoint (openTriangle (stepTriangle i 0) (stepTriangle i 1) (stepTriangle i 2))
      (openTriangle (stepTriangle j 0) (stepTriangle j 1) (stepTriangle j 2)) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  rw [step_mem_openTriangle] at hi hj
  fin_cases i <;> fin_cases j <;> try exact hne rfl
  all_goals
    dsimp [stepWeights] at hi hj
    rcases hi with ⟨hi₁, hi₂, hi₃⟩
    rcases hj with ⟨hj₁, hj₂, hj₃⟩
    linarith

private theorem smul_mem_segment_zero (p : V) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    t • p ∈ segment ℝ (0 : V) p :=
  ⟨1 - t, t, by linarith, h₀, by ring, by simp⟩

-- Used instead of `rfl`: the kernel would otherwise compare the real coordinates of the
-- other vertices when checking `stepTriangle i 0 = stepTriangle j 0`, which is very slow.
private theorem stepTriangle_zero (i : Fin 4) : stepTriangle i 0 = 0 := rfl

private theorem stepTriangle_zero_eq (i j : Fin 4) : stepTriangle i 0 = stepTriangle j 0 :=
  (stepTriangle_zero i).trans (stepTriangle_zero j).symm

private theorem stepTriangle_conforming (i j : Fin 4) (hne : i ≠ j) (x : V)
    (hi : x ∈ closedTriangle (stepTriangle i 0) (stepTriangle i 1) (stepTriangle i 2))
    (hj : x ∈ closedTriangle (stepTriangle j 0) (stepTriangle j 1) (stepTriangle j 2)) :
    (∃ a b : Fin 3, x = stepTriangle i a ∧ stepTriangle i a = stepTriangle j b) ∨
    (∃ a b a' b' : Fin 3, a ≠ b ∧ stepTriangle i a = stepTriangle j a' ∧
      stepTriangle i b = stepTriangle j b' ∧
      x ∈ segment ℝ (stepTriangle i a) (stepTriangle i b)) := by
  rw [step_mem_closedTriangle] at hi hj
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  all_goals
    dsimp [stepWeights] at hi hj
    rcases hi with ⟨hi₁, hi₂, hi₃⟩
    rcases hj with ⟨hj₁, hj₂, hj₃⟩
    first
    | left
      refine ⟨0, 0, ?_, stepTriangle_zero_eq _ _⟩
      rw [stepTriangle_zero]
      apply stepPlane_ext <;> change _ = (0 : ℝ) <;> linarith
    | right
      first
      | refine ⟨0, 2, 0, 1, by decide, stepTriangle_zero_eq _ _, ?_, ?_⟩
        · rfl
      | refine ⟨0, 1, 0, 2, by decide, stepTriangle_zero_eq _ _, ?_, ?_⟩
        · rfl
      rw [stepTriangle_zero]
      first
      | change x ∈ segment ℝ 0 (stepRay 1)
        have he : x = x 1 • stepRay 1 := by
          apply stepPlane_ext
          · norm_num [stepRay, PiLp.smul_apply]
            linarith
          · simp [stepRay, PiLp.smul_apply]
        rw [he]
        exact smul_mem_segment_zero _ (by linarith) (by linarith)
      | change x ∈ segment ℝ 0 (stepRay 2)
        have he : x = x 1 • stepRay 2 := by
          apply stepPlane_ext
          · norm_num [stepRay, PiLp.smul_apply]
            linarith
          · simp [stepRay, PiLp.smul_apply]
        rw [he]
        exact smul_mem_segment_zero _ (by linarith) (by linarith)
      | change x ∈ segment ℝ 0 (stepRay 3)
        have he : x = (-x 1) • stepRay 3 := by
          apply stepPlane_ext
          · norm_num [stepRay, PiLp.smul_apply]
            linarith
          · simp [stepRay, PiLp.smul_apply]
        rw [he]
        exact smul_mem_segment_zero _ (by linarith) (by linarith)

/-- The step polygon is covered by a conforming fan of four triangles from
its reentrant corner. The three radial interior edges are shared in full. -/
def stepTriangulation : Triangulation stepReferenceDomain where
  elems := Finset.univ.image stepTriangle
  linearIndependent := by
    intro T hT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hT
    exact stepTriangle_li i
  openTriangle_subset := by
    intro T hT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hT
    exact fun x => stepTriangle_subset i x
  subset_iUnion := by
    intro x hx
    obtain ⟨i, hi⟩ := stepTriangle_cover x hx
    exact Set.mem_iUnion₂.mpr ⟨stepTriangle i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
  disjoint := by
    intro T hT T' hT' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT'
    exact stepTriangle_disjoint i j (fun he => hne (congrArg stepTriangle he))
  conforming := by
    intro T hT T' hT' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT'
    exact stepTriangle_conforming i j (fun he => hne (congrArg stepTriangle he))

private def stepElem (i : Fin 4) : stepTriangulation.elems :=
  ⟨stepTriangle i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

private theorem stepElem_surjective : Function.Surjective stepElem := by
  intro T
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp T.property
  exact ⟨i, Subtype.ext hi⟩

private def stepVertex : Fin 6 → V :=
  ![0, planeVector (-1) 0, planeVector (-1) 1, planeVector 5 1,
    planeVector 5 (-1), planeVector 0 (-1)]

private def stepVertexIndex (i : Fin 4) : Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4], ![0, 4, 5]] i

private theorem stepVertex_injective : Function.Injective stepVertex := by
  intro i j h
  have h₀ := congrArg (fun x : V => x 0) h
  have h₁ := congrArg (fun x : V => x 1) h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals norm_num [stepVertex] at h₀
  all_goals norm_num [stepVertex] at h₁

private theorem stepTriangle_vertex (i : Fin 4) (a : Fin 3) :
    stepTriangle i a = stepVertex (stepVertexIndex i a) := by
  fin_cases i <;> fin_cases a <;> rfl

private def stepBoundaryIndex (i : Fin 4) (a : Fin 3) : Prop :=
  a = 1 ∨ (i = 0 ∧ a = 0) ∨ (i = 3 ∧ a = 2)

private theorem stepBoundaryIndex_iff (i : Fin 4) (a : Fin 3) :
    stepBoundaryIndex i a ↔ ∀ j : Fin 4, j ≠ i → ∀ b c : Fin 3,
      ¬ (stepVertexIndex i a = stepVertexIndex j b ∧
        stepVertexIndex i (a + 1) = stepVertexIndex j c) :=
  (by decide : ∀ (i : Fin 4) (a : Fin 3),
    (a = 1 ∨ (i = 0 ∧ a = 0) ∨ (i = 3 ∧ a = 2)) ↔
      ∀ j : Fin 4, j ≠ i → ∀ b c : Fin 3,
        ¬ (stepVertexIndex i a = stepVertexIndex j b ∧
          stepVertexIndex i (a + 1) = stepVertexIndex j c)) i a

private theorem stepElem_injective : Function.Injective stepElem := by
  intro i j h
  have h' : stepVertexIndex i 1 = stepVertexIndex j 1 := by
    apply stepVertex_injective
    rw [← stepTriangle_vertex i 1, ← stepTriangle_vertex j 1]
    exact congrArg (fun T : stepTriangulation.elems => T.1 1) h
  exact (by decide : ∀ i j : Fin 4,
    stepVertexIndex i 1 = stepVertexIndex j 1 → i = j) i j h'

private theorem stepBoundaryEdge_iff (i : Fin 4) (a : Fin 3) :
    stepTriangulation.IsBoundaryEdge (stepElem i) a ↔ stepBoundaryIndex i a := by
  rw [stepBoundaryIndex_iff]
  constructor
  · intro h j hj b c ⟨hb, hc⟩
    apply h (stepElem j) (stepElem_injective.ne hj) b c
    change stepTriangle i a = stepTriangle j b ∧ stepTriangle i (a + 1) = stepTriangle j c
    simp only [stepTriangle_vertex, hb, hc, and_self]
  · intro h T hT b c ⟨hb, hc⟩
    obtain ⟨j, rfl⟩ := stepElem_surjective T
    refine h j (fun he => hT (congrArg stepElem he)) b c ⟨?_, ?_⟩
    · apply stepVertex_injective
      rw [← stepTriangle_vertex i a, ← stepTriangle_vertex j b]
      exact hb
    · apply stepVertex_injective
      rw [← stepTriangle_vertex i (a + 1), ← stepTriangle_vertex j c]
      exact hc

private theorem stepCoord_lineMap (p q : V) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t) i = (1 - t) * p i + t * q i := by
  rw [AffineMap.lineMap_apply_module]
  rfl

/-- No radial edge of the triangulation is a boundary slit. -/
theorem stepTriangulation_noSlit : stepTriangulation.InteriorEdgesSubset := by
  intro T a hT x hx
  obtain ⟨i, rfl⟩ := stepElem_surjective T
  rw [stepBoundaryEdge_iff] at hT
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hx
  change ((-1 < _ ∧ _ < 5) ∧ (-1 < _ ∧ _ < 1)) ∧ ¬ (_ ≤ 0 ∧ _ ≤ 0)
  fin_cases i <;> fin_cases a <;> norm_num [stepBoundaryIndex] at hT
  all_goals
    simp only [stepCoord_lineMap]
    norm_num [stepElem, stepTriangle, stepRay, Fin.reduceAdd]
    grind

/-- Physical arclength and the outward normal of the step polygon. -/
def stepBoundaryData : BoundaryData stepReferenceDomain :=
  stepTriangulation.boundaryData

/-- The glued Sobolev trace on the step polygon, including its Green identities. -/
def stepTraceFamily : stepBoundaryData.TraceFamily :=
  stepTriangulation.traceFamily stepTriangulation_noSlit

/-- The open inlet face of the step. -/
def stepInlet : Set V := {x | x 0 = -1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}

/-- The open outlet face of the step, common to Chapters 3, 8 and 10. -/
abbrev stepOutlet : Set V := example_10_1_3.spatial.naturalBoundary

private theorem stepInlet_measurable : MeasurableSet stepInlet :=
  ((EuclideanSpace.proj 0).continuous.measurable (measurableSet_singleton _)).inter
    ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioo)

private theorem stepOutlet_measurable : MeasurableSet stepOutlet := by
  change MeasurableSet ({x : V | x 0 = 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1})
  exact ((EuclideanSpace.proj 0).continuous.measurable (measurableSet_singleton _)).inter
    ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioo)

private theorem stepVertical_segment {a b : ℝ} (hab : a < b) (c : ℝ) :
    openSegment ℝ (planeVector c a) (planeVector c b) =
      {x : V | x 0 = c ∧ x 1 ∈ Ioo a b} := by
  ext x
  rw [openSegment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    have h₀ : 0 < t * (b - a) := mul_pos ht₀ (sub_pos.mpr hab)
    have h₁ : 0 < (1 - t) * (b - a) := mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hab)
    change _ = c ∧ _ < _ ∧ _ < _
    simp only [stepCoord_lineMap, planeVector_zero_coord, planeVector_one_coord]
    exact ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨h₀, h₁, h₂⟩
    let t := (x 1 - a) / (b - a)
    have ht₀ : 0 < t := div_pos (sub_pos.mpr h₁) (sub_pos.mpr hab)
    have ht₁ : t < 1 := (div_lt_one (sub_pos.mpr hab)).2 (by linarith)
    refine ⟨t, ⟨ht₀, ht₁⟩, stepPlane_ext ?_ ?_⟩
    · simp only [stepCoord_lineMap, planeVector_zero_coord, h₀]
      ring
    · simp only [stepCoord_lineMap, planeVector_one_coord]
      have ht : t * (b - a) = x 1 - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
      linarith

private theorem stepInlet_segment :
    stepInlet = openSegment ℝ ((stepElem 0).1 1) ((stepElem 0).1 (1 + 1)) := by
  change stepInlet = openSegment ℝ (planeVector (-1) 0) (planeVector (-1) 1)
  exact (stepVertical_segment (by norm_num) (-1)).symm

private theorem stepOutlet_segment :
    stepOutlet = openSegment ℝ ((stepElem 2).1 1) ((stepElem 2).1 (1 + 1)) := by
  change {x : V | x 0 = 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1} =
    openSegment ℝ (planeVector 5 1) (planeVector 5 (-1))
  rw [openSegment_symm]
  exact (stepVertical_segment (by norm_num) 5).symm

private theorem stepFace_restrict {T : stepTriangulation.elems} {a : Fin 3}
    (h : stepTriangulation.IsBoundaryEdge T a) {S : Set V}
    (he : S = openSegment ℝ (T.1 a) (T.1 (a + 1))) :
    stepBoundaryData.σ.restrict S = edgeMeasure (T.1 a) (T.1 (a + 1)) := by
  ext A hA
  change stepTriangulation.boundaryMeasure.restrict S A = _
  rw [Measure.restrict_apply hA, Triangulation.boundaryMeasure, _root_.sum_apply,
    Finset.sum_eq_single_of_mem (T, a) (Triangulation.mem_boundaryEdges.mpr h)]
  · rw [← Measure.restrict_apply hA, he,
      Measure.restrict_eq_self_of_ae_mem
        (ae_mem_openSegment (stepTriangulation.vertex_ne_vertex_add_one T a))]
  · intro e hmem hne
    have hd := Triangulation.openSegment_disjoint_of_isBoundaryEdge
      (Triangulation.mem_boundaryEdges.mp hmem) h hne
    apply measure_mono_null _ (edgeMeasure_compl_openSegment
      (stepTriangulation.vertex_ne_vertex_add_one e.1 e.2))
    exact fun _ hx hx' => Set.disjoint_left.mp hd hx' (he ▸ hx.2)

/-- The surface measure on the inlet is its vertical segment arclength. -/
theorem stepBoundary_inlet_arclength :
    stepBoundaryData.σ.restrict stepInlet =
      edgeMeasure (planeVector (-1) 0) (planeVector (-1) 1) :=
  stepFace_restrict ((stepBoundaryEdge_iff 0 1).mpr (Or.inl rfl))
    stepInlet_segment

/-- The surface measure on the outlet is its vertical segment arclength. -/
theorem stepBoundary_outlet_arclength :
    stepBoundaryData.σ.restrict stepOutlet =
      edgeMeasure (planeVector 5 (-1)) (planeVector 5 1) := by
  rw [edgeMeasure_symm]
  exact stepFace_restrict ((stepBoundaryEdge_iff 2 1).mpr (Or.inl rfl))
    stepOutlet_segment

private theorem stepVertical_length (c a b : ℝ) :
    ‖planeVector c b - planeVector c a‖ = |b - a| := by
  have he : planeVector c b - planeVector c a =
      (b - a) • (EuclideanSpace.single 1 1 : V) := by
    apply stepPlane_ext <;> simp [PiLp.sub_apply, PiLp.smul_apply]
  rw [he, norm_smul]
  simp [PiLp.norm_single, Real.norm_eq_abs]

private theorem stepVertical_param_isometry (c a : ℝ) :
    Isometry (fun s : ℝ => planeVector c (a + s)) := by
  intro u v
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, stepVertical_length,
    Real.norm_eq_abs]
  rw [add_sub_add_left_eq_sub]

private theorem stepVertical_arclength {a b : ℝ} (hab : a < b) (c : ℝ) :
    edgeMeasure (planeVector c a) (planeVector c b) =
      (volume.restrict (Ioo (0 : ℝ) (b - a))).map (fun t => planeVector c (a + t)) := by
  let d := b - a
  let f := fun t : ℝ => planeVector c (a + t)
  have hd : 0 < d := sub_pos.mpr hab
  have hm : Measurable (fun t : ℝ => d * t) := measurable_const.mul measurable_id
  have hf : Measurable f := (stepVertical_param_isometry c a).continuous.measurable
  have hline : (AffineMap.lineMap (planeVector c a) (planeVector c b) : ℝ → V) =
      f ∘ (fun t => d * t) := by
    funext t
    apply stepPlane_ext <;>
      simp only [Function.comp_apply, f, d, stepCoord_lineMap, planeVector_zero_coord,
        planeVector_one_coord] <;> ring
  have hpre : (fun t : ℝ => d * t) ⁻¹' Icc (0 : ℝ) d = Icc 0 1 := by
    ext t
    change (0 ≤ d * t ∧ d * t ≤ d) ↔ (0 ≤ t ∧ t ≤ 1)
    rw [mul_nonneg_iff_of_pos_left hd]
    exact and_congr Iff.rfl (by simpa only [mul_one] using
      (mul_le_mul_iff_right₀ hd : d * t ≤ d * 1 ↔ t ≤ 1))
  have hmeasure : d.toNNReal • Measure.map (fun t : ℝ => d * t)
        (volume.restrict (Icc (0 : ℝ) 1)) = volume.restrict (Ioo 0 d) := by
    rw [← hpre, ← Measure.restrict_map hm measurableSet_Icc, ← Measure.restrict_smul]
    have hv := Real.smul_map_volume_mul_left hd.ne'
    rw [abs_of_pos hd] at hv
    change ((ENNReal.ofReal d) • Measure.map (fun t : ℝ => d * t) volume).restrict
      (Icc 0 d) = _
    rw [hv, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [edgeMeasure, stepVertical_length, abs_of_pos (sub_pos.mpr hab), hline,
    ← Measure.map_map hf hm, ← Measure.map_smul _ hf.aemeasurable, hmeasure]

/-- Inlet arclength is Lebesgue measure pushed forward by the vertical
unit-speed parametrization on the interval of length one. -/
theorem stepInlet_arclength_param :
    stepBoundaryData.σ.restrict stepInlet =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (planeVector (-1)) := by
  rw [stepBoundary_inlet_arclength, stepVertical_arclength (by norm_num : (0 : ℝ) < 1)]
  simp only [sub_zero, zero_add]

/-- Outlet arclength is Lebesgue measure pushed forward from the lower wall
along the vertical unit-speed parametrization on the interval of length two. -/
theorem stepOutlet_arclength_param :
    stepBoundaryData.σ.restrict stepOutlet =
      (volume.restrict (Ioo (0 : ℝ) 2)).map backwardFacingStepOutletPoint := by
  rw [stepBoundary_outlet_arclength, stepVertical_arclength (by norm_num : (-1 : ℝ) < 1)]
  have h : (fun t => planeVector 5 (-1 + t)) = backwardFacingStepOutletPoint := by
    funext t
    rw [backwardFacingStepOutletPoint, sub_eq_add_neg, add_comm t]
  norm_num only [h, sub_neg_eq_add, one_add_one_eq_two]

/-- The inlet outward normal points to the left. -/
theorem stepNormal_inlet {x : V} (hx : x ∈ stepInlet) :
    stepBoundaryData.ν x = planeVector (-1) 0 := by
  have h := Triangulation.outwardNormal_eq_edgeNormal
    ((stepBoundaryEdge_iff 0 1).mpr (Or.inl rfl)) (stepInlet_segment ▸ hx)
  change stepBoundaryData.ν x =
    edgeNormal (planeVector (-1) 0) (planeVector (-1) 1) 0 at h
  rw [h]
  apply stepPlane_ext <;>
    norm_num [edgeNormal, inner_perp_eq, stepVertical_length, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply]

/-- The outlet outward normal points to the right. -/
theorem stepNormal_outlet {x : V} (hx : x ∈ stepOutlet) :
    stepBoundaryData.ν x = EuclideanSpace.single 0 1 := by
  have h := Triangulation.outwardNormal_eq_edgeNormal
    ((stepBoundaryEdge_iff 2 1).mpr (Or.inl rfl)) (stepOutlet_segment ▸ hx)
  change stepBoundaryData.ν x = edgeNormal (planeVector 5 1) (planeVector 5 (-1)) 0 at h
  rw [h]
  apply stepPlane_ext <;>
    norm_num [edgeNormal, inner_perp_eq, stepVertical_length, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply]

private theorem stepBoundary_ae_mem_inlet_of_x
    : ∀ᵐ x ∂stepBoundaryData.σ, x 0 = -1 → x ∈ stepInlet := by
  change ∀ᵐ x ∂stepTriangulation.boundaryMeasure, x 0 = -1 → x ∈ stepInlet
  rw [Triangulation.boundaryMeasure, ae_finsetSum_measure_iff]
  rintro ⟨T, a⟩ _
  obtain ⟨i, rfl⟩ := stepElem_surjective T
  filter_upwards [ae_mem_openSegment
    (stepTriangulation.vertex_ne_vertex_add_one (stepElem i) a)] with x hx he
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hx
  change _ = -1 ∧ 0 < _ ∧ _ < 1
  fin_cases i <;> fin_cases a <;>
    norm_num [stepCoord_lineMap, stepElem, stepTriangle, stepRay, Fin.reduceAdd] at he
  all_goals
    norm_num [stepCoord_lineMap, stepElem, stepTriangle, stepRay, Fin.reduceAdd]
    grind

/-- The velocity trace restricted to the inlet arclength. -/
def stepInletTrace :
    StokesVelocity stepReferenceDomain →L[ℝ] StokesBoundaryValues
      (stepBoundaryData.σ.restrict stepInlet) :=
  stokesBoundaryTrace stepReferenceDomain stepTraceFamily stepInlet

/-- The velocity trace restricted to the outlet arclength. -/
def stepOutletTrace :
    StokesVelocity stepReferenceDomain →L[ℝ] StokesBoundaryValues
      (stepBoundaryData.σ.restrict stepOutlet) :=
  stokesBoundaryTrace stepReferenceDomain stepTraceFamily stepOutlet

end StepPolygon

/-- **Equation (10.8)** of [elman2014finite]. A step velocity with the ramped
trace has integrated vorticity equal to its vertical outlet trace. The trace
family is for the step geometry. Its normal is rightward on the outlet and
horizontal on the inlet. -/
theorem equation_10_8 {B : BoundaryData stepReferenceDomain} (T : B.TraceFamily)
    (u : StokesVelocity stepReferenceDomain) (t : ℝ)
    (htrace : ∀ i : Fin 2,
      (T.traceL 2 ENNReal.ofNat_ne_top (u i) : FlowSpace 2 → ℝ)
        =ᵐ[B.σ.restrict example_10_1_3.spatial.naturalBoundaryᶜ]
        fun x => example_10_1_3.boundary t x i)
    (hIn : ∀ᵐ x ∂B.σ.restrict example_10_1_3.spatial.naturalBoundaryᶜ,
      x 0 = -1 → B.ν x 1 = 0)
    (hOut : ∀ᵐ x ∂B.σ.restrict example_10_1_3.spatial.naturalBoundary,
      B.ν x = EuclideanSpace.single 0 1) :
    weakMeanVorticity stepReferenceDomain u =
      ∫ x in example_10_1_3.spatial.naturalBoundary,
        T.traceL 2 ENNReal.ofNat_ne_top (u 1) x ∂B.σ := by
  let Γ := example_10_1_3.spatial.naturalBoundary
  let tr (i : Fin 2) := T.traceL 2 ENNReal.ofNat_ne_top (u i)
  let F := fun x => tr 1 x * B.ν x 0 - tr 0 x * B.ν x 1
  have hm : MeasurableSet Γ := by
    change MeasurableSet ({x : FlowSpace 2 | x 0 = 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1})
    exact ((EuclideanSpace.proj 0).continuous.measurable
      (measurableSet_singleton (5 : ℝ))).inter
        ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioo)
  have hFi : Integrable F B.σ :=
    (trace_mul_normal_integrable T (u 1) 0).sub (trace_mul_normal_integrable T (u 0) 1)
  have hN : (∫ x in Γ, F x ∂B.σ) = ∫ x in Γ, tr 1 x ∂B.σ := by
    apply integral_congr_ae
    filter_upwards [hOut] with x hx
    simp [F, hx]
  have hD : (∫ x in Γᶜ, F x ∂B.σ) = 0 := by
    rw [← integral_zero (G := ℝ) (μ := B.σ.restrict Γᶜ)]
    apply integral_congr_ae
    filter_upwards [htrace 0, htrace 1, hIn] with x hx₀ hx₁ hn
    change tr 0 x = _ at hx₀
    change tr 1 x = _ at hx₁
    dsimp [F]
    rw [hx₀, hx₁]
    by_cases h : x 0 = -1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1
    · simp [TransientFlowReferenceData.boundary, equation_10_7, example_10_1_3,
        backwardFacingStepData, example_3_1_2, h, hn h.1, PiLp.smul_apply]
    · simp [TransientFlowReferenceData.boundary, equation_10_7, example_10_1_3,
        backwardFacingStepData, example_3_1_2, h]
  rw [weakMeanVorticity_eq_circulation T]
  change ∫ x, F x ∂B.σ = ∫ x in Γ, tr 1 x ∂B.σ
  rw [← integral_add_compl hm hFi, hN, hD, add_zero]

section StepBoundaryIdentities

local notation "V" => FlowSpace 2

private theorem stepOutletTrace_ae (u : StokesVelocity stepReferenceDomain) (i : Fin 2) :
    (stepOutletTrace u i : V → ℝ) =ᵐ[stepBoundaryData.σ.restrict stepOutlet]
      (stepTraceFamily.traceL 2 ENNReal.ofNat_ne_top (u i) : V → ℝ) :=
  Chapter01.poissonBoundaryTrace_ae_eq stepTraceFamily stepOutlet (u i)

/-- The inlet trace has the prescribed ramped Poiseuille profile when the
essential trace of the velocity agrees with the reference data. -/
theorem stepInletTrace_reference (u : StokesVelocity stepReferenceDomain) (t : ℝ)
    (htrace : ∀ i : Fin 2,
      (stepTraceFamily.traceL 2 ENNReal.ofNat_ne_top (u i) : V → ℝ)
        =ᵐ[stepBoundaryData.σ.restrict stepOutletᶜ] fun x => example_10_1_3.boundary t x i)
    (i : Fin 2) :
    (stepInletTrace u i : V → ℝ) =ᵐ[stepBoundaryData.σ.restrict stepInlet]
      fun x => example_10_1_3.boundary t x i := by
  have hsub : stepInlet ⊆ stepOutletᶜ := by
    intro x hx hy
    have h₀ : x 0 = -1 := hx.1
    have h₁ : x 0 = 5 := hy.1
    linarith
  exact (Chapter01.poissonBoundaryTrace_ae_eq stepTraceFamily stepInlet (u i)).trans
    (ae_mono (Measure.restrict_mono hsub le_rfl) (htrace i))

/-- The physical inlet trace has peak one before multiplication by the
rate-five time ramp. Its vertical component vanishes. -/
theorem stepInletTrace_profile (u : StokesVelocity stepReferenceDomain) (t : ℝ)
    (htrace : ∀ i : Fin 2,
      (stepTraceFamily.traceL 2 ENNReal.ofNat_ne_top (u i) : V → ℝ)
        =ᵐ[stepBoundaryData.σ.restrict stepOutletᶜ] fun x => example_10_1_3.boundary t x i)
    (i : Fin 2) :
    (stepInletTrace u i : V → ℝ) =ᵐ[stepBoundaryData.σ.restrict stepInlet]
      fun x => (boundaryRamp 5 t • planeVector (4 * x 1 * (1 - x 1)) 0) i := by
  filter_upwards [stepInletTrace_reference u t htrace i,
    ae_restrict_mem stepInlet_measurable] with x hx hface
  have ht : x 0 = -1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := ⟨hface.1, hface.2.1.le, hface.2.2.le⟩
  simpa [TransientFlowReferenceData.boundary, equation_10_7, example_10_1_3,
    backwardFacingStepData, example_3_1_2, ht] using hx

/-- Equation (10.8) with the actual arclength trace of the triangulated step.
Only the vertical component of the outlet trace contributes to circulation. -/
theorem equation_10_8_step (u : StokesVelocity stepReferenceDomain) (t : ℝ)
    (htrace : ∀ i : Fin 2,
      (stepTraceFamily.traceL 2 ENNReal.ofNat_ne_top (u i) : V → ℝ)
        =ᵐ[stepBoundaryData.σ.restrict stepOutletᶜ] fun x => example_10_1_3.boundary t x i) :
    weakMeanVorticity stepReferenceDomain u =
      ∫ x, stepOutletTrace u 1 x ∂stepBoundaryData.σ.restrict stepOutlet := by
  have hface : ∀ᵐ x ∂stepBoundaryData.σ.restrict stepOutletᶜ,
      x 0 = -1 → x ∈ stepInlet :=
    ae_mono Measure.restrict_le_self stepBoundary_ae_mem_inlet_of_x
  have hIn : ∀ᵐ x ∂stepBoundaryData.σ.restrict stepOutletᶜ,
      x 0 = -1 → stepBoundaryData.ν x 1 = 0 :=
    hface.mono fun x hx h => by rw [stepNormal_inlet (hx h), planeVector_one_coord]
  have hOut : ∀ᵐ x ∂stepBoundaryData.σ.restrict stepOutlet,
      stepBoundaryData.ν x = EuclideanSpace.single 0 1 :=
    (ae_restrict_mem stepOutlet_measurable).mono fun _ hx => stepNormal_outlet hx
  exact (equation_10_8 stepTraceFamily u t htrace hIn hOut).trans
    (integral_congr_ae (stepOutletTrace_ae u 1).symm)

/-- Outlet integration in the physical unit-speed coordinate, from the lower
wall to the upper wall. The measure embedding also applies to Sobolev traces. -/
theorem stepOutlet_integral_arclength (f : V → ℝ) :
    (∫ x in stepOutlet, f x ∂stepBoundaryData.σ) =
      ∫ y in (0 : ℝ)..2, f (backwardFacingStepOutletPoint y) := by
  have hi : Isometry backwardFacingStepOutletPoint := by
    have h : (fun t => planeVector 5 (-1 + t)) = backwardFacingStepOutletPoint := by
      funext t
      rw [backwardFacingStepOutletPoint, sub_eq_add_neg, add_comm t]
    rw [← h]
    exact stepVertical_param_isometry 5 (-1)
  rw [stepOutlet_arclength_param, hi.isClosedEmbedding.integral_map,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

/-- The Chapter 3 Stokes outlet pressure result on the physical arclength
measure of the same step. The regularity assumptions concern the outlet. -/
theorem stepStokes_outlet_pressure_integral {u : V → V} {p : V → ℝ}
    {U : Set V} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (houtlet : ∀ y ∈ Icc (-1 : ℝ) 1, planeVector 5 y ∈ U)
    (hs : StokesEquations stepDomain u p 0)
    (hwall₀ : u (planeVector 5 (-1)) 1 = 0) (hwall₁ : u (planeVector 5 1) 1 = 0)
    (htraction : ∀ y ∈ Ioo (-1 : ℝ) 1, planarPartial 0 (fun x => u x 0)
      (planeVector 5 y) - p (planeVector 5 y) = 0) :
    (∫ x in stepOutlet, p x ∂stepBoundaryData.σ) = 0 := by
  rw [stepOutlet_integral_arclength p]
  exact step_outlet_pressureMean hU hu houtlet hs hwall₀ hwall₁ htraction

/-- Continuity through the two no-slip walls gives zero vertical velocity at
the outlet endpoints, even when the prescribed trace is only given almost everywhere. -/
theorem stepOutlet_verticalVelocity_endpoints {u : V → V}
    (hu : ContinuousOn u (closure (stepReferenceDomain : Set V)))
    (hzero : ∀ᵐ x ∂stepBoundaryData.σ.restrict stepOutletᶜ, u x 1 = 0) :
    u (backwardFacingStepOutletPoint 0) 1 = 0 ∧ u (backwardFacingStepOutletPoint 2) 1 = 0 := by
  have hwall (i : Fin 4) (hi : i = 1 ∨ i = 3) :
      EqOn (fun x => u x 1) 0 (segment ℝ ((stepElem i).1 1) ((stepElem i).1 2)) := by
    let P := (stepElem i).1 1
    let Q := (stepElem i).1 2
    let E := openSegment ℝ P Q
    have hE : E ⊆ stepOutletᶜ := by
      intro x hx hx'
      change x 0 = 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx'
      change x ∈ openSegment ℝ P Q at hx
      rw [openSegment_eq_image_lineMap] at hx
      obtain ⟨t, _, rfl⟩ := hx
      rcases hi with rfl | rfl
      · have hy : AffineMap.lineMap P Q t 1 = 1 := by
          rw [stepCoord_lineMap]
          change (1 - t) * (planeVector (-1) 1) 1 + t * (planeVector 5 1) 1 = 1
          simp only [planeVector_one_coord]
          ring
        exact hx'.2.2.not_ge hy.ge
      · have hy : AffineMap.lineMap P Q t 1 = -1 := by
          rw [stepCoord_lineMap]
          change (1 - t) * (planeVector 5 (-1)) 1 + t * (planeVector 0 (-1)) 1 = -1
          simp only [planeVector_one_coord]
          ring
        exact hx'.2.1.not_ge hy.le
    have hm : stepBoundaryData.σ.restrict E = EuclideanSpace.edgeMeasure P Q :=
      stepFace_restrict ((stepBoundaryEdge_iff i 1).mpr (Or.inl rfl)) rfl
    have hz := ae_mono (Measure.restrict_mono hE le_rfl) hzero
    rw [hm] at hz
    exact EuclideanSpace.eqOn_segment_of_ae_eq
      (stepTriangulation.vertex_ne_vertex_add_one (stepElem i) 1)
      ((EuclideanSpace.proj 1).continuous.comp_continuousOn
        (hu.mono (stepTriangulation.segment_subset_closure (stepElem i) 1 2)))
      continuousOn_const hz
  constructor
  · have h := hwall 3 (Or.inr rfl) (left_mem_segment ℝ ((stepElem 3).1 1) ((stepElem 3).1 2))
    change u (planeVector 5 (-1)) 1 = 0 at h
    simpa only [backwardFacingStepOutletPoint, zero_sub] using h
  · have h := hwall 1 (Or.inl rfl) (right_mem_segment ℝ ((stepElem 1).1 1) ((stepElem 1).1 2))
    change u (planeVector 5 1) 1 = 0 at h
    norm_num [backwardFacingStepOutletPoint, h]

end StepBoundaryIdentities

end ElmanSilvesterWathen.Chapter10
