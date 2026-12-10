/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section01

/-!
# Elman, Silvester and Wathen, Chapter 8 opening and Section 8.1: Steady reference flows

The steady Navier–Stokes equations of [elman2014finite] add convection and forcing to
the Stokes equations. The boundary condition uses the trace of the velocity and viscous
normal derivative minus the normal pressure. The two dimensionless pressure scales give
coefficients appropriate for the Euler and Stokes models, respectively.

## Main definitions

* Equations (8.1)–(8.2), `ElmanSilvesterWathen.Chapter08.IsSteadyNavierStokes`.
* Equation (8.4), `ElmanSilvesterWathen.Chapter08.reynoldsNumber`.
* Equation (8.5), `ElmanSilvesterWathen.Chapter08.IsSteadyEuler`.

## Main results

* Equation (8.3), `ElmanSilvesterWathen.Chapter08.equation_8_3`, gives the inertial pressure
  scale. `ElmanSilvesterWathen.Chapter08.problem_8_1` gives the viscous pressure scale.
* Equations (8.6)–(8.7), `ElmanSilvesterWathen.Chapter08.example_8_1_1`, verify the
  classical mixed Poiseuille problem and its unforced Euler counterpart.
* Example 8.1.2, `ElmanSilvesterWathen.Chapter08.backwardFacingStepData`, gives the step
  data. The zero outlet pressure integral follows from the stated outlet trace identities.
* Example 8.1.3, `ElmanSilvesterWathen.Chapter08.regularizedCavityData`, gives cavity data.
* Example 8.1.4, `ElmanSilvesterWathen.Chapter08.blasiusPlateData`, gives the outer and
  two-sided plate data. The inviscid free stream satisfies both plate normals.

## Implementation notes

* The classical steady problem uses the Chapter 3 surface and continuous traces.
* The two scalings are equivalences of the interior equations. The Euler and Stokes
  conclusions describe limits of the coefficients at the equation level.
* The slit has two labelled faces at the same planar points, with opposite outward normals.

## Not formalized

* The general derivation of the outlet trace identities for the step geometry is pending.
* The one-sided trace operators and viscous boundary problem on the slit are pending.
* The numerical flow fields, recirculation and stability observations, and boundary-layer
  asymptotics of the reference examples are pending.
-/

namespace ElmanSilvesterWathen.Chapter08

open Set Filter MeasureTheory TopologicalSpace VectorField
open scoped Gradient InnerProductSpace Laplacian Topology

variable {n : ℕ}

/-- The $i$-th component of convection in (8.1) is the sum of velocity-weighted
coordinate derivatives of component $i$. -/
theorem transportDeriv_component (z u : FlowSpace n → FlowSpace n)
    (x : FlowSpace n) (i : Fin n) :
    transportDeriv z u x i =
      ∑ j, z x j * (fderiv ℝ u x (EuclideanSpace.single j 1)) i := by
  simpa [transportDeriv, Matrix.mulVec, dotProduct, EuclideanSpace.jacobian_apply, mul_comm]
    using EuclideanSpace.fderiv_apply_eq_jacobian_mulVec u x (z x) i

/-- **Equations (8.1)–(8.2)** of [elman2014finite]. A regular steady solution has positive
viscosity, $C^2$ interior velocity and $C^1$ interior pressure. Both fields are continuous
on the closure. Traction on the natural part uses a continuous extension of the interior
velocity derivative and the pressure trace. The essential part has positive surface measure,
and so does the natural part whenever it is prescribed. -/
structure IsSteadyNavierStokes {Ω : Opens (FlowSpace n)} (S : Chapter03.StokesSurface Ω)
    (ΓN : Set (FlowSpace n)) (ν : ℝ) (w u : FlowSpace n → FlowSpace n)
    (p : FlowSpace n → ℝ) (f : FlowSpace n → FlowSpace n) : Prop where
  /-- The kinematic viscosity is positive. -/
  viscosity_pos : 0 < ν
  /-- The region where natural traction is prescribed is measurable. -/
  natural_measurable : MeasurableSet ΓN
  /-- The natural region is on the physical boundary. -/
  natural_subset : ΓN ⊆ frontier (Ω : Set (FlowSpace n))
  /-- The essential boundary has positive surface measure. -/
  essential_pos : 0 < S.σ ΓNᶜ
  /-- A nonempty natural part has positive surface measure. -/
  natural_pos : ΓN.Nonempty → 0 < S.σ ΓN
  /-- Interior velocity regularity. -/
  velocity_regular : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n))
  /-- Interior pressure regularity. -/
  pressure_regular : ContDiffOn ℝ 1 p (Ω : Set (FlowSpace n))
  /-- The continuous extension of the velocity supplies the trace. -/
  velocity_continuous : ContinuousOn u (closure (Ω : Set (FlowSpace n)))
  /-- The continuous extension of the pressure supplies the pressure trace. -/
  pressure_continuous : ContinuousOn p (closure (Ω : Set (FlowSpace n)))
  /-- Momentum balance and incompressibility in the interior. -/
  equations : SteadyNavierStokesEquations (Ω : Set (FlowSpace n)) ν u p f
  /-- Equality of the velocity trace and the prescribed essential data. -/
  essential : u =ᵐ[S.σ.restrict ΓNᶜ] w
  /-- The continuously extended velocity derivative and pressure trace give zero traction. -/
  natural : ∃ D : FlowSpace n → FlowSpace n →L[ℝ] FlowSpace n,
    ContinuousOn D (closure (Ω : Set (FlowSpace n))) ∧
    EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n)) ∧
    ∀ᵐ x ∂S.σ.restrict ΓN, ν • D x (S.ν x) - p x • S.ν x = 0

private theorem steady_equations_add_pressure_const_iff (Ω : Set (FlowSpace n)) (ν c : ℝ)
    (u f : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) :
    SteadyNavierStokesEquations Ω ν u (fun x => p x + c) f ↔
      SteadyNavierStokesEquations Ω ν u p f := by
  simp [SteadyNavierStokesEquations, gradient, fderiv_add_const]

/-- For all-essential data in (8.2), adding a spatial constant to pressure preserves the
classical steady solution. -/
theorem steadyNavierStokes_add_pressure_const {Ω : Opens (FlowSpace n)}
    {S : Chapter03.StokesSurface Ω} {ν : ℝ} {w u f : FlowSpace n → FlowSpace n}
    {p : FlowSpace n → ℝ} (c : ℝ) (h : IsSteadyNavierStokes S ∅ ν w u p f) :
    IsSteadyNavierStokes S ∅ ν w u (fun x => p x + c) f where
  viscosity_pos := h.viscosity_pos
  natural_measurable := h.natural_measurable
  natural_subset := h.natural_subset
  essential_pos := h.essential_pos
  natural_pos := h.natural_pos
  velocity_regular := h.velocity_regular
  pressure_regular := h.pressure_regular.add contDiffOn_const
  velocity_continuous := h.velocity_continuous
  pressure_continuous := h.pressure_continuous.add continuousOn_const
  equations := (steady_equations_add_pressure_const_iff _ ν c u f p).2 h.equations
  essential := h.essential
  natural := by
    obtain ⟨D, hD, hDu, _⟩ := h.natural
    exact ⟨D, hD, hDu, by simp⟩

/-- For a fixed velocity and forcing on a connected open domain, two regular pressures
for (8.1) differ by a spatial constant. -/
theorem steadyNavierStokes_pressure_eq_add_const {Ω : Opens (FlowSpace n)}
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n))) {ν : ℝ}
    {u f : FlowSpace n → FlowSpace n} {p q : FlowSpace n → ℝ}
    (hp : DifferentiableOn ℝ p (Ω : Set (FlowSpace n)))
    (hq : DifferentiableOn ℝ q (Ω : Set (FlowSpace n)))
    (h : SteadyNavierStokesEquations Ω ν u p f)
    (h' : SteadyNavierStokesEquations Ω ν u q f) :
    ∃ c : ℝ, EqOn q (fun x => p x + c) (Ω : Set (FlowSpace n)) := by
  apply Ω.isOpen.exists_eq_add_of_fderiv_eq hΩ hq hp
  intro x hx
  have hg : (∇ q) x = (∇ p) x := add_left_cancel ((h' x hx).1.trans (h x hx).1.symm)
  rw [← toDual_gradient, ← toDual_gradient, hg]

/-- For classical solutions with the same velocity and forcing, the pressure gauge
relation extends to their continuous representatives on the closure. -/
theorem IsSteadyNavierStokes.pressure_eq_add_const {Ω : Opens (FlowSpace n)}
    {S : Chapter03.StokesSurface Ω} {ΓN : Set (FlowSpace n)}
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n))) {ν : ℝ}
    {w u f : FlowSpace n → FlowSpace n} {p q : FlowSpace n → ℝ}
    (h : IsSteadyNavierStokes S ΓN ν w u p f) (h' : IsSteadyNavierStokes S ΓN ν w u q f) :
    ∃ c : ℝ, EqOn q (fun x => p x + c) (closure (Ω : Set (FlowSpace n))) := by
  obtain ⟨c, hc⟩ := steadyNavierStokes_pressure_eq_add_const hΩ
    (h.pressure_regular.differentiableOn (by decide))
    (h'.pressure_regular.differentiableOn (by decide)) h.equations h'.equations
  exact ⟨c, hc.of_subset_closure h'.pressure_continuous
    (h.pressure_continuous.add continuousOn_const) subset_closure Subset.rfl⟩

/-- For fixed velocity and forcing on a connected domain, a natural boundary part
fixes the pressure gauge. The two classical pressures agree on the closure. -/
theorem IsSteadyNavierStokes.pressure_eq_of_natural_nonempty {Ω : Opens (FlowSpace n)}
    {S : Chapter03.StokesSurface Ω} {ΓN : Set (FlowSpace n)} (hΓN : ΓN.Nonempty)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n))) {ν : ℝ}
    {w u f : FlowSpace n → FlowSpace n} {p q : FlowSpace n → ℝ}
    (h : IsSteadyNavierStokes S ΓN ν w u p f) (h' : IsSteadyNavierStokes S ΓN ν w u q f) :
    EqOn q p (closure (Ω : Set (FlowSpace n))) := by
  obtain ⟨c, hc⟩ := h.pressure_eq_add_const hΩ h'
  obtain ⟨D, hDc, hDu, hp⟩ := h.natural
  obtain ⟨E, hEc, hEu, hq⟩ := h'.natural
  have hDE := Chapter03.stokes_derivative_trace_unique hDc hEc hDu hEu
  have hc_ae : ∀ᵐ _ ∂S.σ.restrict ΓN, c = 0 := by
    filter_upwards [hp, hq, ae_restrict_mem (μ := S.σ) h.natural_measurable,
      ae_mono Measure.restrict_le_self S.ae_unit_normal] with x hpx hqx hx hnorm
    have hx_closure := frontier_subset_closure (h.natural_subset hx)
    have hν : S.ν x ≠ 0 := by
      intro he
      simp [he] at hnorm
    have hs : c • S.ν x = 0 := by
      rw [← hDE hx_closure, hc hx_closure, add_smul, ← sub_sub, hpx, zero_sub,
        neg_eq_zero] at hqx
      exact hqx
    exact (smul_eq_zero.mp hs).resolve_right hν
  have hμ : S.σ.restrict ΓN ≠ 0 := by
    intro hzero
    have he : S.σ ΓN = 0 := by
      simpa using congrArg (fun (μ : Measure (FlowSpace n)) => μ univ) hzero
    exact (h.natural_pos hΓN).ne' he
  have hc0 := (Filter.eventually_const (t := ae_neBot.mpr hμ)).mp hc_ae
  simpa [hc0] using hc

/-- **Equation (8.5)** of [elman2014finite]. Steady incompressible Euler flow has
convective acceleration plus pressure gradient equal to the force, with zero divergence. -/
def IsSteadyEuler (Ω : Set (FlowSpace n)) (u : FlowSpace n → FlowSpace n)
    (p : FlowSpace n → ℝ) (f : FlowSpace n → FlowSpace n) : Prop :=
  ∀ x ∈ Ω, transportDeriv u u x + ∇ p x = f x ∧ EuclideanSpace.div u x = 0

/-- The Euler equations are the zero-viscosity interior equations. -/
theorem steadyNavierStokes_zero_viscosity_iff_euler (Ω : Set (FlowSpace n))
    (u f : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) :
    SteadyNavierStokesEquations Ω 0 u p f ↔ IsSteadyEuler Ω u p f := by
  simp [SteadyNavierStokesEquations, IsSteadyEuler]

/-- The inviscid wall condition prescribes the normal component of the continuous
velocity trace, including the impermeable case of a wall with zero normal speed. -/
def EulerNormalTrace {Ω : Opens (FlowSpace n)} (S : Chapter03.StokesSurface Ω)
    (Γ : Set (FlowSpace n)) (w u : FlowSpace n → FlowSpace n) : Prop :=
  ContinuousOn u (closure (Ω : Set (FlowSpace n))) ∧
    ∀ᵐ x ∂S.σ.restrict Γ, ⟪u x, S.ν x⟫_ℝ = ⟪w x, S.ν x⟫_ℝ

/-- **Equation (8.4)** of [elman2014finite]. The Reynolds number with reference velocity
$U$, reference length $L$, and kinematic viscosity $\nu$ is $UL/\nu$. -/
noncomputable def reynoldsNumber (U L ν : ℝ) : ℝ := U * L / ν

/-! ### Poiseuille flow -/

/-- **Equation (8.6)** of [elman2014finite]. The pressure for the Poiseuille profile at
viscosity $\nu$, with additive constant $c$. The velocity is the Chapter 3 parabolic profile. -/
noncomputable def poiseuilleFlow (ν c : ℝ) :
    (FlowSpace 2 → FlowSpace 2) × (FlowSpace 2 → ℝ) :=
  (Chapter03.poiseuilleVelocity, fun x => -2 * ν * x 0 + c)

private theorem poiseuille_pressure_outlet_normalization (ν : ℝ) :
    (poiseuilleFlow ν (2 * ν)).2 = ν • Chapter03.poiseuillePressure := by
  funext x
  change -2 * ν * x 0 + 2 * ν = ν * (-2 * x 0 + 2)
  ring

private theorem poiseuille_fderiv_horizontal (x : FlowSpace 2) :
    fderiv ℝ Chapter03.poiseuilleVelocity x (EuclideanSpace.single 0 1) = 0 := by
  let w : ℝ → FlowSpace 2 := fun t => Chapter03.planeVector (1 - t ^ 2) 0
  have hw : DifferentiableAt ℝ w ((EuclideanSpace.proj 1) x) := by
    unfold w Chapter03.planeVector
    fun_prop
  change fderiv ℝ (w ∘ (EuclideanSpace.proj 1)) x (EuclideanSpace.single 0 1) = 0
  have hd : DifferentiableAt ℝ (EuclideanSpace.proj 1 : FlowSpace 2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : FlowSpace 2 →L[ℝ] ℝ).differentiableAt
  rw [fderiv_comp x hw hd,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  simp

/-- The convective acceleration in Poiseuille flow vanishes everywhere. -/
theorem poiseuille_transport_zero (x : FlowSpace 2) :
    transportDeriv Chapter03.poiseuilleVelocity Chapter03.poiseuilleVelocity x = 0 := by
  change fderiv ℝ Chapter03.poiseuilleVelocity x
    ((1 - x 1 ^ 2) • EuclideanSpace.single 0 1 + 0 • EuclideanSpace.single 1 1) = 0
  simp [poiseuille_fderiv_horizontal]

private theorem gradient_const_smul (c : ℝ) (p : FlowSpace n → ℝ) (x : FlowSpace n) :
    (∇ (c • p)) x = c • (∇ p) x := by
  simp [gradient, fderiv_const_smul_field]

/-- A regular homogeneous Stokes solution gives a steady Navier–Stokes solution at
viscosity $\nu$ by multiplying the pressure by $\nu$ and balancing the convective acceleration
with forcing. This construction also scales the traction. -/
theorem IsSteadyNavierStokes.of_stokes {Ω : Opens (FlowSpace n)}
    {S : Chapter03.StokesSurface Ω} {ΓN : Set (FlowSpace n)} {ν : ℝ} (hν : 0 < ν)
    {w u f : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (h : Chapter03.IsClassicalStokesSolution S ΓN w 0 u p)
    (hf : EqOn (transportDeriv u u) f (Ω : Set (FlowSpace n))) :
    IsSteadyNavierStokes S ΓN ν w u (ν • p) f where
  viscosity_pos := hν
  natural_measurable := h.natural_measurable
  natural_subset := h.natural_subset
  essential_pos := h.essential_pos
  natural_pos := h.natural_pos
  velocity_regular := h.velocity_regular
  pressure_regular := h.pressure_regular.const_smul ν
  velocity_continuous := h.velocity_continuous
  pressure_continuous := continuousOn_const.smul h.pressure_continuous
  equations := by
    intro x hx
    obtain ⟨hm, hd⟩ := h.equations x hx
    change -Δ u x + ∇ p x = 0 at hm
    refine ⟨?_, hd⟩
    rw [gradient_const_smul, ← smul_neg, add_right_comm, ← smul_add, hm, smul_zero, zero_add]
    exact hf hx
  essential := h.essential
  natural := by
    obtain ⟨D, hD, hDu, ht⟩ := h.natural
    refine ⟨D, hD, hDu, ht.mono fun x hx => ?_⟩
    change ν • D x (S.ν x) - (ν * p x) • S.ν x = 0
    rw [← smul_smul, ← smul_sub]
    change D x (S.ν x) - p x • S.ν x = 0 at hx
    rw [hx, smul_zero]

/-- **Example 8.1.1, equations (8.6)–(8.7)** of [elman2014finite]. At positive viscosity,
the Poiseuille pair with pressure zero at the outlet satisfies the classical mixed problem.
The same velocity with any constant pressure satisfies the unforced Euler equations. -/
theorem example_8_1_1 (ν : ℝ) (hν : 0 < ν) :
    IsSteadyNavierStokes Chapter03.squareStokesSurface Chapter03.poiseuilleOutlet ν
      Chapter03.poiseuilleData.wallVelocity (poiseuilleFlow ν (2 * ν)).1
      (poiseuilleFlow ν (2 * ν)).2 0 ∧
    ∀ c : ℝ, IsSteadyEuler Chapter03.squareStokesDomain Chapter03.poiseuilleVelocity
      (fun _ => c) 0 := by
  constructor
  · rw [poiseuille_pressure_outlet_normalization]
    exact IsSteadyNavierStokes.of_stokes hν Chapter03.example_3_1_1 fun x _ =>
      poiseuille_transport_zero x
  · intro c x hx
    exact ⟨by simp [poiseuille_transport_zero],
      (Chapter03.poiseuille_satisfies_stokes _ x hx).2⟩

/-- **Equation (8.7)** of [elman2014finite] for the Poiseuille pair. On the outlet
$x=1$ the first component of traction and the horizontal derivative of the vertical
velocity both vanish. -/
theorem poiseuille_outlet_components (ν y : ℝ) :
    ν * (fderiv ℝ (poiseuilleFlow ν (2 * ν)).1 (Chapter03.planeVector 1 y)
        (EuclideanSpace.single 0 1)) 0 -
        (poiseuilleFlow ν (2 * ν)).2 (Chapter03.planeVector 1 y) = 0 ∧
      (fderiv ℝ (poiseuilleFlow ν (2 * ν)).1 (Chapter03.planeVector 1 y)
        (EuclideanSpace.single 0 1)) 1 = 0 := by
  simp [poiseuilleFlow, poiseuille_fderiv_horizontal]

/-! ### Dimensionless equations -/

/-- Pull a field back by $x=L\xi$ and multiply its value by $a$. For the dimensionless
velocity take $a=1/U$. For dimensionless pressure take the reciprocal pressure scale. -/
noncomputable def rescaleField {F : Type*} [SMul ℝ F] (a L : ℝ)
    (f : FlowSpace n → F) : FlowSpace n → F :=
  a • fun ξ => f (L • ξ)

/-- The dimensionless domain consists of the points whose physical image lies in the domain. -/
def dimensionlessDomain (L : ℝ) (Ω : Set (FlowSpace n)) : Set (FlowSpace n) :=
  (L • ·) ⁻¹' Ω

/-- The dimensionless flow equations, with separate diffusion and convection coefficients. -/
def DimensionlessFlowEquations (Ω : Set (FlowSpace n)) (d c : ℝ)
    (u : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) (f : FlowSpace n → FlowSpace n) : Prop :=
  ∀ x ∈ Ω, -(d • Δ u x) + c • transportDeriv u u x + ∇ p x = f x ∧
    EuclideanSpace.div u x = 0

private theorem fderiv_rescaleField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a L : ℝ) (f : FlowSpace n → F) (ξ : FlowSpace n) :
    fderiv ℝ (rescaleField a L f) ξ = (a * L) • fderiv ℝ f (L • ξ) := by
  rw [rescaleField, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]

private theorem gradient_rescaleField (a L : ℝ) (p : FlowSpace n → ℝ) (ξ : FlowSpace n) :
    (∇ (rescaleField a L p)) ξ = (a * L) • (∇ p) (L • ξ) := by
  simp [gradient, fderiv_rescaleField]

private theorem div_rescaleField (a L : ℝ) (u : FlowSpace n → FlowSpace n) (ξ : FlowSpace n) :
    EuclideanSpace.div (rescaleField a L u) ξ = (a * L) * EuclideanSpace.div u (L • ξ) := by
  simp only [EuclideanSpace.div, fderiv_rescaleField, smul_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem transport_rescaleField (a L : ℝ) (u : FlowSpace n → FlowSpace n) (ξ : FlowSpace n) :
    transportDeriv (rescaleField a L u) (rescaleField a L u) ξ =
      (a * a * L) • transportDeriv u u (L • ξ) := by
  rw [transportDeriv, fderiv_rescaleField]
  simp [rescaleField, transportDeriv, smul_smul, mul_left_comm, mul_comm]

private theorem laplacian_rescaleField {Ω : Set (FlowSpace n)} (hΩ : IsOpen Ω)
    {u : FlowSpace n → FlowSpace n} (hu : ContDiffOn ℝ 2 u Ω) (a L : ℝ)
    {ξ : FlowSpace n} (hξ : L • ξ ∈ Ω) :
    Δ (rescaleField a L u) ξ = (a * L ^ 2) • Δ u (L • ξ) := by
  let g : FlowSpace n →L[ℝ] FlowSpace n := L • ContinuousLinearMap.id ℝ (FlowSpace n)
  have hx : ξ ∈ g ⁻¹' Ω := hξ
  have hpre : IsOpen (g ⁻¹' Ω) := hΩ.preimage g.continuous
  have hgξ : g ξ ∈ Ω := hx
  have huc := hu.contDiffAt (hΩ.mem_nhds hgξ)
  have hc : ContDiffAt ℝ 2 (u ∘ g) ξ := huc.comp ξ g.contDiff.contDiffAt
  have hD := g.iteratedFDerivWithin_comp_right hu hΩ.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hc hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn huc hgξ] at hD
  have hD₂ : iteratedFDeriv ℝ 2 (u ∘ g) ξ = L ^ 2 • iteratedFDeriv ℝ 2 u (L • ξ) := by
    rw [hD]
    apply ContinuousMultilinearMap.ext
    intro v
    change iteratedFDeriv ℝ 2 u (L • ξ) (fun i => L • v i) =
      L ^ 2 • iteratedFDeriv ℝ 2 u (L • ξ) v
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  have hΔ : Δ (u ∘ g) ξ = L ^ 2 • Δ u (L • ξ) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, hD₂,
      smul_apply, Finset.smul_sum]
  change Δ (a • (u ∘ g)) ξ = _
  rw [InnerProductSpace.laplacian_smul a hc, hΔ, smul_smul]

private theorem rescale_equations_iff {Ω : Opens (FlowSpace n)} {ν a b L k d c : ℝ}
    {u f : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n))) (ha : a ≠ 0)
    (hL : L ≠ 0) (hk : k ≠ 0)
    (hd : d * (a * L ^ 2) = k * ν) (hc : c * (a * a * L) = k) (hp : b * L = k) :
    SteadyNavierStokesEquations Ω ν u p f ↔
      DimensionlessFlowEquations (dimensionlessDomain L Ω) d c
        (rescaleField a L u) (rescaleField b L p) (rescaleField k L f) := by
  have hlocal (ξ : FlowSpace n) (hξ : L • ξ ∈ Ω) :
      (-(d • Δ (rescaleField a L u) ξ) +
          c • transportDeriv (rescaleField a L u) (rescaleField a L u) ξ +
          ∇ (rescaleField b L p) ξ = rescaleField k L f ξ ∧
        EuclideanSpace.div (rescaleField a L u) ξ = 0) ↔
      (-(ν • Δ u (L • ξ)) + transportDeriv u u (L • ξ) + ∇ p (L • ξ) = f (L • ξ) ∧
        EuclideanSpace.div u (L • ξ) = 0) := by
    rw [laplacian_rescaleField Ω.isOpen hu a L hξ, transport_rescaleField, gradient_rescaleField,
      div_rescaleField, smul_smul, smul_smul, hd, hc, hp]
    change (-((k * ν) • Δ u (L • ξ)) + k • transportDeriv u u (L • ξ) +
      k • ∇ p (L • ξ) = k • f (L • ξ) ∧
      (a * L) * EuclideanSpace.div u (L • ξ) = 0) ↔ _
    simp only [← smul_smul, ← smul_neg, ← smul_add, (smul_right_injective _ hk).eq_iff,
      mul_eq_zero, mul_ne_zero ha hL, false_or]
  constructor
  · intro h ξ hξ
    exact (hlocal ξ hξ).2 (h _ hξ)
  · intro h x hx
    have he : L • (L⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hL, one_smul]
    have hξ : L • (L⁻¹ • x) ∈ Ω := by rwa [he]
    simpa only [he] using (hlocal (L⁻¹ • x) hξ).1 (h _ hξ)

/-- **Equation (8.3)** of [elman2014finite]. Under $x=L\xi$, divide the velocity by
$U$ and pressure by $U^2$. Viscosity becomes $1/\mathcal R$, the convection coefficient
is one, and the pulled-back force is multiplied by $L/U^2$. -/
theorem equation_8_3 (Ω : Opens (FlowSpace n)) {ν U L : ℝ}
    (hν : 0 < ν) (hU : 0 < U) (hL : 0 < L)
    {u f : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n))) :
    SteadyNavierStokesEquations Ω ν u p f ↔
      DimensionlessFlowEquations (dimensionlessDomain L Ω) (reynoldsNumber U L ν)⁻¹ 1
        (rescaleField U⁻¹ L u) (rescaleField (U ^ 2)⁻¹ L p)
        (rescaleField (L / U ^ 2) L f) := by
  apply rescale_equations_iff hu (inv_ne_zero hU.ne') hL.ne'
    (div_ne_zero hL.ne' (pow_ne_zero _ hU.ne'))
  all_goals try unfold reynoldsNumber
  all_goals field_simp [hν.ne', hU.ne', hL.ne']

/-- **Problem 8.1** of [elman2014finite]. For the pressure scale $\nu U/L$, viscosity
becomes one, convection acquires the coefficient $\mathcal R$, and the pulled-back
force is multiplied by $L^2/(\nu U)$. -/
theorem problem_8_1 (Ω : Opens (FlowSpace n)) {ν U L : ℝ}
    (hν : 0 < ν) (hU : 0 < U) (hL : 0 < L)
    {u f : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n))) :
    SteadyNavierStokesEquations Ω ν u p f ↔
      DimensionlessFlowEquations (dimensionlessDomain L Ω) 1 (reynoldsNumber U L ν)
        (rescaleField U⁻¹ L u) (rescaleField (ν * U / L)⁻¹ L p)
        (rescaleField (L ^ 2 / (ν * U)) L f) := by
  apply rescale_equations_iff hu (inv_ne_zero hU.ne') hL.ne'
    (div_ne_zero (pow_ne_zero _ hL.ne') (mul_ne_zero hν.ne' hU.ne'))
  all_goals try unfold reynoldsNumber
  all_goals field_simp [hν.ne', hU.ne', hL.ne']

/-- Removing diffusion from the inertially scaled equation gives Euler's equation. -/
theorem dimensionless_zero_diffusion_iff_euler (Ω : Set (FlowSpace n))
    (u f : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) :
    DimensionlessFlowEquations Ω 0 1 u p f ↔ IsSteadyEuler Ω u p f := by
  simp [DimensionlessFlowEquations, IsSteadyEuler]

/-- Removing convection from the viscously scaled equation gives the Stokes equation. -/
theorem dimensionless_zero_convection_iff_stokes (Ω : Set (FlowSpace n))
    (u f : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) :
    DimensionlessFlowEquations Ω 1 0 u p f ↔ StokesEquations Ω u p f := by
  simp [DimensionlessFlowEquations, StokesEquations]

/-- At large Reynolds number the inertial diffusion coefficient tends to zero. -/
theorem inverse_reynolds_tendsto_zero :
    Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero

/-- At fixed velocity and length scales the viscous convection coefficient tends to
zero as viscosity tends to infinity. -/
theorem reynolds_tendsto_zero_atTop_viscosity (U L : ℝ) :
    Tendsto (reynoldsNumber U L) atTop (𝓝 0) := by
  change Tendsto (fun ν : ℝ => U * L / ν) atTop (𝓝 0)
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero : Tendsto (fun ν : ℝ => ν⁻¹) atTop (𝓝 0)).const_mul (U * L)

/-! ### Remaining reference data -/

/-- The backward-facing step inherits the Chapter 3 channel and boundary values.
The inlet has peak speed one and the body force is zero. -/
noncomputable def backwardFacingStepData :
    Chapter03.StokesReferenceData × (FlowSpace 2 → FlowSpace 2) :=
  (Chapter03.example_3_1_2 1, 0)

/-- With reference height two and speed one, the step Reynolds number is $2/\nu$. -/
theorem backwardFacingStep_reynoldsNumber (ν : ℝ) :
    reynoldsNumber 1 2 ν = 2 / ν := by simp [reynoldsNumber]

/-- The right edge of the step channel, measured from its lower wall. -/
noncomputable def backwardFacingStepOutletPoint (t : ℝ) : FlowSpace 2 :=
  Chapter03.planeVector 5 (t - 1)

section StepOutlet

variable (D : FlowSpace 2 → FlowSpace 2 →L[ℝ] FlowSpace 2)

/-- The horizontal derivative of the horizontal outlet velocity. -/
noncomputable def stepOutletXX (t : ℝ) : ℝ :=
  D (backwardFacingStepOutletPoint t) (EuclideanSpace.single 0 1) 0

/-- The vertical derivative of the vertical outlet velocity. -/
noncomputable def stepOutletYY (t : ℝ) : ℝ :=
  D (backwardFacingStepOutletPoint t) (EuclideanSpace.single 1 1) 1

/-- **Example 8.1.2** of [elman2014finite]. Let `D` give the velocity differential
along the right edge of the channel. If its vertical component differentiates the
vertical velocity trace, the two wall endpoint velocities vanish, and incompressibility
and homogeneous viscous traction hold on the open outlet, the outlet pressure has
zero integral. The coordinate `t` is arclength measured upward from the lower wall. -/
theorem backwardFacingStep_mean_outflow_pressure (ν : ℝ)
    {u : FlowSpace 2 → FlowSpace 2} {p : FlowSpace 2 → ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt
      (fun r => u (backwardFacingStepOutletPoint r) 1) (stepOutletYY D t) t)
    (hint : IntervalIntegrable (stepOutletYY D) volume 0 2)
    (hbottom : u (backwardFacingStepOutletPoint 0) 1 = 0)
    (htop : u (backwardFacingStepOutletPoint 2) 1 = 0)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) 2, stepOutletXX D t + stepOutletYY D t = 0)
    (htraction : ∀ t ∈ Ioo (0 : ℝ) 2,
      ν • D (backwardFacingStepOutletPoint t) (EuclideanSpace.single 0 1) -
        p (backwardFacingStepOutletPoint t) • EuclideanSpace.single 0 1 = 0) :
    (∫ y in (-1 : ℝ)..1, p (Chapter03.planeVector 5 y)) = 0 := by
  have h := Chapter03.channelOutletPressureMean (H := 2) (by norm_num)
    (v := fun t => ν * u (backwardFacingStepOutletPoint t) 1)
    (dy := fun t => ν * stepOutletYY D t) (dx := fun t => ν * stepOutletXX D t)
    (p := fun t => p (backwardFacingStepOutletPoint t)) (s := fun _ => 0)
    (fun t ht => (hderiv t ht).const_mul ν) (hint.const_mul ν)
    (by simp) (by rw [hbottom, mul_zero]) (by rw [htop, mul_zero])
    (fun t ht => by rw [← mul_add, hdiv t ht, mul_zero])
    (fun t ht => by
      have hcomp := congrArg (fun x : FlowSpace 2 => x 0) (htraction t ht)
      simpa [stepOutletXX] using hcomp)
  simp only [intervalIntegral.integral_zero, neg_zero] at h
  change (∫ t in (0 : ℝ)..2, (fun y => p (Chapter03.planeVector 5 y)) (t - 1)) = 0 at h
  have hshift := intervalIntegral.integral_comp_sub_right
    (a := (0 : ℝ)) (b := 2) (fun y => p (Chapter03.planeVector 5 y)) 1
  norm_num at hshift
  exact hshift.symm.trans h

end StepOutlet

/-- The steady cavity uses the Chapter 3 regularized lid and zero body force. -/
noncomputable def regularizedCavityData :
    Chapter03.StokesReferenceData × (FlowSpace 2 → FlowSpace 2) :=
  (Chapter03.example_3_1_3 .regularized, 0)

/-- The Blasius channel is the open rectangle with the flat plate removed. -/
def blasiusDomain : Set (FlowSpace 2) :=
  {x | x 0 ∈ Ioo (-1 : ℝ) 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1} \
    {x | x 0 ∈ Icc (0 : ℝ) 5 ∧ x 1 = 0}

/-- The slit channel is open because the removed plate is closed. -/
theorem isOpen_blasiusDomain : IsOpen blasiusDomain :=
  ((isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)).sdiff
    ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const))

/-- The two wall faces of the slit are indexed by the fluid side from which they are
approached. Both have the same planar coordinates. -/
inductive PlateSide
  | upper
  | lower

/-- On the plate the upper fluid region has downward outward normal, and the lower
fluid region has upward outward normal. -/
noncomputable def plateOutwardNormal : PlateSide → FlowSpace 2
  | .upper => EuclideanSpace.single 1 (-1)
  | .lower => EuclideanSpace.single 1 1

/-- The constant free-stream velocity in the Blasius example. -/
noncomputable def blasiusFreeStream : FlowSpace 2 := Chapter03.planeVector 1 0

/-- **Example 8.1.4** of [elman2014finite]. The datum records the slit domain, outer
inlet and wall velocity, open outlet with zero traction, stationary plate data indexed
by the two faces, and zero body force. The face data are suitable for separate one-sided
traces. The trace operators on the slit are additional geometric structure. -/
structure BlasiusReferenceData where
  /-- The channel and its outer boundary conditions. -/
  outer : Chapter03.StokesReferenceData
  /-- The prescribed velocity on each plate face, parameterized by the plate coordinate. -/
  plateVelocity : PlateSide → ℝ → FlowSpace 2
  /-- The body force. -/
  force : FlowSpace 2 → FlowSpace 2

/-- The data of the steady plate problem with zero velocity prescribed on both slit faces. -/
noncomputable def blasiusPlateData : BlasiusReferenceData where
  outer := {
    domain := blasiusDomain
    essentialBoundary :=
      {x | x 0 = -1 ∧ x 1 ∈ Icc (-1 : ℝ) 1} ∪
        {x | x 0 ∈ Icc (-1 : ℝ) 5 ∧ (x 1 = -1 ∨ x 1 = 1)}
    naturalBoundary := {x | x 0 = 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}
    outletNormal := fun _ => EuclideanSpace.single 0 1
    wallVelocity := fun _ => blasiusFreeStream
    traction := 0 }
  plateVelocity := fun _ _ => 0
  force := 0

/-- With reference length five and speed one, the plate Reynolds number is $5/\nu$. -/
theorem blasius_reynoldsNumber (ν : ℝ) : reynoldsNumber 1 5 ν = 5 / ν := by
  simp [reynoldsNumber]

/-- The constant free stream with constant pressure solves the unforced Euler equations
on the slit domain, and has zero normal velocity on both plate faces. -/
theorem blasius_inviscid_solution (c : ℝ) :
    IsSteadyEuler blasiusDomain (fun _ => blasiusFreeStream) (fun _ => c)
      blasiusPlateData.force ∧
    ∀ side, ⟪blasiusFreeStream, plateOutwardNormal side⟫_ℝ = 0 := by
  constructor
  · intro x _
    simp [blasiusPlateData, transportDeriv, EuclideanSpace.div]
  · intro side
    cases side <;> simp [blasiusFreeStream, plateOutwardNormal, EuclideanSpace.inner_single_right]

end ElmanSilvesterWathen.Chapter08
