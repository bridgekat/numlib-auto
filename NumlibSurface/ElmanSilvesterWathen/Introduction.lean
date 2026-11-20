/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.EuclideanVectorField
import Numlib.Analysis.Sobolev.Boundary.Data
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# Models of incompressible fluid flow

The introduction of [elman2014finite] defines the classical local equations for homogeneous
incompressible fluids and for transport of scalar quantities. Flow takes place in a Euclidean
domain. The velocity, pressure and forcing can depend on time. The equations for steady flow
use pressure divided by the constant fluid density, while the Stokes equations also absorb
viscosity into the velocity. The equations below are interior equations evaluated pointwise.
The no-penetration condition separately specifies vanishing normal velocity at the boundary.

## Deviations from the source

* **Newtonian shear stress** (correction). With the printed definition of the strain,
  its row divergence in incompressible flow is half the vector Laplacian. The stress uses
  twice the strain so that the dynamic viscosity is the coefficient of the Laplacian.
  See `ElmanSilvesterWathen.newtonianShearStress`.
* **Fluid potential** (correction). The negative line integral gives the book's convention
  $u=-\nabla\phi$. See `ElmanSilvesterWathen.flowPotential`.

## Not formalized

* The integral-to-local balance laws, path independence of the potential, the Bernoulli
  formula and the divergence of the Newtonian stress are pending.
-/

open scoped Gradient InnerProductSpace Laplacian Topology
open EuclideanSpace VectorField

namespace ElmanSilvesterWathen

/-- The Euclidean coordinate space for an $n$-dimensional flow. -/
abbrev FlowSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- In the introduction of [elman2014finite], the velocity of a fluid particle is the
time derivative of its position. -/
noncomputable def velocity (path : ℝ → FlowSpace n) (t : ℝ) : FlowSpace n :=
  deriv path t

/-- In the introduction of [elman2014finite], local conservation of mass is
$\partial_t\rho + \operatorname{div}(\rho u)=0$ on the time interval and spatial domain. -/
def continuityEquation (I : Set ℝ) (Ω : Set (FlowSpace n)) (ρ : ℝ × FlowSpace n → ℝ)
    (u : ℝ × FlowSpace n → FlowSpace n) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    deriv (fun s => ρ (s, x)) t + EuclideanSpace.div (fun y => ρ (t, y) • u (t, y)) x = 0

/-- In the introduction of [elman2014finite], for a constant nonzero density,
conservation of mass is equivalent to vanishing velocity divergence. -/
theorem continuityEquation_iff_divergence_eq_zero (I : Set ℝ) (Ω : Set (FlowSpace n))
    {ρ : ℝ} (hρ : ρ ≠ 0) (u : ℝ × FlowSpace n → FlowSpace n) :
    continuityEquation I Ω (fun _ => ρ) u ↔
      ∀ t ∈ I, ∀ x ∈ Ω, EuclideanSpace.div (fun y => u (t, y)) x = 0 := by
  unfold continuityEquation
  simp only [deriv_const, zero_add]
  change (∀ t ∈ I, ∀ x ∈ Ω, EuclideanSpace.div (ρ • fun y => u (t, y)) x = 0) ↔ _
  simp [EuclideanSpace.div_smul, hρ]

/-- The convective derivative in the introduction of [elman2014finite] is the derivative
of a spacetime field in direction $(1,u(t,x))$. At points of differentiability this is
$\partial_t q+(u\cdot\nabla)q$ by `VectorField.materialDeriv_eq`. -/
noncomputable abbrev convectiveDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × FlowSpace n → FlowSpace n) (q : ℝ × FlowSpace n → F) (t : ℝ) (x : FlowSpace n) : F :=
  materialDeriv u q t x

/-- In the introduction of [elman2014finite], the acceleration along a particle path
following a differentiable fluid velocity is the convective derivative of that velocity. -/
theorem particle_acceleration {u : ℝ × FlowSpace n → FlowSpace n} {path : ℝ → FlowSpace n} {t : ℝ}
    (hpath : ∀ᶠ s in nhds t, HasDerivAt path (u (s, path s)) s)
    (hu : DifferentiableAt ℝ u (t, path t)) :
    deriv (velocity path) t = convectiveDerivative u u t (path t) := by
  have ht : HasDerivAt path (u (t, path t)) t :=
    hpath.self_of_nhds (p := fun s => HasDerivAt path (u (s, path s)) s)
  have hder := hasDerivAt_along_of_hasFDerivAt ht hu
  exact (hder.congr_of_eventuallyEq (hpath.mono fun s hs => hs.deriv)).deriv

/-- The Euler equations in the introduction of [elman2014finite] for an ideal
incompressible fluid equate the material acceleration with the sum of the body force per
unit mass and $-\nabla p/\rho$. The velocity has zero divergence. -/
def EulerEquations (I : Set ℝ) (Ω : Set (FlowSpace n)) (ρ : ℝ)
    (u : ℝ × FlowSpace n → FlowSpace n) (p : ℝ × FlowSpace n → ℝ)
    (f : ℝ × FlowSpace n → FlowSpace n) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    convectiveDerivative u u t x = -(1 / ρ) • (∇ fun y => p (t, y)) x + f (t, x) ∧
      EuclideanSpace.div (fun y => u (t, y)) x = 0

/-- The impermeable container condition in the introduction of [elman2014finite] sets the
normal component of the velocity to zero at each boundary point. -/
def NoPenetration (Ω : Set (FlowSpace n)) (normal u : FlowSpace n → FlowSpace n) : Prop :=
  ∀ x ∈ frontier Ω, ⟪u x, normal x⟫_ℝ = 0

/-- In the introduction of [elman2014finite], the vorticity is the curl of the velocity. -/
noncomputable abbrev vorticity (u : FlowSpace 3 → FlowSpace 3) (x : FlowSpace 3) : FlowSpace 3 :=
  curl u x

/-- A velocity field is irrotational on the domain when its vorticity vanishes there,
as in the introduction of [elman2014finite]. -/
def Irrotational (Ω : Set (FlowSpace 3)) (u : FlowSpace 3 → FlowSpace 3) : Prop :=
  ∀ x ∈ Ω, vorticity u x = 0

/-- The fluid potential in the introduction of [elman2014finite] is a signed line
integral of velocity along a path from a reference point to the target point.

## Deviations from the source

* **Correction.** The printed integral has a positive sign but the text subsequently uses
  $u=-\nabla\phi$. With the path oriented from the reference point to the target, it is the
  negative line integral that yields that gradient convention. -/
noncomputable def flowPotential {a b : FlowSpace 3} (u : FlowSpace 3 → FlowSpace 3)
    (path : Path a b) : ℝ :=
  -curveIntegral (fun x => innerSL ℝ (u x)) path

/-- The Poisson equation in the introduction of [elman2014finite] is $-\Delta\phi=f$
throughout the domain. Laplace's equation is the case of zero forcing. -/
def PoissonEquation (Ω : Set (FlowSpace n)) (φ f : FlowSpace n → ℝ) : Prop :=
  ∀ x ∈ Ω, -Δ φ x = f x

/-- The potential of a divergence-free velocity of the form $u=-\nabla\phi$ on an open
domain satisfies Laplace's equation, as in the introduction of [elman2014finite]. -/
theorem laplace_flowPotential {Ω : Set (FlowSpace n)} (hΩ : IsOpen Ω)
    {u : FlowSpace n → FlowSpace n} {φ : FlowSpace n → ℝ}
    (hpotential : Set.EqOn u (-(∇ φ)) Ω) (hdiv : ∀ x ∈ Ω, EuclideanSpace.div u x = 0) :
    PoissonEquation Ω φ 0 := by
  intro x hx
  have hEq : u =ᶠ[nhds x] -(∇ φ) := Filter.Eventually.mono (p := fun y => y ∈ Ω) (hΩ.mem_nhds hx)
    (fun _ hy => hpotential hy)
  have hdiv_x := hdiv x hx
  have heq : EuclideanSpace.div u x = EuclideanSpace.div (-(∇ φ)) x := by
    simp only [EuclideanSpace.div, hEq.fderiv_eq]
  rw [heq, EuclideanSpace.div_neg, EuclideanSpace.div_gradient_eq_laplacian] at hdiv_x
  exact hdiv_x

/-- The total pressure in the introduction of [elman2014finite] is the sum of the pressure,
the kinetic term $\rho |u|^2/2$, and the body force potential term $\rho\Xi$. -/
noncomputable def totalPressure (ρ : ℝ) (u : FlowSpace n) (p Ξ : ℝ) : ℝ :=
  ρ / 2 * ⟪u, u⟫_ℝ + p + ρ * Ξ

/-- The rate-of-strain tensor in the introduction of [elman2014finite] is the symmetric
part of the velocity Jacobian. -/
noncomputable abbrev rateOfStrain (u : FlowSpace n → FlowSpace n) (x : FlowSpace n) :
    Matrix (Fin n) (Fin n) ℝ :=
  strain u x

/-- The shear stress of a Newtonian fluid is
$2\mu\epsilon(u) + \lambda\operatorname{tr}(\epsilon(u)) I$.

## Deviations from the source

* **Correction.** The constitutive relation in the introduction of [elman2014finite] uses
  $\mu\epsilon(u)$ but the divergence formula on the same page treats $\epsilon(u)$ as the
  sum of the Jacobian and its transpose. With the preceding definition of strain as their
  average, the factor $2$ gives $\mu\Delta u$ for the divergence of stress in incompressible
  flow, retaining the book's interpretation of $\mu$ in the momentum equation. -/
noncomputable def newtonianShearStress (μ κ : ℝ) (u : FlowSpace n → FlowSpace n) (x : FlowSpace n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 * μ) • rateOfStrain u x + (κ * Matrix.trace (rateOfStrain u x)) • 1

/-- For incompressible flow, the trace contribution to the Newtonian shear stress vanishes,
as in the introduction of [elman2014finite]. -/
theorem newtonianShearStress_of_divergence_eq_zero (μ κ : ℝ)
    {u : FlowSpace n → FlowSpace n} {x : FlowSpace n} (h : EuclideanSpace.div u x = 0) :
    newtonianShearStress μ κ u x = (2 * μ) • rateOfStrain u x := by
  have htrace : Matrix.trace (jacobian u x) = 0 := h
  simp [newtonianShearStress, htrace]

/-- The unsteady Navier–Stokes equations in the introduction of [elman2014finite] equate
$\rho D_t u$ with the sum of the pressure force, viscous force and body force, with
zero velocity divergence. -/
def NavierStokesEquations (I : Set ℝ) (Ω : Set (FlowSpace n)) (ρ μ : ℝ)
    (u : ℝ × FlowSpace n → FlowSpace n) (p : ℝ × FlowSpace n → ℝ)
    (f : ℝ × FlowSpace n → FlowSpace n) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    ρ • convectiveDerivative u u t x =
      -(∇ fun y => p (t, y)) x + μ • (Δ fun y => u (t, y)) x + ρ • f (t, x) ∧
      EuclideanSpace.div (fun y => u (t, y)) x = 0

/-- The kinematic viscosity in the introduction of [elman2014finite] is the ratio of
dynamic viscosity to density. -/
noncomputable def kinematicViscosity (μ ρ : ℝ) : ℝ :=
  μ / ρ

/-- The steady Navier–Stokes equations in the introduction of [elman2014finite] are
$-\nu\Delta u+(u\cdot\nabla)u+\nabla p=f$ and $\operatorname{div}u=0$, where $p$ is
the pressure scaled by density. -/
def SteadyNavierStokesEquations (Ω : Set (FlowSpace n)) (ν : ℝ)
    (u : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) (f : FlowSpace n → FlowSpace n) : Prop :=
  ∀ x ∈ Ω, -(ν • Δ u x) + transportDeriv u u x + ∇ p x = f x ∧ EuclideanSpace.div u x = 0

/-- On time-independent data, the unsteady incompressible Navier–Stokes equations
of the introduction of [elman2014finite] reduce to the steady equations with kinematic
viscosity $\mu/\rho$ and pressure scaled by $1/\rho$. The time set must be nonempty. -/
theorem steadyNavierStokes_iff_unsteady_const {I : Set ℝ} (hI : I.Nonempty)
    (Ω : Set (FlowSpace n)) {ρ : ℝ} (hρ : ρ ≠ 0) (μ : ℝ)
    (u : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) (f : FlowSpace n → FlowSpace n)
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x) :
    SteadyNavierStokesEquations Ω (kinematicViscosity μ ρ) u (ρ⁻¹ • p) f ↔
      NavierStokesEquations I Ω ρ μ (fun a => u a.2) (fun a => p a.2) (fun a => f a.2) := by
  have hgrad (x : FlowSpace n) : ∇ (ρ⁻¹ • p) x = ρ⁻¹ • ∇ p x := by
    simp only [gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  have hscale (x : FlowSpace n) (hx : x ∈ Ω) (t : ℝ) :
      ρ • convectiveDerivative (fun a => u a.2) (fun a => u a.2) t x =
          -∇ p x + μ • Δ u x + ρ • f x ↔
        -(kinematicViscosity μ ρ • Δ u x) + transportDeriv u u x + ∇ (ρ⁻¹ • p) x = f x := by
    rw [convectiveDerivative, materialDeriv_time_independent (hu x hx), hgrad, kinematicViscosity]
    constructor
    · intro h
      have he := congrArg (ρ⁻¹ • ·) h
      simp only [smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hρ, one_smul,
        ← div_eq_inv_mul] at he
      rw [he]
      abel
    · intro h
      have he := congrArg (ρ • ·) h
      simp only [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hρ, one_smul] at he
      have hm : ρ * (μ / ρ) = μ := by field_simp
      rw [hm] at he
      calc
        ρ • transportDeriv u u x =
            -∇ p x + μ • Δ u x +
              (-(μ • Δ u x) + ρ • transportDeriv u u x + ∇ p x) := by abel
        _ = _ := by rw [he]
  constructor
  · intro h t _ x hx
    exact ⟨(hscale x hx t).2 (h x hx).1, (h x hx).2⟩
  · intro h x hx
    obtain ⟨t, ht⟩ := hI
    exact ⟨(hscale x hx t).1 (h t ht x hx).1, (h t ht x hx).2⟩

/-- The steady Stokes equations in the introduction of [elman2014finite], with viscosity
absorbed into velocity, are $-\Delta u + \nabla p = f$ and $\operatorname{div}u = 0$. -/
def StokesEquations (Ω : Set (FlowSpace n)) (u : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ)
    (f : FlowSpace n → FlowSpace n) : Prop :=
  ∀ x ∈ Ω, -Δ u x + ∇ p x = f x ∧ EuclideanSpace.div u x = 0

/-- A conservative force $-\nabla\Xi$ can be absorbed by replacing $p$ with $p+\Xi$
in the Stokes equations, as in the introduction of [elman2014finite]. -/
theorem stokes_iff_absorb_conservative_force (Ω : Set (FlowSpace n))
    (u : FlowSpace n → FlowSpace n) (p Ξ : FlowSpace n → ℝ)
    (hp : DifferentiableOn ℝ p Ω) (hΞ : DifferentiableOn ℝ Ξ Ω) (hΩ : IsOpen Ω) :
    StokesEquations Ω u p (-(∇ Ξ)) ↔ StokesEquations Ω u (p + Ξ) 0 := by
  have hg (x) (hx : x ∈ Ω) : ∇ (p + Ξ) x = ∇ p x + ∇ Ξ x := by
    simp only [gradient, fderiv_add (hp.differentiableAt (hΩ.mem_nhds hx))
      (hΞ.differentiableAt (hΩ.mem_nhds hx)), map_add]
  simp only [StokesEquations, Pi.neg_apply, Pi.zero_apply]
  constructor <;> intro h x hx
  · rcases h x hx with ⟨he, hd⟩
    exact ⟨by rw [hg x hx, ← add_assoc, he, neg_add_cancel], hd⟩
  · rcases h x hx with ⟨he, hd⟩
    exact ⟨eq_neg_of_add_eq_zero_left (by simpa only [hg x hx, ← add_assoc] using he), hd⟩

/-- The steady convection–diffusion equation of the introduction of [elman2014finite] is
$-\nu\Delta q+(w\cdot\nabla)q=f$, with a prescribed velocity field $w$. -/
def ConvectionDiffusionEquation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (FlowSpace n)) (ν : ℝ) (w : FlowSpace n → FlowSpace n)
    (q f : FlowSpace n → F) : Prop :=
  ∀ x ∈ Ω, -(ν • Δ q x) + transportDeriv w q x = f x

/-- For a twice continuously differentiable vector-valued field, the convection–diffusion equation
of the introduction of [elman2014finite] is equivalent to the scalar equation in every
component. The same prescribed wind transports each component. -/
theorem convectionDiffusion_iff_components {m : ℕ} (Ω : Set (FlowSpace n)) (ν : ℝ)
    (w : FlowSpace n → FlowSpace n) (q f : FlowSpace n → FlowSpace m)
    (hq : ∀ x ∈ Ω, ContDiffAt ℝ 2 q x) :
    ConvectionDiffusionEquation Ω ν w q f ↔
      ∀ i : Fin m, ConvectionDiffusionEquation Ω ν w (fun x => q x i) (fun x => f x i) := by
  have hcoord (x : FlowSpace n) (hx : x ∈ Ω) (i : Fin m) :
      -(ν • Δ (fun y => q y i) x) + transportDeriv w (fun y => q y i) x =
        (-(ν • Δ q x) + transportDeriv w q x) i := by
    let proj : FlowSpace m →L[ℝ] ℝ := EuclideanSpace.proj i
    change -(ν • Δ (proj ∘ q) x) + transportDeriv w (proj ∘ q) x = _
    have hq' := (hq x hx).differentiableAt (by decide)
    rw [(hq x hx).laplacian_CLM_comp_left (l := proj), transportDeriv, transportDeriv,
      (proj.hasFDerivAt.comp x hq'.hasFDerivAt).fderiv]
    rfl
  constructor
  · intro h i x hx
    rw [hcoord x hx i, h x hx]
  · intro h x hx
    ext i
    exact (hcoord x hx i).symm.trans (h i x hx)

/-- The advection–diffusion equation of the introduction of [elman2014finite] is
$\partial_t q-\nu\Delta q+(w\cdot\nabla)q=f$. At jointly differentiable fields the two
first-order terms are the convective derivative with transport field $w$. -/
def AdvectionDiffusionEquation (I : Set ℝ) (Ω : Set (FlowSpace n)) (ν : ℝ)
    (w : ℝ × FlowSpace n → FlowSpace n) (q f : ℝ × FlowSpace n → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    convectiveDerivative w q t x - ν * (Δ fun y => q (t, y)) x = f (t, x)

end ElmanSilvesterWathen
