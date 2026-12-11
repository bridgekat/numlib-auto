import Numlib.Analysis.Sobolev.Domain.Simplex
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section03

/-!
# Elman, Silvester and Wathen §11.2: implicit Boussinesq time stepping

The same extrapolated wind appears in both endpoint equations. The temperature step is independent
of the new velocity, and its increment has twice the velocity scaling. The Galerkin equations give
the three block rows of (11.27), including the thermal lift and the pressure-row residual for an old
velocity that has discrete divergence. The no-slip and mixed thermal trace spaces use physical
rectangular arclength. Green's identities convert the spatial $L^2$ endpoint equations into the weak
step, and the ramped affine temperature profile supplies its essential lift. Closure-regular
pointwise frozen equations give the spatial $L^2$ balances and the physical weak step. This material
accompanies Chapter 11 of [elman2014finite].

## Deviations from the source

* (11.17) uses all $L^2$ pressures at continuum level, as specified in the text.
* In (11.27), the temperature coordinate is the increment of (11.19). The zero continuity load holds
  for an old discretely solenoidal velocity and zero velocity lift.

## Not formalized

The concrete conforming finite element families and their stability remain open. The weighted
perturbation energy estimate assumes the two production bounds and a positive dissipation margin.
Deriving them from the cavity evolution is separate.

* **Section 11.2, physical cavity time stepping.** Uniform stability requires estimates for the
  coupled temperature and velocity lifts and their boundary traces.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter11

open Chapter03 Chapter08 Chapter10 ContinuousLinearMap MeasureTheory Module Set TopologicalSpace
open VectorField
open scoped Chapter08 ENNReal Gradient InnerProductSpace Laplacian Matrix NNReal

variable {d : ℕ}

/-- The strong endpoint rates appearing before (11.15) of [elman2014finite]. -/
def boussinesqEndpointRates (ν ε : ℝ) (up : FlowSpace d) (u : FlowSpace d → FlowSpace d)
    (p θ : FlowSpace d → ℝ) : (FlowSpace d → FlowSpace d) × (FlowSpace d → ℝ) :=
  (fun x => ν • Δ u x - transportDeriv u u x - ∇ p x + θ x • up,
   fun x => ε * Δ θ x - transportDeriv u θ x)

/-- The rates of a classical normalized Boussinesq solution have the signs
in the endpoint data preceding (11.15). -/
theorem IsClassicalBoussinesq.endpointRates {Ω : Opens (FlowSpace d)} {A : StokesSurface Ω}
    {hot cold ins : Set (FlowSpace d)} {ν ε τ : ℝ} {up : FlowSpace d}
    {u a : ℝ → FlowSpace d → FlowSpace d} {p θ b : ℝ → FlowSpace d → ℝ}
    (h : IsClassicalBoussinesq A hot cold ins ν ε τ up u a p θ b)
    {t : ℝ} (ht : t ∈ Ioc 0 τ) {x : FlowSpace d} (hx : x ∈ Ω) :
    let rates := boussinesqEndpointRates ν ε up (u t) (p t) (θ t)
    a t x = rates.1 x ∧ b t x = rates.2 x := by
  have hm := (h.momentum.equations.2.2 t ht x hx).1
  simp only [one_smul] at hm
  have hh := h.heat t ht x hx
  dsimp only [boussinesqEndpointRates]
  refine ⟨?_, by linear_combination hh⟩
  calc
    a t x = (a t x + transportDeriv (u t) (u t) x - ν • Δ (u t) x + ∇ (p t) x) +
        (ν • Δ (u t) x - transportDeriv (u t) (u t) x - ∇ (p t) x) := by abel
    _ = _ := by rw [hm]; abel

/-- The common extrapolated wind of (11.15). -/
abbrev equation_11_15 {V : Type*} [AddCommGroup V] [Module ℝ V] :=
  @equation_10_31 V _ _

variable (Ω : Opens (FlowSpace d))

/-- Scalar temperatures with one weak spatial derivative in $L^2$. -/
abbrev BoussinesqTemperature := SobolevEuclidean d 1 2 Ω

/-- The scalar temperature as an element of the spatial $L^2$ space. -/
def temperatureToL2 : BoussinesqTemperature Ω →L[ℝ] StokesPressure Ω :=
  SobolevMultiIndex.fnL ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis 1 2 Ω volume

/-- The velocity mass form. -/
def boussinesqVelocityMass : StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (velocityToL2 Ω) (velocityToL2 Ω)

/-- The temperature mass form. -/
def boussinesqTemperatureMass :
    BoussinesqTemperature Ω →L[ℝ] BoussinesqTemperature Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (temperatureToL2 Ω) (temperatureToL2 Ω)

/-- The buoyancy pairing $(\theta,j\cdot v)$ in the momentum equation. -/
def boussinesqBuoyancy (up : FlowSpace d) :
    BoussinesqTemperature Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  ∑ i : Fin d, up i • (innerSL ℝ).bilinearComp (temperatureToL2 Ω) (velocityL2Component Ω i)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩

private abbrev temperaturePartial (i : Fin d) :
    BoussinesqTemperature Ω →L[ℝ] StokesPressure Ω :=
  SobolevMultiIndex.weakDerivL ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    1 2 Ω volume (MultiIndexLE.single i)

private def temperatureWindProduct (E : NavierStokesL4Embedding Ω)
    (w : StokesVelocity Ω) (i : Fin d) : BoussinesqTemperature Ω →L[ℝ] StokesPressure Ω :=
  (((ContinuousLinearMap.mul ℝ ℝ).holderL
    (volume.restrict (Ω : Set (FlowSpace d))) 4 4 2) (E.toL4 (w i))).comp E.toL4

/-- The temperature convection form for a fixed wind, using Hölder in $L^4,L^4,L^2$. -/
def boussinesqTemperatureConvection (E : NavierStokesL4Embedding Ω) (w : StokesVelocity Ω) :
    BoussinesqTemperature Ω →L[ℝ] BoussinesqTemperature Ω →L[ℝ] ℝ :=
  ∑ i : Fin d, (innerSL ℝ).bilinearComp (temperaturePartial Ω i)
    (temperatureWindProduct Ω E w i)

/-- The scalar form pairs the directional weak derivative with the test function. -/
theorem boussinesqTemperatureConvection_apply
    (E : NavierStokesL4Embedding Ω) (w : StokesVelocity Ω) (θ s : BoussinesqTemperature Ω) :
    boussinesqTemperatureConvection Ω E w θ s =
      ∑ i : Fin d, ∫ x in (Ω : Set (FlowSpace d)), SobolevMultiIndex.fn (w i) x *
        SobolevMultiIndex.weakDeriv θ (MultiIndexLE.single i) x * SobolevMultiIndex.fn s x := by
  simp only [boussinesqTemperatureConvection, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪temperaturePartial Ω i θ, temperatureWindProduct Ω E w i s⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (E.toL4 (w i)) (E.toL4 s), E.ae_eq (w i), E.ae_eq s] with x hp hw hs
  change temperatureWindProduct Ω E w i s x = E.toL4 (w i) x * E.toL4 s x at hp
  rw [hp, hw, hs, ← mul_assoc, mul_comm _ (SobolevMultiIndex.fn (w i) x)]
  rfl

/-- Pointwise component formula for the rectangular buoyancy coupling. -/
theorem boussinesqBuoyancy_apply (up : FlowSpace d) (θ : BoussinesqTemperature Ω)
    (v : StokesVelocity Ω) :
    boussinesqBuoyancy Ω up θ v =
      ∑ i : Fin d, up i * ∫ x in (Ω : Set (FlowSpace d)),
        SobolevMultiIndex.fn θ x * SobolevMultiIndex.fn (v i) x := by
  simp only [boussinesqBuoyancy, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun r => up i * r) ?_
  change ⟪temperatureToL2 Ω θ, velocityL2Component Ω i v⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  rfl

/-- A velocity basis function supported in one component contributes only that
component to the buoyancy matrix. For the planar upward unit vector the
horizontal component vanishes and the vertical component gives cross mass. -/
theorem boussinesqBuoyancy_single (up : FlowSpace d) (i : Fin d)
    (θ s : BoussinesqTemperature Ω) :
    boussinesqBuoyancy Ω up θ (PiLp.single 2 i s) =
      up i * boussinesqTemperatureMass Ω θ s := by
  simp only [boussinesqBuoyancy, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [boussinesqTemperatureMass, bilinearComp_apply, velocityL2Component, comp_apply,
      PiLp.proj_apply, PiLp.single_eq_same]
    rfl
  · intro j _ hj
    simp only [bilinearComp_apply, velocityL2Component, comp_apply, PiLp.proj_apply,
      PiLp.single_eq_of_ne 2 hj, map_zero, mul_zero]
  · simp

/-- Old spatial fields and $L^2$ rates for one frozen-wind trapezoidal step. -/
structure BoussinesqStepData where
  /-- Step size. -/
  step : ℝ
  /-- Kinematic viscosity. -/
  viscosity : ℝ
  /-- Thermal diffusivity. -/
  diffusivity : ℝ
  /-- Upward direction in the buoyancy force. -/
  up : FlowSpace d
  /-- Extrapolated common wind. -/
  wind : StokesVelocity Ω
  /-- Old velocity. -/
  velocity : StokesVelocity Ω
  /-- Old temperature. -/
  temperature : BoussinesqTemperature Ω
  /-- Old velocity rate. -/
  acceleration : VelocityL2 Ω
  /-- Old temperature rate. -/
  temperatureRate : StokesPressure Ω

variable {Ω} (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω)
variable (X : Submodule ℝ (StokesVelocity Ω)) (P : Submodule ℝ (StokesPressure Ω))
variable (S : Submodule ℝ (BoussinesqTemperature Ω))

/-- Momentum equation (11.16) on the homogeneous velocity test space. -/
def equation_11_16 (u : StokesVelocity Ω) (p : StokesPressure Ω) (θ : BoussinesqTemperature Ω) :
    Prop :=
  ∀ v : X, (2 / D.step) * boussinesqVelocityMass Ω u v +
      D.viscosity * stokesVelocityForm Ω u v + navierStokesConvection Ω E D.wind u v -
      stokesPressureForm Ω p v - boussinesqBuoyancy Ω D.up θ v =
    (2 / D.step) * boussinesqVelocityMass Ω D.velocity v +
      ⟪D.acceleration, velocityToL2 Ω v⟫_ℝ

/-- Incompressibility (11.17). Take the top subspace for all $L^2$ pressure tests. -/
abbrev equation_11_17 (u : StokesVelocity Ω) : Prop := equation_10_33 Ω P u

/-- Testing with the entire pressure space forces the weak divergence to vanish
as an $L^2$ class. A proper Galerkin subspace only enforces orthogonality. -/
theorem boussinesqContinuumDivergence_iff (u : StokesVelocity Ω) :
    equation_11_17 (⊤ : Submodule ℝ (StokesPressure Ω)) u ↔ stokesDivergence Ω u = 0 := by
  constructor
  · intro h
    have hq := h ⟨stokesDivergence Ω u, Submodule.mem_top⟩
    change ⟪stokesDivergence Ω u, stokesDivergence Ω u⟫_ℝ = 0 at hq
    exact inner_self_eq_zero.mp hq
  · intro h q
    change ⟪(q : StokesPressure Ω), stokesDivergence Ω u⟫_ℝ = 0
    rw [h, inner_zero_right]

/-- Temperature equation (11.18) on homogeneous essential temperature tests.
Insulating walls contribute zero boundary load when the Green identity applies. -/
def equation_11_18 (θ : BoussinesqTemperature Ω) : Prop :=
  ∀ s : S, (2 / D.step) * boussinesqTemperatureMass Ω θ s +
      D.diffusivity * Elliptic.dirichletForm Ω θ s +
      boussinesqTemperatureConvection Ω E D.wind θ s =
    (2 / D.step) * boussinesqTemperatureMass Ω D.temperature s +
      ⟪D.temperatureRate, temperatureToL2 Ω s⟫_ℝ

/-- The two scaled increments of (11.19). -/
def equation_11_19 (u : StokesVelocity Ω) (θ : BoussinesqTemperature Ω) :
    StokesVelocity Ω × BoussinesqTemperature Ω :=
  (trVelocityIncrement D.step D.velocity u, (2 / D.step) • (θ - D.temperature))

/-- The velocity block acting on a velocity increment. -/
def BoussinesqStepData.velocityOperator :
    StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  (2 : ℝ) • boussinesqVelocityMass Ω + (D.viscosity * D.step) • stokesVelocityForm Ω +
    D.step • navierStokesConvection Ω E D.wind

/-- The convection–diffusion–reaction block acting on a scaled temperature increment. -/
def BoussinesqStepData.temperatureOperator :
    BoussinesqTemperature Ω →L[ℝ] BoussinesqTemperature Ω →L[ℝ] ℝ :=
  let diffusion : BoussinesqTemperature Ω →L[ℝ] BoussinesqTemperature Ω →L[ℝ] ℝ :=
    Elliptic.dirichletForm Ω
  boussinesqTemperatureMass Ω + (D.diffusivity * D.step / 2) • diffusion +
    (D.step / 2) • boussinesqTemperatureConvection Ω E D.wind

/-- The old velocity rate, viscosity, convection and positive old-temperature source. -/
def BoussinesqStepData.momentumLoad : StokesVelocity Ω →L[ℝ] ℝ :=
  (innerSL ℝ D.acceleration).comp (velocityToL2 Ω) -
    D.viscosity • stokesVelocityForm Ω D.velocity - navierStokesConvection Ω E D.wind D.velocity +
    boussinesqBuoyancy Ω D.up D.temperature

/-- The old temperature rate, diffusion and convection. -/
def BoussinesqStepData.temperatureLoad : BoussinesqTemperature Ω →L[ℝ] ℝ :=
  (innerSL ℝ D.temperatureRate).comp (temperatureToL2 Ω) -
    D.diffusivity • Elliptic.dirichletForm Ω D.temperature -
    boussinesqTemperatureConvection Ω E D.wind D.temperature

/-- Incremental momentum equation (11.20), with the old-temperature source on
the right and the new-temperature increment on the left. -/
theorem equation_11_20 (hk : D.step ≠ 0) (du : StokesVelocity Ω) (p : StokesPressure Ω)
    (h : BoussinesqTemperature Ω) :
    equation_11_16 E D X (D.velocity + D.step • du) p (D.temperature + (D.step / 2) • h) ↔
      ∀ v : X, D.velocityOperator E du v - stokesPressureForm Ω p v -
        (D.step / 2) * boussinesqBuoyancy Ω D.up h v = D.momentumLoad E v := by
  unfold equation_11_16
  apply forall_congr'
  intro v
  simp only [BoussinesqStepData.velocityOperator, BoussinesqStepData.momentumLoad,
    map_add, map_smul, add_apply, smul_apply, sub_apply, comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  have hk' : (2 / D.step) * D.step = 2 := div_mul_cancel₀ _ hk
  simp only [mul_add, ← mul_assoc, hk']
  constructor <;> intro heq <;> linear_combination heq

/-- Incremental incompressibility (11.21) retains the divergence of the old velocity. -/
theorem equation_11_21 (du : StokesVelocity Ω) :
    equation_11_17 P (D.velocity + D.step • du) ↔
      ∀ q : P, D.step * stokesPressureForm Ω q du = -stokesPressureForm Ω q D.velocity :=
  equation_10_35 Ω P D.step D.velocity du

/-- The factor of two in (11.19) gives a unit mass coefficient in (11.22). -/
theorem equation_11_22 (hk : D.step ≠ 0) (h : BoussinesqTemperature Ω) :
    equation_11_18 E D S (D.temperature + (D.step / 2) • h) ↔
      ∀ s : S, D.temperatureOperator E h s = D.temperatureLoad E s := by
  unfold equation_11_18
  apply forall_congr'
  intro s
  simp only [BoussinesqStepData.temperatureOperator, BoussinesqStepData.temperatureLoad,
    map_add, map_smul, add_apply, smul_apply, sub_apply, comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  have hk' : (2 / D.step) * (D.step / 2) = 1 := by field_simp
  simp only [mul_add, ← mul_assoc, hk', one_mul]
  constructor <;> intro heq <;> linear_combination heq


/-- The endpoint problem adds essential affine trial spaces, a positive time step,
and the weak continuity equation on the chosen pressure tests. -/
def IsBoussinesqEndpoint (velocityTrial : Set (StokesVelocity Ω))
    (temperatureTrial : Set (BoussinesqTemperature Ω))
    (u : StokesVelocity Ω) (p : StokesPressure Ω) (θ : BoussinesqTemperature Ω) : Prop :=
  0 < D.step ∧ u ∈ velocityTrial ∧ θ ∈ temperatureTrial ∧
    equation_11_16 E D X u p θ ∧ equation_11_17 P u ∧ equation_11_18 E D S θ

/-- If the affine heat step and the pressure-gauged mixed step are each well posed,
the endpoint has a unique solution, found in that order. -/
theorem boussinesq_tr_sequential_solve (hk : 0 < D.step)
    (velocityTrial : Set (StokesVelocity Ω)) (temperatureTrial : Set (BoussinesqTemperature Ω))
    (pressureTrial : Submodule ℝ (StokesPressure Ω))
    (heat : ∃! θ, θ ∈ temperatureTrial ∧ equation_11_18 E D S θ)
    (mixed : ∀ θ, θ ∈ temperatureTrial → equation_11_18 E D S θ →
      ∃! z : StokesVelocity Ω × pressureTrial,
        z.1 ∈ velocityTrial ∧ equation_11_16 E D X z.1 z.2 θ ∧ equation_11_17 P z.1) :
    ∃! z : (StokesVelocity Ω × pressureTrial) × BoussinesqTemperature Ω,
      IsBoussinesqEndpoint E D X P S velocityTrial temperatureTrial z.1.1 z.1.2 z.2 := by
  obtain ⟨θ, ⟨hθ, hheat⟩, uniqueθ⟩ := heat
  obtain ⟨z, ⟨hu, hmom, hdiv⟩, uniquez⟩ := mixed θ hθ hheat
  refine ⟨(z, θ), ⟨hk, hu, hθ, hmom, hdiv, hheat⟩, ?_⟩
  rintro ⟨y, T⟩ ⟨_, hy, hT, hmom', hdiv', hheat'⟩
  have ht : T = θ := uniqueθ T ⟨hT, hheat'⟩
  subst T
  exact Prod.ext (uniquez y ⟨hy, hmom', hdiv'⟩) rfl

/-- A scaled endpoint difference carries the corresponding scaled difference of traces.
Use scale $1/k$ for velocity and $2/k$ for temperature. -/
theorem boussinesqIncrement_trace {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    (trace : V →L[ℝ] W) (scale : ℝ) (old next : V) :
    trace (scale • (next - old)) = scale • (trace next - trace old) := by
  rw [map_smul, map_sub]

/-- Adding a homogeneous increment to an affine lift imposes the prescribed new trace. -/
theorem boussinesqLift_trace {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    (trace : V →L[ℝ] W) (V₀ : Submodule ℝ V) (hV : V₀ ≤ trace.ker)
    (scale : ℝ) (old lift : V) (g : W) (hlift : scale • trace lift = g - trace old)
    (free : V₀) :
    trace (old + scale • (lift + (free : V))) = g := by
  have hfree : trace free = 0 := hV free.property
  rw [map_add, map_smul, map_add, hfree, add_zero, hlift, add_comm, sub_add_cancel]

section RectangularCavity

open Chapter01 SobolevMultiIndex

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "G" => rectangularCavity L H
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "T" => rectangularCavity_traceFamily hL hH

private def cavityCoordinateScale (L H : ℝ) (i : Fin 2) : ℝ := if i = 0 then L else H

include hL hH in
private theorem cavityCoordinateScale_pos (i : Fin 2) : 0 < cavityCoordinateScale L H i := by
  unfold cavityCoordinateScale
  split <;> assumption

private def cavityScaleEquiv : FlowSpace 2 ≃L[ℝ] FlowSpace 2 :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  (e.trans ((LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfNeZero ℝ ℝ (cavityCoordinateScale L H i)
      (cavityCoordinateScale_pos hL hH i).ne').trans e.symm)).toContinuousLinearEquiv

private theorem cavityScaleEquiv_apply (x : FlowSpace 2) (i : Fin 2) :
    cavityScaleEquiv hL hH x i = cavityCoordinateScale L H i * x i := rfl

include hL hH in
/-- Axis scaling of the unit square gives a Sobolev extension domain for
each positive rectangle. -/
theorem rectangularCavity_isSobolevExtensionDomainAll :
    IsSobolevExtensionDomainAll 2 G := by
  let e : FlowSpace 2 ≃L[ℝ] FlowSpace 2 := cavityScaleEquiv hL hH
  apply isSobolevExtensionDomainAll_unitSquare.of_image_affine e 0
  have hmem (x : FlowSpace 2) :
      e x ∈ (G : Set (FlowSpace 2)) ↔
        x ∈ (EuclideanSpace.rect 0 1 0 1 : Set (FlowSpace 2)) := by
    rw [EuclideanSpace.mem_rect]
    change (e x 0 ∈ Ioo 0 L ∧ e x 1 ∈ Ioo 0 H) ↔
      (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1)
    simp only [e, cavityScaleEquiv_apply, cavityCoordinateScale, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, mem_Ioo]
    constructor
    · rintro ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
      exact ⟨(mul_pos_iff_of_pos_left hL).mp hx₀,
        lt_of_mul_lt_mul_left (c := 1) (by simpa only [mul_one] using hx₁) hL.le,
        (mul_pos_iff_of_pos_left hH).mp hy₀,
        lt_of_mul_lt_mul_left (c := 1) (by simpa only [mul_one] using hy₁) hH.le⟩
    · rintro ⟨hx₀, hx₁, hy₀, hy₁⟩
      exact ⟨⟨mul_pos hL hx₀, by simpa only [mul_one] using mul_lt_mul_of_pos_left hx₁ hL⟩,
        ⟨mul_pos hH hy₀, by simpa only [mul_one] using mul_lt_mul_of_pos_left hy₁ hH⟩⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [add_zero] using (hmem x).mpr hx
  · intro hy
    exact ⟨e.symm y, (hmem _).mp (by simpa only [e.apply_symm_apply] using hy),
      by simp⟩

/-- The physical rectangular cavity has the $H^1$ to $L^4$ embedding
used in both convection forms. -/
def cavityL4Embedding : NavierStokesL4Embedding G :=
  NavierStokesL4Embedding.ofExtensionTwo
    ((rectangularCavity_isSobolevExtensionDomainAll hL hH).isSobolevExtensionDomain 2)

/-- The heated and cooled open faces are the essential temperature boundary. -/
def cavityThermalDirichlet (L H : ℝ) (heating : CavityHeating) : Set (FlowSpace 2) :=
  heating.dirichletFaces L H

private theorem measurableSet_cavityThermalDirichlet (L H : ℝ) (heating : CavityHeating) :
    MeasurableSet (cavityThermalDirichlet L H heating) :=
  (heating.hotWall.measurableSet_face L H).union (heating.coldWall.measurableSet_face L H)

private theorem ae_mem_insulated_of_not_mem_dirichlet (heating : CavityHeating) :
    ∀ᵐ x ∂(B).σ.restrict (cavityThermalDirichlet L H heating)ᶜ,
      x ∈ heating.insulatedFaces L H := by
  filter_upwards [ae_mono Measure.restrict_le_self
      (rectangularCavitySurface hL hH).ae_openFaces,
    ae_restrict_mem (measurableSet_cavityThermalDirichlet L H heating).compl]
    with x hx hn
  obtain ⟨wall, hw⟩ := hx
  cases heating <;> cases wall <;>
    simp_all only [cavityThermalDirichlet, CavityHeating.dirichletFaces,
      CavityHeating.hotWall, CavityHeating.coldWall,
      CavityHeating.insulatedFaces, mem_compl_iff, mem_union, not_or, true_or, or_true,
      not_true_eq_false]

/-- The scalar $L^2$ arclength trace on the two essential thermal faces. -/
def cavityTemperatureTrace (heating : CavityHeating) :
    BoussinesqTemperature G →L[ℝ] Lp ℝ 2 ((B).σ.restrict (cavityThermalDirichlet L H heating)) :=
  poissonBoundaryTrace T (cavityThermalDirichlet L H heating)

/-- The velocity trace on the full arclength measure of the cavity. -/
def cavityVelocityTrace :
    StokesVelocity G →L[ℝ] StokesBoundaryValues ((B).σ.restrict univ) :=
  stokesBoundaryTrace G T univ

/-- Homogeneous thermal test space for (11.18). -/
abbrev cavityTemperatureTests (heating : CavityHeating) :=
  (cavityTemperatureTrace hL hH heating).ker

/-- The no-slip velocity space used for both trial and test fields in (11.16). -/
abbrev cavityVelocityTests := (cavityVelocityTrace hL hH).ker

/-- The affine thermal trial space for a specified arclength trace. -/
def cavityTemperatureTrial {heating : CavityHeating}
    (g : Lp ℝ 2 ((B).σ.restrict (cavityThermalDirichlet L H heating))) :
    Set (BoussinesqTemperature G) :=
  {θ | cavityTemperatureTrace hL hH heating θ = g}

/-- A temperature field belongs to the trial space exactly when its trace on the heated and cooled
walls equals the prescribed boundary data. -/
@[simp] theorem mem_cavityTemperatureTrial {heating : CavityHeating}
    {g : Lp ℝ 2 ((B).σ.restrict (cavityThermalDirichlet L H heating))}
    {θ : BoussinesqTemperature G} :
    θ ∈ cavityTemperatureTrial hL hH g ↔ cavityTemperatureTrace hL hH heating θ = g :=
  Iff.rfl

private theorem cavityComponentTrace_eq_zero (v : cavityVelocityTests hL hH) (i : Fin 2) :
    (T).traceL 2 ENNReal.ofNat_ne_top ((v : StokesVelocity G) i) = 0 := by
  have hv : cavityVelocityTrace hL hH v = 0 := v.property
  have hi : poissonBoundaryTrace T univ ((v : StokesVelocity G) i) = 0 :=
    congrArg (fun z : StokesBoundaryValues ((B).σ.restrict univ) => z i) hv
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  simpa only [Measure.restrict_univ] using
    (poissonBoundaryTrace_ae_eq T univ ((v : StokesVelocity G) i)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hi)

local notation "lower" => SobolevMultiIndex.toLowerOrderL ℝ
  (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)) 2 G volume
    (by decide : (1 : ℕ) ≤ 2)

set_option maxHeartbeats 800000 in
-- The restricted arclength load and full Green trace share dependent measure parameters.
/-- **Equation (11.18)** of [elman2014finite]. The thermal Dirichlet tests and the insulating
normal trace cancel the full boundary pairing in the heat equation for
every $H^1$ test with homogeneous essential trace. -/
theorem cavityBoussinesqMixedGreenIdentity (heating : CavityHeating)
    (θ : SobolevEuclidean 2 2 2 G)
    (hins : (T).normalTrace θ =ᵐ[(B).σ.restrict (heating.insulatedFaces L H)] 0)
    (v : cavityTemperatureTests hL hH heating) :
    Elliptic.dirichletForm G (lower θ) v = Elliptic.load G (-sobolevLaplacianL G θ) v := by
  have hneum : (T).normalTrace θ =ᵐ[(B).σ.restrict (cavityThermalDirichlet L H heating)ᶜ]
      (0 : FlowSpace 2 → ℝ) := by
    have hmeas : MeasurableSet (heating.insulatedFaces L H) := by
      cases heating <;> exact (CavityWall.measurableSet_face L H _).union
        (CavityWall.measurableSet_face L H _)
    have hz := (ae_restrict_iff' hmeas).mp hins
    filter_upwards [ae_mono Measure.restrict_le_self hz,
      ae_mem_insulated_of_not_mem_dirichlet hL hH heating] with x hzero hx
    exact hzero hx
  let q := ((T).memLp_normalTrace θ).toLp ((T).normalTrace θ)
  have hq : (q : FlowSpace 2 → ℝ) =ᵐ[(B).σ.restrict (cavityThermalDirichlet L H heating)ᶜ]
      (0 : Lp ℝ 2 ((B).σ.restrict (cavityThermalDirichlet L H heating)ᶜ)) := by
    filter_upwards [ae_mono Measure.restrict_le_self ((T).memLp_normalTrace θ).coeFn_toLp,
      hneum, Lp.coeFn_zero ℝ 2 ((B).σ.restrict (cavityThermalDirichlet L H heating)ᶜ)]
      with x hx h0 hzero
    exact hx.trans (h0.trans hzero.symm)
  have h := greenPoisson_h2 T θ v
  rw [poissonWeakLoad_apply,
    poissonBoundaryPairing_eq_neumann T (measurableSet_cavityThermalDirichlet L H heating)
      hq v, inner_zero_left, add_zero] at h
  exact h

/-- Classical insulation in (11.8) gives the homogeneous weak natural data.
The continuous extension of the interior differential is the one in the
classical boundary condition. -/
theorem cavityTemperatureNormalTrace_eq_zero {heating : CavityHeating}
    {θ : ℝ → FlowSpace 2 → ℝ} {τ t : ℝ} (ht : t ∈ Ioc 0 τ)
    (hθ : ContDiffOn ℝ 1 (θ t) (G : Set (FlowSpace 2)))
    (hwall : equation_11_8 (rectangularCavitySurface hL hH).surface
      (heating.hotWall.face L H) (heating.coldWall.face L H) (heating.insulatedFaces L H) τ θ)
    {Θ : SobolevEuclidean 2 2 2 G}
    (hΘ : fn Θ =ᵐ[volume.restrict (G : Set (FlowSpace 2))] θ t) :
    (T).normalTrace Θ =ᵐ[(B).σ.restrict (heating.insulatedFaces L H)] 0 := by
  obtain ⟨_, _, D, hD, hDθ, hz⟩ := hwall t ht
  filter_upwards [ae_mono Measure.restrict_le_self
    (poissonNormalTrace_ae_eq T hθ hΘ hD hDθ), hz] with x hnormal hzero
  exact hnormal.trans hzero

set_option maxHeartbeats 1000000 in
-- The proof compares volume and trace pairings at both Sobolev orders.
/-- Cancellation of both viscous and pressure boundary terms for the no-slip
momentum tests, with the sign of the pressure term as in (11.16). -/
theorem cavityBoussinesqMomentumGreen (ν : ℝ)
    (u : Fin 2 → SobolevEuclidean 2 2 2 G) (p : SobolevEuclidean 2 1 2 G)
    (v : cavityVelocityTests hL hH) :
    ν * stokesVelocityForm G (stokesVelocityOfH2 G u) v -
      stokesPressureForm G (temperatureToL2 G p) v =
    ∑ i : Fin 2, Elliptic.load G
      (ν • (-sobolevLaplacianL G (u i)) + weakDeriv p (MultiIndexLE.single i))
      ((v : StokesVelocity G) i) := by
  rw [stokesVelocityForm_apply]
  have hp : stokesPressureForm G (temperatureToL2 G p) v =
      ∑ i : Fin 2, ⟪weakDeriv p 0, weakDeriv ((v : StokesVelocity G) i)
        (MultiIndexLE.single i)⟫_ℝ := by
    change ⟪fnL ℝ _ 1 2 G volume p, stokesDivergence G v⟫_ℝ = _
    rw [fnL_eq_weakDeriv_zero, stokesDivergence_apply, inner_sum]
  rw [hp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let vi := (v : StokesVelocity G) i
  have hz := cavityComponentTrace_eq_zero hL hH v i
  have hvisc := greenPoisson_h2 T (u i) vi
  rw [poissonWeakLoad_apply, hz, inner_zero_right, add_zero] at hvisc
  change Elliptic.dirichletForm G (stokesVelocityOfH2 G u i) vi = _ at hvisc
  have hpressure :
      Elliptic.load G (weakDeriv p (MultiIndexLE.single i)) vi +
        ⟪weakDeriv p 0, weakDeriv vi (MultiIndexLE.single i)⟫_ℝ = 0 := by
    rw [Elliptic.load_apply, L2.inner_eq_integral_mul]
    refine ((T).green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top p vi i).trans ?_
    have hz' := Lp.eq_zero_iff_ae_eq_zero.mp hz
    apply integral_eq_zero_of_ae
    filter_upwards [hz'] with x hx
    have hvi : ((T).traceL 2 ENNReal.ofNat_ne_top vi : FlowSpace 2 → ℝ) x = 0 := hx
    rw [hvi, mul_zero, zero_mul]
    rfl
  rw [hvisc, Elliptic.load_add, Elliptic.load_smul]
  linarith only [hpressure]

/-- The affine steady wall profile, with temperature one half on the hot wall
and minus one half on the opposite wall. -/
def cavityTemperatureProfile (L H : ℝ) (heating : CavityHeating) : FlowSpace 2 → ℝ :=
  match heating with
  | .vertical => conductiveTemperature 1 H
  | .lateral => conductiveTemperature 0 L

private theorem cavityTemperatureProfile_smooth (L H : ℝ) (heating : CavityHeating) :
    ContDiff ℝ 2 (cavityTemperatureProfile L H heating) := by
  cases heating <;> unfold cavityTemperatureProfile conductiveTemperature <;> fun_prop

include hL hH in
private theorem cavityTemperatureProfile_faces (heating : CavityHeating) :
    EqOn (cavityTemperatureProfile L H heating) (fun _ => 1 / 2)
      (heating.hotWall.face L H) ∧
    EqOn (cavityTemperatureProfile L H heating) (fun _ => -(1 / 2))
      (heating.coldWall.face L H) := by
  cases heating <;> constructor <;> intro x hx <;>
    norm_num [cavityTemperatureProfile, conductiveTemperature, CavityHeating.hotWall,
      CavityHeating.coldWall, hx.1, hL.ne', hH.ne']

include hL hH in
private theorem cavityTemperatureProfile_hasSobolev (heating : CavityHeating) :
    ∃ U : SobolevEuclidean 2 2 2 G,
      fn U =ᵐ[volume.restrict (G : Set (FlowSpace 2))] cavityTemperatureProfile L H heating := by
  have hs : ContDiffOnClosure ℝ 2 (cavityTemperatureProfile L H heating)
      (G : Set (FlowSpace 2)) :=
    (cavityTemperatureProfile_smooth L H heating).contDiffOn.contDiffOnClosure (G).isOpen
  exact (hs.memSobolevMultiIndex_of_isBounded_of_le G (B).isBounded 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex

/-- The affine profile realized in $H^2$ on the physical rectangle. -/
def cavityTemperatureProfileH2 (heating : CavityHeating) : SobolevEuclidean 2 2 2 G :=
  (cavityTemperatureProfile_hasSobolev hL hH heating).choose

/-- The Sobolev profile has the prescribed affine spatial representative. -/
theorem cavityTemperatureProfileH2_ae_eq (heating : CavityHeating) :
    fn (cavityTemperatureProfileH2 hL hH heating) =ᵐ[volume.restrict (G : Set (FlowSpace 2))]
      cavityTemperatureProfile L H heating :=
  (cavityTemperatureProfile_hasSobolev hL hH heating).choose_spec

/-- A concrete volume lift for the ramped thermal Dirichlet data (11.8). -/
def cavityTemperatureLift (heating : CavityHeating) (t : ℝ) : BoussinesqTemperature G :=
  boundaryRamp 10 t • lower (cavityTemperatureProfileH2 hL hH heating)

/-- Ramped boundary data in the restricted $L^2$ arclength trace space. -/
def cavityTemperatureDatum (heating : CavityHeating) (t : ℝ) :
    Lp ℝ 2 ((B).σ.restrict (cavityThermalDirichlet L H heating)) :=
  cavityTemperatureTrace hL hH heating (cavityTemperatureLift hL hH heating t)

/-- The trace of a continuous temperature slice agrees with its classical wall
values on the two corresponding arclength measures. -/
private theorem cavityTemperatureTrace_faces {heating : CavityHeating}
    (U : BoussinesqTemperature G) {u : FlowSpace 2 → ℝ}
    (hu : ContinuousOn u (closure (G : Set (FlowSpace 2))))
    (hU : fn U =ᵐ[volume.restrict (G : Set (FlowSpace 2))] u) :
    (cavityTemperatureTrace hL hH heating U : FlowSpace 2 → ℝ)
      =ᵐ[(B).σ.restrict (cavityThermalDirichlet L H heating)] u :=
  (poissonBoundaryTrace_ae_eq T _ U).trans
    (ae_mono Measure.restrict_le_self ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top U u hU hu))

private theorem cavityTemperatureDatum_ae_eq (heating : CavityHeating) (t : ℝ) :
    (cavityTemperatureDatum hL hH heating t : FlowSpace 2 → ℝ)
      =ᵐ[(B).σ.restrict (cavityThermalDirichlet L H heating)]
      fun x => boundaryRamp 10 t * cavityTemperatureProfile L H heating x := by
  apply cavityTemperatureTrace_faces hL hH
  · exact continuousOn_const.mul
      (cavityTemperatureProfile_smooth L H heating).continuous.continuousOn
  · have hU := cavityTemperatureProfileH2_ae_eq hL hH heating
    let U := lower (cavityTemperatureProfileH2 hL hH heating)
    change fn U =ᵐ[_] _ at hU
    have he : fn (boundaryRamp 10 t • U) =ᵐ[volume.restrict (G : Set (FlowSpace 2))]
        boundaryRamp 10 t • fn U := by
      change ((temperatureToL2 G (boundaryRamp 10 t • U)) : FlowSpace 2 → ℝ) =ᵐ[_] _
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    exact he.trans (hU.mono fun x hx => by simp [Pi.smul_apply, smul_eq_mul, hx])

private theorem cavityTemperature_restrict_hot (heating : CavityHeating) :
    (B).σ.restrict (heating.hotWall.face L H) ≤
      (B).σ.restrict (cavityThermalDirichlet L H heating) :=
  Measure.restrict_mono subset_union_left le_rfl

private theorem cavityTemperature_restrict_cold (heating : CavityHeating) :
    (B).σ.restrict (heating.coldWall.face L H) ≤
      (B).σ.restrict (cavityThermalDirichlet L H heating) :=
  Measure.restrict_mono subset_union_right le_rfl

/-- The realized thermal datum has exactly the two ramped wall values in (11.8). -/
theorem cavityTemperatureDatum_wall_values (heating : CavityHeating) (t : ℝ) :
    ((cavityTemperatureDatum hL hH heating t : FlowSpace 2 → ℝ)
        =ᵐ[(B).σ.restrict (heating.hotWall.face L H)] fun _ => temperatureWallAmplitude t) ∧
    ((cavityTemperatureDatum hL hH heating t : FlowSpace 2 → ℝ)
        =ᵐ[(B).σ.restrict (heating.coldWall.face L H)] fun _ => -temperatureWallAmplitude t) := by
  have hd := cavityTemperatureDatum_ae_eq hL hH heating t
  have hv := cavityTemperatureProfile_faces hL hH heating
  constructor
  · filter_upwards [ae_mono (cavityTemperature_restrict_hot hL hH heating) hd,
      ae_restrict_mem (heating.hotWall.measurableSet_face L H)] with x hdx hx
    simp [hdx, hv.1 hx, temperatureWallAmplitude, div_eq_mul_inv]
  · filter_upwards [ae_mono (cavityTemperature_restrict_cold hL hH heating) hd,
      ae_restrict_mem (heating.coldWall.measurableSet_face L H)] with x hdx hx
    simp [hdx, hv.2 hx, temperatureWallAmplitude, div_eq_mul_inv]

/-- A field has the ramped essential trace precisely when its difference from
the explicit lift belongs to the homogeneous thermal test space. -/
theorem mem_cavityTemperatureTrial_iff_sub_lift {heating : CavityHeating}
    (t : ℝ) (U : BoussinesqTemperature G) :
    U ∈ cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t) ↔
      U - cavityTemperatureLift hL hH heating t ∈ cavityTemperatureTests hL hH heating := by
  rw [mem_cavityTemperatureTrial, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    sub_eq_zero]
  rfl

/-- A continuous Sobolev representative of the classical temperature slice
belongs to the physical affine thermal space at that time. -/
theorem cavityTemperature_mem_trial_of_classical {heating : CavityHeating}
    {θ : ℝ → FlowSpace 2 → ℝ} {τ t : ℝ} (ht : t ∈ Ioc 0 τ)
    (hθ : ContinuousOn (θ t) (closure (G : Set (FlowSpace 2))))
    (hwall : equation_11_8 (rectangularCavitySurface hL hH).surface
      (heating.hotWall.face L H) (heating.coldWall.face L H) (heating.insulatedFaces L H) τ θ)
    {U : BoussinesqTemperature G}
    (hU : fn U =ᵐ[volume.restrict (G : Set (FlowSpace 2))] θ t) :
    U ∈ cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t) := by
  obtain ⟨hh, hc, -⟩ := hwall t ht
  have := cavityTemperatureDatum_wall_values hL hH heating t
  have hθg : θ t =ᵐ[(B).σ.restrict (cavityThermalDirichlet L H heating)]
      (cavityTemperatureDatum hL hH heating t : FlowSpace 2 → ℝ) := by
    change ∀ᵐ x ∂(B).σ.restrict (heating.hotWall.face L H ∪ heating.coldWall.face L H),
      θ t x = cavityTemperatureDatum hL hH heating t x
    rw [ae_restrict_union_eq]
    exact ⟨hh.trans this.1.symm, hc.trans this.2.symm⟩
  exact Lp.ext ((cavityTemperatureTrace_faces hL hH U hθ hU).trans hθg)

/-- The physical ramp gives an admissible lift for the temperature increment
in (11.19) when the old value has its prescribed essential trace. -/
theorem cavityTemperatureLift_step {heating : CavityHeating} {k : ℝ} (hk : k ≠ 0)
    (oldTime newTime : ℝ) (old : BoussinesqTemperature G)
    (hold : old ∈ cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating oldTime))
    (free : cavityTemperatureTests hL hH heating) :
    old + (k / 2) • ((2 / k) • (cavityTemperatureLift hL hH heating newTime -
      cavityTemperatureLift hL hH heating oldTime) + (free : BoussinesqTemperature G)) ∈
    cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating newTime) := by
  rw [mem_cavityTemperatureTrial]
  refine boussinesqLift_trace _ _ le_rfl _ old _ _ ?_ free
  rw [map_smul, map_sub, smul_smul, show k / 2 * (2 / k) = 1 by field_simp, one_smul]
  rw [mem_cavityTemperatureTrial] at hold
  rw [hold]
  rfl

/-- For an $H^2$ transported field the frozen-wind convection term belongs to
$L^2$, using the rectangular $H^1$ to $L^4$ embedding for both factors. -/
def cavityFrozenTransport (w : StokesVelocity G) (u : SobolevEuclidean 2 2 2 G) :
    StokesPressure G :=
  ∑ i : Fin 2, (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict (G : Set (FlowSpace 2)))
    4 4 2 ((cavityL4Embedding hL hH).toL4 (w i))
    ((cavityL4Embedding hL hH).toL4
      (partialDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 G volume i u))

set_option maxHeartbeats 1000000 in
-- The two Hölder products require elaboration at different Sobolev orders.
/-- Testing the frozen transport in $L^2$ gives the thermal convection form. -/
theorem cavityFrozenTransport_load (w : StokesVelocity G)
    (u : SobolevEuclidean 2 2 2 G) (v : BoussinesqTemperature G) :
    Elliptic.load G (cavityFrozenTransport hL hH w u) v =
      boussinesqTemperatureConvection G (cavityL4Embedding hL hH) w (lower u) v := by
  rw [boussinesqTemperatureConvection_apply, cavityFrozenTransport, Elliptic.load_apply_inner,
    sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  let E := cavityL4Embedding hL hH
  let uᵢ := partialDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 G volume i u
  let prod := (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict (G : Set (FlowSpace 2)))
    4 4 2 (E.toL4 (w i)) (E.toL4 uᵢ)
  change Elliptic.load G prod v = _
  rw [Elliptic.load_apply]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (E.toL4 (w i)) (E.toL4 uᵢ), E.ae_eq (w i), E.ae_eq uᵢ] with x hprod hw hu
  change prod x = E.toL4 (w i) x * E.toL4 uᵢ x at hprod
  rw [hprod, hw, hu]
  have hd : temperatureToL2 G uᵢ = weakDeriv (lower u) (MultiIndexLE.single i) :=
    (fnL_partialDerivL i u).trans (weakDeriv_toLowerOrderL_single i u).symm
  change fn (w i) x * (temperatureToL2 G uᵢ) x * fn v x = _
  rw [hd]

private theorem cavityVelocityConvection_eq_sum (w v : StokesVelocity G)
    (u : Fin 2 → SobolevEuclidean 2 2 2 G) :
    navierStokesConvection G (cavityL4Embedding hL hH) w (stokesVelocityOfH2 G u) v =
      ∑ i : Fin 2,
        boussinesqTemperatureConvection G (cavityL4Embedding hL hH) w (lower (u i)) (v i) := by
  rw [navierStokesConvection_apply]
  simp_rw [boussinesqTemperatureConvection_apply]
  rfl

private theorem cavityVelocityMass_eq_sum (u v : StokesVelocity G) :
    boussinesqVelocityMass G u v =
      ∑ i : Fin 2, Elliptic.load G (temperatureToL2 G (u i)) (v i) := by
  change ⟪velocityToL2 G u, velocityToL2 G v⟫_ℝ = _
  rw [PiLp.inner_apply]
  rfl

private theorem cavityBuoyancy_eq_sum (up : FlowSpace 2)
    (θ : BoussinesqTemperature G) (v : StokesVelocity G) :
    boussinesqBuoyancy G up θ v =
      ∑ i : Fin 2, up i * Elliptic.load G (temperatureToL2 G θ) (v i) := by
  rw [boussinesqBuoyancy_apply]
  simp_rw [Elliptic.load_apply]
  rfl

set_option maxHeartbeats 1200000 in
-- The endpoint proof combines the component forms and the two Green identities.
/-- **Equations (11.16)–(11.18)** of [elman2014finite]. A sufficiently regular
solution of the frozen-wind endpoint equations in volume $L^2$ gives the
variational step in the physical no-slip and mixed thermal spaces. The continuity
equation is tested against all of $L^2$, and the transported fields have two
spatial weak derivatives. -/
theorem cavityBoussinesqEndpoint_of_L2 (heating : CavityHeating) (t : ℝ)
    (D : BoussinesqStepData G) (hk : 0 < D.step)
    (u : Fin 2 → SobolevEuclidean 2 2 2 G) (p : SobolevEuclidean 2 1 2 G)
    (θ : SobolevEuclidean 2 2 2 G)
    (hu : stokesVelocityOfH2 G u ∈ cavityVelocityTests hL hH)
    (hθ : lower θ ∈ cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t))
    (hins : (T).normalTrace θ =ᵐ[(B).σ.restrict (heating.insulatedFaces L H)] 0)
    (hdiv : stokesDivergence G (stokesVelocityOfH2 G u) = 0)
    (hmom : ∀ i : Fin 2,
      (2 / D.step) • temperatureToL2 G (lower (u i)) +
        (D.viscosity • (-sobolevLaplacianL G (u i)) + weakDeriv p (MultiIndexLE.single i)) +
        cavityFrozenTransport hL hH D.wind (u i) - D.up i • temperatureToL2 G (lower θ) =
      (2 / D.step) • temperatureToL2 G (D.velocity i) + D.acceleration i)
    (hheat :
      (2 / D.step) • temperatureToL2 G (lower θ) +
        D.diffusivity • (-sobolevLaplacianL G θ) + cavityFrozenTransport hL hH D.wind θ =
      (2 / D.step) • temperatureToL2 G D.temperature + D.temperatureRate) :
    IsBoussinesqEndpoint (cavityL4Embedding hL hH) D (cavityVelocityTests hL hH) ⊤
      (cavityTemperatureTests hL hH heating) (cavityVelocityTests hL hH : Set (StokesVelocity G))
      (cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t))
      (stokesVelocityOfH2 G u) (temperatureToL2 G p) (lower θ) := by
  refine ⟨hk, hu, hθ, ?_, (boussinesqContinuumDivergence_iff _).2 hdiv, ?_⟩
  · intro v
    let V := (v : StokesVelocity G)
    have hgreen := cavityBoussinesqMomentumGreen hL hH D.viscosity u p v
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => congrArg (fun f => Elliptic.load G f (V i)) (hmom i))
    simp only [Elliptic.load_add, Elliptic.load_sub, Elliptic.load_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    simp only [cavityVelocityMass_eq_sum, cavityVelocityConvection_eq_sum hL hH,
      ← cavityFrozenTransport_load hL hH, cavityBuoyancy_eq_sum, PiLp.inner_apply]
    have hmass (i : Fin 2) :
        Elliptic.load G (temperatureToL2 G (lower (u i))) (V i) =
        Elliptic.load G (temperatureToL2 G (stokesVelocityOfH2 G u i)) (V i) := rfl
    have hacc (i : Fin 2) :
        Elliptic.load G (D.acceleration i) (V i) =
          ⟪D.acceleration i, velocityToL2 G V i⟫_ℝ := rfl
    simp only [hmass, hacc] at hsum
    simp only [Elliptic.load_add, Elliptic.load_smul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hgreen
    linarith only [hgreen, hsum]
  · intro v
    have he := congrArg (fun f => Elliptic.load G f v) hheat
    simp only [Elliptic.load_add, Elliptic.load_smul, cavityFrozenTransport_load hL hH,
      ← cavityBoussinesqMixedGreenIdentity hL hH heating θ hins v] at he
    exact he

/-- A continuous velocity representative with the classical no-slip datum
belongs to the homogeneous velocity space on the whole cavity boundary. -/
theorem cavityVelocity_mem_tests_of_classical
    {u : FlowSpace 2 → FlowSpace 2} {U : StokesVelocity G}
    (hu : ContinuousOn u (closure (G : Set (FlowSpace 2))))
    (hU : ∀ i, fn (U i) =ᵐ[volume.restrict (G : Set (FlowSpace 2))] fun x => u x i)
    (hwall : u =ᵐ[(B).σ] (0 : FlowSpace 2 → FlowSpace 2)) :
    U ∈ cavityVelocityTests hL hH := by
  change cavityVelocityTrace hL hH U = 0
  apply WithLp.ofLp_injective 2
  funext i
  have hui := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu
  have htrace := (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (U i) (fun x => u x i) (hU i) hui
  change poissonBoundaryTrace T univ (U i) = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (poissonBoundaryTrace_ae_eq T univ (U i)).trans ?_
  filter_upwards [ae_mono Measure.restrict_le_self htrace,
    ae_mono Measure.restrict_le_self hwall] with x hxu hx
  rw [hxu, hx]
  rfl

/-- Any two no-slip endpoints give a homogeneous velocity increment with
the scaling of (11.19). -/
theorem cavityVelocityIncrement_mem_tests (D : BoussinesqStepData G) (u : StokesVelocity G)
    (hold : D.velocity ∈ cavityVelocityTests hL hH) (hnew : u ∈ cavityVelocityTests hL hH) :
    (equation_11_19 D u (0 : BoussinesqTemperature G)).1 ∈ cavityVelocityTests hL hH := by
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hnew hold)

/-- A classical cavity slice with Sobolev representatives supplies the actual
no-slip and ramped affine trial data and the zero heat normal trace. -/
theorem cavityBoussinesqClassicalTraces {heating : CavityHeating} {ν ε τ t : ℝ}
    {up : FlowSpace 2} {u a : ℝ → FlowSpace 2 → FlowSpace 2}
    {p θ b : ℝ → FlowSpace 2 → ℝ}
    (h : IsClassicalBoussinesq (rectangularCavitySurface hL hH).surface
      (heating.hotWall.face L H) (heating.coldWall.face L H) (heating.insulatedFaces L H)
      ν ε τ up u a p θ b) (ht : t ∈ Ioc 0 τ)
    {U : StokesVelocity G} {Θ : SobolevEuclidean 2 2 2 G}
    (hU : ∀ i, fn (U i) =ᵐ[volume.restrict (G : Set (FlowSpace 2))] fun x => u t x i)
    (hΘ : fn Θ =ᵐ[volume.restrict (G : Set (FlowSpace 2))] θ t) :
    U ∈ cavityVelocityTests hL hH ∧
      lower Θ ∈ cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t) ∧
      (T).normalTrace Θ =ᵐ[(B).σ.restrict (heating.insulatedFaces L H)] 0 := by
  have hs := h.momentum.slices t ht
  have hz : u t =ᵐ[(B).σ] (0 : FlowSpace 2 → FlowSpace 2) := by
    have he := hs.essential
    rw [compl_empty, Measure.restrict_univ] at he
    exact he
  exact ⟨cavityVelocity_mem_tests_of_classical hL hH hs.velocity_continuous hU hz,
    cavityTemperature_mem_trial_of_classical hL hH ht (h.temperature_continuous t ht)
      h.boundary hΘ,
    cavityTemperatureNormalTrace_eq_zero hL hH ht
      ((h.temperature_regular t ht).of_le (by norm_num)) h.boundary hΘ⟩

local notation "μG" => volume.restrict (G : Set (FlowSpace 2))
local notation "H₂" => SobolevEuclidean 2 2 2 G

include hL hH in
private theorem cavityScalarH2_representative {u : FlowSpace 2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (G : Set (FlowSpace 2)))) :
    ∃ U : H₂, fn U =ᵐ[μG] u := by
  exact ((hu.contDiffOnClosure (G).isOpen).memSobolevMultiIndex_of_isBounded_of_le
    G (B).isBounded 2 (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex

private theorem cavityPartial_apply {u : FlowSpace 2 → FlowSpace 2}
    (hu : ContDiffOn ℝ 1 u (G : Set (FlowSpace 2))) {x : FlowSpace 2}
    (hx : x ∈ G) (i j : Fin 2) :
    fderiv ℝ (fun y => u y i) x (EuclideanSpace.single j 1) =
      fderiv ℝ u x (EuclideanSpace.single j 1) i := by
  let proj : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := (hu.differentiableOn (by norm_num)).differentiableAt ((G).isOpen.mem_nhds hx)
  exact congrArg (fun f : FlowSpace 2 →L[ℝ] ℝ => f (EuclideanSpace.single j 1))
    (proj.hasFDerivAt.comp x h.hasFDerivAt).fderiv

/-- The $L^2$ frozen transport is represented by the classical directional
derivative whenever the advected field has a classical interior derivative. -/
theorem cavityFrozenTransport_ae_eq {w : FlowSpace 2 → FlowSpace 2} {u : FlowSpace 2 → ℝ}
    (W : StokesVelocity G) (U : H₂)
    (hW : ∀ i, fn (W i) =ᵐ[μG] fun x => w x i)
    (hu : ContDiffOn ℝ 1 u (G : Set (FlowSpace 2))) (hU : fn U =ᵐ[μG] u) :
    (cavityFrozenTransport hL hH W U : FlowSpace 2 → ℝ) =ᵐ[μG] transportDeriv w u := by
  let E := cavityL4Embedding hL hH
  let v (i : Fin 2) := partialDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    2 G volume i U
  let q (i : Fin 2) := (ContinuousLinearMap.mul ℝ ℝ).holderL μG 4 4 2
    (E.toL4 (W i)) (E.toL4 (v i))
  have he (i : Fin 2) : (q i : FlowSpace 2 → ℝ) =ᵐ[μG]
      fun x => w x i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
    have hd : temperatureToL2 G (v i) = weakDeriv U (MultiIndexLE.singleLE i) :=
      fnL_partialDerivL i U
    have hp := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn G hu
      (show fn (lower U) =ᵐ[μG] u from hU) i
    rw [weakDeriv_toLowerOrderL_single i U] at hp
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
      (E.toL4 (W i)) (E.toL4 (v i)), E.ae_eq (W i), E.ae_eq (v i), hW i, hp]
      with x hq hW' hV' hw hp'
    change q i x = _ at hq
    rw [hq, hW', hw, hV']
    change w x i * (temperatureToL2 G (v i)) x = _
    rw [hd, hp']
  change ((∑ i, q i : StokesPressure G) : FlowSpace 2 → ℝ) =ᵐ[μG] transportDeriv w u
  refine (Lp.coeFn_fun_finsetSum Finset.univ q).trans ?_
  filter_upwards [ae_all_iff.2 he] with x hx
  simp only [hx, transportDeriv]
  conv_rhs =>
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (w x), map_sum]
  simp only [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

/-- Spatial weak divergence agrees with the classical divergence for compatible
continuously differentiable components. -/
theorem cavityDivergence_ae_eq {u : FlowSpace 2 → FlowSpace 2}
    (U : StokesVelocity G) (hu : ContDiffOn ℝ 1 u (G : Set (FlowSpace 2)))
    (hU : ∀ i, fn (U i) =ᵐ[μG] fun x => u x i) :
    (stokesDivergence G U : FlowSpace 2 → ℝ) =ᵐ[μG] EuclideanSpace.div u := by
  have hpart (i : Fin 2) :
      (weakDeriv (U i) (MultiIndexLE.single i) : FlowSpace 2 → ℝ) =ᵐ[μG]
        fun x => fderiv ℝ u x (EuclideanSpace.single i 1) i := by
    have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn G
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu) (hU i) i
    filter_upwards [h, ae_restrict_mem (G).isOpen.measurableSet] with x hx hmem
    exact hx.trans (cavityPartial_apply hu hmem i i)
  rw [stokesDivergence_apply]
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  filter_upwards [ae_all_iff.2 hpart] with x hx
  simp [EuclideanSpace.div, hx]

/-- The full velocity trace is zero when the continuous field vanishes on
each of the four physical wall measures. -/
theorem cavityVelocity_mem_tests_of_walls
    {u : FlowSpace 2 → FlowSpace 2} {U : StokesVelocity G}
    (hu : ContinuousOn u (closure (G : Set (FlowSpace 2))))
    (hU : ∀ i, fn (U i) =ᵐ[μG] fun x => u x i)
    (hw : ∀ wall : CavityWall, u =ᵐ[wall.arclength L H] (0 : FlowSpace 2 → FlowSpace 2)) :
    U ∈ cavityVelocityTests hL hH := by
  apply cavityVelocity_mem_tests_of_classical hL hH hu hU
  change u =ᵐ[rectangularCavityArclength L H] (0 : FlowSpace 2 → FlowSpace 2)
  simp only [Filter.EventuallyEq, rectangularCavityArclength, ae_add_measure_iff]
  exact ⟨⟨⟨hw .left, hw .right⟩, hw .bottom⟩, hw .top⟩

/-- A continuous thermal field with zero values on the hot and cold physical
wall measures belongs to the homogeneous mixed temperature space. -/
theorem cavityTemperature_mem_tests_of_walls (heating : CavityHeating)
    {u : FlowSpace 2 → ℝ} {U : BoussinesqTemperature G}
    (hu : ContinuousOn u (closure (G : Set (FlowSpace 2))))
    (hU : fn U =ᵐ[μG] u)
    (hhot : u =ᵐ[heating.hotWall.arclength L H] 0)
    (hcold : u =ᵐ[heating.coldWall.arclength L H] 0) :
    U ∈ cavityTemperatureTests hL hH heating := by
  change cavityTemperatureTrace hL hH heating U = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (cavityTemperatureTrace_faces (heating := heating) hL hH U hu hU).trans ?_
  change ∀ᵐ x ∂(rectangularCavityArclength L H).restrict
    (heating.hotWall.face L H ∪ heating.coldWall.face L H), u x = 0
  rw [ae_restrict_union_eq, rectangularCavityArclength_restrict_face hL hH,
    rectangularCavityArclength_restrict_face hL hH]
  exact ⟨hhot, hcold⟩

/-- No slip in the vector trace space is equivalent to full scalar zero
trace of both velocity components. -/
theorem cavityVelocity_mem_tests_iff (U : StokesVelocity G) :
    U ∈ cavityVelocityTests hL hH ↔
      ∀ i : Fin 2, (T).traceL 2 ENNReal.ofNat_ne_top (U i) = 0 := by
  constructor
  · intro hu i
    exact cavityComponentTrace_eq_zero hL hH ⟨U, hu⟩ i
  · intro h
    change cavityVelocityTrace hL hH U = 0
    apply WithLp.ofLp_injective 2
    funext i
    change poissonBoundaryTrace T univ (U i) = 0
    simp only [poissonBoundaryTrace, comp_apply, h i, map_zero]

/-- Velocities with each component in $H^1_0$ have zero full wall trace. -/
theorem cavityVelocity_mem_tests_of_components_mem_zero (U : StokesVelocity G)
    (hU : ∀ i : Fin 2, U i ∈ SobolevEuclideanZero 2 1 2 G) :
    U ∈ cavityVelocityTests hL hH :=
  (cavityVelocity_mem_tests_iff hL hH U).mpr
    (fun i => (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (hU i))

/-- The stationary lateral heat problem uses the same trace kernel as the
lateral thermal time step. -/
theorem isWeakLateralCavityConductive_iff (U : BoussinesqTemperature G) :
    IsWeakLateralCavityConductive hL hH U ↔
      U ∈ cavityTemperatureTrial hL hH (heating := .lateral) (cavityLateralDatum hL hH) ∧
        ∀ v : cavityTemperatureTests hL hH .lateral, Elliptic.dirichletForm G U v = 0 := by
  unfold IsWeakLateralCavityConductive isWeakPoissonSolution
  refine and_congr Iff.rfl (forall_congr' fun v => ?_)
  rw [poissonWeakLoad_apply, Elliptic.load_apply_inner, inner_zero_left, inner_zero_left, add_zero]

/-- The historical data of a trapezoidal step as spatial representatives.
The old rates are already in $L^2$. The frozen wind can be obtained by (11.15). -/
structure CavityFrozenHistory (D : BoussinesqStepData G) (w u₀ a₀ : FlowSpace 2 → FlowSpace 2)
    (θ₀ b₀ : FlowSpace 2 → ℝ) : Prop where
  wind : ∀ i, fn (D.wind i) =ᵐ[μG] fun x => w x i
  velocity : ∀ i, fn (D.velocity i) =ᵐ[μG] fun x => u₀ x i
  temperature : fn D.temperature =ᵐ[μG] θ₀
  acceleration : ∀ i, (D.acceleration i : FlowSpace 2 → ℝ) =ᵐ[μG] fun x => a₀ x i
  temperatureRate : (D.temperatureRate : FlowSpace 2 → ℝ) =ᵐ[μG] b₀

include hL hH in
private theorem cavityScalarH1_representative {u : FlowSpace 2 → ℝ}
    (hu : ContDiffOn ℝ 1 u (closure (G : Set (FlowSpace 2)))) :
    ∃ U : BoussinesqTemperature G, fn U =ᵐ[μG] u :=
  ((hu.contDiffOnClosure (G).isOpen).memSobolevMultiIndex_of_isBounded
    G (B).isBounded 2).exists_sobolevMultiIndex

include hL hH in
/-- The historical fields admit step-data representatives when the old
temperature, velocity and wind are continuously differentiable up to the
walls and the supplied rates are square-integrable. -/
theorem exists_cavityFrozenHistory (k ν ε : ℝ) (up : FlowSpace 2)
    {w u₀ a₀ : FlowSpace 2 → FlowSpace 2} {θ₀ b₀ : FlowSpace 2 → ℝ}
    (hw : ContDiffOn ℝ 1 w (closure (G : Set (FlowSpace 2))))
    (hu : ContDiffOn ℝ 1 u₀ (closure (G : Set (FlowSpace 2))))
    (hθ : ContDiffOn ℝ 1 θ₀ (closure (G : Set (FlowSpace 2))))
    (ha : ∀ i : Fin 2, MemLp (fun x => a₀ x i) 2 μG) (hb : MemLp b₀ 2 μG) :
    ∃ D : BoussinesqStepData G, D.step = k ∧ D.viscosity = ν ∧ D.diffusivity = ε ∧ D.up = up ∧
      CavityFrozenHistory D w u₀ a₀ θ₀ b₀ := by
  have hex {z : FlowSpace 2 → FlowSpace 2}
      (hz : ContDiffOn ℝ 1 z (closure (G : Set (FlowSpace 2)))) (i : Fin 2) :=
    cavityScalarH1_representative hL hH
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hz)
  choose W hW using hex hw
  choose U hU using hex hu
  obtain ⟨Θ, hΘ⟩ := cavityScalarH1_representative hL hH hθ
  exact ⟨⟨k, ν, ε, up, WithLp.toLp 2 W, WithLp.toLp 2 U, Θ,
    WithLp.toLp 2 (fun i => (ha i).toLp (fun x => a₀ x i)), hb.toLp b₀⟩,
    rfl, rfl, rfl, rfl, ⟨hW, hU, hΘ, fun i => (ha i).coeFn_toLp, hb.coeFn_toLp⟩⟩

private theorem cavityLp_add_ae_eq {a b : StokesPressure G} {f g : FlowSpace 2 → ℝ}
    (ha : (a : FlowSpace 2 → ℝ) =ᵐ[μG] f) (hb : (b : FlowSpace 2 → ℝ) =ᵐ[μG] g) :
    ((a + b : StokesPressure G) : FlowSpace 2 → ℝ) =ᵐ[μG] f + g :=
  (Lp.coeFn_add a b).trans (ha.add hb)

private theorem cavityLp_sub_ae_eq {a b : StokesPressure G} {f g : FlowSpace 2 → ℝ}
    (ha : (a : FlowSpace 2 → ℝ) =ᵐ[μG] f) (hb : (b : FlowSpace 2 → ℝ) =ᵐ[μG] g) :
    ((a - b : StokesPressure G) : FlowSpace 2 → ℝ) =ᵐ[μG] f - g :=
  (Lp.coeFn_sub a b).trans (ha.sub hb)

private theorem cavityLp_neg_ae_eq {a : StokesPressure G} {f : FlowSpace 2 → ℝ}
    (ha : (a : FlowSpace 2 → ℝ) =ᵐ[μG] f) :
    ((-a : StokesPressure G) : FlowSpace 2 → ℝ) =ᵐ[μG] -f :=
  (Lp.coeFn_neg a).trans ha.neg

private theorem cavityLp_smul_ae_eq {a : StokesPressure G} {f : FlowSpace 2 → ℝ}
    (c : ℝ) (ha : (a : FlowSpace 2 → ℝ) =ᵐ[μG] f) :
    ((c • a : StokesPressure G) : FlowSpace 2 → ℝ) =ᵐ[μG] c • f :=
  (Lp.coeFn_smul c a).trans (ha.const_smul c)

set_option maxHeartbeats 1400000 in
-- The endpoint proof assembles several coordinatewise almost-everywhere identities.
/-- Terminal frozen-wind endpoint equations (11.16)–(11.18) in their
pointwise spatial form imply the physical weak step. Closure regularity
supplies the new Sobolev representatives. The theorem takes the frozen time
discrete equations as hypotheses at the new time. -/
theorem cavityBoussinesqClassicalFrozenEndpoint (heating : CavityHeating)
    (D : BoussinesqStepData G) (hk : 0 < D.step)
    {t τ : ℝ} (ht : t ∈ Ioc 0 τ)
    {w u₀ a₀ u : FlowSpace 2 → FlowSpace 2} {θ₀ b₀ p : FlowSpace 2 → ℝ}
    {θ : ℝ → FlowSpace 2 → ℝ}
    (hist : CavityFrozenHistory D w u₀ a₀ θ₀ b₀)
    (hu : ContDiffOn ℝ 2 u (closure (G : Set (FlowSpace 2))))
    (hp : ContDiffOn ℝ 1 p (closure (G : Set (FlowSpace 2))))
    (hθ : ContDiffOn ℝ 2 (θ t) (closure (G : Set (FlowSpace 2))))
    (hwall : ∀ wall : CavityWall, u =ᵐ[wall.arclength L H] (0 : FlowSpace 2 → FlowSpace 2))
    (hθwall : equation_11_8 (rectangularCavitySurface hL hH).surface
      (heating.hotWall.face L H) (heating.coldWall.face L H) (heating.insulatedFaces L H) τ θ)
    (hdiv : EqOn (EuclideanSpace.div u) 0 (G : Set (FlowSpace 2)))
    (hmom : ∀ x ∈ G, (2 / D.step) • u x +
      (D.viscosity • (-Δ u x) + ∇ p x) + transportDeriv w u x - θ t x • D.up =
        (2 / D.step) • u₀ x + a₀ x)
    (hheat : ∀ x ∈ G, (2 / D.step) * θ t x +
      D.diffusivity * (-Δ (θ t) x) + transportDeriv w (θ t) x = (2 / D.step) * θ₀ x + b₀ x) :
    ∃ (U : Fin 2 → H₂) (P : BoussinesqTemperature G) (Θ : H₂),
      (∀ i, fn (U i) =ᵐ[μG] fun x => u x i) ∧ fn P =ᵐ[μG] p ∧ fn Θ =ᵐ[μG] θ t ∧
      IsBoussinesqEndpoint (cavityL4Embedding hL hH) D (cavityVelocityTests hL hH) ⊤
        (cavityTemperatureTests hL hH heating)
        (cavityVelocityTests hL hH : Set (StokesVelocity G))
        (cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t))
        (stokesVelocityOfH2 G U) (temperatureToL2 G P) (lower Θ) := by
  have huu (i : Fin 2) :
      ContDiffOn ℝ 2 (fun x => u x i) (closure (G : Set (FlowSpace 2))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu
  have hex (i : Fin 2) := cavityScalarH2_representative hL hH (huu i)
  choose U hU using hex
  obtain ⟨P, hP⟩ := ((hp.contDiffOnClosure (G).isOpen).memSobolevMultiIndex_of_isBounded
    G (B).isBounded 2).exists_sobolevMultiIndex
  obtain ⟨Θ, hΘ⟩ := cavityScalarH2_representative hL hH hθ
  have hu₁ : ContDiffOn ℝ 1 u (G : Set (FlowSpace 2)) :=
    (hu.mono subset_closure).of_le (by norm_num)
  have ht₁ : ContDiffOn ℝ 1 (θ t) (G : Set (FlowSpace 2)) :=
    (hθ.mono subset_closure).of_le (by norm_num)
  have hdiv' : stokesDivergence G (stokesVelocityOfH2 G U) = 0 := by
    apply Lp.ext
    filter_upwards [cavityDivergence_ae_eq (stokesVelocityOfH2 G U) hu₁ hU,
      ae_restrict_mem (G).isOpen.measurableSet, Lp.coeFn_zero ℝ 2 μG] with x hd hx hz
    exact hd.trans ((hdiv hx).trans hz.symm)
  refine ⟨U, P, Θ, hU, hP, hΘ, cavityBoussinesqEndpoint_of_L2 hL hH heating t
    D hk U P Θ
    (cavityVelocity_mem_tests_of_walls hL hH hu.continuousOn hU hwall)
    (cavityTemperature_mem_trial_of_classical hL hH ht hθ.continuousOn hθwall hΘ)
    (cavityTemperatureNormalTrace_eq_zero hL hH ht ht₁ hθwall hΘ)
    hdiv' ?_ ?_⟩
  · intro i
    apply Lp.ext
    have hPr := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn G
      (hp.mono subset_closure) hP i
    have hΔ := poissonLaplacian_ae_eq ((huu i).mono subset_closure) (hU i)
    have htr := cavityFrozenTransport_ae_eq hL hH D.wind (U i) hist.wind
      (((huu i).mono subset_closure).of_le (by norm_num)) (hU i)
    have hmass : (temperatureToL2 G (lower (U i)) : FlowSpace 2 → ℝ) =ᵐ[μG]
        fun x => u x i := hU i
    have hbuoy : (temperatureToL2 G (lower Θ) : FlowSpace 2 → ℝ) =ᵐ[μG] θ t := hΘ
    have hold : (temperatureToL2 G (D.velocity i) : FlowSpace 2 → ℝ) =ᵐ[μG]
        fun x => u₀ x i := hist.velocity i
    have hleft := cavityLp_sub_ae_eq
      (cavityLp_add_ae_eq
        (cavityLp_add_ae_eq (cavityLp_smul_ae_eq (2 / D.step) hmass)
          (cavityLp_add_ae_eq (cavityLp_smul_ae_eq D.viscosity (cavityLp_neg_ae_eq hΔ)) hPr))
        htr)
      (cavityLp_smul_ae_eq (D.up i) hbuoy)
    have hright := cavityLp_add_ae_eq (cavityLp_smul_ae_eq (2 / D.step) hold) (hist.acceleration i)
    filter_upwards [hleft, hright, ae_restrict_mem (G).isOpen.measurableSet] with x hl hr hx
    rw [hl, hr]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    let proj : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hlap : Δ (fun y => u y i) x = (Δ u x) i :=
      (hu.contDiffAt (Filter.mem_of_superset ((G).isOpen.mem_nhds hx) subset_closure)
        ).laplacian_CLM_comp_left (l := proj)
    have htrans : transportDeriv w (fun y => u y i) x = transportDeriv w u x i := by
      have hd := hu₁.differentiableOn (by norm_num)
      exact congrArg (fun f : FlowSpace 2 →L[ℝ] ℝ => f (w x))
        (proj.hasFDerivAt.comp x (hd.differentiableAt ((G).isOpen.mem_nhds hx)).hasFDerivAt).fderiv
    rw [hlap, htrans, ← EuclideanSpace.gradient_apply]
    simpa only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, mul_comm (D.up i)] using
      congrArg (fun z : FlowSpace 2 => z i) (hmom x hx)
  · apply Lp.ext
    have hΔ := poissonLaplacian_ae_eq (hθ.mono subset_closure) hΘ
    have htr := cavityFrozenTransport_ae_eq hL hH D.wind Θ hist.wind ht₁ hΘ
    have hmass : (temperatureToL2 G (lower Θ) : FlowSpace 2 → ℝ) =ᵐ[μG] θ t := hΘ
    have hold : (temperatureToL2 G D.temperature : FlowSpace 2 → ℝ) =ᵐ[μG] θ₀ := hist.temperature
    have hleft := cavityLp_add_ae_eq
      (cavityLp_add_ae_eq (cavityLp_smul_ae_eq (2 / D.step) hmass)
        (cavityLp_smul_ae_eq D.diffusivity (cavityLp_neg_ae_eq hΔ))) htr
    have hright := cavityLp_add_ae_eq (cavityLp_smul_ae_eq (2 / D.step) hold) hist.temperatureRate
    filter_upwards [hleft, hright, ae_restrict_mem (G).isOpen.measurableSet] with x hl hr hx
    rw [hl, hr]
    exact hheat x hx

end RectangularCavity

/-- A weighted dissipation margin for the two perturbation energy balances.
Here the two gradient norms are `gu` and `gθ`. The coefficients `au` and
`aθ` bound within-field production, and `bu` and `bθ` bound the two cross
terms, including buoyancy. The forcing defects are `fu` and `fθ`. -/
theorem cavityBoussinesqEnergyMargin
    {ν ε weight margin au aθ bu bθ gu gθ rateU rateθ fu fθ : ℝ}
    (hw : 0 ≤ weight) (hcross : 0 ≤ bu + weight * bθ)
    (hν : margin + (bu + weight * bθ) / 2 ≤ ν - au)
    (hε : margin + (bu + weight * bθ) / 2 ≤ weight * (ε - aθ))
    (hu : rateU + ν * gu ^ 2 ≤ au * gu ^ 2 + bu * (gu * gθ) + fu)
    (hθ : rateθ + ε * gθ ^ 2 ≤ aθ * gθ ^ 2 + bθ * (gu * gθ) + fθ) :
    rateU + weight * rateθ + margin * (gu ^ 2 + gθ ^ 2) ≤ fu + weight * fθ := by
  have hcoupling : (bu + weight * bθ) * (gu * gθ) ≤
      ((bu + weight * bθ) / 2) * (gu ^ 2 + gθ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left
      (show 2 * (gu * gθ) ≤ gu ^ 2 + gθ ^ 2 by nlinarith only [sq_nonneg (gu - gθ)])
      (show 0 ≤ (bu + weight * bθ) / 2 by positivity)
    linarith only [h]
  have hν' := mul_le_mul_of_nonneg_right hν (sq_nonneg gu)
  have hε' := mul_le_mul_of_nonneg_right hε (sq_nonneg gθ)
  have hθ' := mul_le_mul_of_nonneg_left hθ hw
  linarith only [hu, hθ', hν', hε', hcoupling]

/-- Exponential decay under a positive coupled dissipation margin, homogeneous
perturbation balances, and a Poincaré bound of the weighted energy by the two
gradient norms. -/
theorem cavityBoussinesqEnergyDecay
    {E rateU rateθ gu gθ : ℝ → ℝ}
    {ν ε weight margin au aθ bu bθ C t : ℝ}
    (ht : 0 ≤ t) (hw : 0 ≤ weight) (hm : 0 < margin) (hC : 0 < C)
    (hcross : 0 ≤ bu + weight * bθ)
    (hν : margin + (bu + weight * bθ) / 2 ≤ ν - au)
    (hε : margin + (bu + weight * bθ) / 2 ≤ weight * (ε - aθ))
    (hcont : ContinuousOn E (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt E (rateU s + weight * rateθ s) s)
    (hP : ∀ s ∈ Ioo 0 t, E s ≤ C * (gu s ^ 2 + gθ s ^ 2))
    (hu : ∀ s ∈ Ioo 0 t, rateU s + ν * gu s ^ 2 ≤ au * gu s ^ 2 + bu * (gu s * gθ s))
    (hθ : ∀ s ∈ Ioo 0 t, rateθ s + ε * gθ s ^ 2 ≤ aθ * gθ s ^ 2 + bθ * (gu s * gθ s)) :
    E t ≤ E 0 * Real.exp (-(margin / C) * t) := by
  refine equation_10_18 ht hcont hderiv (fun s hs => ?_)
  have h := cavityBoussinesqEnergyMargin hw hcross hν hε
    (by simpa only [add_zero] using hu s hs : _ ≤ _ + (0 : ℝ))
    (by simpa only [add_zero] using hθ s hs : _ ≤ _ + (0 : ℝ))
  have hp := mul_le_mul_of_nonneg_left (hP s hs)
    (show 0 ≤ margin / C by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne'] at hp
  linarith only [h, hp]

/-- **Equation (11.23)**. The trapezoidal endpoint identities reconstruct both
fields and both new rates from the differently scaled increments. -/
theorem equation_11_23 {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {k : ℝ} (hk : k ≠ 0)
    (uOld u aOld a : U) (θOld θ bOld b : T)
    (hu : u = uOld + (k / 2) • (aOld + a))
    (hθ : θ = θOld + (k / 2) • (bOld + b)) :
    let du := trVelocityIncrement k uOld u
    let h := (2 / k) • (θ - θOld)
    u = uOld + k • du ∧ a = (2 : ℝ) • du - aOld ∧
      θ = θOld + (k / 2) • h ∧ b = h - bOld := by
  dsimp only
  obtain ⟨hu', ha⟩ := equation_10_36 hk uOld u aOld a hu
  have hh : (2 / k) • (θ - θOld) = bOld + b := by
    rw [hθ, add_sub_cancel_left, smul_smul, show (2 / k) * (k / 2) = 1 by field_simp, one_smul]
  exact ⟨hu', ha, hh.symm ▸ hθ, (congrArg (· - bOld) hh).trans (add_sub_cancel_left bOld b) |>.symm⟩

/-- **Equation (11.24)**. One step controller uses the product $L^2$ error,
computed from the two differences between the trapezoidal and AB2 values.
The previous step, current step, tolerance, and combined error are positive
when the formula is used to propose a next step. -/
def equation_11_24 (kold k tolerance : ℝ)
    (uOld u aPrev aOld : VelocityL2 Ω) (θOld θ bPrev bOld : StokesPressure Ω) : ℝ :=
  equation_10_37 k tolerance
    (Real.sqrt (trAb2Error kold k uOld u aPrev aOld ^ 2 +
      trAb2Error kold k θOld θ bPrev bOld ^ 2))

/-- **Equation (11.25)**. The reset time, temperature and temperature rate at
the old and new positions, using the scaled temperature increment. -/
def equation_11_25 {T : Type*} [AddCommGroup T] [Module ℝ T]
    (tPrev tOld kold k : ℝ) (θPrev θOld bPrev bOld h : T) :
    (ℝ × T × T) × (ℝ × T × T) :=
  ((tPrev + kold / 2, thetaInterpolant (1 / 2) θPrev θOld,
      thetaInterpolant (1 / 2) bPrev bOld),
   (tOld + k / 2, θOld + (k / 4) • h, (1 / 2 : ℝ) • h))

/-- The reset at the new position is the midpoint of its original trajectory values. -/
theorem boussinesqAveraging_next {T : Type*} [AddCommGroup T] [Module ℝ T]
    (tPrev tOld kold k : ℝ) (θPrev θOld bPrev bOld h : T) :
    (equation_11_25 tPrev tOld kold k θPrev θOld bPrev bOld h).2 =
      (thetaInterpolant (1 / 2) tOld (tOld + k),
       thetaInterpolant (1 / 2) θOld (θOld + (k / 2) • h),
       thetaInterpolant (1 / 2) bOld (h - bOld)) := by
  simp only [equation_11_25, Prod.mk.injEq, thetaInterpolant]
  refine ⟨by simp only [smul_eq_mul]; ring, ?_, ?_⟩ <;> module


section Assembly

set_option backward.isDefEq.respectTransparency false

variable {ι κ η : Type*}
variable (φ : Basis ι ℝ X) (ψ : Basis κ ℝ P) (χ : Basis η ℝ S)

/-- The velocity block, with rows indexed by velocity tests. -/
def boussinesqVelocityMatrix : Matrix ι ι ℝ :=
  fun i j => D.velocityOperator E (φ j) (φ i)

/-- The temperature block (11.28), with rows indexed by temperature tests. -/
def boussinesqTemperatureMatrix : Matrix η η ℝ :=
  fun i j => D.temperatureOperator E (χ j) (χ i)

/-- The rectangular buoyancy matrix (11.29) pairs a temperature basis member
with the upward component of a velocity test. -/
def boussinesqBuoyancyMatrix : Matrix ι η ℝ :=
  fun i j => boussinesqBuoyancy Ω D.up (χ j) (φ i)

/-- Entrywise mass, diffusion and frozen convection decomposition of (11.28). -/
theorem boussinesqTemperatureMatrix_apply (i j : η) :
    boussinesqTemperatureMatrix E D S χ i j =
      boussinesqTemperatureMass Ω (χ j) (χ i) +
      (D.diffusivity * D.step / 2) * Elliptic.dirichletForm Ω (χ j) (χ i) +
      (D.step / 2) * boussinesqTemperatureConvection Ω E D.wind (χ j) (χ i) := by
  simp [boussinesqTemperatureMatrix, BoussinesqStepData.temperatureOperator]

/-- The system in (11.27). Temperature coordinates represent the scaled
temperature increment, as required by the factors in (11.20) and (11.22). -/
def boussinesqBlockMatrix : Matrix ((ι ⊕ κ) ⊕ η) ((ι ⊕ κ) ⊕ η) ℝ :=
  let B := mixedStokesDivergence Ω φ ψ
  Matrix.fromBlocks (Matrix.fromBlocks (boussinesqVelocityMatrix E D X φ) Bᵀ B 0)
    (Matrix.of (Sum.elim (-(D.step / 2) • boussinesqBuoyancyMatrix D X S φ χ) 0))
    0 (boussinesqTemperatureMatrix E D S χ)

/-- The three assembled loads with affine increments. The heat lift gives a
positive buoyancy load in the velocity row and a negative lift in the heat row. -/
def boussinesqBlockLoad (lu : StokesVelocity Ω) (lt : BoussinesqTemperature Ω) :
    (ι ⊕ κ) ⊕ η → ℝ :=
  Sum.elim (Sum.elim
    (fun i => D.momentumLoad E (φ i) - D.velocityOperator E lu (φ i) +
      (D.step / 2) * boussinesqBuoyancy Ω D.up lt (φ i))
    (fun j => stokesPressureForm Ω (ψ j) D.velocity / D.step +
      stokesPressureForm Ω (ψ j) lu))
    (fun i => D.temperatureLoad E (χ i) - D.temperatureOperator E lt (χ i))

private theorem mulVec_basis_row {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Submodule ℝ V} {I : Type*} [Fintype I]
    (b : Basis I ℝ W) (a : I → ℝ) (L : V →L[ℝ] ℝ) :
    (∑ j, L (b j) * a j) = L (b.equivFun.symm a : V) := by
  have hb : (b.equivFun.symm a : V) = ∑ j, a j • (b j : V) := by
    change W.subtype (b.equivFun.symm a) = _
    rw [b.equivFun_symm_apply, map_sum]
    simp
  rw [hb, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

private theorem forall_basis_row {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Submodule ℝ V} {I : Type*} (b : Basis I ℝ W) (L R : V →L[ℝ] ℝ) :
    (∀ w : W, L w = R w) ↔ ∀ i, L (b i) = R (b i) := by
  refine ⟨fun h i => h (b i), fun h w => ?_⟩
  have heq : (L.comp W.subtypeL).toLinearMap = (R.comp W.subtypeL).toLinearMap := b.ext h
  exact DFunLike.congr_fun heq w

set_option maxHeartbeats 1000000 in
-- The basis comparison identifies several Sobolev-valued linear forms.
private theorem momentum_basis_row (hk : D.step ≠ 0) (lu u : StokesVelocity Ω)
    (p : StokesPressure Ω) (lt t : BoussinesqTemperature Ω) :
    equation_11_16 E D X (D.velocity + D.step • (lu + u)) p
        (D.temperature + (D.step / 2) • (lt + t)) ↔
      (fun i => D.velocityOperator E u (φ i) - stokesPressureForm Ω p (φ i) -
        (D.step / 2) * boussinesqBuoyancy Ω D.up t (φ i)) =
      (fun i => D.momentumLoad E (φ i) - D.velocityOperator E lu (φ i) +
        (D.step / 2) * boussinesqBuoyancy Ω D.up lt (φ i)) := by
  rw [equation_11_20 E D X hk, funext_iff]
  let L := D.velocityOperator E (lu + u) - stokesPressureForm Ω p -
    (D.step / 2) • boussinesqBuoyancy Ω D.up (lt + t)
  refine (forall_basis_row φ L (D.momentumLoad E)).trans (forall_congr' fun i => ?_)
  simp only [L, sub_apply, smul_apply, smul_eq_mul, map_add, add_apply]
  constructor <;> intro heq <;> linear_combination heq

private theorem continuity_basis_row (hk : D.step ≠ 0) (lu u : StokesVelocity Ω) :
    equation_11_17 P (D.velocity + D.step • (lu + u)) ↔
      (fun j => -stokesPressureForm Ω (ψ j) u) =
      (fun j => stokesPressureForm Ω (ψ j) D.velocity / D.step +
        stokesPressureForm Ω (ψ j) lu) := by
  rw [equation_11_21 D P, funext_iff]
  let L := D.step • (stokesPressureForm Ω).flip (lu + u)
  let R := -((stokesPressureForm Ω).flip D.velocity)
  refine (forall_basis_row ψ L R).trans (forall_congr' fun j => ?_)
  simp only [L, R, flip_apply, smul_apply, smul_eq_mul, neg_apply, map_add, add_apply]
  constructor
  · intro heq
    have hz : stokesPressureForm Ω (ψ j) D.velocity / D.step =
        -(stokesPressureForm Ω (ψ j) lu + stokesPressureForm Ω (ψ j) u) :=
      (div_eq_iff hk).mpr (by linear_combination heq)
    rw [hz]
    ring
  · intro heq
    field_simp [hk] at heq
    linear_combination -heq

private theorem heat_basis_row (hk : D.step ≠ 0) (lt t : BoussinesqTemperature Ω) :
    equation_11_18 E D S (D.temperature + (D.step / 2) • (lt + t)) ↔
      (fun i => D.temperatureOperator E t (χ i)) =
      (fun i => D.temperatureLoad E (χ i) - D.temperatureOperator E lt (χ i)) := by
  rw [equation_11_22 E D S hk, funext_iff]
  refine (forall_basis_row χ (D.temperatureOperator E (lt + t)) (D.temperatureLoad E)).trans
    (forall_congr' fun i => ?_)
  simp only [map_add, add_apply]
  constructor <;> intro heq <;> linear_combination heq

variable [Fintype ι] [Fintype κ] [Fintype η]

private theorem triangular_block_mulVec
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (C : Matrix ι η ℝ) (F : Matrix η η ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (c : η → ℝ) :
    Matrix.fromBlocks (Matrix.fromBlocks A Bᵀ B 0)
        (Matrix.of (Sum.elim C 0)) 0 F *ᵥ Sum.elim (Sum.elim a b) c =
      Sum.elim (Sum.elim (A *ᵥ a + Bᵀ *ᵥ b + C *ᵥ c) (B *ᵥ a)) (F *ᵥ c) := by
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  funext idx
  rcases idx with (i | j) | i
  · rfl
  · simp [Matrix.mulVec, dotProduct]
  · rfl

private theorem velocity_matrix_mulVec (a : ι → ℝ) (i : ι) :
    (boussinesqVelocityMatrix E D X φ *ᵥ a) i =
      D.velocityOperator E (φ.equivFun.symm a) (φ i) := by
  exact mulVec_basis_row φ a ((D.velocityOperator E).flip (φ i))

omit [Fintype ι] in
private theorem buoyancy_matrix_mulVec (c : η → ℝ) (i : ι) :
    (boussinesqBuoyancyMatrix D X S φ χ *ᵥ c) i =
      boussinesqBuoyancy Ω D.up (χ.equivFun.symm c) (φ i) := by
  exact mulVec_basis_row χ c ((boussinesqBuoyancy Ω D.up).flip (φ i))

private theorem heat_matrix_mulVec (c : η → ℝ) (i : η) :
    (boussinesqTemperatureMatrix E D S χ *ᵥ c) i =
      D.temperatureOperator E (χ.equivFun.symm c) (χ i) := by
  exact mulVec_basis_row χ c ((D.temperatureOperator E).flip (χ i))

omit [Fintype ι] in
private theorem pressure_matrix_mulVec (b : κ → ℝ) (i : ι) :
    ((mixedStokesDivergence Ω φ ψ)ᵀ *ᵥ b) i =
      -stokesPressureForm Ω (ψ.equivFun.symm b) (φ i) := by
  exact mulVec_basis_row ψ b (-((stokesPressureForm Ω).flip (φ i)))

omit [Fintype κ] in
private theorem divergence_matrix_mulVec (a : ι → ℝ) (j : κ) :
    (mixedStokesDivergence Ω φ ψ *ᵥ a) j =
      -stokesPressureForm Ω (ψ j) (φ.equivFun.symm a) := by
  exact mulVec_basis_row φ a (-stokesPressureForm Ω (ψ j))

set_option maxHeartbeats 1200000 in
-- Reduction of the assembled blocks crosses the Sobolev instances.
private theorem boussinesqBlockMatrix_rows
    (a : ι → ℝ) (b : κ → ℝ) (c : η → ℝ) :
    boussinesqBlockMatrix E D X P S φ ψ χ *ᵥ Sum.elim (Sum.elim a b) c =
      Sum.elim (Sum.elim
        (fun i => D.velocityOperator E (φ.equivFun.symm a) (φ i) -
          stokesPressureForm Ω (ψ.equivFun.symm b) (φ i) -
          (D.step / 2) * boussinesqBuoyancy Ω D.up (χ.equivFun.symm c) (φ i))
        (fun j => -stokesPressureForm Ω (ψ j) (φ.equivFun.symm a)))
        (fun i => D.temperatureOperator E (χ.equivFun.symm c) (χ i)) := by
  unfold boussinesqBlockMatrix
  rw [triangular_block_mulVec, Matrix.smul_mulVec]
  funext idx
  rcases idx with (i | j) | i
  · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      velocity_matrix_mulVec, pressure_matrix_mulVec, buoyancy_matrix_mulVec, neg_mul,
      sub_eq_add_neg]
  · simpa only [Sum.elim_inl, Sum.elim_inr] using
      divergence_matrix_mulVec (Ω := Ω) (X := X) (P := P) (φ := φ) (ψ := ψ) a j
  · simpa only [Sum.elim_inr] using heat_matrix_mulVec E D S χ c i

set_option maxHeartbeats 1200000 in
-- The matrix intertwines the three basis coordinate maps.
/-- The three discrete weak equations with affine increments are equivalent to
the signed block system (11.27), with row two divided by the step size. -/
theorem boussinesqIncrement_iff_blockSystem (hk : D.step ≠ 0)
    (lu : StokesVelocity Ω) (lt : BoussinesqTemperature Ω)
    (a : ι → ℝ) (b : κ → ℝ) (c : η → ℝ) :
    let du := lu + (φ.equivFun.symm a : StokesVelocity Ω)
    let h := lt + (χ.equivFun.symm c : BoussinesqTemperature Ω)
    let p := (ψ.equivFun.symm b : StokesPressure Ω)
    (equation_11_16 E D X (D.velocity + D.step • du) p (D.temperature + (D.step / 2) • h) ∧
      equation_11_17 P (D.velocity + D.step • du) ∧
      equation_11_18 E D S (D.temperature + (D.step / 2) • h)) ↔
    boussinesqBlockMatrix E D X P S φ ψ χ *ᵥ Sum.elim (Sum.elim a b) c =
      boussinesqBlockLoad E D X P S φ ψ χ lu lt := by
  dsimp only
  rw [boussinesqBlockMatrix_rows E D X P S φ ψ χ, boussinesqBlockLoad,
    Sum.elim_eq_iff, Sum.elim_eq_iff, and_assoc]
  exact and_congr (momentum_basis_row E D X φ hk lu _ _ lt _)
    (and_congr (continuity_basis_row D P ψ hk lu _) (heat_basis_row E D S χ hk lt _))

set_option maxHeartbeats 1200000 in
-- The trace fibres and the assembly reduce through distinct Sobolev subtypes.
/-- The assembled system solves the affine endpoint problem when the two lifts
carry the scaled differences of the prescribed traces. The measures and trace
maps specify the wall geometry, and the bases span homogeneous tests. -/
theorem boussinesqEndpoint_iff_blockSystem (hk : 0 < D.step)
    {σu σt : Measure (FlowSpace d)}
    (traceU : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σu)
    (traceT : BoussinesqTemperature Ω →L[ℝ] Lp ℝ 2 σt)
    (hX : X ≤ traceU.ker) (hS : S ≤ traceT.ker)
    (gu : StokesBoundaryValues σu) (gt : Lp ℝ 2 σt)
    (lu : StokesVelocity Ω) (lt : BoussinesqTemperature Ω)
    (hlu : D.step • traceU lu = gu - traceU D.velocity)
    (hlt : (D.step / 2) • traceT lt = gt - traceT D.temperature)
    (a : ι → ℝ) (b : κ → ℝ) (c : η → ℝ) :
    IsBoussinesqEndpoint E D X P S {u | traceU u = gu} {t | traceT t = gt}
        (D.velocity + D.step • (lu + (φ.equivFun.symm a : StokesVelocity Ω)))
        (ψ.equivFun.symm b)
        (D.temperature + (D.step / 2) • (lt + (χ.equivFun.symm c : BoussinesqTemperature Ω))) ↔
      boussinesqBlockMatrix E D X P S φ ψ χ *ᵥ Sum.elim (Sum.elim a b) c =
        boussinesqBlockLoad E D X P S φ ψ χ lu lt := by
  have hu := boussinesqLift_trace traceU X hX D.step D.velocity lu gu hlu (φ.equivFun.symm a)
  have ht := boussinesqLift_trace traceT S hS (D.step / 2) D.temperature lt gt hlt
    (χ.equivFun.symm c)
  simpa only [IsBoussinesqEndpoint, hk, true_and, mem_ofPred_eq, hu, ht] using
    boussinesqIncrement_iff_blockSystem E D X P S φ ψ χ hk.ne' lu lt a b c

omit [Fintype ι] [Fintype κ] [Fintype η] in
/-- The enclosed-flow pressure row is zero if the old velocity is discretely
divergence free and the velocity increment has zero lift. -/
theorem boussinesqBlockLoad_pressure_zero
    (hu : equation_11_17 P D.velocity) (lt : BoussinesqTemperature Ω) (j : κ) :
    boussinesqBlockLoad E D X P S φ ψ χ 0 lt (Sum.inl (Sum.inr j)) = 0 := by
  simp [boussinesqBlockLoad, hu (ψ j)]

set_option synthInstance.maxHeartbeats 180000 in
-- The component Sobolev pairings require extra synthesis time in this identity.
omit [Fintype ι] [Fintype κ] [Fintype η] in
/-- Changing the thermal lift changes the momentum load by positive buoyancy
and the temperature load by the negative action of the temperature block.
There is no change to the pressure-row load. -/
theorem boussinesqBlockLoad_temperatureLift_sub (lu : StokesVelocity Ω)
    (l₁ l₀ : BoussinesqTemperature Ω) :
    boussinesqBlockLoad E D X P S φ ψ χ lu l₁ - boussinesqBlockLoad E D X P S φ ψ χ lu l₀ =
      Sum.elim (Sum.elim
        (fun i => (D.step / 2) * boussinesqBuoyancy Ω D.up (l₁ - l₀) (φ i)) 0)
        (fun i => -(D.temperatureOperator E (l₁ - l₀) (χ i))) := by
  funext idx
  rcases idx with (i | j) | i
  · simp only [boussinesqBlockLoad, Pi.sub_apply, Sum.elim_inl, map_sub, sub_apply]
    ring
  · simp [boussinesqBlockLoad]
  · simp only [boussinesqBlockLoad, Pi.sub_apply, Sum.elim_inr, map_sub, sub_apply]
    ring

/-- For fixed wind and old data, perturbing the thermal lift changes the
solution coefficients by a solve with the same matrix and the signed load
difference. This statement also applies before a pressure gauge is fixed. -/
theorem boussinesqBlockSystem_temperatureLift_perturbation (lu : StokesVelocity Ω)
    (l₁ l₀ : BoussinesqTemperature Ω) (a₁ a₀ : (ι ⊕ κ) ⊕ η → ℝ)
    (h₁ : boussinesqBlockMatrix E D X P S φ ψ χ *ᵥ a₁ =
      boussinesqBlockLoad E D X P S φ ψ χ lu l₁)
    (h₀ : boussinesqBlockMatrix E D X P S φ ψ χ *ᵥ a₀ =
      boussinesqBlockLoad E D X P S φ ψ χ lu l₀) :
    boussinesqBlockMatrix E D X P S φ ψ χ *ᵥ (a₁ - a₀) =
      Sum.elim (Sum.elim
        (fun i => (D.step / 2) * boussinesqBuoyancy Ω D.up (l₁ - l₀) (φ i)) 0)
        (fun i => -(D.temperatureOperator E (l₁ - l₀) (χ i))) := by
  rw [Matrix.mulVec_sub, h₁, h₀, boussinesqBlockLoad_temperatureLift_sub]

end Assembly

end ElmanSilvesterWathen.Chapter11
