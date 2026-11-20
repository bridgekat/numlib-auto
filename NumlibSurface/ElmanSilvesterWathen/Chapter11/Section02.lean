import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03

/-!
# Elman, Silvester and Wathen §11.2: implicit Boussinesq time stepping

The same extrapolated wind appears in both endpoint equations. The temperature step
is independent of the new velocity, and its increment has twice the velocity scaling.
The Galerkin equations give the three block rows of (11.27), including the thermal lift
and the pressure-row residual for an old velocity that has discrete divergence.

## Deviations from the source

* (11.17) uses all $L^2$ pressures at continuum level, as specified in the text.
* In (11.27), the temperature coordinate is the increment of (11.19). The zero
  continuity load holds for an old discretely solenoidal velocity and zero velocity lift.

## Not formalized

Essential traces are supplied by continuous trace maps. Construction of the concrete
cavity trace spaces, their natural boundary Green identity, and conforming finite
element families is separate from the algebra of a time step.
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
