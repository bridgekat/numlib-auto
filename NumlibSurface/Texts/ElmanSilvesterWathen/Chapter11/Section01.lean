/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Numlib.Analysis.Sobolev.Boundary.Polygon
import Numlib.Analysis.Sobolev.Boundary.Trace.Basic
import Numlib.Analysis.Sobolev.Inequality.Friedrichs
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section01

/-!
# Elman, Silvester and Wathen, Chapter 11 opening and §11.1

The Boussinesq model couples incompressible momentum to an advected and diffused temperature.
Gravity points downward in the dimensional model. Absorbing its temperature-independent part into
pressure leaves positive buoyancy in the upward direction for positive dimensionless temperature.

The reference problems use no-slip walls and ramped relative temperatures on opposite faces. The
laterally heated examples use the left wall as the hot wall. The physical initial temperature is the
reference temperature. The motionless conductive solution uses the limiting vertical wall values.

The rectangular boundary carries physical arclength on each open wall. The Sobolev trace family uses
that measure and the outward normals. The lateral harmonic heat problem has a unique affine
temperature in the weak Sobolev formulation and in the classical problem on the closed cavity. This
material accompanies Chapter 11 of [elman2014finite].

## Not formalized

* Stability, critical Rayleigh numbers, and the observed steady and periodic branches.

* **Example 11.1, coupled ramped trajectories.** Constructing the physical transient solution and
  its pressure requires mixed heat evolution and nonlinear stability estimates.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter11

open Chapter03 Chapter08 Chapter10 Filter MeasureTheory Set TopologicalSpace VectorField
open scoped ENNReal Gradient InnerProductSpace Laplacian Topology

variable {n : ℕ}

/-- **Equation (11.1)** of [elman2014finite]. The dimensional body-force density,
where `down` is the downward unit direction. -/
def equation_11_1 (ρ β g T₀ : ℝ) (down : FlowSpace n) (T : ℝ) : FlowSpace n :=
  (ρ * (1 - β * (T - T₀)) * g) • down

/-- **Equation (11.2)** of [elman2014finite]. Momentum with density frozen in the
inertial terms. The field `a` supplies the time derivative of velocity.
Physical density $\rho$ and dynamic viscosity $\mu$ are positive. -/
def equation_11_2 (Ω : Set (FlowSpace n)) (I : Set ℝ) (ρ μ β g T₀ : ℝ)
    (down : FlowSpace n) (u a : ℝ → FlowSpace n → FlowSpace n)
    (p T : ℝ → FlowSpace n → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    ρ • (a t x + transportDeriv (u t) (u t) x) - μ • Δ (u t) x + ∇ (p t) x =
      equation_11_1 ρ β g T₀ down (T t x)

/-- **Equation (11.3)** of [elman2014finite]. The velocity is incompressible. -/
def equation_11_3 (Ω : Set (FlowSpace n)) (I : Set ℝ) (u : ℝ → FlowSpace n → FlowSpace n) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, EuclideanSpace.div (u t) x = 0

/-- **Equation (11.4)** of [elman2014finite]. The temperature satisfies
advection–diffusion with the evolving velocity as wind and time derivative `b`. -/
def equation_11_4 (Ω : Set (FlowSpace n)) (I : Set ℝ) (ε : ℝ)
    (u : ℝ → FlowSpace n → FlowSpace n) (T b : ℝ → FlowSpace n → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, b t x + transportDeriv (u t) (T t) x - ε * Δ (T t) x = 0

/-- **Equation (11.5)** of [elman2014finite]. The fluid starts at rest at the
reference temperature. Use `T₀ = 0` for the nondimensional deviation. -/
def equation_11_5 (Ω : Set (FlowSpace n)) (T₀ : ℝ)
    (u : ℝ → FlowSpace n → FlowSpace n) (T : ℝ → FlowSpace n → ℝ) : Prop :=
  equation_10_3 Ω u ∧ EqOn (T 0) (fun _ => T₀) (closure Ω)

/-- **Equation (11.6)** of [elman2014finite]. Scale relative to the mean of the
prescribed hot and cold temperatures, using the full temperature difference. -/
def equation_11_6 (hot cold T : ℝ) : ℝ := (T - (hot + cold) / 2) / (hot - cold)

/-- When the hot temperature exceeds the cold temperature, the normalization in `equation_11_6` maps
the hot and cold wall values to $1/2$ and $-1/2$. -/
theorem equation_11_6_wall_values {hot cold : ℝ} (h : cold < hot) :
    equation_11_6 hot cold hot = 1 / 2 ∧ equation_11_6 hot cold cold = -(1 / 2) := by
  unfold equation_11_6
  constructor <;> field_simp [sub_ne_zero.mpr h.ne'] <;> ring

/-- The Prandtl number is momentum diffusivity divided by thermal diffusivity. -/
def prandtlNumber (ν ε : ℝ) : ℝ := ν / ε

/-- **Equation (11.9)** of [elman2014finite]. The Rayleigh number uses the
separation of the heated walls and the full temperature difference. -/
def equation_11_9 (g β ΔT d ν ε : ℝ) : ℝ := g * β * ΔT * d ^ 3 / (ν * ε)

/-- The Grashof number is the ratio of Rayleigh to Prandtl numbers. -/
def grashofNumber (Ra Pr : ℝ) : ℝ := Ra / Pr

/-- When $ν$ and $ε$ are nonzero, the ratio of Rayleigh to Prandtl numbers is $g β ΔT d^3 / ν^2$. -/
theorem grashofNumber_eq (g β ΔT d : ℝ) {ν ε : ℝ} (hν : ν ≠ 0) (hε : ε ≠ 0) :
    grashofNumber (equation_11_9 g β ΔT d ν ε) (prandtlNumber ν ε) =
      g * β * ΔT * d ^ 3 / ν ^ 2 := by
  unfold grashofNumber equation_11_9 prandtlNumber
  field_simp

/-- The characteristic velocity derived from buoyancy and the wall separation. -/
def buoyancyVelocity (g β ΔT d : ℝ) : ℝ := Real.sqrt (g * β * ΔT * d)

/-- The Peclet number based on the full wall separation. -/
def pecletNumber (U d ε : ℝ) : ℝ := U * d / ε

private theorem buoyancyVelocity_sq {g β ΔT d : ℝ} (hg : 0 < g) (hβ : 0 < β)
    (hT : 0 < ΔT) (hd : 0 < d) :
    buoyancyVelocity g β ΔT d ^ 2 = g * β * ΔT * d :=
  Real.sq_sqrt (by positivity)

private theorem buoyancyVelocity_pos {g β ΔT d : ℝ} (hg : 0 < g) (hβ : 0 < β)
    (hT : 0 < ΔT) (hd : 0 < d) : 0 < buoyancyVelocity g β ΔT d :=
  Real.sqrt_pos.2 (by positivity)

/-- The thermal and momentum transport scales in terms of Rayleigh and Prandtl numbers. -/
theorem peclet_reynolds_of_rayleigh_prandtl {g β ΔT d ν ε : ℝ}
    (hg : 0 < g) (hβ : 0 < β) (hT : 0 < ΔT) (hd : 0 < d) (hν : 0 < ν) (hε : 0 < ε) :
    pecletNumber (buoyancyVelocity g β ΔT d) d ε =
        Real.sqrt (equation_11_9 g β ΔT d ν ε * prandtlNumber ν ε) ∧
      reynoldsNumber (buoyancyVelocity g β ΔT d) d ν =
        Real.sqrt (grashofNumber (equation_11_9 g β ΔT d ν ε) (prandtlNumber ν ε)) := by
  have hU := buoyancyVelocity_pos hg hβ hT hd
  have hU₂ := buoyancyVelocity_sq hg hβ hT hd
  constructor
  · unfold pecletNumber
    rw [← Real.sqrt_sq (show 0 ≤ buoyancyVelocity g β ΔT d * d / ε by positivity)]
    congr 1
    rw [div_pow, mul_pow, hU₂]
    unfold equation_11_9 prandtlNumber
    field_simp
  · unfold reynoldsNumber
    rw [← Real.sqrt_sq (show 0 ≤ buoyancyVelocity g β ΔT d * d / ν by positivity)]
    congr 1
    rw [div_pow, mul_pow, hU₂, grashofNumber_eq _ _ _ _ hν.ne' hε.ne']
    ring

/-- **Equation (11.13)** of [elman2014finite]. The viscosity and thermal
diffusivity of the nondimensional problem. -/
def equation_11_13 (Ra Pr : ℝ) : ℝ × ℝ :=
  (Real.sqrt (Pr / Ra), (Real.sqrt (Pr * Ra))⁻¹)

/-- Positive Rayleigh and Prandtl numbers give positive diffusivities. -/
theorem equation_11_13_pos {Ra Pr : ℝ} (hRa : 0 < Ra) (hPr : 0 < Pr) :
    0 < (equation_11_13 Ra Pr).1 ∧ 0 < (equation_11_13 Ra Pr).2 :=
  ⟨Real.sqrt_pos.2 (div_pos hPr hRa), inv_pos.2 (Real.sqrt_pos.2 (mul_pos hPr hRa))⟩

/-- Both inverse transport numbers give the dimensionless diffusivities in (11.13). -/
theorem equation_11_13_eq_inverses {g β ΔT d ν ε : ℝ}
    (hg : 0 < g) (hβ : 0 < β) (hT : 0 < ΔT) (hd : 0 < d) (hν : 0 < ν) (hε : 0 < ε) :
    equation_11_13 (equation_11_9 g β ΔT d ν ε) (prandtlNumber ν ε) =
      ((reynoldsNumber (buoyancyVelocity g β ΔT d) d ν)⁻¹,
        (pecletNumber (buoyancyVelocity g β ΔT d) d ε)⁻¹) := by
  obtain ⟨hP, hR⟩ := peclet_reynolds_of_rayleigh_prandtl hg hβ hT hd hν hε
  rw [hP, hR, equation_11_13, grashofNumber]
  apply Prod.ext
  · exact (by simp only [← Real.sqrt_inv, inv_div])
  · simp only [mul_comm (equation_11_9 g β ΔT d ν ε)]


/-- The pulled-back dimensionless temperature, with reference temperature
subtracted before scaling by the full temperature difference.
The physical scaling uses a positive temperature difference, length, and speed. -/
def rescaleTemperature (T₀ ΔT d U : ℝ) (T : ℝ → FlowSpace n → ℝ) :
    ℝ → FlowSpace n → ℝ :=
  rescaleTransientField ΔT⁻¹ d U (fun t x => T t x - T₀)

/-- The temperature pullback uses the scaling of (11.6) at the corresponding
physical point and time. -/
theorem rescaleTemperature_eq_equation_11_6 (hot cold d U : ℝ)
    (T : ℝ → FlowSpace n → ℝ) (s : ℝ) (ξ : FlowSpace n) :
    rescaleTemperature ((hot + cold) / 2) (hot - cold) d U T s ξ =
      equation_11_6 hot cold (T ((d / U) * s) (d • ξ)) := by
  simp [rescaleTemperature, equation_11_6, rescaleTransientField, rescaleField,
    div_eq_mul_inv, mul_comm]

/-- The dimensional pressure with the temperature-independent gravity term
absorbed. Here `up` points in the opposite direction to gravity. -/
def hydrostaticCorrectedPressure (ρ g : ℝ) (up : FlowSpace n)
    (p : ℝ → FlowSpace n → ℝ) (t : ℝ) (x : FlowSpace n) : ℝ :=
  p t x + (ρ * g) * ⟪up, x⟫_ℝ

private theorem gradient_hydrostaticCorrectedPressure (ρ g : ℝ) (up : FlowSpace n)
    {p : ℝ → FlowSpace n → ℝ} {t : ℝ} {x : FlowSpace n}
    (hp : DifferentiableAt ℝ (p t) x) :
    ∇ (hydrostaticCorrectedPressure ρ g up p t) x = ∇ (p t) x + (ρ * g) • up := by
  let l : FlowSpace n →L[ℝ] ℝ := innerSL ℝ up
  have h := hp.hasFDerivAt.add (l.hasFDerivAt.const_mul (ρ * g))
  change HasFDerivAt (hydrostaticCorrectedPressure ρ g up p t) _ x at h
  apply (InnerProductSpace.toDual ℝ (FlowSpace n)).injective
  rw [toDual_gradient, h.fderiv, map_add, map_smul, toDual_gradient]
  rfl

/-- **Equation (11.10)** of [elman2014finite]. Use Chapter 10's momentum scaling
after absorbing uniform downward gravity. The temperature-dependent force in the
scaled equation is the relative temperature in the upward direction.
The last conjunct also gives incompressibility, equation (11.11). -/
theorem equation_11_10 (Ω : Opens (FlowSpace n)) (I : Set ℝ) {ρ μ β g ΔT d : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hβ : 0 < β) (hg : 0 < g) (hT : 0 < ΔT) (hd : 0 < d)
    (T₀ : ℝ) (up : FlowSpace n) {u a : ℝ → FlowSpace n → FlowSpace n}
    {p T : ℝ → FlowSpace n → ℝ}
    (hu : ∀ t ∈ I, ContDiffOn ℝ 2 (u t) (Ω : Set (FlowSpace n)))
    (hp : ∀ t ∈ I, DifferentiableOn ℝ (p t) (Ω : Set (FlowSpace n)))
    (hm : equation_11_2 Ω I ρ μ β g T₀ (-up) u a p T) (hdiv : equation_11_3 Ω I u) :
    let U := buoyancyVelocity g β ΔT d
    let ν := (reynoldsNumber U d (μ / ρ))⁻¹
    let u' := rescaleTransientField U⁻¹ d U u
    let a' := rescaleTransientField (d / U ^ 2) d U a
    let p' := rescaleTransientField (ρ * U ^ 2)⁻¹ d U (hydrostaticCorrectedPressure ρ g up p)
    let θ := rescaleTemperature T₀ ΔT d U T
    ∀ s : ℝ, (d / U) * s ∈ I → ∀ ξ ∈ dimensionlessDomain d Ω,
      a' s ξ + transportDeriv (u' s) (u' s) ξ - ν • Δ (u' s) ξ +
        ∇ (p' s) ξ = θ s ξ • up ∧ EuclideanSpace.div (u' s) ξ = 0 := by
  intro U ν u' a' p' θ
  have hU : 0 < U := buoyancyVelocity_pos hg hβ hT hd
  let f : ℝ → FlowSpace n → FlowSpace n := fun t x => (g * β * (T t x - T₀)) • up
  have hphys : equation_10_1 Ω I ρ μ u a f (hydrostaticCorrectedPressure ρ g up p) := by
    refine ⟨hρ, hμ, fun t ht x hx => ⟨?_, hdiv t ht x hx⟩⟩
    have h := hm t ht x hx
    rw [gradient_hydrostaticCorrectedPressure _ _ _
      ((hp t ht).differentiableAt (Ω.isOpen.mem_nhds hx))]
    rw [← add_assoc, h]
    unfold equation_11_1 f
    rw [smul_neg, smul_smul, ← sub_eq_neg_add, ← sub_smul]
    congr 1
    ring
  have hscaled := (equation_10_2 Ω I hρ hμ hU hd hu).mp hphys
  intro s hs ξ hξ
  obtain ⟨he, hv⟩ := hscaled s hs ξ hξ
  refine ⟨?_, hv⟩
  simp only [one_smul] at he
  change -(ν • Δ (u' s) ξ) + transportDeriv (u' s) (u' s) ξ + ∇ (p' s) ξ =
    rescaleTransientField (d / U ^ 2) d U f s ξ - a' s ξ at he
  have hcoef : d / U ^ 2 * (g * β) = ΔT⁻¹ := by
    rw [show U ^ 2 = g * β * ΔT * d from buoyancyVelocity_sq hg hβ hT hd]
    field_simp
  have hforce : rescaleTransientField (d / U ^ 2) d U f s ξ = θ s ξ • up := by
    change (d / U ^ 2) • ((g * β * (T ((d / U) * s) (d • ξ) - T₀)) • up) =
      (ΔT⁻¹ * (T ((d / U) * s) (d • ξ) - T₀)) • up
    rw [smul_smul, ← mul_assoc, hcoef]
  calc
    _ = (-(ν • Δ (u' s) ξ) + transportDeriv (u' s) (u' s) ξ + ∇ (p' s) ξ) +
        a' s ξ := by abel
    _ = _ := by rw [he, sub_add_cancel, hforce]

/-- **Equation (11.11)** of [elman2014finite]. The scaled divergence vanishes
exactly when the dimensional divergence does at the corresponding point. -/
theorem equation_11_11 {d U : ℝ} (hd : d ≠ 0) (hU : U ≠ 0)
    (u : ℝ → FlowSpace n → FlowSpace n) (s : ℝ) (ξ : FlowSpace n) :
    EuclideanSpace.div (rescaleTransientField U⁻¹ d U u s) ξ = 0 ↔
      EuclideanSpace.div (u ((d / U) * s)) (d • ξ) = 0 := by
  have hD : fderiv ℝ (rescaleTransientField U⁻¹ d U u s) ξ =
      (U⁻¹ * d) • fderiv ℝ (u ((d / U) * s)) (d • ξ) := by
    rw [rescaleTransientField, rescaleField, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_comp_smul, smul_smul]
  simp only [EuclideanSpace.div, hD, smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_eq_zero_iff_left (mul_ne_zero (inv_ne_zero hU) hd)

private theorem fderiv_rescaleSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c d : ℝ) (f : FlowSpace n → F) (ξ : FlowSpace n) :
    fderiv ℝ (rescaleField c d f) ξ = (c * d) • fderiv ℝ f (d • ξ) := by
  rw [rescaleField, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]

private theorem fderiv_rescaleTemperature (T₀ ΔT d U : ℝ)
    (T : ℝ → FlowSpace n → ℝ) (s : ℝ) :
    fderiv ℝ (rescaleTemperature T₀ ΔT d U T s) =
      rescaleField (ΔT⁻¹ * d) d (fderiv ℝ (T ((d / U) * s))) := by
  funext ξ
  unfold rescaleTemperature rescaleTransientField
  rw [fderiv_rescaleSpace, fderiv_sub_const]
  rfl

private theorem laplacian_rescaleTemperature (T₀ ΔT d U : ℝ)
    (T : ℝ → FlowSpace n → ℝ) (s : ℝ) (ξ : FlowSpace n) :
    Δ (rescaleTemperature T₀ ΔT d U T s) ξ =
      (ΔT⁻¹ * d ^ 2) * Δ (T ((d / U) * s)) (d • ξ) := by
  rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single,
    EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single (T ((d / U) * s)),
    fderiv_rescaleTemperature, fderiv_rescaleSpace]
  simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The temporal chain rule for relative temperature under the Chapter 10 clock. -/
theorem rescaleTemperature_hasDerivAt {T₀ ΔT d U : ℝ}
    {T b : ℝ → FlowSpace n → ℝ} {s : ℝ} {ξ : FlowSpace n}
    (h : HasDerivAt (fun t => T t (d • ξ)) (b ((d / U) * s) (d • ξ)) ((d / U) * s)) :
    HasDerivAt (fun t => rescaleTemperature T₀ ΔT d U T t ξ)
      (rescaleTransientField (ΔT⁻¹ * (d / U)) d U b s ξ) s := by
  have ht : HasDerivAt (fun t : ℝ => (d / U) * t) (d / U) s := by
    simpa using (hasDerivAt_id s).const_mul (d / U)
  have hcomp := ((h.sub_const T₀).scomp s ht).const_mul ΔT⁻¹
  change HasDerivAt (fun t => ΔT⁻¹ * (T ((d / U) * t) (d • ξ) - T₀))
    ((ΔT⁻¹ * (d / U)) * b ((d / U) * s) (d • ξ)) s
  change HasDerivAt (fun t => ΔT⁻¹ * (T ((d / U) * t) (d • ξ) - T₀))
    (ΔT⁻¹ * ((d / U) * b ((d / U) * s) (d • ξ))) s at hcomp
  simpa only [mul_assoc] using hcomp

/-- **Equation (11.7)** of [elman2014finite]. Temperature advection and diffusion
scale with the same factor as the temporal derivative when diffusivity is
replaced by inverse Peclet number. -/
theorem equation_11_7 {Ω : Set (FlowSpace n)} {I : Set ℝ} {ε d U : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hU : 0 < U) (T₀ ΔT : ℝ)
    {u : ℝ → FlowSpace n → FlowSpace n} {T b : ℝ → FlowSpace n → ℝ}
    (h : equation_11_4 Ω I ε u T b) :
    equation_11_4 (dimensionlessDomain d Ω) {s | (d / U) * s ∈ I}
      (pecletNumber U d ε)⁻¹ (rescaleTransientField U⁻¹ d U u)
      (rescaleTemperature T₀ ΔT d U T) (rescaleTransientField (ΔT⁻¹ * (d / U)) d U b) := by
  intro s hs ξ hξ
  let t := (d / U) * s
  let x := d • ξ
  let k := ΔT⁻¹ * (d / U)
  have hdiff : (pecletNumber U d ε)⁻¹ * (ΔT⁻¹ * d ^ 2) = k * ε := by
    dsimp [pecletNumber, k]
    field_simp
  have hadv :
      transportDeriv (rescaleTransientField U⁻¹ d U u s) (rescaleTemperature T₀ ΔT d U T s) ξ =
      k * transportDeriv (u t) (T t) x := by
    rw [transportDeriv, fderiv_rescaleTemperature]
    change ((ΔT⁻¹ * d) • fderiv ℝ (T t) x) (U⁻¹ • u t x) =
      k * fderiv ℝ (T t) x (u t x)
    simp only [smul_apply, map_smul, smul_eq_mul, k, div_eq_mul_inv]
    ring
  change k * b t x + _ - _ = 0
  rw [hadv, laplacian_rescaleTemperature, ← mul_assoc, hdiff]
  calc
    _ = k * (b t x + transportDeriv (u t) (T t) x - ε * Δ (T t) x) := by ring
    _ = 0 := by rw [h t hs x hξ, mul_zero]

/-- **Equation (11.12)** of [elman2014finite]. At the buoyancy velocity scale,
the heat equation uses the thermal coefficient of (11.13). -/
theorem equation_11_12 {Ω : Set (FlowSpace n)} {I : Set ℝ} {ε ν d g β ΔT : ℝ}
    (hε : 0 < ε) (hν : 0 < ν) (hd : 0 < d) (hg : 0 < g) (hβ : 0 < β) (hT : 0 < ΔT)
    (T₀ : ℝ) {u : ℝ → FlowSpace n → FlowSpace n} {T b : ℝ → FlowSpace n → ℝ}
    (h : equation_11_4 Ω I ε u T b) :
    let U := buoyancyVelocity g β ΔT d
    equation_11_4 (dimensionlessDomain d Ω) {s | (d / U) * s ∈ I}
      (equation_11_13 (equation_11_9 g β ΔT d ν ε) (prandtlNumber ν ε)).2
      (rescaleTransientField U⁻¹ d U u) (rescaleTemperature T₀ ΔT d U T)
      (rescaleTransientField (ΔT⁻¹ * (d / U)) d U b) := by
  rw [equation_11_13_eq_inverses hg hβ hT hd hν hε]
  exact equation_11_7 hε hd (buoyancyVelocity_pos hg hβ hT hd) T₀ ΔT h

/-- The transient thermal boundary conditions for a supplied wall amplitude.
The boundary measure and outward normal come from the trace geometry. -/
def temperatureBoundary {Ω : Opens (FlowSpace n)} (S : StokesSurface Ω)
    (hot cold ins : Set (FlowSpace n)) (τ : ℝ) (amplitude : ℝ → ℝ)
    (θ : ℝ → FlowSpace n → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 τ,
    (θ t =ᵐ[S.σ.restrict hot] fun _ => amplitude t) ∧
    (θ t =ᵐ[S.σ.restrict cold] fun _ => -amplitude t) ∧
    ∃ D : FlowSpace n → FlowSpace n →L[ℝ] ℝ,
      ContinuousOn D (closure (Ω : Set (FlowSpace n))) ∧
      EqOn D (fderiv ℝ (θ t)) (Ω : Set (FlowSpace n)) ∧
      ∀ᵐ x ∂S.σ.restrict ins, D x (S.ν x) = 0

/-- The absolute relative temperature setpoint for the heated and cooled walls. -/
def temperatureWallAmplitude (t : ℝ) : ℝ := boundaryRamp 10 t / 2

/-- The prescribed temperature wall amplitude is zero at time zero. -/
@[simp] theorem temperatureWallAmplitude_zero : temperatureWallAmplitude 0 = 0 := by
  simp [temperatureWallAmplitude]

/-- The amplitude tends to the limiting hot-wall temperature. -/
theorem temperatureWallAmplitude_tendsto :
    Tendsto temperatureWallAmplitude atTop (𝓝 (1 / 2)) :=
  (boundaryRamp_tendsto (β := 10) (by norm_num)).div_const 2

/-- **Equation (11.8)** of [elman2014finite]. The hot and cold walls ramp toward
one half and minus one half, and the remaining faces are insulated. -/
def equation_11_8 {Ω : Opens (FlowSpace n)} (S : StokesSurface Ω)
    (hot cold ins : Set (FlowSpace n)) (τ : ℝ) (θ : ℝ → FlowSpace n → ℝ) : Prop :=
  temperatureBoundary S hot cold ins τ temperatureWallAmplitude θ

/-- A classical nondimensional Boussinesq solution with fixed no-slip walls.
The momentum forcing is the relative temperature times the upward direction.
The supplied thermal and velocity rates are linked to their temporal trajectories. -/
structure IsClassicalBoussinesq {Ω : Opens (FlowSpace n)} (S : StokesSurface Ω)
    (hot cold ins : Set (FlowSpace n)) (ν ε τ : ℝ) (up : FlowSpace n)
    (u a : ℝ → FlowSpace n → FlowSpace n) (p θ b : ℝ → FlowSpace n → ℝ) : Prop where
  /-- The thermal diffusivity is positive. -/
  thermalDiffusivity_pos : 0 < ε
  /-- The momentum and divergence equations with no-slip traces. -/
  momentum : IsClassicalUnsteadyNavierStokes S ∅ ν τ 0 u a (fun t x => θ t x • up) p
  /-- The initial temperature equals its nondimensional reference value. -/
  initialTemperature : EqOn (θ 0) 0 (closure (Ω : Set (FlowSpace n)))
  /-- The temperature trajectory is continuous through the initial time. -/
  temperature_time_continuous : ∀ x ∈ closure (Ω : Set (FlowSpace n)),
    ContinuousOn (fun t => θ t x) (Icc 0 τ)
  /-- The temperature rate is the time derivative within the integration interval. -/
  temperature_rate : ∀ t ∈ Ioc 0 τ, ∀ x ∈ (Ω : Set (FlowSpace n)),
    HasDerivWithinAt (fun s => θ s x) (b t x) (Icc 0 τ) t
  /-- The temperature is spatially twice differentiable in the interior. -/
  temperature_regular : ∀ t ∈ Ioc 0 τ, ContDiffOn ℝ 2 (θ t) (Ω : Set (FlowSpace n))
  /-- The boundary values of temperature are its continuous spatial traces. -/
  temperature_continuous : ∀ t ∈ Ioc 0 τ,
    ContinuousOn (θ t) (closure (Ω : Set (FlowSpace n)))
  /-- The temperature is advected by the velocity in the momentum equation. -/
  heat : equation_11_4 (Ω : Set (FlowSpace n)) (Ioc 0 τ) ε u θ b
  /-- Ramped temperature and insulated wall conditions. -/
  boundary : equation_11_8 S hot cold ins τ θ


/-- The open rectangular cavity with lower-left corner at the origin. -/
def rectangularCavity (L H : ℝ) : Opens (FlowSpace 2) :=
  ⟨{x | x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 H},
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)⟩

/-- The four open faces of a rectangular cavity. Corner points are omitted. -/
inductive CavityWall
  | left
  | right
  | bottom
  | top
  deriving DecidableEq

/-- The open face indexed by the given wall. -/
def CavityWall.face (L H : ℝ) : CavityWall → Set (FlowSpace 2)
  | .left => {x | x 0 = 0 ∧ x 1 ∈ Ioo 0 H}
  | .right => {x | x 0 = L ∧ x 1 ∈ Ioo 0 H}
  | .bottom => {x | x 1 = 0 ∧ x 0 ∈ Ioo 0 L}
  | .top => {x | x 1 = H ∧ x 0 ∈ Ioo 0 L}

/-- The outward unit normal on the interior of the given face. -/
def CavityWall.normal : CavityWall → FlowSpace 2
  | .left => planeVector (-1) 0
  | .right => planeVector 1 0
  | .bottom => planeVector 0 (-1)
  | .top => planeVector 0 1

/-- Heating from below or from the left, with the opposite wall cold. -/
inductive CavityHeating
  | vertical
  | lateral

/-- For vertical heating the bottom is hot; for lateral heating the left wall is hot. -/
def CavityHeating.hotWall : CavityHeating → CavityWall
  | .vertical => .bottom
  | .lateral => .left

/-- For vertical heating the top is cold; for lateral heating the right wall is cold. -/
def CavityHeating.coldWall : CavityHeating → CavityWall
  | .vertical => .top
  | .lateral => .right

/-- The hot and cold open faces for a choice of heating direction. -/
def CavityHeating.dirichletFaces (L H : ℝ) (heating : CavityHeating) : Set (FlowSpace 2) :=
  heating.hotWall.face L H ∪ heating.coldWall.face L H

/-- The two open insulated faces for a choice of heating direction. -/
def CavityHeating.insulatedFaces (L H : ℝ) : CavityHeating → Set (FlowSpace 2)
  | .vertical => CavityWall.left.face L H ∪ CavityWall.right.face L H
  | .lateral => CavityWall.bottom.face L H ∪ CavityWall.top.face L H

/-- Nondimensional data for a no-slip, initially quiescent cavity. -/
structure CavityReferenceData where
  width : ℝ
  height : ℝ
  heating : CavityHeating
  rayleigh : ℝ
  prandtl : ℝ
  width_pos : 0 < width
  height_pos : 0 < height
  rayleigh_pos : 0 < rayleigh
  prandtl_pos : 0 < prandtl

/-- The fluid domain of the cavity reference data is the rectangle with its specified width and
height. -/
def CavityReferenceData.domain (D : CavityReferenceData) := rectangularCavity D.width D.height

/-- The trace geometry for a rectangular cavity. Each face carries positive measure,
and the surface measure is concentrated on the open faces with their outward normals.
The physical benchmark uses arclength on every face. -/
structure CavitySurface (L H : ℝ) where
  /-- The surface measure and outward normal field. -/
  surface : StokesSurface (rectangularCavity L H)
  /-- Every open wall has positive surface measure. -/
  wall_pos (wall : CavityWall) : 0 < surface.σ (wall.face L H)
  /-- Corners are surface-null. -/
  ae_openFaces : ∀ᵐ x ∂surface.σ, ∃ wall : CavityWall, x ∈ wall.face L H
  /-- The normal is the geometric face normal. -/
  ae_wall_normal (wall : CavityWall) :
    ∀ᵐ x ∂surface.σ.restrict (wall.face L H), surface.ν x = wall.normal

/-- Every wall face of a rectangular cavity is measurable. -/
theorem CavityWall.measurableSet_face (L H : ℝ) (wall : CavityWall) :
    MeasurableSet (wall.face L H) := by
  have m (i : Fin 2) : Measurable (EuclideanSpace.proj i : FlowSpace 2 → ℝ) :=
    (EuclideanSpace.proj i).continuous.measurable
  cases wall <;> exact (m _ (measurableSet_singleton _)).inter (m _ measurableSet_Ioo)

/-- The cavity problem with the prescribed heating direction, no-slip velocity,
and quiescent initial fields. The surface should represent the cavity walls. -/
def CavityReferenceData.IsSolution (D : CavityReferenceData) (S : CavitySurface D.width D.height)
    (τ : ℝ) (u a : ℝ → FlowSpace 2 → FlowSpace 2) (p θ b : ℝ → FlowSpace 2 → ℝ) : Prop :=
  IsClassicalBoussinesq S.surface (D.heating.hotWall.face D.width D.height)
    (D.heating.coldWall.face D.width D.height) (D.heating.insulatedFaces D.width D.height)
    (equation_11_13 D.rayleigh D.prandtl).1 (equation_11_13 D.rayleigh D.prandtl).2 τ
    (planeVector 0 1) u a p θ b

/-- The signed integral of vorticity vanishes for an (H^1) velocity with
zero trace on all walls. -/
theorem cavity_mean_vorticity_zero {L H : ℝ} {B : BoundaryData (rectangularCavity L H)}
    (T : B.TraceFamily) (u : StokesVelocity (rectangularCavity L H))
    (hwall : ∀ i : Fin 2, T.traceL 2 ENNReal.ofNat_ne_top (u i) = 0) :
    weakMeanVorticity (rectangularCavity L H) u = 0 := by
  rw [weakMeanVorticity_eq_circulation T]
  trans ∫ _ : FlowSpace 2, (0 : ℝ) ∂B.σ
  · apply integral_congr_ae
    have h (i : Fin 2) : (T.traceL 2 ENNReal.ofNat_ne_top (u i) : FlowSpace 2 → ℝ)
        =ᵐ[B.σ] 0 := by
      rw [hwall i]
      exact Lp.coeFn_zero ℝ 2 B.σ
    filter_upwards [h 0, h 1] with x hx hy
    simp [hx, hy]
  · simp

/-- **Equation (11.14)** of [elman2014finite]. The vorticity and velocity
diagnostics are the square roots of the corresponding squared integrals
divided by twice the cavity area. -/
def equation_11_14 (L H : ℝ) (u : FlowSpace 2 → FlowSpace 2) : ℝ × ℝ :=
  (Real.sqrt ((∫ x in (rectangularCavity L H : Set (FlowSpace 2)),
      (planarPartial 0 (fun y => u y 1) x - planarPartial 1 (fun y => u y 0) x) ^ 2) /
      (2 * (L * H))),
    Real.sqrt ((∫ x in (rectangularCavity L H : Set (FlowSpace 2)), ⟪u x, u x⟫_ℝ) /
      (2 * (L * H))))

/-- **Example 11.1.1** of [elman2014finite]. Vertically heated water. -/
def example_11_1_1 : CavityReferenceData :=
  ⟨8, 1, .vertical, 15000, 71 / 10, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Example 11.1.2** of [elman2014finite]. A wide, laterally heated cavity
$(0,4)\times(0,1)$ and with the reported nondimensional coefficients. -/
def example_11_1_2 : CavityReferenceData :=
  ⟨4, 1, .lateral, 3000, 3 / 200, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The wide laterally heated benchmark has Grashof number two hundred thousand. -/
theorem example_11_1_2_grashof :
    grashofNumber example_11_1_2.rayleigh example_11_1_2.prandtl = 200000 := by
  norm_num [example_11_1_2, grashofNumber]

/-- **Example 11.1.3** of [elman2014finite]. A tall, laterally heated air cavity,
using the numerical Prandtl number from the prose. -/
def example_11_1_3 : CavityReferenceData :=
  ⟨1, 8, .lateral, 340000, 71 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The affine conductive temperature with opposite wall values at coordinates
zero and `length` on axis `i`. -/
def conductiveTemperature (i : Fin 2) (length : ℝ) (x : FlowSpace 2) : ℝ :=
  1 / 2 - x i * length⁻¹

/-- Pressure balancing buoyancy in the vertically heated conductive state. -/
def conductivePressure (H : ℝ) (x : FlowSpace 2) : ℝ :=
  (1 / 2 : ℝ) * x 1 - (1 / (2 * H)) * x 1 ^ 2

private theorem conductiveTemperature_fderiv (i : Fin 2) (d : ℝ) (x : FlowSpace 2) :
    fderiv ℝ (conductiveTemperature i d) x =
      (-d⁻¹) • (EuclideanSpace.proj i : FlowSpace 2 →L[ℝ] ℝ) := by
  let l : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := (hasFDerivAt_const (1 / 2 : ℝ) x).sub (l.hasFDerivAt.mul_const d⁻¹)
  change HasFDerivAt (conductiveTemperature i d) _ x at h
  simpa [l, neg_smul] using h.fderiv

private theorem conductiveTemperature_laplacian (i : Fin 2) (d : ℝ) (x : FlowSpace 2) :
    Δ (conductiveTemperature i d) x = 0 := by
  rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single]
  have h : fderiv ℝ (conductiveTemperature i d) =
      fun _ => (-d⁻¹) • (EuclideanSpace.proj i : FlowSpace 2 →L[ℝ] ℝ) :=
    funext (conductiveTemperature_fderiv i d)
  rw [h]
  simp

private theorem conductivePressure_gradient (H : ℝ) (x : FlowSpace 2) :
    (∇ (conductivePressure H)) x = conductiveTemperature 1 H x • planeVector 0 1 := by
  let y : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hy := y.hasFDerivAt (x := x)
  have h := (hy.const_mul (1 / 2 : ℝ)).sub ((hy.pow 2).const_mul (1 / (2 * H)))
  change HasFDerivAt (conductivePressure H) _ x at h
  ext i
  fin_cases i <;> rw [EuclideanSpace.gradient_apply, h.fderiv] <;>
    simp [y, conductiveTemperature, PiLp.smul_apply, div_eq_mul_inv]; ring

/-- The exact motionless conductive state with the limiting hot bottom and
cold top data. Momentum is balanced by the conductive pressure, and the
vertical faces have zero normal heat flux. This holds at any positive
Rayleigh and Prandtl numbers through their viscosity and diffusivity. -/
theorem cavity_conductive_state (L : ℝ) {H : ℝ} (hH : 0 < H) (ν ε : ℝ) :
    SteadyNavierStokesEquations (rectangularCavity L H : Set (FlowSpace 2)) ν 0
      (conductivePressure H) (fun x => conductiveTemperature 1 H x • planeVector 0 1) ∧
    equation_11_4 (rectangularCavity L H : Set (FlowSpace 2)) univ ε 0
      (fun _ => conductiveTemperature 1 H) 0 ∧
    EqOn (conductiveTemperature 1 H) (fun _ => 1 / 2) (CavityWall.bottom.face L H) ∧
    EqOn (conductiveTemperature 1 H) (fun _ => -(1 / 2)) (CavityWall.top.face L H) ∧
    (∀ x : FlowSpace 2, fderiv ℝ (conductiveTemperature 1 H) x CavityWall.left.normal = 0 ∧
      fderiv ℝ (conductiveTemperature 1 H) x CavityWall.right.normal = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    have hz : Δ (0 : FlowSpace 2 → FlowSpace 2) = 0 :=
      InnerProductSpace.laplacian_const (c := (0 : FlowSpace 2))
    simp [hz, transportDeriv, EuclideanSpace.div, conductivePressure_gradient]
  · intro t ht x hx
    simp [transportDeriv, conductiveTemperature_laplacian]
  · intro x hx
    simp [conductiveTemperature, show x 1 = 0 from hx.1]
  · intro x hx
    simp [conductiveTemperature, show x 1 = H from hx.1, hH.ne']
    norm_num
  · intro x
    simp [conductiveTemperature_fderiv, CavityWall.normal]


/-- The vertical conductive profile satisfies the limit temperature traces
and the no-slip classical momentum problem for the same cavity surface. -/
theorem cavity_conductive_state_on_surface {L H : ℝ} (S : CavitySurface L H)
    (hH : 0 < H) {ν : ℝ} (hν : 0 < ν) (ε τ : ℝ) :
    IsSteadyNavierStokes S.surface ∅ ν 0 0 (conductivePressure H)
      (fun x => conductiveTemperature 1 H x • planeVector 0 1) ∧
    equation_11_4 (rectangularCavity L H : Set (FlowSpace 2)) univ ε 0
      (fun _ => conductiveTemperature 1 H) 0 ∧
    temperatureBoundary S.surface (CavityWall.bottom.face L H) (CavityWall.top.face L H)
      (CavityHeating.vertical.insulatedFaces L H) τ (fun _ => 1 / 2)
      (fun _ => conductiveTemperature 1 H) := by
  obtain ⟨hm, hh, hhot, hcold, hins⟩ := cavity_conductive_state L hH ν ε
  have hp : ContDiff ℝ 1 (conductivePressure H) := by unfold conductivePressure; fun_prop
  refine ⟨?_, hh, ?_⟩
  · refine ⟨hν, MeasurableSet.empty, empty_subset _, ?_, by simp, contDiffOn_const,
      hp.contDiffOn, continuousOn_const, hp.continuous.continuousOn, hm, ?_, ?_⟩
    · simpa only [compl_empty] using
        lt_of_lt_of_le (S.wall_pos .bottom) (measure_mono (subset_univ _))
    · rfl
    · exact ⟨0, continuousOn_const, fun _ _ => by simp, by simp⟩
  · intro t ht
    refine ⟨(ae_restrict_mem ((CavityWall.bottom).measurableSet_face L H)).mono
      (fun x hx => hhot hx),
      (ae_restrict_mem ((CavityWall.top).measurableSet_face L H)).mono (fun x hx => hcold hx),
      fun _ => (-H⁻¹) • EuclideanSpace.proj 1, continuousOn_const,
      fun x _ => (conductiveTemperature_fderiv 1 H x).symm, ?_⟩
    rw [CavityHeating.insulatedFaces, ae_restrict_union_iff]
    constructor
    · filter_upwards [S.ae_wall_normal .left] with x hn
      rw [hn, ← conductiveTemperature_fderiv 1 H x]
      exact (hins x).1
    · filter_upwards [S.ae_wall_normal .right] with x hn
      rw [hn, ← conductiveTemperature_fderiv 1 H x]
      exact (hins x).2

private theorem hasDerivAt_horizontalLine (y x : ℝ) :
    HasDerivAt (fun s => planeVector s y) (EuclideanSpace.single 0 1) x := by
  let e₀ : FlowSpace 2 := EuclideanSpace.single 0 1
  let e₁ : FlowSpace 2 := EuclideanSpace.single 1 1
  have h := ((hasDerivAt_id x).smul_const e₀).add (hasDerivAt_const x (y • e₁))
  change HasDerivAt (fun s => planeVector s y) (1 • e₀ + 0) x at h
  simpa only [one_smul, add_zero] using h

private theorem hasDerivAt_verticalLine (x y : ℝ) :
    HasDerivAt (fun s => planeVector x s) (EuclideanSpace.single 1 1) y := by
  let e₀ : FlowSpace 2 := EuclideanSpace.single 0 1
  let e₁ : FlowSpace 2 := EuclideanSpace.single 1 1
  have h := (hasDerivAt_const y (x • e₀)).add ((hasDerivAt_id y).smul_const e₁)
  change HasDerivAt (fun s => planeVector x s) (0 + 1 • e₁) y at h
  simpa only [one_smul, zero_add] using h

/-- A lateral temperature contrast rules out motionless equilibrium.
The horizontal momentum balance would make pressure independent of the
horizontal coordinate. The vertical pressure derivative, and therefore the
temperature, would then have the same value on the two vertical walls. -/
theorem lateralHeating_not_motionless {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (ν : ℝ)
    {p θ : FlowSpace 2 → ℝ}
    (hp : DifferentiableOn ℝ p (rectangularCavity L H : Set (FlowSpace 2)))
    (hθ : ContinuousOn θ (closure (rectangularCavity L H : Set (FlowSpace 2))))
    (hleft : EqOn θ (fun _ => 1 / 2) (CavityWall.left.face L H))
    (hright : EqOn θ (fun _ => -(1 / 2)) (CavityWall.right.face L H)) :
    ¬ SteadyNavierStokesEquations (rectangularCavity L H : Set (FlowSpace 2)) ν 0
        p (fun x => θ x • planeVector 0 1) := by
  intro heq
  let Ω := rectangularCavity L H
  have hmem {x y : ℝ} (hx : x ∈ Ioo 0 L) (hy : y ∈ Ioo 0 H) :
      planeVector x y ∈ (Ω : Set (FlowSpace 2)) := by
    change planeVector x y 0 ∈ Ioo 0 L ∧ planeVector x y 1 ∈ Ioo 0 H
    simpa using And.intro hx hy
  have hgrad (x : FlowSpace 2) (hx : x ∈ (Ω : Set (FlowSpace 2))) :
      ∇ p x = θ x • planeVector 0 1 := by
    have hz : Δ (0 : FlowSpace 2 → FlowSpace 2) = 0 :=
      InnerProductSpace.laplacian_const (c := (0 : FlowSpace 2))
    simpa [hz, transportDeriv] using (heq x hx).1
  have hhor (y : ℝ) (hy : y ∈ Ioo 0 H) (x : ℝ) (hx : x ∈ Ioo 0 L) :
      HasDerivAt (fun s => p (planeVector s y)) 0 x := by
    have hz := (hp.differentiableAt (Ω.isOpen.mem_nhds (hmem hx hy))).hasFDerivAt
    have h := hz.comp_hasDerivAt x (hasDerivAt_horizontalLine y x)
    have hz' : fderiv ℝ p (planeVector x y) (EuclideanSpace.single 0 1) = 0 := by
      rw [← EuclideanSpace.gradient_apply, hgrad _ (hmem hx hy)]
      simp [PiLp.smul_apply]
    rw [hz'] at h
    exact h
  have hver (x : ℝ) (hx : x ∈ Ioo 0 L) (y : ℝ) (hy : y ∈ Ioo 0 H) :
      HasDerivAt (fun s => p (planeVector x s)) (θ (planeVector x y)) y := by
    have hz := (hp.differentiableAt (Ω.isOpen.mem_nhds (hmem hx hy))).hasFDerivAt
    have h := hz.comp_hasDerivAt y (hasDerivAt_verticalLine x y)
    have hz' : fderiv ℝ p (planeVector x y) (EuclideanSpace.single 1 1) =
        θ (planeVector x y) := by
      rw [← EuclideanSpace.gradient_apply, hgrad _ (hmem hx hy)]
      simp [PiLp.smul_apply]
    rw [hz'] at h
    exact h
  have hpRow {x₁ x₂ y : ℝ} (h₁ : x₁ ∈ Ioo 0 L) (h₂ : x₂ ∈ Ioo 0 L) (hy : y ∈ Ioo 0 H) :
      p (planeVector x₁ y) = p (planeVector x₂ y) := by
    apply (isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (0 : ℝ) L).isPreconnected
      (f := fun s => p (planeVector s y)) (g := fun _ => p (planeVector x₂ y)) ?_
      (differentiableOn_const _) ?_ h₂ rfl) h₁
    · exact fun x hx => (hhor y hy x hx).differentiableAt.differentiableWithinAt
    · exact fun x hx => by simp [(hhor y hy x hx).deriv]
  let y := H / 2
  have hy : y ∈ Ioo 0 H := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hmid : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have hSame : EqOn (fun x => θ (planeVector x y)) (fun _ => θ (planeVector (L / 2) y))
      (Ioo 0 L) := by
    intro x hx
    have he : (fun z => p (planeVector x z)) =ᶠ[𝓝 y] (fun z => p (planeVector (L / 2) z)) :=
      (isOpen_Ioo.eventually_mem hy).mono fun _ hz => hpRow hx hmid hz
    change θ (planeVector x y) = θ (planeVector (L / 2) y)
    rw [← (hver x hx y hy).deriv, ← (hver (L / 2) hmid y hy).deriv]
    exact he.deriv_eq
  have hcLine : Continuous (fun x : ℝ => planeVector x y) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_horizontalLine y x).continuousAt
  have hLine : MapsTo (fun x => planeVector x y) (Ioo 0 L) (Ω : Set (FlowSpace 2)) :=
    fun _ hx => hmem hx hy
  have hClosed : EqOn (fun x => θ (planeVector x y)) (fun _ => θ (planeVector (L / 2) y))
      (closure (Ioo 0 L)) :=
    hSame.of_subset_closure (hθ.comp hcLine.continuousOn (hLine.closure hcLine)) continuousOn_const
      subset_closure Subset.rfl
  rw [closure_Ioo hL.ne] at hClosed
  have h₀ := hClosed (show 0 ∈ Icc 0 L from ⟨le_rfl, hL.le⟩)
  have hL' := hClosed (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩)
  change θ (planeVector 0 y) = θ (planeVector (L / 2) y) at h₀
  change θ (planeVector L y) = θ (planeVector (L / 2) y) at hL'
  have hLeft := hleft (x := planeVector 0 y)
    (show planeVector 0 y 0 = 0 ∧ planeVector 0 y 1 ∈ Ioo 0 H by simp [hy])
  have hRight := hright (x := planeVector L y)
    (show planeVector L y 0 = L ∧ planeVector L y 1 ∈ Ioo 0 H by simp [hy])
  change θ (planeVector 0 y) = (1 / 2 : ℝ) at hLeft
  change θ (planeVector L y) = -(1 / 2 : ℝ) at hRight
  linarith


section RectangularArclength

private def cavityPlaneEquiv : (ℝ × ℝ) ≃L[ℝ] FlowSpace 2 :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

private theorem cavityPlaneEquiv_eq (x : ℝ × ℝ) :
    cavityPlaneEquiv x = planeVector x.1 x.2 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [cavityPlaneEquiv]

private theorem cavityPlaneEquiv_measurePreserving : MeasurePreserving cavityPlaneEquiv :=
  (EuclideanSpace.measurePreserving_planeMeasurableEquiv).symm

private theorem preimage_rectangularCavity (L H : ℝ) :
    cavityPlaneEquiv ⁻¹' (rectangularCavity L H : Set (FlowSpace 2)) =
      Ioo 0 L ×ˢ Ioo 0 H := by
  ext x
  simp [cavityPlaneEquiv_eq, rectangularCavity]

/-- The closure of a positive rectangle is the closed coordinate box. -/
theorem closure_rectangularCavity {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    closure (rectangularCavity L H : Set (FlowSpace 2)) =
      {x | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H} := by
  apply cavityPlaneEquiv.surjective.preimage_injective
  change cavityPlaneEquiv.toHomeomorph ⁻¹' closure _ = _
  rw [cavityPlaneEquiv.toHomeomorph.preimage_closure]
  change closure (cavityPlaneEquiv ⁻¹' (rectangularCavity L H : Set (FlowSpace 2))) = _
  rw [preimage_rectangularCavity, closure_prod_eq, closure_Ioo hL.ne, closure_Ioo hH.ne]
  ext x
  simp [cavityPlaneEquiv_eq, Prod.le_def, and_assoc, and_left_comm, and_comm]

private theorem convex_rectangularCavity (L H : ℝ) :
    Convex ℝ (rectangularCavity L H : Set (FlowSpace 2)) :=
  ((convex_Ioo 0 L).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

private theorem isCompact_closure_rectangularCavity {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    IsCompact (closure (rectangularCavity L H : Set (FlowSpace 2))) := by
  rw [closure_rectangularCavity hL hH]
  have h : cavityPlaneEquiv '' (Icc 0 L ×ˢ Icc 0 H) =
      {x : FlowSpace 2 | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H} := by
    apply cavityPlaneEquiv.surjective.preimage_injective
    rw [preimage_image_eq _ cavityPlaneEquiv.injective]
    ext x
    simp [cavityPlaneEquiv_eq, Prod.le_def, and_assoc, and_left_comm, and_comm]
  rw [← h]
  exact (isCompact_Icc.prod isCompact_Icc).image cavityPlaneEquiv.continuous

private theorem rectangularCavity_nonempty {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    (rectangularCavity L H : Set (FlowSpace 2)).Nonempty := by
  refine ⟨planeVector (L / 2) (H / 2), ?_⟩
  change planeVector _ _ 0 ∈ Ioo 0 L ∧ planeVector _ _ 1 ∈ Ioo 0 H
  simp only [planeVector_zero_coord, planeVector_one_coord, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The length of a vertical or horizontal wall, respectively. -/
def CavityWall.length (L H : ℝ) : CavityWall → ℝ
  | .left | .right => H
  | .bottom | .top => L

/-- Unit-speed positive-coordinate parametrization of a wall. -/
def CavityWall.param (L H : ℝ) : CavityWall → ℝ → FlowSpace 2
  | .left => planeVector 0
  | .right => planeVector L
  | .bottom => fun t => planeVector t 0
  | .top => fun t => planeVector t H

/-- The wall parametrizations preserve distances, so the pushed-forward
Lebesgue measures use unit-speed arclength. -/
theorem CavityWall.isometry_param (L H : ℝ) (w : CavityWall) : Isometry (w.param L H) := by
  have hv (a u v : ℝ) :
      planeVector a u - planeVector a v = (u - v) • EuclideanSpace.single 1 1 := by
    unfold planeVector
    rw [sub_smul]
    abel
  have hh (a u v : ℝ) :
      planeVector u a - planeVector v a = (u - v) • EuclideanSpace.single 0 1 := by
    unfold planeVector
    rw [sub_smul]
    abel
  intro u v
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  cases w <;>
    simp [CavityWall.param, hv, hh, norm_smul, PiLp.norm_single]

private theorem CavityWall.continuous_param (L H : ℝ) (w : CavityWall) :
    Continuous (w.param L H) :=
  (w.isometry_param L H).continuous

private theorem CavityWall.param_mem_face (L H : ℝ) (w : CavityWall) {t : ℝ}
    (ht : t ∈ Ioo 0 (w.length L H)) : w.param L H t ∈ w.face L H := by
  cases w <;>
    simpa only [CavityWall.param, CavityWall.length, CavityWall.face, mem_ofPred_eq,
      planeVector_zero_coord, planeVector_one_coord, true_and] using ht

/-- Arclength on one wall, in physical coordinates. Each side uses its own
actual length and the corners are excluded from the parameter interval. -/
def CavityWall.arclength (L H : ℝ) (w : CavityWall) : Measure (FlowSpace 2) :=
  (volume.restrict (Ioo 0 (w.length L H))).map (w.param L H)

/-- Physical arclength on the four open walls of a rectangle. -/
def rectangularCavityArclength (L H : ℝ) : Measure (FlowSpace 2) :=
  CavityWall.left.arclength L H + CavityWall.right.arclength L H +
    CavityWall.bottom.arclength L H + CavityWall.top.arclength L H

/-- The arclength measure of a wall assigns the full wall length to the whole boundary parameter
set. -/
theorem CavityWall.arclength_univ (L H : ℝ) (w : CavityWall) :
    w.arclength L H univ = ENNReal.ofReal (w.length L H) := by
  rw [CavityWall.arclength, Measure.map_apply (w.continuous_param L H).measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

private theorem CavityWall.ae_mem_face (L H : ℝ) (w : CavityWall) :
    ∀ᵐ x ∂w.arclength L H, x ∈ w.face L H :=
  (ae_map_iff (w.continuous_param L H).measurable.aemeasurable
    (w.measurableSet_face L H)).2 ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx => w.param_mem_face L H hx)

private theorem CavityWall.disjoint_face {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {v w : CavityWall} (h : v ≠ w) : Disjoint (v.face L H) (w.face L H) := by
  rw [Set.disjoint_left]
  cases v <;> cases w
  all_goals first | exact (h rfl).elim | (rintro x ⟨ha, hb, hc⟩ ⟨hd, he, hf⟩; linarith)

/-- Restricting the total arclength to a face recovers its unit-speed line measure. -/
theorem rectangularCavityArclength_restrict_face {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (w : CavityWall) :
    (rectangularCavityArclength L H).restrict (w.face L H) = w.arclength L H := by
  have h_same (v : CavityWall) : (v.arclength L H).restrict (v.face L H) = v.arclength L H :=
    Measure.restrict_eq_self_of_ae_mem (v.ae_mem_face L H)
  have h_other (v : CavityWall) (hne : v ≠ w) :
      (v.arclength L H).restrict (w.face L H) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    have ha : ∀ᵐ x ∂v.arclength L H, x ∉ w.face L H :=
      (v.ae_mem_face L H).mono fun _ hx hy =>
        (Set.disjoint_left.mp (CavityWall.disjoint_face hL hH hne)) hx hy
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp ha
  simp only [rectangularCavityArclength, Measure.restrict_add]
  cases w <;>
    simp [h_same, h_other]

/-- The arclength of every open wall is its physical length. -/
theorem rectangularCavityArclength_face {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (w : CavityWall) :
    rectangularCavityArclength L H (w.face L H) = ENNReal.ofReal (w.length L H) := by
  rw [← Measure.restrict_apply_univ, rectangularCavityArclength_restrict_face hL hH,
    CavityWall.arclength_univ]

/-- The geometric normal extends the square construction to a rectangle.
The horizontal walls determine the representative at the corners. -/
def rectangularCavityNormal (L H : ℝ) (x : FlowSpace 2) : FlowSpace 2 :=
  if x 1 = H then CavityWall.top.normal
  else if x 1 = 0 then CavityWall.bottom.normal
  else if x 0 = L then CavityWall.right.normal
  else CavityWall.left.normal

private theorem CavityWall.norm_normal (w : CavityWall) : ‖w.normal‖ = 1 := by
  cases w <;> simp [CavityWall.normal, planeVector, PiLp.norm_single]

private theorem measurable_rectangularCavityNormal (L H : ℝ) :
    Measurable (rectangularCavityNormal L H) := by
  have h (i : Fin 2) (a : ℝ) : MeasurableSet {x : FlowSpace 2 | x i = a} :=
    measurableSet_eq_fun (EuclideanSpace.proj i).continuous.measurable measurable_const
  unfold rectangularCavityNormal
  exact Measurable.ite (h _ _) measurable_const
    (Measurable.ite (h _ _) measurable_const
      (Measurable.ite (h _ _) measurable_const measurable_const))

/-- The rectangle normal agrees with the prescribed outward normal on each open face. -/
theorem rectangularCavityNormal_eq_wall {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (w : CavityWall) : EqOn (rectangularCavityNormal L H) (fun _ => w.normal) (w.face L H) := by
  rintro x hx
  cases w <;> rcases hx with ⟨h, h₁, h₂⟩
  · simp [rectangularCavityNormal, h, hL.ne, h₁.ne', h₂.ne]
  · simp [rectangularCavityNormal, h, h₁.ne', h₂.ne]
  · simp [rectangularCavityNormal, h, hH.ne]
  · simp [rectangularCavityNormal, h]

private theorem rectangularCavityArclength_ae_openFaces (L H : ℝ) :
    ∀ᵐ x ∂rectangularCavityArclength L H, ∃ w : CavityWall, x ∈ w.face L H := by
  simp only [rectangularCavityArclength, ae_add_measure_iff]
  exact ⟨⟨⟨(CavityWall.left.ae_mem_face L H).mono (fun x hx => ⟨_, hx⟩),
    (CavityWall.right.ae_mem_face L H).mono (fun x hx => ⟨_, hx⟩)⟩,
    (CavityWall.bottom.ae_mem_face L H).mono (fun x hx => ⟨_, hx⟩)⟩,
    (CavityWall.top.ae_mem_face L H).mono (fun x hx => ⟨_, hx⟩)⟩

/-- A point at the intersection of two closed walls has zero arclength. -/
theorem rectangularCavityArclength_corner {L H : ℝ} {x : FlowSpace 2}
    (hx : x 0 = 0 ∨ x 0 = L) (hy : x 1 = 0 ∨ x 1 = H) :
    rectangularCavityArclength L H {x} = 0 := by
  have he : ∀ᵐ y ∂rectangularCavityArclength L H, y ≠ x := by
    filter_upwards [rectangularCavityArclength_ae_openFaces L H] with y hw
    rintro rfl
    obtain ⟨w, hw⟩ := hw
    cases w <;> rcases hw with ⟨h, hlo, hhi⟩
    all_goals first | rcases hy with he | he <;> linarith | rcases hx with he | he <;> linarith
  simpa only [not_not, Set.ofPred_eq_eq_singleton] using ae_iff.mp he

private theorem CavityWall.face_subset_frontier {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (w : CavityWall) : w.face L H ⊆ frontier (rectangularCavity L H : Set (FlowSpace 2)) := by
  rw [frontier, (rectangularCavity L H).isOpen.interior_eq, closure_rectangularCavity hL hH]
  intro x hx
  change (x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H) ∧
    ¬ (x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 H)
  cases w <;> rcases hx with ⟨h, h₁, h₂⟩ <;> simp only [h, mem_Icc, mem_Ioo] <;>
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by
      rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
      linarith⟩

/-- The physical rectangular cavity surface, with positive arclength on
every wall and null corners. -/
def rectangularCavitySurface {L H : ℝ} (hL : 0 < L) (hH : 0 < H) : CavitySurface L H where
  surface :=
    { σ := rectangularCavityArclength L H
      ν := rectangularCavityNormal L H
      finite := ⟨by
        simp only [rectangularCavityArclength, _root_.add_apply, CavityWall.arclength_univ,
          CavityWall.length, ENNReal.add_lt_top, ENNReal.ofReal_lt_top, and_self]⟩
      ae_frontier := (rectangularCavityArclength_ae_openFaces L H).mono fun _ ⟨w, hw⟩ =>
        w.face_subset_frontier hL hH hw
      normal_measurable := (measurable_rectangularCavityNormal L H).aestronglyMeasurable
      ae_unit_normal := (rectangularCavityArclength_ae_openFaces L H).mono fun _ ⟨w, hw⟩ => by
        rw [rectangularCavityNormal_eq_wall hL hH w hw, w.norm_normal] }
  wall_pos w := by
    rw [rectangularCavityArclength_face hL hH]
    exact ENNReal.ofReal_pos.mpr (by cases w <;> assumption)
  ae_openFaces := rectangularCavityArclength_ae_openFaces L H
  ae_wall_normal w := (ae_restrict_mem (w.measurableSet_face L H)).mono
    fun _ hx => rectangularCavityNormal_eq_wall hL hH w hx

private theorem cavityPlaneEquiv_basis_zero :
    cavityPlaneEquiv (1, 0) = EuclideanSpace.single 0 1 := by
  rw [cavityPlaneEquiv_eq]
  simp [planeVector]

private theorem cavityPlaneEquiv_basis_one :
    cavityPlaneEquiv (0, 1) = EuclideanSpace.single 1 1 := by
  rw [cavityPlaneEquiv_eq]
  simp [planeVector]

private theorem cavityPlaneEquiv_mapsTo_closed {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    MapsTo cavityPlaneEquiv (Icc (0, 0) (L, H))
      (closure (rectangularCavity L H : Set (FlowSpace 2))) := by
  rw [closure_rectangularCavity hL hH]
  intro x hx
  simpa [cavityPlaneEquiv_eq, Prod.le_def, and_assoc, and_left_comm, and_comm] using hx

private theorem cavityWall_flux_integrable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (w : CavityWall) {F : FlowSpace 2 → FlowSpace 2}
    (hF : ContinuousOn F (closure (rectangularCavity L H : Set (FlowSpace 2)))) :
    Integrable (fun x => ⟪F x, rectangularCavityNormal L H x⟫_ℝ) (w.arclength L H) := by
  let μ := w.arclength L H
  have : IsFiniteMeasure μ := ⟨by rw [CavityWall.arclength_univ]; exact ENNReal.ofReal_lt_top⟩
  have hmem : ∀ᵐ x ∂μ, x ∈ closure (rectangularCavity L H : Set (FlowSpace 2)) :=
    (w.ae_mem_face L H).mono fun _ hx => (w.face_subset_frontier hL hH hx).1
  have hi : Integrable (fun x => ⟪F x, w.normal⟫_ℝ) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hmem]
    exact (hF.inner continuousOn_const).integrableOn_compact
      (isCompact_closure_rectangularCavity hL hH)
  apply hi.congr
  filter_upwards [w.ae_mem_face L H] with x hx
  rw [rectangularCavityNormal_eq_wall hL hH w hx]

private theorem cavityWall_flux_integral {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (w : CavityWall) {F : FlowSpace 2 → FlowSpace 2}
    (hF : ContinuousOn F (closure (rectangularCavity L H : Set (FlowSpace 2)))) :
    (∫ x, ⟪F x, rectangularCavityNormal L H x⟫_ℝ ∂w.arclength L H) =
      ∫ t in (0 : ℝ)..w.length L H, ⟪F (w.param L H t), w.normal⟫_ℝ := by
  have hnorm : (fun x => ⟪F x, rectangularCavityNormal L H x⟫_ℝ) =ᵐ[w.arclength L H]
      fun x => ⟪F x, w.normal⟫_ℝ := by
    filter_upwards [w.ae_mem_face L H] with x hx
    rw [rectangularCavityNormal_eq_wall hL hH w hx]
  have hi := (cavityWall_flux_integrable hL hH w hF).congr hnorm
  have hw : 0 ≤ w.length L H := by cases w <;> first | exact hL.le | exact hH.le
  rw [integral_congr_ae hnorm, CavityWall.arclength, integral_map
    (w.continuous_param L H).measurable.aemeasurable hi.aestronglyMeasurable,
    intervalIntegral.integral_of_le hw, setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]

private theorem cavity_boundary_flux_eq {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {F : FlowSpace 2 → FlowSpace 2}
    (hF : ContinuousOn F (closure (rectangularCavity L H : Set (FlowSpace 2)))) :
    (∫ x, ⟪F x, rectangularCavityNormal L H x⟫_ℝ ∂rectangularCavityArclength L H) =
      (((∫ x in (0 : ℝ)..L, F (planeVector x H) 1) -
          ∫ x in (0 : ℝ)..L, F (planeVector x 0) 1) +
          ∫ y in (0 : ℝ)..H, F (planeVector L y) 0) -
        ∫ y in (0 : ℝ)..H, F (planeVector 0 y) 0 := by
  have hI (w : CavityWall) := cavityWall_flux_integrable hL hH w hF
  rw [rectangularCavityArclength,
    integral_add_measure (((hI .left).add_measure (hI .right)).add_measure (hI .bottom)) (hI .top),
    integral_add_measure ((hI .left).add_measure (hI .right)) (hI .bottom),
    integral_add_measure (hI .left) (hI .right)]
  have hl (x : FlowSpace 2) : ⟪x, CavityWall.left.normal⟫_ℝ = -x 0 := by
    simp [CavityWall.normal, planeVector, EuclideanSpace.inner_single_right]
  have hr (x : FlowSpace 2) : ⟪x, CavityWall.right.normal⟫_ℝ = x 0 := by
    simp [CavityWall.normal, planeVector, EuclideanSpace.inner_single_right]
  have hb (x : FlowSpace 2) : ⟪x, CavityWall.bottom.normal⟫_ℝ = -x 1 := by
    simp [CavityWall.normal, planeVector, EuclideanSpace.inner_single_right]
  have ht (x : FlowSpace 2) : ⟪x, CavityWall.top.normal⟫_ℝ = x 1 := by
    simp [CavityWall.normal, planeVector, EuclideanSpace.inner_single_right]
  simp only [cavityWall_flux_integral hL hH _ hF, CavityWall.param, CavityWall.length,
    hl, hr, hb, ht, intervalIntegral.integral_neg]
  abel

/-- Gauss–Green for the physical rectangle, with derivative extension on the
closed box and the four signed arclength contributions. -/
theorem rectangularCavity_integral_div_eq {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (F : FlowSpace 2 → FlowSpace 2)
    (hF : ContinuousOn F (closure (rectangularCavity L H : Set (FlowSpace 2))))
    (hD : ContDiffOnClosure ℝ 1 F (rectangularCavity L H : Set (FlowSpace 2))) :
    (∫ x in (rectangularCavity L H : Set (FlowSpace 2)), EuclideanSpace.div F x) =
      ∫ x, ⟪F x, rectangularCavityNormal L H x⟫_ℝ ∂rectangularCavityArclength L H := by
  obtain ⟨hC, _, A, hAc, hAe⟩ := contDiffOnClosure_one_iff.mp hD
  let f (i : Fin 2) (z : ℝ × ℝ) : ℝ := F (cavityPlaneEquiv z) i
  let D (i : Fin 2) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp ((A (cavityPlaneEquiv z)).comp
      cavityPlaneEquiv.toContinuousLinearMap)
  have hm (z : ℝ × ℝ) (hz : z ∈ Ioo 0 L ×ˢ Ioo 0 H) :
      cavityPlaneEquiv z ∈ (rectangularCavity L H : Set (FlowSpace 2)) := by
    change z ∈ cavityPlaneEquiv ⁻¹' (rectangularCavity L H : Set (FlowSpace 2))
    rwa [preimage_rectangularCavity]
  have hcf (i : Fin 2) : ContinuousOn (f i) (Icc (0, 0) (L, H)) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn
      (hF.comp cavityPlaneEquiv.continuous.continuousOn (cavityPlaneEquiv_mapsTo_closed hL hH))
  have hdf (i : Fin 2) (z : ℝ × ℝ) (hz : z ∈ Ioo 0 L ×ˢ Ioo 0 H) :
      HasFDerivAt (f i) (D i z) z := by
    have hdiff := (hC.differentiableOn one_ne_zero).differentiableAt
      ((rectangularCavity L H).isOpen.mem_nhds (hm z hz))
    have he := hdiff.hasFDerivAt
    rw [← hAe (hm z hz)] at he
    exact (EuclideanSpace.proj i).hasFDerivAt.comp z
      (he.comp z cavityPlaneEquiv.toContinuousLinearMap.hasFDerivAt)
  have hc (i : Fin 2) (d : ℝ × ℝ) :
      ContinuousOn (fun z => D i z d) (Icc (0, 0) (L, H)) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn
      ((hAc.comp cavityPlaneEquiv.continuous.continuousOn
        (cavityPlaneEquiv_mapsTo_closed hL hH)).clm_apply continuousOn_const)
  have hI : IntegrableOn (fun z => D 0 z (1, 0) + D 1 z (0, 1)) (Icc (0, 0) (L, H)) :=
    ((hc 0 (1, 0)).add (hc 1 (0, 1))).integrableOn_compact isCompact_Icc
  have hbox := MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (f 0) (f 1) (D 0) (D 1) (0, 0) (L, H) ⟨hL.le, hH.le⟩
    (hcf 0) (hcf 1) (hdf 0) (hdf 1) hI
  have ha : (Ioo 0 L ×ˢ Ioo 0 H) =ᵐ[(volume : Measure (ℝ × ℝ))] Icc (0, 0) (L, H) := by
    rw [Icc_prod_eq]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [← cavityPlaneEquiv_measurePreserving.setIntegral_preimage_emb
    cavityPlaneEquiv.toHomeomorph.measurableEmbedding, preimage_rectangularCavity,
    cavity_boundary_flux_eq hL hH hF]
  calc
    (∫ z in Ioo 0 L ×ˢ Ioo 0 H, EuclideanSpace.div F (cavityPlaneEquiv z)) =
        ∫ z in Ioo 0 L ×ˢ Ioo 0 H, D 0 z (1, 0) + D 1 z (0, 1) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro z hz
      simp only [EuclideanSpace.div, Fin.sum_univ_two, D, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, cavityPlaneEquiv_basis_zero, cavityPlaneEquiv_basis_one,
        hAe (hm z hz)]
      rfl
    _ = _ := by rw [setIntegral_congr_set ha]; simpa only [f, cavityPlaneEquiv_eq] using hbox

/-- The rectangular cavity boundary data in the Sobolev Green identity. -/
def rectangularCavityBoundaryData {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    BoundaryData (rectangularCavity L H) where
  σ := rectangularCavityArclength L H
  ν := rectangularCavityNormal L H
  isBounded := (isCompact_closure_rectangularCavity hL hH).isBounded.subset subset_closure
  isFiniteMeasure := (rectangularCavitySurface hL hH).surface.finite
  measure_compl_frontier := ae_iff.mp (rectangularCavitySurface hL hH).surface.ae_frontier
  aestronglyMeasurable_ν := (rectangularCavitySurface hL hH).surface.normal_measurable
  ae_norm_ν := (rectangularCavitySurface hL hH).surface.ae_unit_normal
  integral_div_eq := rectangularCavity_integral_div_eq hL hH

/-- The affine coordinate normalization from a positive rectangle to the
reference square. Axis-aligned scalings preserve the face normals. -/
def rectangularCavityNormalize (L H : ℝ) (x : FlowSpace 2) : FlowSpace 2 :=
  planeVector (2 * x 0 / L - 1) (2 * x 1 / H - 1)

/-- The rectangular rule is the square rule applied to normalized coordinates.
At corners both conventions use the horizontal face. -/
theorem rectangularCavityNormal_eq_square {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (x : FlowSpace 2) :
    rectangularCavityNormal L H x = squareStokesNormal (rectangularCavityNormalize L H x) := by
  have done (d : ℝ) (hd : d ≠ 0) (z : ℝ) :
      (2 * z / d - 1 = 1 ↔ z = d) := by
    constructor
    · intro hz
      field_simp [hd] at hz
      linarith
    · intro hz
      subst z
      field_simp [hd]; ring
  have dzero (d : ℝ) (hd : d ≠ 0) (z : ℝ) :
      (2 * z / d - 1 = -1 ↔ z = 0) := by
    constructor
    · intro hz
      field_simp [hd] at hz
      linarith
    · intro hz
      simp [hz]
  simp only [rectangularCavityNormal, squareStokesNormal, rectangularCavityNormalize,
    planeVector_one_coord, planeVector_zero_coord, done _ hH.ne', done _ hL.ne', dzero _ hH.ne']
  split_ifs <;> simp [CavityWall.normal, planeVector, PiLp.single_neg]

private theorem rectangularCavity_hasTransversalField {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    (rectangularCavityBoundaryData hL hH).HasTransversalField := by
  obtain ⟨r, hr⟩ :=
    (isCompact_closure_rectangularCavity hL hH).isBounded.subset_closedBall (0 : FlowSpace 2)
  let χ : ContDiffBump (0 : FlowSpace 2) :=
    ⟨max r 0 + 1, max r 0 + 2, by positivity, by linarith⟩
  have hχ : ∀ x ∈ closure (rectangularCavity L H : Set (FlowSpace 2)), χ x = 1 :=
    fun x hx => χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
      (by linarith [le_max_left r 0]) (hr hx))
  have hC : ContDiff ℝ 1 (rectangularCavityNormalize L H) := by
    unfold rectangularCavityNormalize planeVector
    fun_prop
  refine ⟨fun x => χ x • rectangularCavityNormalize L H x, χ.contDiff.smul hC,
    χ.hasCompactSupport.smul_right, ?_⟩
  change ∀ᵐ x ∂rectangularCavityArclength L H,
    1 ≤ ⟪χ x • rectangularCavityNormalize L H x, rectangularCavityNormal L H x⟫_ℝ
  filter_upwards [rectangularCavityArclength_ae_openFaces L H] with x hx
  obtain ⟨w, hx⟩ := hx
  rw [hχ x (w.face_subset_frontier hL hH hx).1, one_smul,
    rectangularCavityNormal_eq_wall hL hH w hx]
  cases w <;> rcases hx with ⟨he, -, -⟩ <;>
    norm_num [CavityWall.normal, rectangularCavityNormalize, planeVector, he,
      EuclideanSpace.inner_single_right, hL.ne', hH.ne', mul_comm]

/-- The full finite-exponent Sobolev trace family for the physical rectangle.
Its Green identities use the unit-speed wall arclength and outward normals. -/
def rectangularCavity_traceFamily {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    (rectangularCavityBoundaryData hL hH).TraceFamily :=
  let B := rectangularCavityBoundaryData hL hH
  B.traceFamily (rectangularCavity_hasTransversalField hL hH)
    (fun _ _ hp => Convex.hasSmoothDensity B.isBounded (convex_rectangularCavity L H)
      (rectangularCavity_nonempty hL hH) hp)
    (fun _ _ hp => Convex.hasUniformSmoothDensity B.isBounded (convex_rectangularCavity L H)
      (rectangularCavity_nonempty hL hH) hp)

/-- Translating the reference square to $(0,2)^2$ carries its arclength
to the rectangular construction. The unequal-side case uses separate wall lengths. -/
theorem rectangularCavityArclength_two_eq_map_square :
    rectangularCavityArclength 2 2 =
      squareStokesArclength.map (fun x => planeVector (x 0 + 1) (x 1 + 1)) := by
  let shift : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight 1
  have hpre : shift ⁻¹' Ioo (0 : ℝ) 2 = Ioo (-1 : ℝ) 1 := by
    ext y
    change (0 < y + 1 ∧ y + 1 < 2) ↔ (-1 < y ∧ y < 1)
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hshift : (volume.restrict (Ioo (-1 : ℝ) 1)).map shift =
      volume.restrict (Ioo (0 : ℝ) 2) := by
    rw [← hpre]
    exact ((measurePreserving_add_right (volume : Measure ℝ) 1).restrict_preimage_emb
      shift.measurableEmbedding (Ioo 0 2)).map_eq
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 2)
  let τ : FlowSpace 2 → FlowSpace 2 := fun x => planeVector (x 0 + 1) (x 1 + 1)
  have hτ : Measurable τ := by
    apply Continuous.measurable
    unfold τ planeVector
    fun_prop
  have hv (a : ℝ) : Measurable (planeVector a) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_verticalLine a x).continuousAt).measurable
  have hh (a : ℝ) : Measurable (fun x => planeVector x a) :=
    (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_horizontalLine a x).continuousAt).measurable
  have transport (u v : ℝ → FlowSpace 2) (hu : Measurable u) (hv : Measurable v)
      (he : τ ∘ u = v ∘ shift) : (μ.map u).map τ = ν.map v := by
    rw [Measure.map_map hτ hu, he, ← Measure.map_map hv shift.measurable]
    exact congrArg (Measure.map v) hshift
  have hl : (μ.map (planeVector (-1))).map τ = CavityWall.left.arclength 2 2 := by
    apply transport _ _ (hv _) (hv _)
    funext t
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [τ, shift, Function.comp_def]
  have hr : (μ.map (planeVector 1)).map τ = CavityWall.right.arclength 2 2 := by
    apply transport _ _ (hv _) (hv _)
    funext t
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [τ, shift, Function.comp_def]
  have hb : (μ.map (fun t => planeVector t (-1))).map τ = CavityWall.bottom.arclength 2 2 := by
    apply transport _ _ (hh _) (hh _)
    funext t
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [τ, shift, Function.comp_def]
  have ht : (μ.map (fun t => planeVector t 1)).map τ = CavityWall.top.arclength 2 2 := by
    apply transport _ _ (hh _) (hh _)
    funext t
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [τ, shift, Function.comp_def]
  change rectangularCavityArclength 2 2 = (μ.map (planeVector (-1)) + μ.map (planeVector 1) +
    μ.map (fun t => planeVector t (-1)) + μ.map (fun t => planeVector t 1)).map τ
  simp only [Measure.map_add _ _ hτ, hl, hr, hb, ht, rectangularCavityArclength]

end RectangularArclength

section LateralConductiveTemperature

/-- The stationary harmonic heat problem with left and right Dirichlet walls
and insulated horizontal walls. The derivative in the boundary condition
extends continuously from the interior to the closed rectangle. -/
structure IsLateralCavityConductive (L H : ℝ) (θ : FlowSpace 2 → ℝ) : Prop where
  /-- The temperature is twice continuously differentiable on the closed rectangle. -/
  regular : ContDiffOn ℝ 2 θ (closure (rectangularCavity L H : Set (FlowSpace 2)))
  /-- The temperature is harmonic in the interior. -/
  harmonic : EqOn (Δ θ) (0 : FlowSpace 2 → ℝ) (rectangularCavity L H : Set (FlowSpace 2))
  /-- The hot wall has limiting temperature one half. -/
  hot : θ =ᵐ[CavityWall.left.arclength L H] fun _ => 1 / 2
  /-- The cold wall has limiting temperature minus one half. -/
  cold : θ =ᵐ[CavityWall.right.arclength L H] fun _ => -(1 / 2)
  /-- The normal derivative vanishes on both horizontal walls. -/
  insulated :
    ∃ D : FlowSpace 2 → FlowSpace 2 →L[ℝ] ℝ,
      ContinuousOn D (closure (rectangularCavity L H : Set (FlowSpace 2))) ∧
      EqOn D (fderiv ℝ θ) (rectangularCavity L H : Set (FlowSpace 2)) ∧
      (∀ᵐ x ∂CavityWall.bottom.arclength L H, D x CavityWall.bottom.normal = 0) ∧
      (∀ᵐ x ∂CavityWall.top.arclength L H, D x CavityWall.top.normal = 0)

/-- The affine lateral profile solves the harmonic mixed heat problem. -/
theorem cavity_lateral_conductive_profile (L H : ℝ) (hL : 0 < L) :
    IsLateralCavityConductive L H (conductiveTemperature 0 L) := by
  have hC : ContDiff ℝ 2 (conductiveTemperature 0 L) := by
    unfold conductiveTemperature
    fun_prop
  let D : FlowSpace 2 →L[ℝ] ℝ := (-L⁻¹) • EuclideanSpace.proj 0
  have hD (x : FlowSpace 2) : fderiv ℝ (conductiveTemperature 0 L) x = D :=
    conductiveTemperature_fderiv 0 L x
  refine ⟨hC.contDiffOn, fun x _ => conductiveTemperature_laplacian 0 L x, ?_, ?_, ?_⟩
  · filter_upwards [CavityWall.left.ae_mem_face L H] with x hx
    simp [conductiveTemperature, show x 0 = 0 from hx.1]
  · filter_upwards [CavityWall.right.ae_mem_face L H] with x hx
    norm_num [conductiveTemperature, show x 0 = L from hx.1, hL.ne']
  · refine ⟨fun _ => D, continuousOn_const, fun x _ => (hD x).symm, ?_, ?_⟩
    · exact Eventually.of_forall fun _ => by simp [D, CavityWall.normal]
    · exact Eventually.of_forall fun _ => by simp [D, CavityWall.normal]

private theorem cavity_homogeneous_mixed_unique {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {w : FlowSpace 2 → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure (rectangularCavity L H : Set (FlowSpace 2))))
    (hΔ : EqOn (Δ w) (0 : FlowSpace 2 → ℝ) (rectangularCavity L H : Set (FlowSpace 2)))
    (hl : w =ᵐ[CavityWall.left.arclength L H] 0)
    (hr : w =ᵐ[CavityWall.right.arclength L H] 0)
    {D : FlowSpace 2 → FlowSpace 2 →L[ℝ] ℝ}
    (hDc : ContinuousOn D (closure (rectangularCavity L H : Set (FlowSpace 2))))
    (hDe : EqOn D (fderiv ℝ w) (rectangularCavity L H : Set (FlowSpace 2)))
    (hb : ∀ᵐ x ∂CavityWall.bottom.arclength L H, D x CavityWall.bottom.normal = 0)
    (ht : ∀ᵐ x ∂CavityWall.top.arclength L H, D x CavityWall.top.normal = 0) :
    EqOn w 0 (closure (rectangularCavity L H : Set (FlowSpace 2))) := by
  let Ω := rectangularCavity L H
  let B := rectangularCavityBoundaryData hL hH
  have hreg := hw.contDiffOnClosure Ω.isOpen
  have hgreen := B.integral_laplacian_mul_add_eq hreg hDc hDe hw.continuousOn
    (hreg.of_le (by norm_num))
  have hLap : ∫ x in (Ω : Set (FlowSpace 2)), Δ w x * w x = 0 := by
    calc
      _ = ∫ x in (Ω : Set (FlowSpace 2)), (0 : ℝ) :=
        setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => by
          rw [hΔ hx, Pi.zero_apply, zero_mul]
      _ = _ := integral_zero _ _
  have hBW : (fun x => D x (B.ν x) * w x) =ᵐ[B.σ] 0 := by
    change ∀ᵐ x ∂rectangularCavityArclength L H, D x (rectangularCavityNormal L H x) * w x = 0
    simp only [rectangularCavityArclength, ae_add_measure_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · filter_upwards [hl] with x hx
      simp [hx]
    · filter_upwards [hr] with x hx
      simp [hx]
    · filter_upwards [hb, CavityWall.bottom.ae_mem_face L H] with x hx hw'
      rw [rectangularCavityNormal_eq_wall hL hH _ hw', hx, zero_mul]
    · filter_upwards [ht, CavityWall.top.ae_mem_face L H] with x hx hw'
      rw [rectangularCavityNormal_eq_wall hL hH _ hw', hx, zero_mul]
  rw [hLap, zero_add, integral_congr_ae hBW] at hgreen
  simp only [Pi.zero_apply, integral_zero] at hgreen
  let G := fun x => (InnerProductSpace.toDualReal (FlowSpace 2)).symm (D x)
  have hGc : ContinuousOn G (closure (Ω : Set (FlowSpace 2))) :=
    (InnerProductSpace.toDualReal (FlowSpace 2)).symm.continuous.comp_continuousOn hDc
  have hGe : EqOn G (∇ w) (Ω : Set (FlowSpace 2)) := by
    intro x hx
    change (InnerProductSpace.toDualReal (FlowSpace 2)).symm (D x) = ∇ w x
    rw [hDe hx]
    rfl
  have hI0 : IntegrableOn (fun x => ⟪G x, G x⟫_ℝ) (Ω : Set (FlowSpace 2)) :=
    B.integrableOn_of_continuousOn (hGc.inner hGc)
  have hI : IntegrableOn (fun x => ⟪∇ w x, ∇ w x⟫_ℝ) (Ω : Set (FlowSpace 2)) :=
    hI0.congr_fun (fun x hx => by dsimp only; rw [hGe hx]) Ω.isOpen.measurableSet
  have hae : (fun x => ⟪∇ w x, ∇ w x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => real_inner_self_nonneg) hI).mp hgreen
  have hgrad : (∇ w) =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))] 0 :=
    hae.mono fun x hx => inner_self_eq_zero.mp hx
  have hDgrad : EqOn (∇ w) 0 (Ω : Set (FlowSpace 2)) :=
    Measure.eqOn_open_of_ae_eq hgrad Ω.isOpen
      ((hGc.mono subset_closure).congr fun x hx => (hGe hx).symm) continuousOn_const
  have hz : EqOn (fderiv ℝ w) 0 (Ω : Set (FlowSpace 2)) := by
    intro x hx
    apply (InnerProductSpace.toDualReal (FlowSpace 2)).symm.injective
    have he := hDgrad hx
    change (InnerProductSpace.toDualReal (FlowSpace 2)).symm (fderiv ℝ w x) = 0 at he
    change (InnerProductSpace.toDualReal (FlowSpace 2)).symm (fderiv ℝ w x) =
      (InnerProductSpace.toDualReal (FlowSpace 2)).symm 0
    rwa [map_zero]
  obtain ⟨c, hc⟩ := Ω.isOpen.exists_is_const_of_fderiv_eq_zero
    (convex_rectangularCavity L H).isPreconnected
    ((hw.mono subset_closure).differentiableOn (by norm_num)) hz
  have hclosed : EqOn w (fun _ => c) (closure (Ω : Set (FlowSpace 2))) :=
    (show EqOn w (fun _ => c) (Ω : Set (FlowSpace 2)) from hc).of_subset_closure
      hw.continuousOn continuousOn_const subset_closure Subset.rfl
  have hc₀ : c = 0 := by
    by_contra hn
    have hfalse : ∀ᵐ x ∂CavityWall.left.arclength L H, False := by
      filter_upwards [hl, CavityWall.left.ae_mem_face L H] with x hx hx'
      exact hn ((hclosed (CavityWall.left.face_subset_frontier hL hH hx').1).symm.trans hx)
    have hzero : CavityWall.left.arclength L H univ = 0 := by
      simpa using ae_iff.mp hfalse
    rw [CavityWall.arclength_univ, CavityWall.length] at hzero
    exact (ENNReal.ofReal_pos.mpr hH).ne' hzero
  subst c
  exact hclosed

/-- The lateral stationary harmonic heat problem has the affine conductive
profile as its unique temperature on the closed cavity. -/
theorem cavity_lateral_conductive_unique {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {θ : FlowSpace 2 → ℝ} (hθ : IsLateralCavityConductive L H θ) :
    EqOn θ (conductiveTemperature 0 L) (closure (rectangularCavity L H : Set (FlowSpace 2))) := by
  obtain ⟨D, hDc, hDe, hDb, hDt⟩ := hθ.insulated
  let a := conductiveTemperature 0 L
  let w := fun x => θ x - a x
  let A : FlowSpace 2 →L[ℝ] ℝ := (-L⁻¹) • EuclideanSpace.proj 0
  have ha : ContDiff ℝ 2 a := by
    unfold a conductiveTemperature
    fun_prop
  have hA (x : FlowSpace 2) : fderiv ℝ a x = A := conductiveTemperature_fderiv 0 L x
  have hΔ : EqOn (Δ w) (0 : FlowSpace 2 → ℝ) (rectangularCavity L H : Set (FlowSpace 2)) := by
    intro x hx
    have hθx := (hθ.regular.mono subset_closure).contDiffAt
      ((rectangularCavity L H).isOpen.mem_nhds hx)
    change Δ (θ - a) x = 0
    rw [hθx.laplacian_sub ha.contDiffAt, hθ.harmonic hx,
      conductiveTemperature_laplacian 0 L x, sub_zero]
    rfl
  have hD : EqOn (fun x => D x - A) (fderiv ℝ w) (rectangularCavity L H : Set (FlowSpace 2)) := by
    intro x hx
    have hθx := ((hθ.regular.mono subset_closure).differentiableOn (by norm_num)).differentiableAt
      ((rectangularCavity L H).isOpen.mem_nhds hx)
    change D x - A = fderiv ℝ (θ - a) x
    rw [fderiv_sub hθx (ha.differentiable (by norm_num) x), hDe hx, hA]
  have hprofile := cavity_lateral_conductive_profile L H hL
  have hleft : w =ᵐ[CavityWall.left.arclength L H] 0 := by
    filter_upwards [hθ.hot, hprofile.hot] with x hx ht
    simp [w, a, hx, ht]
  have hright : w =ᵐ[CavityWall.right.arclength L H] 0 := by
    filter_upwards [hθ.cold, hprofile.cold] with x hx ht
    simp [w, a, hx, ht]
  have hb : ∀ᵐ x ∂CavityWall.bottom.arclength L H, (D x - A) CavityWall.bottom.normal = 0 := by
    filter_upwards [hDb] with x hx
    rw [sub_apply, hx]
    simp [A, CavityWall.normal]
  have ht : ∀ᵐ x ∂CavityWall.top.arclength L H, (D x - A) CavityWall.top.normal = 0 := by
    filter_upwards [hDt] with x hx
    rw [sub_apply, hx]
    simp [A, CavityWall.normal]
  have hw := cavity_homogeneous_mixed_unique hL hH (hθ.regular.sub ha.contDiffOn) hΔ hleft hright
    (hDc.sub continuousOn_const) hD hb ht
  exact fun x hx => sub_eq_zero.mp (hw hx)

/-- For a constant wall setpoint, the stationary lateral boundary conditions
are exactly the reference thermal boundary conditions on the physical surface. -/
theorem isLateralCavityConductive_iff_temperatureBoundary {L H τ : ℝ}
    (hL : 0 < L) (hH : 0 < H) (hτ : 0 < τ) (θ : FlowSpace 2 → ℝ) :
    IsLateralCavityConductive L H θ ↔
      ContDiffOn ℝ 2 θ (closure (rectangularCavity L H : Set (FlowSpace 2))) ∧
      EqOn (Δ θ) (0 : FlowSpace 2 → ℝ) (rectangularCavity L H : Set (FlowSpace 2)) ∧
      temperatureBoundary (rectangularCavitySurface hL hH).surface
        (CavityWall.left.face L H) (CavityWall.right.face L H)
        (CavityHeating.lateral.insulatedFaces L H) τ (fun _ => 1 / 2) (fun _ => θ) := by
  have hf (w : CavityWall) (D : FlowSpace 2 → FlowSpace 2 →L[ℝ] ℝ) :
      (∀ᵐ x ∂(rectangularCavityArclength L H).restrict (w.face L H),
        D x (rectangularCavityNormal L H x) = 0) ↔
          ∀ᵐ x ∂w.arclength L H, D x w.normal = 0 := by
    rw [rectangularCavityArclength_restrict_face hL hH]
    constructor <;> intro h
    · filter_upwards [h, w.ae_mem_face L H] with x hx hw
      rwa [rectangularCavityNormal_eq_wall hL hH w hw] at hx
    · filter_upwards [h, w.ae_mem_face L H] with x hx hw
      rwa [rectangularCavityNormal_eq_wall hL hH w hw]
  have he (w : CavityWall) :
      (rectangularCavitySurface hL hH).surface.σ.restrict (w.face L H) = w.arclength L H :=
    rectangularCavityArclength_restrict_face hL hH w
  constructor
  · intro h
    refine ⟨h.regular, h.harmonic, fun _ _ => ⟨?_, ?_, ?_⟩⟩
    · simpa only [he] using h.hot
    · simpa only [he] using h.cold
    · obtain ⟨D, hDc, hDe, hb, ht⟩ := h.insulated
      refine ⟨D, hDc, hDe, ?_⟩
      change ∀ᵐ x ∂(rectangularCavityArclength L H).restrict
        (CavityWall.bottom.face L H ∪ CavityWall.top.face L H),
        D x (rectangularCavityNormal L H x) = 0
      rw [ae_restrict_union_iff, hf, hf]
      exact ⟨hb, ht⟩
  · rintro ⟨hreg, hΔ, hT⟩
    obtain ⟨hl, hr, D, hDc, hDe, hIns⟩ := hT τ ⟨hτ, le_rfl⟩
    change (∀ᵐ x ∂(rectangularCavityArclength L H).restrict
      (CavityWall.bottom.face L H ∪ CavityWall.top.face L H),
      D x (rectangularCavityNormal L H x) = 0) at hIns
    rw [ae_restrict_union_iff, hf, hf] at hIns
    exact ⟨hreg, hΔ, by simpa only [he] using hl, by simpa only [he] using hr,
      ⟨D, hDc, hDe, hIns⟩⟩

end LateralConductiveTemperature

section WeakLateralConduction

open Chapter01 SobolevMultiIndex

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "G" => rectangularCavity L H
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "Γ" => CavityHeating.lateral.dirichletFaces L H
local notation "H₁" => SobolevEuclidean 2 1 2 G
local notation "H₂" => SobolevEuclidean 2 2 2 G
local notation "lower" => SobolevMultiIndex.toLowerOrderL ℝ
  (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)) 2 G volume
    (by decide : (1 : ℕ) ≤ 2)

/-- On the connected rectangle a vanishing gradient and a zero trace on a set
of positive wall arclength force an $H^1$ function to vanish. -/
theorem rectangularCavity_eq_zero_of_gradNorm_eq_zero
    {S : Set (FlowSpace 2)} (hS : 0 < (B).σ S) (u : H₁)
    (hgrad : gradNorm u = 0) (htrace : poissonBoundaryTrace T S u = 0) :
    u = 0 := by
  obtain ⟨D, hD, _, hcoord, -⟩ := exists_hasWeakFDerivOn_fn u
  have hz (i : Fin 2) : weakDeriv u (MultiIndexLE.single i) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm ((norm_weakDeriv_single_le_gradNorm u i).trans (le_of_eq hgrad))
      (norm_nonneg _)
  have hc0 (i : Fin 2) :
      (fun x => D x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) =ᵐ[
        volume.restrict (G : Set (FlowSpace 2))] (0 : FlowSpace 2 → ℝ) := by
    refine (hcoord i).trans ?_
    rw [hz i]
    exact Lp.coeFn_zero ℝ 2 _
  have hD0 : D =ᵐ[volume.restrict (G : Set (FlowSpace 2))] 0 := by
    filter_upwards [ae_all_iff.2 hc0] with x hx
    apply ContinuousLinearMap.coe_injective
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext hx
  obtain ⟨c, hc⟩ := hD.ae_eq_const_of_isPreconnected hD0
    (convex_rectangularCavity L H).isPreconnected
  have ht := (poissonBoundaryTrace_ae_eq T S u).trans (ae_mono Measure.restrict_le_self
    ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top u (fun _ => c) hc continuousOn_const))
  rw [htrace] at ht
  have hce := (Lp.coeFn_zero ℝ 2 ((B).σ.restrict S)).symm.trans ht
  have hμ : (B).σ.restrict S ≠ 0 := by
    intro h
    have := congrArg (fun m : Measure (FlowSpace 2) => m univ) h
    exact hS.ne' (by simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply]
      using this)
  let : (ae ((B).σ.restrict S)).NeBot := ae_neBot.mpr hμ
  have hcz : (0 : ℝ) = c := Filter.eventually_const.mp hce
  apply ext_of_fn_ae_eq
  rw [← hcz] at hc
  exact hc.trans fn_zero.symm

include hL hH in
private theorem cavityLateralProfile_hasSobolev :
    ∃ U : H₂, fn U =ᵐ[volume.restrict (G : Set (FlowSpace 2))]
      conductiveTemperature 0 L := by
  have hs : ContDiffOnClosure ℝ 2 (conductiveTemperature 0 L) (G : Set (FlowSpace 2)) :=
    (cavity_lateral_conductive_profile L H hL).regular.contDiffOnClosure (G).isOpen
  exact (hs.memSobolevMultiIndex_of_isBounded_of_le G (B).isBounded 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex

/-- The limiting lateral conductive profile as a physical $H^2$ field. -/
def cavityLateralProfileH2 : H₂ := (cavityLateralProfile_hasSobolev hL hH).choose

/-- The conductive field agrees almost everywhere with the affine horizontal profile. -/
theorem cavityLateralProfileH2_ae_eq :
    fn (cavityLateralProfileH2 hL hH) =ᵐ[volume.restrict (G : Set (FlowSpace 2))]
      conductiveTemperature 0 L :=
  (cavityLateralProfile_hasSobolev hL hH).choose_spec

/-- The lateral limiting datum, namely the trace of the affine profile on the
two vertical walls. -/
def cavityLateralDatum : Lp ℝ 2 ((B).σ.restrict Γ) :=
  poissonBoundaryTrace T Γ (lower (cavityLateralProfileH2 hL hH))

/-- On the left and right wall arclength measures the datum is respectively
one half and minus one half. -/
theorem cavityLateralDatum_wall_values :
    ((cavityLateralDatum hL hH : FlowSpace 2 → ℝ) =ᵐ[CavityWall.left.arclength L H]
      fun _ => 1 / 2) ∧
    ((cavityLateralDatum hL hH : FlowSpace 2 → ℝ) =ᵐ[CavityWall.right.arclength L H]
      fun _ => -(1 / 2)) := by
  let U := cavityLateralProfileH2 hL hH
  have h := cavity_lateral_conductive_profile L H hL
  have ht := (poissonBoundaryTrace_ae_eq T Γ (lower U)).trans (ae_mono Measure.restrict_le_self
    ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (lower U) _
      (cavityLateralProfileH2_ae_eq hL hH) h.regular.continuousOn))
  have hl : CavityWall.left.arclength L H ≤ (B).σ.restrict Γ := by
    rw [← rectangularCavityArclength_restrict_face hL hH CavityWall.left]
    exact Measure.restrict_mono subset_union_left le_rfl
  have hr : CavityWall.right.arclength L H ≤ (B).σ.restrict Γ := by
    rw [← rectangularCavityArclength_restrict_face hL hH CavityWall.right]
    exact Measure.restrict_mono subset_union_right le_rfl
  constructor
  · filter_upwards [ae_mono hl ht, h.hot] with x htr hv
    exact htr.trans hv
  · filter_upwards [ae_mono hr ht, h.cold] with x htr hv
    exact htr.trans hv

/-- The stationary weak lateral heat problem has the limiting Dirichlet data,
zero volume load and zero natural flux on the horizontal walls. -/
def IsWeakLateralCavityConductive (u : H₁) : Prop :=
  isWeakPoissonSolution G (poissonBoundaryTrace T Γ) (poissonBoundaryTrace T Γᶜ)
    (cavityLateralDatum hL hH) 0 0 u

/-- The affine lateral profile satisfies the weak mixed heat equation. -/
theorem cavityLateralProfile_isWeak :
    IsWeakLateralCavityConductive hL hH (lower (cavityLateralProfileH2 hL hH)) := by
  let U := cavityLateralProfileH2 hL hH
  have h := cavity_lateral_conductive_profile L H hL
  have hU := cavityLateralProfileH2_ae_eq hL hH
  have hΔ : sobolevLaplacianL G U = 0 := by
    apply Lp.ext
    filter_upwards [poissonLaplacian_ae_eq (h.regular.mono subset_closure) hU,
      Lp.coeFn_zero ℝ 2 (volume.restrict (G : Set (FlowSpace 2)))] with x hx hz
    exact hx.trans ((conductiveTemperature_laplacian 0 L x).trans hz.symm)
  let D : FlowSpace 2 →L[ℝ] ℝ := (-L⁻¹) • EuclideanSpace.proj 0
  have hN := poissonNormalTrace_ae_eq T ((h.regular.mono subset_closure).of_le (by norm_num))
    hU (D := fun _ => D) continuousOn_const
    (fun x _ => (conductiveTemperature_fderiv 0 L x).symm)
  have hm : MeasurableSet Γ :=
    (CavityWall.left.measurableSet_face L H).union (CavityWall.right.measurableSet_face L H)
  have hzero : (T).normalTrace U =ᵐ[(B).σ.restrict Γᶜ] (0 : Lp ℝ 2 ((B).σ.restrict Γᶜ)) := by
    filter_upwards [ae_mono Measure.restrict_le_self hN,
      ae_mono Measure.restrict_le_self (rectangularCavitySurface hL hH).ae_openFaces,
      ae_restrict_mem hm.compl, Lp.coeFn_zero ℝ 2 ((B).σ.restrict Γᶜ)] with x hn hx hnot hzero
    rw [hn, hzero]
    obtain ⟨wall, hx⟩ := hx
    cases wall with
    | left => exact False.elim (hnot (Or.inl hx))
    | right => exact False.elim (hnot (Or.inr hx))
    | bottom =>
      change D (rectangularCavityNormal L H x) = 0
      rw [rectangularCavityNormal_eq_wall hL hH CavityWall.bottom hx]
      simp [D, CavityWall.normal]
    | top =>
      change D (rectangularCavityNormal L H x) = 0
      rw [rectangularCavityNormal_eq_wall hL hH CavityWall.top hx]
      simp [D, CavityWall.normal]
  unfold IsWeakLateralCavityConductive
  simpa only [hΔ, neg_zero] using weakPoissonOfH2 T hm U
    (gD := cavityLateralDatum hL hH) (gN := 0) rfl hzero

/-- The weak lateral conduction problem on the physical rectangle has exactly
one $H^1$ solution, the affine horizontal conductive profile. -/
theorem cavity_lateral_conductive_weak_unique :
    ∃! u : H₁, IsWeakLateralCavityConductive hL hH u := by
  let U := lower (cavityLateralProfileH2 hL hH)
  have hU := cavityLateralProfile_isWeak hL hH
  refine ⟨U, hU, fun u hu => ?_⟩
  let w := u - U
  have huD : poissonBoundaryTrace T Γ u = cavityLateralDatum hL hH := hu.1
  have hUD : poissonBoundaryTrace T Γ U = cavityLateralDatum hL hH := hU.1
  have hw : poissonBoundaryTrace T Γ w = 0 := by
    rw [show w = u - U from rfl, map_sub, huD, hUD, sub_self]
  let v : poissonHomogeneousTraceSpace G (poissonBoundaryTrace T Γ) := ⟨w, hw⟩
  have he : Elliptic.dirichletForm G w w = 0 := by
    rw [show w = u - U from rfl]
    have h₁ := hu.2 v
    have h₂ := hU.2 v
    change Elliptic.dirichletForm G u w = _ at h₁
    change Elliptic.dirichletForm G U w = _ at h₂
    change Elliptic.dirichletForm G (u - U) w = 0
    rw [map_sub (Elliptic.dirichletForm G) u U, sub_apply, h₁, h₂, sub_self]
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at he
  have hp : 0 < (B).σ Γ :=
    (rectangularCavitySurface hL hH).wall_pos .left |>.trans_le (measure_mono subset_union_left)
  exact sub_eq_zero.mp (rectangularCavity_eq_zero_of_gradNorm_eq_zero hL hH hp w
    (by nlinarith [gradNorm_nonneg w]) hw)

end WeakLateralConduction

end ElmanSilvesterWathen.Chapter11
