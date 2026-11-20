/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-!
# Elman, Silvester and Wathen, Chapter 11 opening and §11.1

The Boussinesq model couples incompressible momentum to an advected and diffused
temperature. Gravity points downward in the dimensional model. Absorbing its
temperature-independent part into pressure leaves positive buoyancy in the
upward direction for positive dimensionless temperature.

The reference problems use no-slip walls and ramped relative temperatures on
opposite faces. The laterally heated examples use the left wall as the hot wall.
The physical initial temperature is the reference temperature. The motionless
conductive solution uses the limiting vertical wall values.

## Not formalized

* Construction of the cavity trace families and their compatibility with arclength.
* Stability, critical Rayleigh numbers, and the observed steady and periodic branches.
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

def CavityHeating.hotWall : CavityHeating → CavityWall
  | .vertical => .bottom
  | .lateral => .left

def CavityHeating.coldWall : CavityHeating → CavityWall
  | .vertical => .top
  | .lateral => .right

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

/-- **Example 11.1.2** of [elman2014finite]. A wide, laterally heated cavity, in the reported benchmark coordinates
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

end ElmanSilvesterWathen.Chapter11
