/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section02

/-!
# Elman, Silvester and Wathen, Chapter 8: Navier–Stokes perturbation energy in §8.2.1

The weak energy identity uses the Chapter 10 temporal $L^2$ derivative and the Chapter 8 trilinear
form. Solenoidal cancellation, the convection estimate in spatial norms, and Poincaré's inequality
are supplied explicitly. The nondimensional equations are expressed on the normalized domain. This
material accompanies Chapter 8 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Chapter10 MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace
open scoped ElmanSilvesterWathen.Chapter08

noncomputable section
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (Ω : Opens (FlowSpace n))
variable (E : NavierStokesL4Embedding Ω)
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "c" => navierStokesConvection Ω E
local notation "m" => navierStokesLoad Ω
local notation "D" => convectionDifference Ω E
local notation "G" => fun v : StokesVelocity Ω => Real.sqrt (stokesVelocityForm Ω v v)

variable {σD : Measure (FlowSpace n)}
variable (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)

/-- The weak equations for a homogeneous-trace perturbation at a fixed time,
with convection coefficient $R$ and residual load $F$. The temporal regularity
assumption identifies the supplied $a_t$ with the spatial $L^2$ time derivative. -/
def IsNavierStokesPerturbationForLoad (embedding : NavierStokesL4Embedding Ω)
    (T : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (ν R : ℝ)
    (u e : StokesVelocity Ω) (aₜ : Fin n → StokesPressure Ω) (r : StokesPressure Ω)
    (F : StokesVelocity Ω →L[ℝ] ℝ) : Prop :=
  T e = 0 ∧ (∀ v : T.ker, navierStokesLoad Ω aₜ v +
    R * convectionDifference Ω embedding u e v + ν * stokesVelocityForm Ω e v -
    stokesPressureForm Ω r v = F v) ∧
    ∀ q : StokesPressure Ω, stokesPressureForm Ω q e = 0

/-- **Equations (8.18)–(8.20)** of [elman2014finite], in dimensional variables
with common forcing and essential boundary data. -/
abbrev IsNavierStokesPerturbation (embedding : NavierStokesL4Embedding Ω)
    (T : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (ν : ℝ) (u e : StokesVelocity Ω)
    (aₜ : Fin n → StokesPressure Ω) (r : StokesPressure Ω) : Prop :=
  IsNavierStokesPerturbationForLoad Ω embedding T ν 1 u e aₜ r 0

set_option maxHeartbeats 1200000 in
-- The two weak systems use different affine trace spaces and bundled linear loads.
/-- **Equations (8.18)–(8.21)** of [elman2014finite]. Adding the steady weak
equations to the perturbation equations recovers the unsteady slice, with the
$L^2$ acceleration moved to the right. A load difference stays on the right. -/
theorem isNavierStokesPerturbationForLoad_iff
    {w : StokesBoundaryValues σD} {ν : ℝ} {ℓ : StokesVelocity Ω →L[ℝ] ℝ}
    {u e : StokesVelocity Ω} {p r : StokesPressure Ω} (aₜ : Fin n → StokesPressure Ω) (F :
      StokesVelocity Ω →L[ℝ] ℝ)
    (hs : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p) :
    IsNavierStokesPerturbationForLoad Ω E traceD ν 1 u e aₜ r F ↔
      IsWeakNavierStokesForLoad Ω E traceD w ν (ℓ + F - m aₜ) (u + e) (p + r) := by
  have htrace : traceD u = w := hs.1
  have hm (v : traceD.ker) :
      m aₜ v + 1 * D u e v + ν * a e v - b r v = F v ↔
      ν * a (u + e) v + c (u + e) (u + e) v - b (p + r) v =
        (ℓ + F - m aₜ) v := by
    have hu := hs.2.1 v
    simp only [convectionDifference, one_mul, map_add, add_apply, sub_apply]
    constructor <;> intro hh <;> linarith only [hh, hu]
  have hd (q : StokesPressure Ω) : b q (u + e) = b q e := by
    rw [map_add, hs.2.2 q, zero_add]
  constructor
  · rintro ⟨he, hmom, hdiv⟩
    refine ⟨?_, fun v => (hm v).1 (hmom v), fun q => (hd q).trans (hdiv q)⟩
    change traceD (u + e) = w
    rw [map_add, htrace, he, add_zero]
  · intro h
    refine ⟨?_, fun v => (hm v).2 (h.2.1 v), fun q => (hd q).symm.trans (h.2.2 q)⟩
    have he : traceD (u + e) = w := h.1
    rw [map_add, htrace, add_eq_left] at he
    exact he

/-- The common-load case of the perturbation equation. -/
theorem isNavierStokesPerturbation_iff
    {w : StokesBoundaryValues σD} {ν : ℝ} {ℓ : StokesVelocity Ω →L[ℝ] ℝ}
    {u e : StokesVelocity Ω} {p r : StokesPressure Ω} (aₜ : Fin n → StokesPressure Ω)
    (hs : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p) :
    IsNavierStokesPerturbation Ω E traceD ν u e aₜ r ↔
      IsWeakNavierStokesForLoad Ω E traceD w ν (ℓ - m aₜ) (u + e) (p + r) := by
  simpa only [IsNavierStokesPerturbation, add_zero] using
    isNavierStokesPerturbationForLoad_iff Ω E traceD aₜ 0 hs

/-- $K$ in (8.27) is the squared spatial $L^2$ norm of the perturbation. -/
def perturbationEnergy (e : StokesVelocity Ω) : ℝ := ‖velocityToL2 Ω e‖ ^ 2

/-- **Equation (8.23)** of [elman2014finite]. Testing with the perturbation
eliminates the pressure by the full continuity equation. -/
theorem equation_8_23 {ν R : ℝ} {u e : StokesVelocity Ω} {aₜ : Fin n → StokesPressure Ω} {r :
    StokesPressure Ω}
    {F : StokesVelocity Ω →L[ℝ] ℝ} (h : IsNavierStokesPerturbationForLoad Ω E traceD ν R u e aₜ r F)
      :
    m aₜ e + R * D u e e + ν * a e e = F e := by
  simpa only [h.2.2 r, sub_zero] using h.2.1 ⟨e, h.1⟩

/-- **Equation (8.24)** of [elman2014finite]. The weak mass pairing is the
derivative of one half of the squared spatial perturbation norm. -/
theorem equation_8_24 {e : ℝ → StokesVelocity Ω} {aₜ : Fin n → StokesPressure Ω} {t : ℝ}
    (hderiv : ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (e s)) (aₜ i) t) :
    HasDerivAt (fun s => perturbationEnergy Ω (e s) / 2) (m aₜ (e t)) t :=
  Chapter10.kineticEnergy_derivative Ω hderiv

set_option maxHeartbeats 2500000 in
-- Expand the trilinear form on the nested Sobolev velocity spaces.
/-- The two diagonal terms vanish and the remaining term is exchanged in its
last two arguments. The cancellation hypotheses are the consequences of
divergence-free winds and zero boundary flux in the full Dirichlet setting. -/
theorem convectionDifference_self_of_solenoidal {u e : StokesVelocity Ω}
    (hbase : c u e e = 0) (hself : c e e e = 0)
    (hskew : c e u e = -c e e u) :
    D u e e = -c e e u := by
  calc
    D u e e = c e e e + c e u e + c u e e := equation_8_21 Ω E u e e
    _ = -c e e u := by rw [hbase, hself, hskew, zero_add, add_zero]

/-- The weak perturbation energy identity with a separate residual load.
Cancellation concerns only the convective terms. -/
theorem perturbationEnergy_derivative_forLoad
    {ν R : ℝ} {u : StokesVelocity Ω} {e : ℝ → StokesVelocity Ω} {aₜ : Fin n → StokesPressure Ω} {r :
      StokesPressure Ω}
    {F : StokesVelocity Ω →L[ℝ] ℝ} {t : ℝ}
    (h : IsNavierStokesPerturbationForLoad Ω E traceD ν R u (e t) aₜ r F)
    (hderiv : ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (e s)) (aₜ i) t)
    (hbase : c u (e t) (e t) = 0) (hself : c (e t) (e t) (e t) = 0)
    (hskew : c (e t) u (e t) = -c (e t) (e t) u) :
    HasDerivAt (fun s => perturbationEnergy Ω (e s) / 2)
      (R * c (e t) (e t) u - ν * a (e t) (e t) + F (e t)) t := by
  have he := equation_8_23 Ω E traceD h
  rw [convectionDifference_self_of_solenoidal Ω E hbase hself hskew] at he
  convert equation_8_24 Ω hderiv using 1
  linarith only [he]

/-- **Equation (8.25)** of [elman2014finite], for common physical forcing. -/
theorem equation_8_25 {ν : ℝ} {u : StokesVelocity Ω} {e : ℝ → StokesVelocity Ω} {aₜ :
    Fin n → StokesPressure Ω}
    {r : StokesPressure Ω} {t : ℝ} (h : IsNavierStokesPerturbation Ω E traceD ν u (e t) aₜ r)
    (hderiv : ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (e s)) (aₜ i) t)
    (hbase : c u (e t) (e t) = 0) (hself : c (e t) (e t) (e t) = 0)
    (hskew : c (e t) u (e t) = -c (e t) (e t) u) :
    HasDerivAt (fun s => perturbationEnergy Ω (e s) / 2)
      (c (e t) (e t) u - ν * a (e t) (e t)) t := by
  simpa only [one_mul, zero_apply, add_zero] using
    perturbationEnergy_derivative_forLoad Ω E traceD h hderiv hbase hself hskew

/-- **Equation (8.26)** of [elman2014finite], expressed in nondimensional
variables. Diffusion has unit coefficient and convection has coefficient $R$. -/
theorem equation_8_26 {R : ℝ} {u : StokesVelocity Ω} {e : ℝ → StokesVelocity Ω} {aₜ :
    Fin n → StokesPressure Ω}
    {r : StokesPressure Ω} {t : ℝ} (h : IsNavierStokesPerturbationForLoad Ω E traceD 1 R u (e t) aₜ
      r 0)
    (hderiv : ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (e s)) (aₜ i) t)
    (hbase : c u (e t) (e t) = 0) (hself : c (e t) (e t) (e t) = 0)
    (hskew : c (e t) u (e t) = -c (e t) (e t) u) :
    HasDerivAt (fun s => perturbationEnergy Ω (e s) / 2)
      (R * c (e t) (e t) u - a (e t) (e t)) t := by
  simpa only [one_mul, zero_apply, add_zero] using
    perturbationEnergy_derivative_forLoad Ω E traceD h hderiv hbase hself hskew


private theorem perturbation_young_poincare
    {ν R U L v g C : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (hL : 0 < L)
    (hv : 0 ≤ v) (hconv : C ≤ U * v * g) (hpoincare : v ≤ L * g) :
    2 * (R * C - ν * g ^ 2) + (ν / L ^ 2 - (R * U) ^ 2 / ν) * v ^ 2 ≤ 0 := by
  let M := R * U
  have hy : 2 * M * v * g ≤ ν * g ^ 2 + (M ^ 2 / ν) * v ^ 2 := by
    apply le_of_mul_le_mul_right _ hν
    have hterm : (M ^ 2 / ν) * v ^ 2 * ν = M ^ 2 * v ^ 2 := by
      field_simp [hν.ne']
    rw [add_mul, hterm]
    nlinarith only [sq_nonneg (ν * g - M * v)]
  have hc : R * C ≤ M * v * g := by
    convert mul_le_mul_of_nonneg_left hconv hR using 1
    dsimp [M]
    ring
  have hp : (ν / L ^ 2) * v ^ 2 ≤ ν * g ^ 2 := by
    calc
      _ ≤ (ν / L ^ 2) * (L * g) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hpoincare 2) (by positivity)
      _ = _ := by field_simp [hL.ne']
  change 2 * (R * C - ν * g ^ 2) + (ν / L ^ 2 - M ^ 2 / ν) * v ^ 2 ≤ 0
  linarith only [hy, hc, hp, show (ν / L ^ 2 - M ^ 2 / ν) * v ^ 2 =
    (ν / L ^ 2) * v ^ 2 - (M ^ 2 / ν) * v ^ 2 by ring]

private theorem perturbationEnergy_hasDerivAt_of_half
    {e : ℝ → StokesVelocity Ω} {k t : ℝ}
    (h : HasDerivAt (fun s => perturbationEnergy Ω (e s) / 2) k t) :
    HasDerivAt (fun s => perturbationEnergy Ω (e s)) (2 * k) t := by
  convert h.const_mul 2 using 1
  funext s
  ring

/-- The dimensional Young–Poincaré bound with the residual energy forcing
retained. The source bound assumes a convection estimate in the spatial
$L^2$ and gradient norms and a Poincaré constant $L$. -/
theorem perturbationEnergy_differential_bound
    {ν R U L F C : ℝ} {e : ℝ → StokesVelocity Ω} {t : ℝ}
    (hν : 0 < ν) (hR : 0 ≤ R) (hL : 0 < L)
    (hconv : C ≤ U * ‖velocityToL2 Ω (e t)‖ * G (e t))
    (hpoincare : ‖velocityToL2 Ω (e t)‖ ≤ L * G (e t))
    (hd : HasDerivAt (fun s => perturbationEnergy Ω (e s) / 2)
      (R * C - ν * a (e t) (e t) + F) t) :
    HasDerivAt (fun s => perturbationEnergy Ω (e s))
        (2 * (R * C - ν * a (e t) (e t) + F)) t ∧
      2 * (R * C - ν * a (e t) (e t) + F) +
        (ν / L ^ 2 - (R * U) ^ 2 / ν) * perturbationEnergy Ω (e t) ≤ 2 * F := by
  refine ⟨perturbationEnergy_hasDerivAt_of_half Ω hd, ?_⟩
  have hsq : G (e t) ^ 2 = a (e t) (e t) :=
    Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω (e t))
  have h := perturbation_young_poincare hν hR hL (norm_nonneg _) hconv hpoincare
  rw [hsq] at h
  unfold perturbationEnergy
  linarith only [h]

/-- **Equation (8.27)** of [elman2014finite]. On the normalized domain,
the unit amplitude bound and normalized Poincaré inequality give decay
coefficient $1-R^2$. The estimate includes $R=0$. -/
theorem equation_8_27 {R C : ℝ} {e : ℝ → StokesVelocity Ω} {t : ℝ}
    (hR : 0 ≤ R)
    (hconv : C ≤ ‖velocityToL2 Ω (e t)‖ * G (e t))
    (hpoincare : ‖velocityToL2 Ω (e t)‖ ≤ G (e t))
    (hd : HasDerivAt (fun s => perturbationEnergy Ω (e s) / 2) (R * C - a (e t) (e t)) t) :
    HasDerivAt (fun s => perturbationEnergy Ω (e s)) (2 * (R * C - a (e t) (e t))) t ∧
      2 * (R * C - a (e t) (e t)) + (1 - R ^ 2) * perturbationEnergy Ω (e t) ≤ 0 := by
  have hh := perturbationEnergy_differential_bound Ω (ν := 1) (L := 1) (U := 1) (F := 0)
    zero_lt_one hR zero_lt_one (by simpa only [one_mul] using hconv)
    (by simpa only [one_mul] using hpoincare) (by simpa only [one_mul, add_zero] using hd)
  simpa only [one_mul, mul_one, one_pow, div_one, add_zero, mul_zero] using hh

/-- **Equation (8.28)** of [elman2014finite]. Applying the integrating factor
to the normalized weak perturbation rate gives the energy bound over any
closed time interval starting at zero. The rate is positive for $0 \le R < 1$. -/
theorem equation_8_28 {R t : ℝ} {e : ℝ → StokesVelocity Ω} {C : ℝ → ℝ}
    (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hcont : ContinuousOn (fun s => velocityToL2 Ω (e s)) (Icc 0 t))
    (hconv : ∀ s ∈ Ioo 0 t, C s ≤ ‖velocityToL2 Ω (e s)‖ * G (e s))
    (hpoincare : ∀ s ∈ Ioo 0 t, ‖velocityToL2 Ω (e s)‖ ≤ G (e s))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun z => perturbationEnergy Ω (e z) / 2)
      (R * C s - a (e s) (e s)) s) :
    perturbationEnergy Ω (e t) ≤ perturbationEnergy Ω (e 0) * Real.exp (-(1 - R ^ 2) * t) := by
  have h (s : ℝ) (hs : s ∈ Ioo 0 t) :=
    equation_8_27 Ω hR (hconv s hs) (hpoincare s hs) (hd s hs)
  exact equation_10_18 (energy := fun s => perturbationEnergy Ω (e s)) ht (hcont.norm.pow 2) (fun s
    hs => (h s hs).1)
    (fun s hs => (h s hs).2)

set_option maxHeartbeats 1000000 in
-- This lifts the full weak momentum and continuity equations to an interval estimate.
/-- The small-Reynolds bound for weak perturbations with unit normalized
coefficients and common data. Only spatial $L^2$ time regularity is used. -/
theorem weakNavierStokes_perturbation_decay {R t : ℝ}
    {u e : ℝ → StokesVelocity Ω} {aₜ : ℝ → Fin n → StokesPressure Ω} {r : ℝ → StokesPressure Ω}
    (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hcont : ContinuousOn (fun s => velocityToL2 Ω (e s)) (Icc 0 t))
    (hweak : ∀ s ∈ Ioo 0 t,
      IsNavierStokesPerturbationForLoad Ω E traceD 1 R (u s) (e s) (aₜ s) (r s) 0)
    (hderiv : ∀ s ∈ Ioo 0 t, ∀ i,
      HasDerivAt (fun z => velocityL2Component Ω i (e z)) (aₜ s i) s)
    (hbase : ∀ s ∈ Ioo 0 t, c (u s) (e s) (e s) = 0)
    (hself : ∀ s ∈ Ioo 0 t, c (e s) (e s) (e s) = 0)
    (hskew : ∀ s ∈ Ioo 0 t, c (e s) (u s) (e s) = -c (e s) (e s) (u s))
    (hconv : ∀ s ∈ Ioo 0 t, c (e s) (e s) (u s) ≤ ‖velocityToL2 Ω (e s)‖ * G (e s))
    (hpoincare : ∀ s ∈ Ioo 0 t, ‖velocityToL2 Ω (e s)‖ ≤ G (e s)) :
    perturbationEnergy Ω (e t) ≤ perturbationEnergy Ω (e 0) * Real.exp (-(1 - R ^ 2) * t) := by
  exact equation_8_28 Ω ht hR hcont hconv hpoincare fun s hs =>
    equation_8_26 Ω E traceD (hweak s hs) (hderiv s hs) (hbase s hs) (hself s hs) (hskew s hs)


/-- The dimensional counterpart of (8.28). The rate is the viscous time
scale times $1-R^2$, using the actual convection amplitude bound $U$ and
Poincaré constant $L$. -/
theorem perturbationEnergy_dimensional_decay {ν U L t : ℝ}
    {e : ℝ → StokesVelocity Ω} {C : ℝ → ℝ}
    (hν : 0 < ν) (hL : 0 < L) (ht : 0 ≤ t)
    (hcont : ContinuousOn (fun s => velocityToL2 Ω (e s)) (Icc 0 t))
    (hconv : ∀ s ∈ Ioo 0 t, C s ≤ U * ‖velocityToL2 Ω (e s)‖ * G (e s))
    (hpoincare : ∀ s ∈ Ioo 0 t, ‖velocityToL2 Ω (e s)‖ ≤ L * G (e s))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun z => perturbationEnergy Ω (e z) / 2)
      (C s - ν * a (e s) (e s)) s) :
    perturbationEnergy Ω (e t) ≤ perturbationEnergy Ω (e 0) *
      Real.exp (-((ν / L ^ 2) * (1 - (reynoldsNumber U L ν) ^ 2)) * t) := by
  have h (s : ℝ) (hs : s ∈ Ioo 0 t) :=
    perturbationEnergy_differential_bound Ω hν (R := 1) (F := 0) zero_le_one hL
      (hconv s hs) (hpoincare s hs) (by simpa only [one_mul, add_zero] using hd s hs)
  have hr : (ν / L ^ 2) * (1 - (reynoldsNumber U L ν) ^ 2) = ν / L ^ 2 - U ^ 2 / ν := by
    unfold reynoldsNumber
    field_simp [hν.ne', hL.ne']
  rw [hr]
  exact equation_10_18 (energy := fun s => perturbationEnergy Ω (e s)) ht (hcont.norm.pow 2) (fun s
    hs => (h s hs).1)
    (fun s hs => by simpa only [one_mul, add_zero, mul_zero] using (h s hs).2)

/-- A velocity is determined by its spatial $L^2$ class. -/
theorem velocityToL2_injective : Function.Injective (velocityToL2 Ω) := by
  intro u w h
  apply PiLp.ext
  intro i
  apply SobolevMultiIndex.fnL_injective
  exact congrArg (fun v : VelocityL2 Ω => v i) h

/-- A zero energy difference implies equality of the Sobolev velocities. -/
theorem perturbationEnergy_eq_zero_iff (v : StokesVelocity Ω) : perturbationEnergy Ω v = 0 ↔
    v = 0 := by
  rw [perturbationEnergy, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), norm_eq_zero, ← map_zero
    (velocityToL2 Ω), (velocityToL2_injective Ω).eq_iff]

/-- Equal initial velocities force a common-data perturbation to vanish.
The normalized comparison uses the same bounded-base-flow and Poincaré
hypotheses as the decay estimate. -/
theorem weakNavierStokes_perturbation_zero_of_initial
    {R t : ℝ} {u e : ℝ → StokesVelocity Ω} {aₜ : ℝ → Fin n → StokesPressure Ω} {r : ℝ →
      StokesPressure Ω}
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hinit : velocityToL2 Ω (e 0) = 0)
    (hcont : ContinuousOn (fun s => velocityToL2 Ω (e s)) (Icc 0 t))
    (hweak : ∀ s ∈ Ioo 0 t,
      IsNavierStokesPerturbationForLoad Ω E traceD 1 R (u s) (e s) (aₜ s) (r s) 0)
    (hderiv : ∀ s ∈ Ioo 0 t, ∀ i,
      HasDerivAt (fun z => velocityL2Component Ω i (e z)) (aₜ s i) s)
    (hbase : ∀ s ∈ Ioo 0 t, c (u s) (e s) (e s) = 0)
    (hself : ∀ s ∈ Ioo 0 t, c (e s) (e s) (e s) = 0)
    (hskew : ∀ s ∈ Ioo 0 t, c (e s) (u s) (e s) = -c (e s) (e s) (u s))
    (hconv : ∀ s ∈ Ioo 0 t, c (e s) (e s) (u s) ≤ ‖velocityToL2 Ω (e s)‖ * G (e s))
    (hpoincare : ∀ s ∈ Ioo 0 t, ‖velocityToL2 Ω (e s)‖ ≤ G (e s)) :
    e t = 0 := by
  apply (perturbationEnergy_eq_zero_iff Ω _).1
  have h := weakNavierStokes_perturbation_decay Ω E traceD ht hR hcont hweak hderiv
    hbase hself hskew hconv hpoincare
  have hz : perturbationEnergy Ω (e 0) = 0 := by simp [perturbationEnergy, hinit]
  rw [hz, zero_mul] at h
  exact le_antisymm h (sq_nonneg _)

/-- Once the velocity and acceleration differences vanish, the continuous
inf–sup condition makes the pressure difference zero in its gauge. -/
theorem weakNavierStokes_perturbation_pressure_zero {Q : Submodule ℝ (StokesPressure Ω)} {γ ν R : ℝ}
    {u : StokesVelocity Ω} {r : Q} (hinf : continuousStokesInfSup Ω traceD Q γ)
    (h : IsNavierStokesPerturbationForLoad Ω E traceD ν R u 0 0 r 0) : r = 0 := by
  by_contra hr
  have hz (v : traceD.ker) : b r v = 0 := by
    have hm := h.2.1 v
    have hload : m (0 : Fin n → StokesPressure Ω) v = 0 := by
      simp [navierStokesLoad, Elliptic.load_apply_inner]
    simpa only [hload, convectionDifference, add_zero, sub_self, mul_zero, map_zero,
      zero_apply, zero_add, zero_sub, neg_eq_zero] using hm
  have hh := hinf.2 r hr
  simp only [hz, abs_zero, zero_div, ciSup_const] at hh
  exact (not_le_of_gt hinf.1) hh


set_option maxHeartbeats 1700000 in
-- Apply the smooth-representative identification to each of the three terms.
/-- For smooth divergence-free base and perturbation representatives, zero
perturbation trace on the whole boundary gives all three weak cancellations.
The base velocity may have nonzero essential data. -/
theorem perturbationConvection_cancel_of_smooth_fullTrace (B : BoundaryData Ω)
    {u e : StokesVelocity Ω} {U W : FlowSpace n → FlowSpace n}
    (hu : ContDiff ℝ 1 U) (he : ContDiff ℝ 1 W)
    (hU : ∀ i, SobolevMultiIndex.fn (u i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => U x i)
    (hW : ∀ i, SobolevMultiIndex.fn (e i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => W x i)
    (hdivU : ∀ x ∈ (Ω : Set (FlowSpace n)), EuclideanSpace.div U x = 0)
    (hdivW : ∀ x ∈ (Ω : Set (FlowSpace n)), EuclideanSpace.div W x = 0)
    (htrace : ∀ᵐ x ∂B.σ, W x = 0) :
    c u e e = 0 ∧ c e e e = 0 ∧ c e u e = -c e e u := by
  have hbase := classicalConvection_skew Ω B hu he he hdivU
    (htrace.mono fun _ h => Or.inr (Or.inl h))
  have hself := classicalConvection_skew Ω B he he he hdivW
    (htrace.mono fun _ h => Or.inr (Or.inl h))
  have hcross := classicalConvection_skew Ω B he hu he hdivW
    (htrace.mono fun _ h => Or.inr (Or.inr h))
  rw [navierStokesConvection_eq_classical Ω B E hu he he hU hW hW,
    navierStokesConvection_eq_classical Ω B E he he he hW hW hW,
    navierStokesConvection_eq_classical Ω B E he hu he hW hU hW,
    navierStokesConvection_eq_classical Ω B E he he hu hW hW hU]
  exact ⟨by linarith only [hbase], by linarith only [hself], hcross⟩

set_option maxHeartbeats 1000000 in
-- Use the product Sobolev coercivity estimate and the operator norm of the mass embedding.
/-- On a bounded domain, the componentwise $H^1_0$ hypothesis supplies a
physical Poincaré constant on the homogeneous trace space. -/
theorem perturbation_poincare_of_zeroTraceComponents
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    {σ : Measure (FlowSpace (d + 1))}
    (T : StokesVelocity O →L[ℝ] StokesBoundaryValues σ)
    (hO : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (hT : ∀ v : T.ker, ∀ i, (v : StokesVelocity O) i ∈ SobolevEuclideanZero (d + 1) 1 2 O) :
    ∃ L > 0, ∀ v : T.ker, ‖velocityToL2 O v‖ ≤
      L * Real.sqrt (stokesVelocityForm O v v) := by
  obtain ⟨α, hα, hc⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hO T.ker hT
  let N := ‖velocityToL2 O‖ + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hroot : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  refine ⟨N / Real.sqrt α, div_pos hN hroot, fun v => ?_⟩
  have hgrad := Real.sqrt_le_sqrt (hc v)
  rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _)] at hgrad
  calc
    ‖velocityToL2 O v‖ ≤ ‖velocityToL2 O‖ * ‖(v : StokesVelocity O)‖ :=
      (velocityToL2 O).le_opNorm _
    _ ≤ N * ‖v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hroot]
      calc
        _ = N * (Real.sqrt α * ‖v‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hgrad hN.le

set_option maxHeartbeats 1000000 in
-- The load is a sum of real inner products composed with component maps.
private theorem perturbationLoad_add (x y : Fin n → StokesPressure Ω) : m (x + y) = m x + m y := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
    Pi.add_apply, Elliptic.load_apply_inner, inner_add_left, Finset.sum_add_distrib, add_apply]

/-- A time-dependent solenoidal lift leaves homogeneous trace and contributes
its acceleration, diffusion and self-convection to the residual load. -/
def navierStokesLiftResidual (ν : ℝ) (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (l : StokesVelocity Ω) (aₗ :
    Fin n → StokesPressure Ω) :
    StokesVelocity Ω →L[ℝ] ℝ :=
  ℓ - m aₗ - ν • a l - c l l

set_option maxHeartbeats 2500000 in
-- Relate the forced perturbation system to the spatial slice with effective acceleration load.
/-- Subtracting a solenoidal lift produces the forced perturbation equations.
The supplied acceleration splits into the lift and homogeneous derivatives. -/
theorem weakNavierStokes_lift_iff {ν : ℝ} {w : StokesBoundaryValues σD}
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (l e : StokesVelocity Ω) (aₗ aₑ : Fin n →
      StokesPressure Ω) (p :
      StokesPressure Ω)
    (hw : traceD l = w) (hdiv : stokesDivergence Ω l = 0) :
    IsWeakNavierStokesForLoad Ω E traceD w ν (ℓ - m (aₗ + aₑ)) (l + e) p ↔
      IsNavierStokesPerturbationForLoad Ω E traceD ν 1 l e aₑ p
        (navierStokesLiftResidual Ω E ν ℓ l aₗ) := by
  let ℓₗ : StokesVelocity Ω →L[ℝ] ℝ := ν • a l + c l l
  have hbase : IsWeakNavierStokesForLoad Ω E traceD w ν ℓₗ l 0 :=
    ⟨hw, fun v => by simp [ℓₗ], (navierStokes_continuity_iff Ω l).2 hdiv⟩
  have h := isNavierStokesPerturbationForLoad_iff Ω E traceD (e := e) aₑ
    (navierStokesLiftResidual Ω E ν ℓ l aₗ) (r := p) hbase
  have hl : ℓₗ + navierStokesLiftResidual Ω E ν ℓ l aₗ - m aₑ =
      ℓ - m (aₗ + aₑ) := by
    rw [perturbationLoad_add Ω]
    dsimp [ℓₗ, navierStokesLiftResidual]
    abel
  rw [hl, zero_add] at h
  exact h.symm


set_option maxHeartbeats 2200000 in
-- Subtract the two unsteady spatial momentum equations in their bundled spaces.
/-- At each interior time, two Chapter 10 weak solutions with common data
give the homogeneous, dimensional Chapter 8 perturbation equations. -/
theorem unsteadyNavierStokes_sameData_perturbation
    {ν τ : ℝ} {g : ℝ → StokesBoundaryValues σD} {u w : ℝ → StokesVelocity Ω}
    {aᵤ aᵥ f : ℝ → Fin n → StokesPressure Ω} {p q : ℝ → StokesPressure Ω}
    (hu : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g u aᵤ f p)
    (hw : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g w aᵥ f q)
    {s : ℝ} (hs : s ∈ Ioo 0 τ) :
    IsNavierStokesPerturbation Ω E traceD ν (u s) (w s - u s) (aᵥ s - aᵤ s) (q s - p s) := by
  have htu : traceD (u s) = g s := (hu.slices s hs).1
  have htw : traceD (w s) = g s := (hw.slices s hs).1
  refine ⟨by rw [map_sub, htw, htu, sub_self], fun v => ?_, fun r => ?_⟩
  · have hmu := hu.momentum hs v
    have hmw := hw.momentum hs v
    have hm : m (aᵥ s - aᵤ s) v = m (aᵥ s) v - m (aᵤ s) v := by
      simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
        Pi.sub_apply, Elliptic.load_apply_inner, inner_sub_left, Finset.sum_sub_distrib]
    change m (aᵥ s - aᵤ s) v + 1 * D (u s) (w s - u s) v +
      ν * a (w s - u s) v - b (q s - p s) v = 0
    rw [hm, one_mul, convectionDifference,
      show u s + (w s - u s) = w s by abel]
    simp only [map_sub, sub_apply]
    linarith only [hmu, hmw]
  · rw [map_sub, (hw.slices s hs).2.2 r, (hu.slices s hs).2.2 r, sub_self]

private theorem velocityToL2_continuousOn_of_components {u : ℝ → StokesVelocity Ω} {s : Set ℝ}
    (h : ∀ i, ContinuousOn (fun t => velocityL2Component Ω i (u t)) s) :
    ContinuousOn (fun t => velocityToL2 Ω (u t)) s := by
  let toLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => StokesPressure Ω)).symm
  exact toLp.continuous.comp_continuousOn (continuousOn_pi.mpr h)

set_option maxHeartbeats 1600000 in
-- The energy comparison uses the component derivative and continuity fields of both solutions.
/-- A bounded, time-differentiable weak solution is unique in velocity among
Chapter 10 solutions with the same data. The convection and Poincaré bounds
are on the difference. Zero initial difference yields equality even before
assuming the strict Reynolds margin needed for decay of nonzero differences. -/
theorem unsteadyNavierStokes_sameData_velocity_unique
    {ν τ U L t : ℝ} {g : ℝ → StokesBoundaryValues σD} {u w : ℝ → StokesVelocity Ω}
    {aᵤ aᵥ f : ℝ → Fin n → StokesPressure Ω} {p q : ℝ → StokesPressure Ω}
    (hu : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g u aᵤ f p)
    (hw : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g w aᵥ f q)
    (ht : t ∈ Icc 0 τ) (hL : 0 < L)
    (hcancel : ∀ s ∈ Ioo 0 t, let e := w s - u s
      c (u s) e e = 0 ∧ c e e e = 0 ∧ c e (u s) e = -c e e (u s))
    (hconv : ∀ s ∈ Ioo 0 t, let e := w s - u s
      c e e (u s) ≤ U * ‖velocityToL2 Ω e‖ * G e)
    (hpoincare : ∀ s ∈ Ioo 0 t, let e := w s - u s
      ‖velocityToL2 Ω e‖ ≤ L * G e) :
    w t = u t := by
  let e := fun s => w s - u s
  have hcont := velocityToL2_continuousOn_of_components Ω (u := e) (s := Icc 0 τ) (fun i => by
    have hi := (hw.time_continuous i).sub (hu.time_continuous i)
    change ContinuousOn (fun s => velocityL2Component Ω i (w s) -
      velocityL2Component Ω i (u s)) (Icc 0 τ) at hi
    simpa only [e, map_sub] using hi)
  have hD (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun z => perturbationEnergy Ω (e z) / 2)
      (c (e s) (e s) (u s) - ν * a (e s) (e s)) s := by
    have hst : s ∈ Ioo 0 τ := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hpert := unsteadyNavierStokes_sameData_perturbation Ω E traceD hu hw hst
    obtain ⟨hb, hd, hsk⟩ := hcancel s hs
    refine equation_8_25 Ω E traceD hpert (fun i => ?_) hb hd hsk
    have hi := (hw.time_derivative s hst i).sub (hu.time_derivative s hst i)
    change HasDerivAt (fun z => velocityL2Component Ω i (w z) -
      velocityL2Component Ω i (u z)) (aᵥ s i - aᵤ s i) s at hi
    simpa only [e, map_sub, Pi.sub_apply] using hi
  have hbound := perturbationEnergy_dimensional_decay Ω hu.viscosity_pos hL ht.1
    (hcont.mono (Icc_subset_Icc_right ht.2)) hconv hpoincare hD
  have he0 : velocityToL2 Ω (e 0) = 0 := by
    apply PiLp.ext
    intro i
    change velocityL2Component Ω i (w 0 - u 0) = (0 : StokesPressure Ω)
    rw [map_sub, hw.initial i, hu.initial i, sub_self]
  rw [show perturbationEnergy Ω (e 0) = 0 by simp [perturbationEnergy, he0], zero_mul] at hbound
  exact sub_eq_zero.mp ((perturbationEnergy_eq_zero_iff Ω _).1
    (le_antisymm hbound (sq_nonneg _)))


set_option maxHeartbeats 1400000 in
-- Equality of the velocity functions near the evaluation time identifies their derivatives.
/-- At an interior time, equality of the two velocities on the time interval
also gives equality of their pressures in a gauge satisfying continuous inf–sup. -/
theorem unsteadyNavierStokes_sameData_pressure_unique
    {ν τ : ℝ} {g : ℝ → StokesBoundaryValues σD} {u w : ℝ → StokesVelocity Ω}
    {aᵤ aᵥ f : ℝ → Fin n → StokesPressure Ω} {p q : ℝ → StokesPressure Ω}
    (hu : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g u aᵤ f p)
    (hw : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g w aᵥ f q)
    {Q : Submodule ℝ (StokesPressure Ω)} {γ t : ℝ} (hinf : continuousStokesInfSup Ω traceD Q γ)
    (ht : t ∈ Ioo 0 τ) (hvel : ∀ s ∈ Ioo 0 τ, w s = u s)
    (hp : p t ∈ Q) (hq : q t ∈ Q) : q t = p t := by
  have hacc : aᵥ t = aᵤ t := by
    funext i
    apply (hw.time_derivative t ht i).unique
    apply (hu.time_derivative t ht i).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [hvel s hs]
  have hh := unsteadyNavierStokes_sameData_perturbation Ω E traceD hu hw ht
  rw [hvel t ht, sub_self, hacc, sub_self] at hh
  let r : Q := ⟨q t - p t, Q.sub_mem hq hp⟩
  have hr := weakNavierStokes_perturbation_pressure_zero Ω E traceD (r := r) hinf hh
  exact sub_eq_zero.mp (congrArg Subtype.val hr)

/-- In dimensional variables the viscous-time decay rate is positive whenever
the nonnegative Reynolds number is below one. -/
theorem perturbationEnergy_reynolds_rate_pos {ν U L : ℝ}
    (hν : 0 < ν) (hU : 0 ≤ U) (hL : 0 < L) (hR : reynoldsNumber U L ν < 1) :
    0 < (ν / L ^ 2) * (1 - (reynoldsNumber U L ν) ^ 2) := by
  have hn : 0 ≤ reynoldsNumber U L ν := by unfold reynoldsNumber; positivity
  have hsq : (reynoldsNumber U L ν) ^ 2 < 1 := by
    have hplus : 0 < reynoldsNumber U L ν + 1 := by positivity
    nlinarith only [mul_lt_mul_of_pos_right hR hplus]
  exact mul_pos (div_pos hν (sq_pos_of_pos hL)) (sub_pos.mpr hsq)

end

end ElmanSilvesterWathen.Chapter08
