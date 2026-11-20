/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-!
# Elman, Silvester and Wathen, Section 10.2: Temporal discretization

The split stages are relations between strong velocity and pressure fields,
with the specified essential data at each stage. The midpoint and endpoint
formulations below use the same convention for the pressure gradient and wind.
The scalar heat calculation includes the temporal derivative of the boundary
lift in the source and uses that corrected source in the energy estimates.
-/

namespace ElmanSilvesterWathen.Chapter10

open Chapter03 Chapter08 Matrix MeasureTheory Set VectorField TopologicalSpace
open scoped Gradient Laplacian InnerProductSpace

section RampedHeat

variable {n : ℕ}
local notation "V" => FlowSpace n

/-- The homogeneous perturbation of the lifted scalar field in §10.2.1. -/
noncomputable def rampedLift (u : ℝ → V → ℝ) (g : V → ℝ) : ℝ → V → ℝ :=
  fun t => u t - boundaryRamp 5 t • g

/-- Subtracting the ramped lift makes the essential boundary data homogeneous. -/
theorem rampedLift_eq_zero_of_trace {Γ : Set V} (u : ℝ → V → ℝ) (g : V → ℝ)
    (t : ℝ) (hu : EqOn (u t) (boundaryRamp 5 t • g) Γ) :
    EqOn (rampedLift u g t) 0 Γ := by
  intro x hx
  exact sub_eq_zero.mpr (hu hx)

/-- The corrected load in (10.13) includes the negative time derivative
of the ramped lift. The printed load corresponds to stationary lifting or
a compensating source in the original equation. -/
noncomputable def rampedLiftSource (ε : ℝ) (w : V → V) (g : V → ℝ) (t : ℝ) (x : V) : ℝ :=
  boundaryRamp 5 t * (ε * Δ g x - transportDeriv w g x) -
    (5 * Real.exp (-5 * t)) * g x

/-- **Equation (10.13)** of [elman2014finite], with the time derivative of
the lift included. At each interior point the perturbation satisfies the
forced scalar equation with the corrected load. -/
theorem equation_10_13 {I : Set ℝ} {ε t a : ℝ} {x : V}
    (w : V → V) (u : ℝ → V → ℝ) (g : V → ℝ)
    (hu : ContDiffAt ℝ 2 (u t) x) (hg : ContDiffAt ℝ 2 g x)
    (ht : HasDerivWithinAt (fun s => u s x) a I t)
    (hm : a - ε * Δ (u t) x + transportDeriv w (u t) x = 0) :
    let aLift := a - (5 * Real.exp (-5 * t)) * g x
    HasDerivWithinAt (fun s => rampedLift u g s x) aLift I t ∧
      aLift - ε * Δ (rampedLift u g t) x + transportDeriv w (rampedLift u g t) x =
        rampedLiftSource ε w g t x := by
  intro aLift
  have hgt : ContDiffAt ℝ 2 (boundaryRamp 5 t • g) x := by
    change ContDiffAt ℝ 2 (fun y => boundaryRamp 5 t • g y) x
    exact hg.const_smul _
  have hdu := hu.differentiableAt (by decide)
  have hdg := hg.differentiableAt (by decide)
  have hdt := hgt.differentiableAt (by decide)
  constructor
  · exact ht.sub (((hasDerivAt_boundaryRamp 5 t).mul_const (g x)).hasDerivWithinAt)
  · rw [rampedLift, hu.laplacian_sub hgt, InnerProductSpace.laplacian_smul _ hg]
    have htransport :
        transportDeriv w (u t - boundaryRamp 5 t • g) x =
          transportDeriv w (u t) x - boundaryRamp 5 t * transportDeriv w g x := by
      have hgderiv : fderiv ℝ (boundaryRamp 5 t • g) x =
          boundaryRamp 5 t • fderiv ℝ g x :=
        (hdg.hasFDerivAt.const_smul (boundaryRamp 5 t)).fderiv
      rw [transportDeriv, fderiv_sub hdu hdt, hgderiv]
      rfl
    rw [htransport, rampedLiftSource, smul_eq_mul]
    dsimp only [aLift]
    linear_combination hm

/-- The scalar transient reference problem has the lifted strong equation
at every interior time and position where the spatial lift is twice differentiable. -/
theorem equation_10_5_lifted {Ω : Opens V} {τ ε : ℝ} {w : V → V}
    {u a : ℝ → V → ℝ} (h : equation_10_5 (Ω : Set V) τ ε w u a)
    (g : V → ℝ) (hg : ContDiffOn ℝ 2 g (Ω : Set V))
    {t : ℝ} (ht : t ∈ Ioc 0 τ) {x : V} (hx : x ∈ Ω) :
    let alift := a t x - (5 * Real.exp (-5 * t)) * g x
    HasDerivWithinAt (fun s => rampedLift u g s x) alift (Icc 0 τ) t ∧
      alift - ε * Δ (rampedLift u g t) x + transportDeriv w (rampedLift u g t) x =
        rampedLiftSource ε w g t x := by
  obtain ⟨_, _, _, _, _, hEq⟩ := h
  obtain ⟨hu, htime⟩ := hEq t ht
  have hΩ := Ω.isOpen.mem_nhds hx
  exact equation_10_13 w u g (hu.contDiffAt hΩ) (hg.contDiffAt hΩ)
    (htime x hx).1 (htime x hx).2

set_option maxHeartbeats 800000 in
-- Green's identity compares the two Sobolev orders and the volume inclusion.
open Chapter01 Chapter06 SobolevMultiIndex in
/-- **Equation (10.14)** of [elman2014finite]. Green's identity gives the
weak lifted equation when the homogeneous natural data cancel the full
normal-trace pairing on zero-Dirichlet test functions. -/
theorem equation_10_14 {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (ΓD : Set V) (ε : ℝ) (w : Lp V ⊤ (volume.restrict (Ω : Set V)))
    (f a : poissonL2 Ω) (U : SobolevEuclidean n 2 2 Ω)
    {u : V → ℝ} (hu : ContDiffOn ℝ 2 u (Ω : Set V))
    (hU : fn U =ᵐ[volume.restrict (Ω : Set V)] u)
    (hf : ((f - a : poissonL2 Ω) : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)]
      convectionDiffusionOperator ε (fun x => w x) u)
    (hN : ∀ v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace T ΓD),
      ⟪(T.memLp_normalTrace U).toLp (T.normalTrace U),
        T.traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ = 0) :
    let U₁ := toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 Ω volume
      (by decide : (1 : ℕ) ≤ 2) U
    ∀ v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace T ΓD),
      Elliptic.load Ω a v + convectionDiffusionForm Ω ε w U₁ v = Elliptic.load Ω f v := by
  intro U₁ v
  have h := convectionDiffusionForm_eq_load_of_classical T ε w (f - a) U v hu hU hf
  change convectionDiffusionForm Ω ε w U₁ v =
    convectionDiffusionLoad Ω ε (T.traceL 2 ENNReal.ofNat_ne_top) (f - a)
      ((T.memLp_normalTrace U).toLp (T.normalTrace U)) v at h
  rw [convectionDiffusionLoad_apply, hN v, mul_zero, add_zero, inner_sub_left] at h
  exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp h)

open Chapter01 Chapter06 SobolevMultiIndex in
/-- **Equation (10.15)** of [elman2014finite]. Test the scalar weak equation
by the zero-trace lifted field and use the convective boundary flux identity. -/
theorem equation_10_15 {Ω : Opens V} {σD : Measure V}
    (traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD)
    (ε : ℝ) (w : Lp V ⊤ (volume.restrict (Ω : Set V)))
    (u : ℝ → SobolevEuclidean n 1 2 Ω) (a f : poissonL2 Ω) (t flux : ℝ)
    (ht : traceD (u t) = 0)
    (hderiv : HasDerivAt (fun s => poissonVolumeValue (u s)) a t)
    (hweak : ∀ v : poissonHomogeneousTraceSpace Ω traceD,
      Elliptic.load Ω a v + convectionDiffusionForm Ω ε w (u t) v = Elliptic.load Ω f v)
    (hflux : convectionForm Ω w (u t) (u t) = flux) :
    HasDerivAt (fun s => ‖poissonVolumeValue (u s)‖ ^ 2 / 2)
      (Elliptic.load Ω f (u t) - ε * (gradNorm (u t)) ^ 2 - flux) t := by
  have hm := hweak ⟨u t, ht⟩
  change Elliptic.load Ω a (u t) + convectionDiffusionForm Ω ε w (u t) (u t) =
    Elliptic.load Ω f (u t) at hm
  rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq, hflux] at hm
  have hrate : 2 * ⟪poissonVolumeValue (u t), a⟫_ℝ / 2 =
      Elliptic.load Ω f (u t) - ε * (gradNorm (u t)) ^ 2 - flux := by
    rw [real_inner_comm]
    change 2 * Elliptic.load Ω a (u t) / 2 = _
    linarith
  simpa only [hrate] using hderiv.norm_sq.div_const 2

/-- **Equation (10.16)** of [elman2014finite]. A Poincaré bound and
nonnegative outflow flux give a dissipative differential inequality
with the squared norm of the corrected forcing. -/
theorem equation_10_16 {ε L energyRate velNorm gradNorm loadNorm flux : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (hv : 0 ≤ velNorm) (hp : velNorm ≤ L * gradNorm)
    (hflux : 0 ≤ flux)
    (hbalance : energyRate + ε * gradNorm ^ 2 + flux ≤ loadNorm * velNorm) :
    energyRate + (ε / L ^ 2) * (velNorm ^ 2 / 2) ≤
      L ^ 2 / (2 * ε) * loadNorm ^ 2 := by
  have hdiff : (ε / L ^ 2) * velNorm ^ 2 ≤ ε * gradNorm ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hL)]
    simpa only [mul_pow, mul_left_comm, mul_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hp 2) hε.le)
  have hyoung : loadNorm * velNorm ≤
      (ε / L ^ 2) * (velNorm ^ 2 / 2) + L ^ 2 / (2 * ε) * loadNorm ^ 2 := by
    have hd : 0 < 2 * ε * L ^ 2 := by positivity
    apply (mul_le_mul_iff_right₀ hd).mp
    field_simp
    nlinarith [sq_nonneg (ε * velNorm - L ^ 2 * loadNorm)]
  have he : (ε / L ^ 2) * velNorm ^ 2 = 2 * ((ε / L ^ 2) * (velNorm ^ 2 / 2)) := by ring
  rw [he] at hdiff
  linarith only [hdiff, hbalance, hflux, hyoung]

/-- **Equation (10.17)** of [elman2014finite]. Integration of the
differential inequality bounds the final energy and the accumulated dissipation. -/
theorem equation_10_17 {energy deriv loadSq : ℝ → ℝ} {a c t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn energy (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt energy (deriv s) s)
    (hE : IntervalIntegrable energy volume 0 t)
    (hd : IntervalIntegrable deriv volume 0 t)
    (hF : IntervalIntegrable loadSq volume 0 t)
    (hinequality : ∀ s ∈ Ioo 0 t, deriv s + a * energy s ≤ c * loadSq s) :
    energy t + a * (∫ s in (0 : ℝ)..t, energy s) ≤
      energy 0 + c * (∫ s in (0 : ℝ)..t, loadSq s) := by
  have hI := intervalIntegral.integral_mono_on_of_le_Ioo ht
    (hd.add (hE.const_mul a)) (hF.const_mul c) hinequality
  rw [intervalIntegral.integral_add hd (hE.const_mul a), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hd] at hI
  linarith

/-- The printed bound in (10.17) follows in the auxiliary case with only
a ramped stationary forcing, since the ramp has modulus at most one. -/
theorem equation_10_17_boundaryRamp_bound {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, boundaryRamp β s ^ 2) ≤ t := by
  have hcont : Continuous (fun s => boundaryRamp β s ^ 2) := by
    exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht (hcont.intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable 0 t) (g := fun _ => (1 : ℝ)) (fun s hs => by
      have hR := boundaryRamp_mem_Ico hβ hs.1
      exact pow_le_one₀ hR.1 hR.2.le)
  simpa using hi

/-- **Equation (10.18)** of [elman2014finite]. The energy of an unforced
homogeneous perturbation decays exponentially at the coercivity rate. -/
theorem equation_10_18 {energy deriv : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn energy (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt energy (deriv s) s)
    (hinequality : ∀ s ∈ Ioo 0 t, deriv s + a * energy s ≤ 0) :
    energy t ≤ energy 0 * Real.exp (-a * t) := by
  have hc : ContinuousOn (fun s => Real.exp (a * s) * energy s) (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hcont
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun z => Real.exp (a * z) * energy z)
        (Real.exp (a * s) * (deriv s + a * energy s)) s := by
    convert (((hasDerivAt_id s).const_mul a).exp.mul (hderiv s hs)) using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have hAnti : AntitoneOn (fun s => Real.exp (a * s) * energy s) (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hc
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hinequality s hs)
  have hb : Real.exp (a * t) * energy t ≤ Real.exp (a * 0) * energy 0 :=
    hAnti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  rw [mul_zero, Real.exp_zero, one_mul, mul_comm (Real.exp (a * t))] at hb
  rw [← le_div_iff₀ (Real.exp_pos (a * t))] at hb
  simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using hb

end RampedHeat

section TimeInterpolation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The two endpoint values combined at a fractional time step. -/
def thetaInterpolant (θ : ℝ) (old next : V) : V :=
  (1 - θ) • old + θ • next

@[simp] theorem thetaInterpolant_zero (old next : V) :
    thetaInterpolant 0 old next = old := by simp [thetaInterpolant]

@[simp] theorem thetaInterpolant_one (old next : V) :
    thetaInterpolant 1 old next = next := by simp [thetaInterpolant]

/-- The extrapolated wind at the new time in (10.31) of [elman2014finite]. -/
noncomputable def equation_10_31 (kold knew : ℝ) (prev old : V) : V :=
  (1 + knew / kold) • old - (knew / kold) • prev

/-- The extrapolated wind is the value of the affine interpolant of the
previous two values at the new endpoint. -/
theorem equation_10_31_eq_interpolant (kold knew : ℝ) (prev old : V) :
    equation_10_31 kold knew prev old = thetaInterpolant (1 + knew / kold) prev old := by
  have h : 1 - (1 + knew / kold) = -(knew / kold) := by ring
  rw [thetaInterpolant, h, neg_smul, equation_10_31, sub_eq_add_neg, add_comm]

/-- The velocity increment divided by the accepted step length. -/
noncomputable def trVelocityIncrement (k : ℝ) (old next : V) : V :=
  k⁻¹ • (next - old)

/-- The endpoint velocity and endpoint rate update in (10.36). -/
theorem equation_10_36 {k : ℝ} (hk : k ≠ 0) (old next aOld aNext : V)
    (hTR : next = old + (k / 2) • (aOld + aNext)) :
    next = old + k • trVelocityIncrement k old next ∧
      aNext = (2 : ℝ) • trVelocityIncrement k old next - aOld := by
  have hdelta : next - old = (k / 2) • (aOld + aNext) := by
    rw [hTR, add_sub_cancel_left]
  constructor
  · simp [trVelocityIncrement, smul_inv_smul₀ hk]
  · rw [trVelocityIncrement, hdelta, smul_smul, smul_smul,
      show (2 : ℝ) * k⁻¹ * (k / 2) = 1 by field_simp, one_smul]
    exact (add_sub_cancel_left aOld aNext).symm

/-- Variable-step AB2 uses the integral of the extrapolated affine rate. -/
noncomputable def trAb2Predictor (kold knew : ℝ) (old prevRate oldRate : V) : V :=
  let r := knew / kold
  old + knew • ((1 + r / 2) • oldRate - (r / 2) • prevRate)

/-- The local error indicator compares the trapezoidal update with its AB2 predictor. -/
noncomputable def trAb2Error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (kold knew : ℝ) (old next prevRate oldRate : E) : ℝ :=
  ‖next - trAb2Predictor kold knew old prevRate oldRate‖

/-- **Equation (10.37)** of [elman2014finite]. For positive tolerance and
positive error, the proposed step length uses the positive cubic root. -/
noncomputable def equation_10_37 (k tolerance error : ℝ) : ℝ :=
  k * (tolerance / error) ^ (1 / 3 : ℝ)

/-- The controller requests a retry exactly above the error threshold in
footnote 7 of [elman2014finite]. -/
theorem trAb2_rejection_criterion {k tolerance error : ℝ}
    (hk : 0 < k) (htol : 0 < tolerance) (herror : 0 < error) :
    equation_10_37 k tolerance error < (7 / 10) * k ↔
      (1 / (7 / 10 : ℝ)) ^ 3 * tolerance < error := by
  have hq : 0 ≤ tolerance / error := (div_pos htol herror).le
  have hc : (0 : ℝ) < 7 / 10 := by norm_num
  unfold equation_10_37
  rw [mul_comm (7 / 10 : ℝ) k, mul_lt_mul_iff_right₀ hk]
  have hpow : (tolerance / error) ^ (1 / 3 : ℝ) < 7 / 10 ↔
      tolerance / error < (7 / 10 : ℝ) ^ (3 : ℕ) := by
    constructor
    · intro h
      have h3 := pow_lt_pow_left₀ h (Real.rpow_nonneg hq _) (by decide : (3 : ℕ) ≠ 0)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hq, show (1 / 3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num,
        Real.rpow_one] at h3
    · intro h
      have hroot := Real.rpow_lt_rpow hq h (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hc.le, show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at hroot
  rw [hpow, div_lt_iff₀ herror, one_div, inv_pow, mul_comm ((7 / 10 : ℝ) ^ 3) error,
    inv_mul_eq_div, div_lt_iff₀ (pow_pos hc _)]

/-- Averaging two adjacent endpoints is the periodic averaging update
in (10.38), applied separately to time, velocity, and rate. -/
noncomputable def equation_10_38 (prev old next : V) : V × V :=
  (thetaInterpolant (1 / 2) prev old, thetaInterpolant (1 / 2) old next)

/-- Midpoint averaging removes the alternating component exactly. -/
theorem tr_averaging_kills_alternating_mode (x : V) :
    equation_10_38 x (-x) x = (0, 0) := by
  have h : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [equation_10_38, thetaInterpolant, h, smul_neg, add_neg_cancel, neg_add_cancel]

end TimeInterpolation

section StrongStages

variable {d : ℕ}
local notation "V" => FlowSpace d

/-- The first Peaceman–Rachford stage, a convection–diffusion problem
on the enclosed domain. -/
def equation_10_19 (Ω : Set V) (k θ α β ν : ℝ)
    (old stage wind : V → V) (pold : V → ℝ) (data : V → V) : Prop :=
  (∀ x ∈ Ω,
    (θ * k)⁻¹ • (stage x - old x) - (α * ν) • (Δ stage) x + transportDeriv wind stage x =
      (β * ν) • (Δ old) x - gradient pold x) ∧
    EqOn stage data (frontier Ω)

/-- The second Peaceman–Rachford stage, a generalized Stokes problem. -/
def equation_10_20 (Ω : Set V) (k θ α β ν : ℝ)
    (stage next wind : V → V) (pnext : V → ℝ) (data : V → V) : Prop :=
  (∀ x ∈ Ω,
    ((1 - θ) * k)⁻¹ • (next x - stage x) - (β * ν) • (Δ next) x + gradient pnext x =
      (α * ν) • (Δ stage) x - transportDeriv wind stage x) ∧
    EqOn (EuclideanSpace.div next) 0 Ω ∧ EqOn next data (frontier Ω)

/-- **Algorithm 10.1** of [elman2014finite]. The two split denominators
are positive for the stated interior range of the stage parameter. -/
def algorithm_10_1 (Ω : Set V) (k θ α β ν : ℝ)
    (old stage next wind : V → V) (pold pnext : V → ℝ) (gstage gnext : V → V) : Prop :=
  0 < k ∧ 0 < θ ∧ θ < 1 ∧ 0 < α ∧ 0 < β ∧ α + β = 1 ∧
  equation_10_19 Ω k θ α β ν old stage wind pold gstage ∧
  equation_10_20 Ω k θ α β ν stage next wind pnext gnext

/-- The first Glowinski stage advances to the fractional time $\theta$. -/
def equation_10_21 (Ω : Set V) (k θ α β ν : ℝ)
    (old stage : V → V) (pstage : V → ℝ) (data : V → V) : Prop :=
  (∀ x ∈ Ω,
    (θ * k)⁻¹ • (stage x - old x) - (α * ν) • (Δ stage) x + gradient pstage x =
      (β * ν) • (Δ old) x - transportDeriv old old x) ∧
    EqOn (EuclideanSpace.div stage) 0 Ω ∧ EqOn stage data (frontier Ω)

/-- The middle Glowinski stage advances the convection–diffusion problem
to the fractional time $1-\theta$. -/
def equation_10_22 (Ω : Set V) (k θ α β ν : ℝ)
    (stage mid wind : V → V) (pstage : V → ℝ) (data : V → V) : Prop :=
  (∀ x ∈ Ω,
    ((1 - 2 * θ) * k)⁻¹ • (mid x - stage x) -
      (β * ν) • (Δ mid) x + transportDeriv wind mid x =
      (α * ν) • (Δ stage) x - gradient pstage x) ∧
    EqOn mid data (frontier Ω)

/-- The final Glowinski stage is a generalized Stokes problem at the
new endpoint. -/
def equation_10_23 (Ω : Set V) (k θ α β ν : ℝ)
    (mid next wind : V → V) (pnext : V → ℝ) (data : V → V) : Prop :=
  (∀ x ∈ Ω,
    (θ * k)⁻¹ • (next x - mid x) - (α * ν) • (Δ next) x + gradient pnext x =
      (β * ν) • (Δ mid) x - transportDeriv wind mid x) ∧
    EqOn (EuclideanSpace.div next) 0 Ω ∧ EqOn next data (frontier Ω)

/-- **Algorithm 10.2** of [elman2014finite]. The pressure at the first
stage is an output of the first solve. -/
def algorithm_10_2 (Ω : Set V) (k θ α β ν : ℝ)
    (old stage mid next wind : V → V) (pstage pnext : V → ℝ)
    (gstage gmid gnext : V → V) : Prop :=
  0 < k ∧ 0 < θ ∧ θ < 1 / 2 ∧ 0 < α ∧ 0 < β ∧ α + β = 1 ∧
  equation_10_21 Ω k θ α β ν old stage pstage gstage ∧
  equation_10_22 Ω k θ α β ν stage mid wind pstage gmid ∧
  equation_10_23 Ω k θ α β ν mid next wind pnext gnext

/-- The frozen wind for the linear middle stage in (10.24). -/
noncomputable def equation_10_24 (θ : ℝ) (old stage : V → V) : V → V :=
  ((2 * θ - 1) / θ) • old + ((1 - θ) / θ) • stage

/-- The implicit theta momentum, divergence and trace conditions, with a
specified wind for the convection term. -/
def equation_10_25 (Ω : Set V) (k θ ν : ℝ) (old next wind : V → V)
    (pold pnext : V → ℝ) (gold gnext : V → V) : Prop :=
  let mid := thetaInterpolant θ old next
  let pmid := thetaInterpolant θ pold pnext
  0 < k ∧ 1 / 2 ≤ θ ∧ θ ≤ 1 ∧
    (∀ x ∈ Ω, k⁻¹ • (next x - old x) + transportDeriv wind mid x -
      ν • (Δ mid) x + gradient pmid x = 0) ∧
    EqOn (EuclideanSpace.div mid) 0 Ω ∧ EqOn mid (thetaInterpolant θ gold gnext) (frontier Ω)

/-- **Algorithm 10.3** of [elman2014finite]. In the nonlinear theta method
the wind is the velocity at the fractional time. -/
def algorithm_10_3 (Ω : Set V) (k θ ν : ℝ) (old next : V → V)
    (pold pnext : V → ℝ) (gold gnext : V → V) : Prop :=
  equation_10_25 Ω k θ ν old next (thetaInterpolant θ old next) pold pnext gold gnext

/-- The extrapolated midpoint momentum equation of Simo–Armero, (10.26). -/
def equation_10_26 (Ω : Set V) (k ν : ℝ) (prev old next : V → V)
    (pmid : V → ℝ) : Prop :=
  let mid := thetaInterpolant (1 / 2) old next
  let wind := (3 / 2 : ℝ) • old - (1 / 2 : ℝ) • prev
  ∀ x ∈ Ω, k⁻¹ • (next x - old x) + transportDeriv wind mid x -
    ν • (Δ mid) x + gradient pmid x = 0

/-- The midpoint divergence constraint in (10.27). -/
def equation_10_27 (Ω : Set V) (old next : V → V) : Prop :=
  EqOn (EuclideanSpace.div (thetaInterpolant (1 / 2) old next)) 0 Ω

/-- The prescribed midpoint trace in (10.28). -/
def equation_10_28 (Ω : Set V) (old next gmid : V → V) : Prop :=
  EqOn (thetaInterpolant (1 / 2) old next) gmid (frontier Ω)

/-- **Algorithm 10.4** of [elman2014finite]. One midpoint step uses both
of the preceding endpoint velocities and a new midpoint pressure. -/
def algorithm_10_4 (Ω : Set V) (k ν : ℝ) (prev old next gmid : V → V)
    (pmid : V → ℝ) : Prop :=
  0 < k ∧ equation_10_26 Ω k ν prev old next pmid ∧ equation_10_27 Ω old next ∧
    equation_10_28 Ω old next gmid

end StrongStages

section WeakTimeStepping

variable {d : ℕ} (Ω : Opens (FlowSpace d))

/-- The spatial $L^2$ velocity space used in the time derivative. -/
abbrev VelocityL2 := WithLp 2 (Fin d → StokesPressure Ω)

/-- The spatial $L^2$ class of a Sobolev velocity. -/
noncomputable def velocityToL2 : StokesVelocity Ω →L[ℝ] VelocityL2 Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => velocityL2Component Ω i)

/-- The spatial $L^2$ mass pairing of two Sobolev velocities. -/
noncomputable def velocityMassPairing (u v : StokesVelocity Ω) : ℝ :=
  ⟪velocityToL2 Ω u, velocityToL2 Ω v⟫_ℝ

/-- The kinetic energy is one half the squared spatial $L^2$ velocity norm. -/
noncomputable def kineticEnergy (u : StokesVelocity Ω) : ℝ :=
  ‖velocityToL2 Ω u‖ ^ 2 / 2

/-- The endpoint trapezoidal momentum equation (10.32) on homogeneous
velocity tests and with the new endpoint essential trace. -/
def equation_10_32 (E : NavierStokesL4Embedding Ω)
    {σD : Measure (FlowSpace d)} (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (g : StokesBoundaryValues σD) (k ν : ℝ) (wind old next : StokesVelocity Ω)
    (p : StokesPressure Ω) (aOld : VelocityL2 Ω) : Prop :=
  0 < k ∧ traceD next = g ∧
    ∀ v : homogeneousVelocitySpace Ω traceD,
      (2 / k) * velocityMassPairing Ω next v + ν * stokesVelocityForm Ω next v +
        navierStokesConvection Ω E wind next v - stokesPressureForm Ω p v =
      (2 / k) * velocityMassPairing Ω old v + ⟪aOld, velocityToL2 Ω v⟫_ℝ

/-- The increment carries the scaled difference of the old and new traces. -/
theorem trVelocityIncrement_trace {σD : Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (k : ℝ) (old next : StokesVelocity Ω) :
    traceD (trVelocityIncrement k old next) = k⁻¹ • (traceD next - traceD old) := by
  rw [trVelocityIncrement, map_smul, map_sub]

/-- The new endpoint satisfies incompressibility against the selected
pressure tests, with full $L^2$ testing obtained by taking the top subspace. -/
def equation_10_33 (Q : Submodule ℝ (StokesPressure Ω)) (next : StokesVelocity Ω) : Prop :=
  ∀ q : Q, stokesPressureForm Ω q next = 0

/-- **Equation (10.34)** of [elman2014finite]. Writing the new velocity as
the old velocity plus the time step times the increment gives the incremental
momentum equation. The trace condition uses the same endpoint update. -/
theorem equation_10_34 (E : NavierStokesL4Embedding Ω)
    {σD : Measure (FlowSpace d)} (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (g : StokesBoundaryValues σD) {k : ℝ} (hk : 0 < k) (ν : ℝ)
    (wind old inc : StokesVelocity Ω) (p : StokesPressure Ω) (aOld : VelocityL2 Ω) :
    equation_10_32 Ω E traceD g k ν wind old (old + k • inc) p aOld ↔
      traceD old + k • traceD inc = g ∧
      ∀ v : homogeneousVelocitySpace Ω traceD,
        2 * velocityMassPairing Ω inc v + ν * k * stokesVelocityForm Ω inc v +
          k * navierStokesConvection Ω E wind inc v - stokesPressureForm Ω p v =
        ⟪aOld, velocityToL2 Ω v⟫_ℝ - ν * stokesVelocityForm Ω old v -
          navierStokesConvection Ω E wind old v := by
  simp only [equation_10_32, hk, true_and, map_add, map_smul]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  simp only [velocityMassPairing, map_add, map_smul, inner_add_left, real_inner_smul_left,
    add_apply, smul_apply, smul_eq_mul]
  have hcoeff : (2 / k) * k = 2 := div_mul_cancel₀ _ hk.ne'
  simp only [mul_add, ← mul_assoc, hcoeff]
  constructor <;> intro h <;> linear_combination h

/-- **Equation (10.35)** of [elman2014finite]. The divergence row constrains the
increment by the old divergence. The old velocity may have nonzero divergence. -/
theorem equation_10_35 (Q : Submodule ℝ (StokesPressure Ω))
    (k : ℝ) (old inc : StokesVelocity Ω) :
    equation_10_33 Ω Q (old + k • inc) ↔
      ∀ q : Q, k * stokesPressureForm Ω q inc = -stokesPressureForm Ω q old := by
  unfold equation_10_33
  apply forall_congr'
  intro q
  rw [map_add, map_smul, smul_eq_mul, add_comm, add_eq_zero_iff_eq_neg]

/-- Averaging the two endpoint convection terms differs from convection of
the averaged wind and velocity by the product of the two endpoint changes. -/
theorem endpoint_tr_midpoint_convection (E : NavierStokesL4Embedding Ω)
    (oldWind newWind old next v : StokesVelocity Ω) :
    (navierStokesConvection Ω E oldWind old v + navierStokesConvection Ω E newWind next v) / 2 =
      navierStokesConvection Ω E (thetaInterpolant (1 / 2) oldWind newWind)
        (thetaInterpolant (1 / 2) old next) v +
      (1 / 4) * navierStokesConvection Ω E (newWind - oldWind) (next - old) v := by
  simp only [thetaInterpolant, map_add, map_smul, map_sub, add_apply, smul_apply, sub_apply,
    smul_eq_mul]
  ring

/-- **Equation (10.9)** of [elman2014finite]. The spatial weak momentum equation
at a time with acceleration $a$ and zero body force. -/
def equation_10_9 (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (g : StokesBoundaryValues σD)
    (ν : ℝ) (a : Fin d → StokesPressure Ω) (u : StokesVelocity Ω) (p : StokesPressure Ω) : Prop :=
  traceD u = g ∧
    ∀ v : homogeneousVelocitySpace Ω traceD,
      navierStokesLoad Ω a v + navierStokesConvection Ω E u u v +
        ν * stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0

/-- **Equation (10.10)** of [elman2014finite]. Test divergence against the full
scalar $L^2$ pressure space. -/
def equation_10_10 (u : StokesVelocity Ω) : Prop :=
  ∀ q : StokesPressure Ω, stokesPressureForm Ω q u = 0

/-- A source-free unsteady weak solution satisfies both spatial equations at
each interior time. -/
theorem IsTimeDifferentiableWeakNavierStokes.temporalDiscretization_slices
    (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    {ν τ : ℝ} {g : ℝ → StokesBoundaryValues σD} {u : ℝ → StokesVelocity Ω}
    {a : ℝ → Fin d → StokesPressure Ω} {p : ℝ → StokesPressure Ω}
    (h : IsTimeDifferentiableWeakNavierStokes Ω E traceD ν τ g u a 0 p)
    {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    equation_10_9 Ω E traceD (g t) ν (a t) (u t) (p t) ∧ equation_10_10 Ω (u t) := by
  refine ⟨⟨(h.slices t ht).1, ?_⟩, (h.slices t ht).2.2⟩
  intro v
  have hm := h.momentum ht v
  have hz : navierStokesLoad Ω ((0 : ℝ → Fin d → StokesPressure Ω) t) v = 0 := by
    simp [navierStokesLoad, Elliptic.load_apply_inner]
  rw [hz] at hm
  linarith

private theorem kineticEnergy_derivative {u : ℝ → StokesVelocity Ω} {t : ℝ}
    {a : Fin d → StokesPressure Ω}
    (h : ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (u s)) (a i) t) :
    HasDerivAt (fun s => kineticEnergy Ω (u s)) (navierStokesLoad Ω a (u t)) t := by
  let toLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => StokesPressure Ω)).symm
    |>.toContinuousLinearMap
  have hpi : HasDerivAt (fun s i => velocityL2Component Ω i (u s)) a t :=
    hasDerivAt_pi.mpr h
  have hv : HasDerivAt (fun s => velocityToL2 Ω (u s)) (toLp a) t :=
    toLp.hasFDerivAt.comp_hasDerivAt _ hpi
  have hload : ⟪velocityToL2 Ω (u t), toLp a⟫_ℝ = navierStokesLoad Ω a (u t) := by
    rw [real_inner_comm, PiLp.inner_apply]
    change (∑ i, ⟪a i, velocityL2Component Ω i (u t)⟫_ℝ) = _
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply, Elliptic.load_apply_inner]
    rfl
  have halg : 2 * ⟪velocityToL2 Ω (u t), toLp a⟫_ℝ / 2 =
      navierStokesLoad Ω a (u t) := by rw [hload]; ring
  simpa only [kineticEnergy, halg] using hv.norm_sq.div_const 2

/-- **Equation (10.11)** of [elman2014finite]. For a homogeneous test velocity,
pointwise cancellation of convection and vanishing divergence give the kinetic
energy derivative. The cancellation applies, for example, to smooth solenoidal
no-slip velocities via the boundary flux formula. -/
theorem equation_10_11 (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (ν : ℝ)
    {u : ℝ → StokesVelocity Ω} {a : Fin d → StokesPressure Ω} {p : StokesPressure Ω} {t : ℝ}
    (hderiv : ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (u s)) (a i) t)
    (hm : equation_10_9 Ω E traceD 0 ν a (u t) p) (hd : equation_10_10 Ω (u t))
    (hc : navierStokesConvection Ω E (u t) (u t) (u t) = 0) :
    HasDerivAt (fun s => kineticEnergy Ω (u s))
      (-(ν * stokesVelocityForm Ω (u t) (u t))) t := by
  have ht : u t ∈ homogeneousVelocitySpace Ω traceD := hm.1
  have hmom := hm.2 ⟨u t, ht⟩
  change navierStokesLoad Ω a (u t) + navierStokesConvection Ω E (u t) (u t) (u t) +
    ν * stokesVelocityForm Ω (u t) (u t) - stokesPressureForm Ω p (u t) = 0 at hmom
  rw [hc, hd p, add_zero, sub_zero] at hmom
  rw [← eq_neg_of_add_eq_zero_left hmom]
  exact kineticEnergy_derivative Ω hderiv

/-- **Equation (10.12)** of [elman2014finite]. Integrating the kinetic energy
derivative gives the integrated viscous dissipation identity. -/
theorem equation_10_12 (ν : ℝ) (u : ℝ → StokesVelocity Ω) {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn (fun s => kineticEnergy Ω (u s)) (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => kineticEnergy Ω (u r))
      (-(ν * stokesVelocityForm Ω (u s) (u s))) s)
    (hint : IntervalIntegrable (fun s => stokesVelocityForm Ω (u s) (u s)) volume 0 t) :
    kineticEnergy Ω (u t) +
        ν * (∫ s in (0 : ℝ)..t, stokesVelocityForm Ω (u s) (u s)) =
      kineticEnergy Ω (u 0) := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hd
    ((hint.const_mul ν).neg)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hf
  linarith

private theorem real_inner_sub_theta {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : ℝ) (old next : H) :
    ⟪next - old, thetaInterpolant θ old next⟫_ℝ =
      ‖next‖ ^ 2 / 2 - ‖old‖ ^ 2 / 2 + (θ - 1 / 2) * ‖next - old‖ ^ 2 := by
  rw [thetaInterpolant, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm old next]
  ring

/-- Testing the weak theta step by the intermediate velocity gives the
discrete kinetic energy balance and nonincrease for $\theta\ge 1/2$ when
pressure and convection cancel. -/
theorem implicit_theta_energy {k : ℝ} (hk : 0 < k) {θ ν : ℝ}
    (hθ : 1 / 2 ≤ θ) (hν : 0 ≤ ν) (old next : StokesVelocity Ω)
    (hbal : k⁻¹ * velocityMassPairing Ω (next - old) (thetaInterpolant θ old next) +
      ν * stokesVelocityForm Ω (thetaInterpolant θ old next) (thetaInterpolant θ old next) = 0) :
    kineticEnergy Ω next - kineticEnergy Ω old +
      (θ - 1 / 2) * ‖velocityToL2 Ω (next - old)‖ ^ 2 +
      ν * k * stokesVelocityForm Ω (thetaInterpolant θ old next) (thetaInterpolant θ old next) = 0 ∧
    kineticEnergy Ω next ≤ kineticEnergy Ω old := by
  have hpair : velocityMassPairing Ω (next - old) (thetaInterpolant θ old next) =
      kineticEnergy Ω next - kineticEnergy Ω old +
        (θ - 1 / 2) * ‖velocityToL2 Ω (next - old)‖ ^ 2 := by
    simpa only [velocityMassPairing, kineticEnergy, thetaInterpolant, map_sub, map_add, map_smul]
      using real_inner_sub_theta θ (velocityToL2 Ω old) (velocityToL2 Ω next)
  have henergy := congrArg (k * ·) hbal
  rw [mul_add, ← mul_assoc k k⁻¹, mul_inv_cancel₀ hk.ne', one_mul, mul_zero, hpair] at henergy
  have hv : 0 ≤ stokesVelocityForm Ω (thetaInterpolant θ old next)
      (thetaInterpolant θ old next) := by
    rw [stokesVelocityForm_apply]
    exact Finset.sum_nonneg fun i _ => Elliptic.dirichletForm_self_nonneg Ω _
  constructor
  · linear_combination henergy
  · have hdefect : 0 ≤ (θ - 1 / 2) * ‖velocityToL2 Ω (next - old)‖ ^ 2 := by positivity
    have hvisc : 0 ≤ k * (ν * stokesVelocityForm Ω (thetaInterpolant θ old next)
        (thetaInterpolant θ old next)) := mul_nonneg hk.le (mul_nonneg hν hv)
    linarith

private theorem velocityMassPairing_midpoint (old next : StokesVelocity Ω) :
    velocityMassPairing Ω (next - old) (thetaInterpolant (1 / 2) old next) =
      (1 / 2) * velocityMassPairing Ω (next - old) (next + old) := by
  have hmid : thetaInterpolant (1 / 2) old next = (1 / 2 : ℝ) • (next + old) := by
    rw [thetaInterpolant, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, smul_add, add_comm]
  rw [hmid, velocityMassPairing, map_smul, real_inner_smul_right, velocityMassPairing]

/-- **Equation (10.29)** of [elman2014finite]. Testing the midpoint equation
with the midpoint velocity gives the kinetic energy balance on one time slab.
The homogeneous trace makes the midpoint an admissible test, the pressure
term vanishes by its constraint, and the wind must give zero convection flux. -/
theorem equation_10_29 (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) {k ν : ℝ}
    (old next wind : StokesVelocity Ω) (p : StokesPressure Ω)
    (htrace : traceD (thetaInterpolant (1 / 2) old next) = 0)
    (hdiv : stokesPressureForm Ω p (thetaInterpolant (1 / 2) old next) = 0)
    (hconv : navierStokesConvection Ω E wind (thetaInterpolant (1 / 2) old next)
      (thetaInterpolant (1 / 2) old next) = 0)
    (hm : ∀ v : homogeneousVelocitySpace Ω traceD,
      k⁻¹ * velocityMassPairing Ω (next - old) v +
        navierStokesConvection Ω E wind (thetaInterpolant (1 / 2) old next) v +
        ν * stokesVelocityForm Ω (thetaInterpolant (1 / 2) old next) v -
        stokesPressureForm Ω p v = 0) :
    (2 * k)⁻¹ * velocityMassPairing Ω (next - old) (next + old) +
      ν * stokesVelocityForm Ω (thetaInterpolant (1 / 2) old next)
        (thetaInterpolant (1 / 2) old next) = 0 := by
  have h := hm ⟨thetaInterpolant (1 / 2) old next, htrace⟩
  dsimp only at h
  rw [hconv, hdiv, add_zero, sub_zero] at h
  have hk : (2 * k)⁻¹ = k⁻¹ * (1 / 2) := by rw [_root_.mul_inv_rev, one_div]
  rw [hk, mul_assoc, ← velocityMassPairing_midpoint Ω]
  exact h

/-- **Equation (10.30)** of [elman2014finite]. The midpoint is time-constant
on the slab, and its viscous dissipation accounts for the loss of kinetic energy. -/
theorem equation_10_30 {t₀ t₁ ν : ℝ} (ht : t₀ < t₁) (hν : 0 ≤ ν)
    (old next : StokesVelocity Ω)
    (hbal : (2 * (t₁ - t₀))⁻¹ * velocityMassPairing Ω (next - old) (next + old) +
      ν * stokesVelocityForm Ω (thetaInterpolant (1 / 2) old next)
        (thetaInterpolant (1 / 2) old next) = 0) :
    kineticEnergy Ω next +
      ν * (∫ _ in t₀..t₁, stokesVelocityForm Ω (thetaInterpolant (1 / 2) old next)
        (thetaInterpolant (1 / 2) old next)) = kineticEnergy Ω old ∧
    kineticEnergy Ω next ≤ kineticEnergy Ω old := by
  have hk : (2 * (t₁ - t₀))⁻¹ = (t₁ - t₀)⁻¹ * (1 / 2) := by rw [_root_.mul_inv_rev, one_div]
  rw [hk, mul_assoc, ← velocityMassPairing_midpoint Ω] at hbal
  obtain ⟨he, hle⟩ := implicit_theta_energy Ω (sub_pos.mpr ht) le_rfl hν old next hbal
  rw [sub_self, zero_mul, add_zero] at he
  refine ⟨?_, hle⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  linarith

end WeakTimeStepping

end ElmanSilvesterWathen.Chapter10
