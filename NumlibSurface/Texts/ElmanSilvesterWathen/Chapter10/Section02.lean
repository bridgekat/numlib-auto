/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section01

/-!
# Elman, Silvester and Wathen, Section 10.2: Temporal discretization

The split stages are relations between strong velocity and pressure fields, with the specified
essential data at each stage. The midpoint and endpoint formulations below use the same convention
for the pressure gradient and wind. The scalar heat calculation includes the temporal derivative of
the boundary lift in the source and uses that corrected source in the energy estimates. The scalar
diffusion test checks the amplification and large-step limits of the split stages. The endpoint
time-grid and rate identities give the exact variable-step AB2 integral and the trapezoidal
averaging formulas. This material accompanies Chapter 10 of [elman2014finite].

## Not formalized

* **Section 10.2.1, long-time behavior with the inflow ramp.** This needs an existence theory with
  inhomogeneous data, weak outlet flux and pressure reconstruction.
-/

namespace ElmanSilvesterWathen.Chapter10

open Chapter03 Chapter08 Matrix MeasureTheory Set VectorField TopologicalSpace
open scoped Gradient Laplacian InnerProductSpace

section RampedHeat

open Filter Topology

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
    exact (continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2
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

/-- A differential energy inequality with exponentially decaying forcing
gives exponential decay at any positive rate below the coercivity rate
and at most the forcing decay rate. -/
theorem energy_le_exp_of_exp_forcing {energy rate : ℝ → ℝ} {a b δ C t : ℝ}
    (ht : 0 ≤ t) (hδa : δ < a) (hδb : δ ≤ b) (hC : 0 ≤ C)
    (hzero : 0 ≤ energy 0) (hc : ContinuousOn energy (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt energy (rate s) s)
    (hineq : ∀ s ∈ Ioo 0 t, rate s + a * energy s ≤ C * Real.exp (-b * s)) :
    energy t ≤ (energy 0 + C / (a - δ)) * Real.exp (-δ * t) := by
  let K := energy 0 + C / (a - δ)
  let W := fun s => K * Real.exp (-δ * s)
  have haδ : 0 < a - δ := sub_pos.mpr hδa
  have hK : C ≤ (a - δ) * K := by
    calc
      C = (a - δ) * (C / (a - δ)) := by field_simp
      _ ≤ (a - δ) * K := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hzero) haδ.le
  have hCW : Continuous W :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hDW (s : ℝ) : HasDerivAt W (-δ * W s) s := by
    convert (((hasDerivAt_id s).const_mul (-δ)).exp.const_mul K) using 1
    · rfl
    · change -δ * (K * Real.exp (-δ * s)) = K * (Real.exp (-δ * s) * (-δ * 1))
      ring
  have hupper := equation_10_18 (a := a) ht (hc.sub hCW.continuousOn)
    (fun s hs => (hd s hs).sub (hDW s)) (fun s hs => by
      have hexp : Real.exp (-b * s) ≤ Real.exp (-δ * s) := by
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hδb) hs.1.le)
      have hsrc : C * Real.exp (-b * s) ≤ (a - δ) * W s := by
        calc
          C * Real.exp (-b * s) ≤ C * Real.exp (-δ * s) :=
            mul_le_mul_of_nonneg_left hexp hC
          _ ≤ ((a - δ) * K) * Real.exp (-δ * s) :=
            mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
          _ = (a - δ) * W s := by
            change _ = (a - δ) * (K * Real.exp (-δ * s))
            rw [mul_assoc]
      have hh := (hineq s hs).trans hsrc
      change rate s - -δ * W s + a * (energy s - W s) ≤ 0
      linarith only [hh])
  have hW0 : W 0 = K := by dsimp [W]; simp
  have hstart : energy 0 - W 0 ≤ 0 := by
    rw [hW0, sub_nonpos]
    exact le_add_of_nonneg_right (div_nonneg hC haδ.le)
  exact sub_nonpos.mp
    (hupper.trans (mul_nonpos_of_nonpos_of_nonneg hstart (Real.exp_pos _).le))

/-- The scalar energy and solution converge for a steady lift with the ramped
source `−5 exp(−5t) g`. The balance is the energy inequality after testing
with the perturbation, in a real normed space representing spatial $L^2$. -/
theorem rampedHeat_forced_decay {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u : ℝ → H) (g : H) (rate : ℝ → ℝ) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hc : ContinuousOn (fun s => ‖u s - boundaryRamp 5 s • g‖ ^ 2 / 2) (Ici 0))
    (hd : ∀ s > 0, HasDerivAt (fun t => ‖u t - boundaryRamp 5 t • g‖ ^ 2 / 2) (rate s) s)
    (hineq : ∀ s > 0, rate s + a * (‖u s - boundaryRamp 5 s • g‖ ^ 2 / 2) ≤
      C * Real.exp (-10 * s)) :
    Tendsto (fun s => ‖u s - boundaryRamp 5 s • g‖ ^ 2 / 2) atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 g) := by
  let z := fun s => u s - boundaryRamp 5 s • g
  let energy := fun s => ‖z s‖ ^ 2 / 2
  let δ := min a 10 / 2
  have hδ : 0 < δ := half_pos (lt_min ha (by norm_num))
  have hδa : δ < a := (half_lt_self (lt_min ha (by norm_num))).trans_le (min_le_left _ _)
  have hδb : δ ≤ 10 := (half_le_self (lt_min ha (by norm_num)).le).trans (min_le_right _ _)
  have hE : ∀ s, 0 ≤ energy s := fun s => div_nonneg (sq_nonneg _) (by norm_num)
  have hbound : ∀ t ≥ 0, energy t ≤ (energy 0 + C / (a - δ)) * Real.exp (-δ * t) :=
    fun t ht => energy_le_exp_of_exp_forcing ht hδa hδb hC (hE 0)
      (hc.mono fun _ hs => hs.1) (fun s hs => hd s hs.1) (fun s hs => hineq s hs.1)
  have harg : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hδ)).mpr tendsto_id
  have hexp : Tendsto (fun t : ℝ => Real.exp (-δ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have htop : Tendsto (fun t => (energy 0 + C / (a - δ)) * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul (energy 0 + C / (a - δ))
  have hlimit : Tendsto energy atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall hE) ((eventually_ge_atTop 0).mono hbound)
  have hsquare : Tendsto (fun s => 2 * energy s) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlimit.const_mul 2
  have hsqrt : Tendsto (fun s => Real.sqrt (2 * energy s)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsquare
  have hnorm : Tendsto (fun s => ‖z s‖) atTop (𝓝 0) := by
    refine hsqrt.congr fun s => ?_
    have he : 2 * energy s = ‖z s‖ ^ 2 := by dsimp [energy]; ring
    rw [he, Real.sqrt_sq (norm_nonneg _)]
  have hz : Tendsto z atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hg : Tendsto (fun s => boundaryRamp 5 s • g) atTop (𝓝 g) := by
    simpa only [one_smul] using
      (boundaryRamp_tendsto (β := 5) (by norm_num)).smul (tendsto_const_nhds (x := g))
  refine ⟨hlimit, ?_⟩
  simpa only [z, zero_add, sub_add_cancel] using hz.add hg

set_option maxHeartbeats 1000000 in
-- The Sobolev and L² instances are synthesized repeatedly in the weak form.
open Chapter01 Chapter06 MeasureTheory SobolevMultiIndex in
open scoped InnerProductSpace in
/-- A homogeneous weak perturbation driven by the time derivative of the
steady lift converges to zero in the spatial $L^2$ energy. Adding back the
ramped lift gives convergence of the original field to its steady lift. -/
theorem rampedHeat_weak_tendsto_steady {n : ℕ} {Ω : Opens (FlowSpace n)}
    {σD : Measure (FlowSpace n)}
    (traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (w : Lp (FlowSpace n) ⊤ (volume.restrict (Ω : Set (FlowSpace n))))
    (z : ℝ → SobolevEuclidean n 1 2 Ω) (g : poissonL2 Ω) (rate : ℝ → poissonL2 Ω)
    (flux : ℝ → ℝ)
    (hc : ContinuousOn (fun t => ‖poissonVolumeValue (z t)‖ ^ 2 / 2) (Ici 0))
    (htrace : ∀ t > 0, traceD (z t) = 0)
    (hz : ∀ t > 0, HasDerivAt (fun s => poissonVolumeValue (z s)) (rate t) t)
    (hP : ∀ t > 0, ‖poissonVolumeValue (z t)‖ ≤ L * gradNorm (z t))
    (hflux : ∀ t > 0, convectionForm Ω w (z t) (z t) = flux t ∧ 0 ≤ flux t)
    (hweak : ∀ t > 0, ∀ v : poissonHomogeneousTraceSpace Ω traceD,
      Elliptic.load Ω (rate t) v + convectionDiffusionForm Ω ε w (z t) v =
        Elliptic.load Ω ((-(5 * Real.exp (-5 * t))) • g) v) :
    Tendsto (fun t => ‖poissonVolumeValue (z t)‖ ^ 2 / 2) atTop (𝓝 0) ∧
      Tendsto (fun t => poissonVolumeValue (z t) + boundaryRamp 5 t • g) atTop (𝓝 g) := by
  let f : ℝ → poissonL2 Ω := fun t => (-(5 * Real.exp (-5 * t))) • g
  let E := fun t => ‖poissonVolumeValue (z t)‖ ^ 2 / 2
  let d := fun t => Elliptic.load Ω (f t) (z t) - ε * (gradNorm (z t)) ^ 2 - flux t
  let u := fun t => poissonVolumeValue (z t) + boundaryRamp 5 t • g
  let C := L ^ 2 / (2 * ε) * (5 * ‖g‖) ^ 2
  have hE (t : ℝ) : ‖u t - boundaryRamp 5 t • g‖ ^ 2 / 2 = E t := by
    dsimp [u, E]
    rw [add_sub_cancel_right]
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt E (d t) t :=
    equation_10_15 traceD ε w z (rate t) (f t) t (flux t)
      (htrace t ht) (hz t ht) (hweak t ht) (hflux t ht).1
  have hin (t : ℝ) (ht : 0 < t) : d t + (ε / L ^ 2) * E t ≤ C * Real.exp (-10 * t) := by
    have hbound : d t + ε * (gradNorm (z t)) ^ 2 + flux t ≤
        ‖f t‖ * ‖poissonVolumeValue (z t)‖ := by
      change Elliptic.load Ω (f t) (z t) - ε * (gradNorm (z t)) ^ 2 - flux t +
        ε * (gradNorm (z t)) ^ 2 + flux t ≤ ‖f t‖ * ‖poissonVolumeValue (z t)‖
      have hinner := real_inner_le_norm (f t) (poissonVolumeValue (z t))
      change Elliptic.load Ω (f t) (z t) ≤ _ at hinner
      linarith only [hinner]
    refine (equation_10_16 hε hL (norm_nonneg _) (hP t ht) (hflux t ht).2 hbound).trans_eq ?_
    have hcoef : 0 ≤ 5 * Real.exp (-5 * t) := by positivity
    have hExp : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hnorm : ‖f t‖ = 5 * Real.exp (-5 * t) * ‖g‖ := by
      change ‖(-(5 * Real.exp (-5 * t))) • g‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hcoef]
    rw [hnorm, mul_pow, mul_pow, hExp]
    dsimp [C]
    ring
  have hεL : 0 < ε / L ^ 2 := by positivity
  have hC : 0 ≤ C := by positivity
  have hC' : ContinuousOn (fun t => ‖u t - boundaryRamp 5 t • g‖ ^ 2 / 2) (Ici 0) := by
    simpa only [hE] using hc
  have hD' (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => ‖u s - boundaryRamp 5 s • g‖ ^ 2 / 2) (d t) t := by
    simpa only [hE] using hderiv t ht
  obtain ⟨he, hu⟩ := rampedHeat_forced_decay u g d hεL hC hC' hD'
    (fun t ht => by simpa only [hE] using hin t ht)
  exact ⟨by simpa only [hE] using he, hu⟩

end RampedHeat

section TimeInterpolation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The two endpoint values combined at a fractional time step. -/
def thetaInterpolant (θ : ℝ) (old next : V) : V :=
  (1 - θ) • old + θ • next

/-- At interpolation parameter $θ = 0$, the interpolant equals the old value. -/
@[simp] theorem thetaInterpolant_zero (old next : V) :
    thetaInterpolant 0 old next = old := by simp [thetaInterpolant]

/-- At interpolation parameter $θ = 1$, the interpolant equals the next value. -/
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
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hc.le, show (↑(3 : ℕ) : ℝ) * (1 / 3) =
        1 by norm_num,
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

/-- Variable-step AB2 integrates the affine extrapolant through the two
available endpoint rates, with time measured from the current endpoint. -/
theorem trAb2Predictor_integrates_affine_rate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (kold knew : ℝ) (old prevRate oldRate : E) :
    trAb2Predictor kold knew old prevRate oldRate =
      old + ∫ s in (0 : ℝ)..knew, equation_10_31 kold s prevRate oldRate := by
  have h₁ : Continuous (fun s : ℝ => (1 + s / kold) • oldRate) :=
    (continuous_const.add (continuous_id.div_const kold)).smul continuous_const
  have h₂ : Continuous (fun s : ℝ => (s / kold) • prevRate) :=
    (continuous_id.div_const kold).smul continuous_const
  have hI : (∫ s in (0 : ℝ)..knew, s / kold) = knew * (knew / kold / 2) := by
    rw [intervalIntegral.integral_div, integral_id]
    ring
  have hIC : IntervalIntegrable (fun s : ℝ => s / kold) volume 0 knew :=
    (continuous_id.div_const kold).intervalIntegrable _ _
  have hJ : (∫ s in (0 : ℝ)..knew, 1 + s / kold) = knew * (1 + knew / kold / 2) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      hIC, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_one, hI]
    ring
  simp only [trAb2Predictor, equation_10_31]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const, hI, hJ,
    smul_sub, smul_smul, smul_smul]

/-- At a fixed nonzero step, AB2 uses the coefficients $3/2$ and $-1/2$. -/
theorem trAb2Predictor_fixed_step {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℝ} (hk : k ≠ 0) (old prevRate oldRate : V) :
    trAb2Predictor k k old prevRate oldRate =
      old + k • ((3 / 2 : ℝ) • oldRate - (1 / 2 : ℝ) • prevRate) := by
  simp only [trAb2Predictor, div_self hk]
  norm_num

/-- The endpoint trapezoidal update gives exactly the two averaged time,
velocity and rate records in (10.38). -/
theorem trAveraging_endpoint_updates {V : Type*} [AddCommGroup V] [Module ℝ V]
    {kprev knew : ℝ} (hk : knew ≠ 0) (tprev : ℝ)
    (prev old next prevRate oldRate nextRate : V)
    (hTR : next = old + (knew / 2) • (oldRate + nextRate)) :
    equation_10_38 tprev (tprev + kprev) (tprev + kprev + knew) =
      (tprev + kprev / 2, tprev + kprev + knew / 2) ∧
    equation_10_38 prev old next =
      ((1 / 2 : ℝ) • (old + prev), old + (knew / 2) • trVelocityIncrement knew old next) ∧
    equation_10_38 prevRate oldRate nextRate =
      ((1 / 2 : ℝ) • (oldRate + prevRate), trVelocityIncrement knew old next) := by
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  obtain ⟨hu, hr⟩ := equation_10_36 hk old next oldRate nextRate hTR
  simp only [equation_10_38, thetaInterpolant, hhalf, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [smul_eq_mul]
    ring
  · simp only [smul_eq_mul]
    ring
  · rw [smul_add, add_comm]
  · conv_lhs => rw [hu]
    rw [smul_add, ← add_assoc, ← add_smul, smul_smul]
    norm_num
    congr 1
    ring
  · rw [smul_add, add_comm]
  · rw [hr, smul_sub, smul_smul]
    norm_num

section ScalarDiffusionModes

open Filter Topology

/-- A scalar diffusion stage with explicit coefficient `β`, implicit
coefficient `α`, and scaled step `z`. -/
noncomputable def splitDiffusionStageFactor (α β z : ℝ) : ℝ :=
  (1 - β * z) / (1 + α * z)

private theorem splitDiffusionStage_eq {α β z old next : ℝ}
    (hα : 0 ≤ α) (hz : 0 ≤ z) :
    next - old + α * z * next = -(β * z) * old ↔
      next = splitDiffusionStageFactor α β z * old := by
  have hd : 0 < 1 + α * z := by positivity
  rw [splitDiffusionStageFactor, div_mul_eq_mul_div, eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith only [h]

private theorem splitDiffusionStage_tendsto {α β s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    Tendsto (fun z : ℝ => splitDiffusionStageFactor (s * α) (s * β) z)
      atTop (𝓝 (-β / α)) := by
  have hconst (x : ℝ) : Tendsto (fun z : ℝ => z⁻¹ + x) atTop (𝓝 x) := by
    simpa only [zero_add] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const x
  have hden : s * α ≠ 0 := (mul_pos hs hα).ne'
  have h := (hconst (-(s * β))).div (hconst (s * α)) hden
  have hratio : -(s * β) / (s * α) = -β / α := by field_simp
  rw [hratio] at h
  refine h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun z hz => ?_)
  have hz' : 0 < z := zero_lt_one.trans_le hz
  change (z⁻¹ + -(s * β)) / (z⁻¹ + s * α) = (1 - s * β * z) / (1 + s * α * z)
  have hh : 0 < z⁻¹ + s * α := add_pos (inv_pos.mpr hz') (mul_pos hs hα)
  have hh' : 0 < 1 + s * α * z := by positivity
  field_simp [hh.ne', hh'.ne', hz'.ne']
  ring

/-- The two-stage scalar response of Algorithm 10.1. -/
noncomputable def peacemanRachfordDiffusionFactor (θ α β z : ℝ) : ℝ :=
  splitDiffusionStageFactor ((1 - θ) * β) ((1 - θ) * α) z *
    splitDiffusionStageFactor (θ * α) (θ * β) z

/-- **Algorithm 10.1** on a scalar diffusion mode with time-step parameter
`z = λ Δt`. The stage equations determine the response uniquely. -/
theorem peaceman_rachford_diffusion_test_factor {θ α β z : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (old : ℝ) :
    ∃! uv : ℝ × ℝ,
      (uv.1 - old + (θ * α) * z * uv.1 = -((θ * β) * z) * old) ∧
      (uv.2 - uv.1 + ((1 - θ) * β) * z * uv.2 = -(((1 - θ) * α) * z) * uv.1) ∧
      uv.2 = peacemanRachfordDiffusionFactor θ α β z * old := by
  let a := splitDiffusionStageFactor (θ * α) (θ * β) z * old
  let b := peacemanRachfordDiffusionFactor θ α β z * old
  have h₁ (v : ℝ) := splitDiffusionStage_eq (β := θ * β) (old := old) (next := v)
    (mul_nonneg hθ hα) hz
  have h₂ (u v : ℝ) := splitDiffusionStage_eq (β := (1 - θ) * α) (old := u) (next := v)
    (mul_nonneg (sub_nonneg.mpr hθ') hβ) hz
  have hb : b = splitDiffusionStageFactor ((1 - θ) * β) ((1 - θ) * α) z * a := by
    dsimp [a, b, peacemanRachfordDiffusionFactor]
    rw [mul_assoc]
  exact ⟨(a, b), ⟨(h₁ a).mpr rfl, (h₂ a b).mpr hb, rfl⟩, fun uv h =>
    Prod.ext ((h₁ uv.1).mp h.1) h.2.2⟩

/-- With interior parameters, the response does not damp arbitrarily stiff
scalar modes in the large-step limit. -/
theorem peacemanRachfordDiffusionFactor_tendsto {θ α β : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (peacemanRachfordDiffusionFactor θ α β) atTop (𝓝 1) := by
  have h := (splitDiffusionStage_tendsto (β := α) hβ (sub_pos.mpr hθ')).mul
    (splitDiffusionStage_tendsto (β := β) hα hθ)
  have hr : (-α / β) * (-β / α) = 1 := by field_simp
  rw [hr] at h
  exact h

/-- One consistent interior choice has amplification greater than one. -/
theorem peacemanRachfordDiffusionFactor_unstable_example :
    1 < |peacemanRachfordDiffusionFactor (1 / 100) (99 / 100) (1 / 100) 10| := by
  norm_num [peacemanRachfordDiffusionFactor, splitDiffusionStageFactor]

/-- At a symmetric split in time, the scalar diffusion response is
nonexpansive for every nonnegative scaled time step. -/
theorem peacemanRachfordDiffusionFactor_half_abs_le_one {α β z : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hz : 0 ≤ z) :
    |peacemanRachfordDiffusionFactor (1 / 2) α β z| ≤ 1 := by
  have hx : 0 ≤ 1 / 2 * α * z := by positivity
  have hy : 0 ≤ 1 / 2 * β * z := by positivity
  have h (x : ℝ) (hₓ : 0 ≤ x) : |1 - x| ≤ 1 + x := by
    rw [abs_le]
    constructor <;> linarith
  have hd : 0 < (1 + 1 / 2 * β * z) * (1 + 1 / 2 * α * z) := by positivity
  unfold peacemanRachfordDiffusionFactor splitDiffusionStageFactor
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_mul_div_comm, abs_div,
    abs_of_pos hd, div_le_iff₀ hd, one_mul, abs_mul]
  rw [mul_comm (1 + 1 / 2 * β * z) (1 + 1 / 2 * α * z)]
  exact mul_le_mul (h _ hx) (h _ hy) (abs_nonneg _) (by positivity)

/-- The three-stage scalar response of Algorithm 10.2. -/
noncomputable def glowinskiDiffusionFactor (θ α β z : ℝ) : ℝ :=
  splitDiffusionStageFactor (θ * α) (θ * β) z ^ 2 *
    splitDiffusionStageFactor ((1 - 2 * θ) * β) ((1 - 2 * θ) * α) z

/-- **Algorithm 10.2** on a scalar diffusion mode. Its last stage returns
the three-stage amplification of the starting value. -/
theorem glowinski_diffusion_test_factor {θ α β z x y v w : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (h₁ : y - x + (θ * α) * z * y = -((θ * β) * z) * x)
    (h₂ : v - y + ((1 - 2 * θ) * β) * z * v = -(((1 - 2 * θ) * α) * z) * y)
    (h₃ : w - v + (θ * α) * z * w = -((θ * β) * z) * v) :
    w = glowinskiDiffusionFactor θ α β z * x := by
  have hc : 0 ≤ 1 - 2 * θ := by linarith
  rw [(splitDiffusionStage_eq (mul_nonneg hθ hα) hz).mp h₃,
    (splitDiffusionStage_eq (mul_nonneg hc hβ) hz).mp h₂,
    (splitDiffusionStage_eq (mul_nonneg hθ hα) hz).mp h₁, glowinskiDiffusionFactor]
  ring

/-- With interior parameters the large-step limit is the ratio $-β/α$. -/
theorem glowinskiDiffusionFactor_tendsto {θ α β : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (glowinskiDiffusionFactor θ α β) atTop (𝓝 (-β / α)) := by
  have hc : 0 < 1 - 2 * θ := by linarith
  have h := ((splitDiffusionStage_tendsto (β := β) hα hθ).pow 2).mul
    (splitDiffusionStage_tendsto (β := α) hβ hc)
  have hr : (-β / α) ^ 2 * (-α / β) = -β / α := by field_simp
  rw [hr] at h
  exact h

/-- The distinguished splitting parameters share the same implicit diffusion
coefficient and give a nonexpansive scalar response at every step size. -/
theorem glowinskiDiffusionFactor_distinguished {z : ℝ} (hz : 0 ≤ z) :
    let θ := 1 - 1 / Real.sqrt 2
    let α := (1 - 2 * θ) / (1 - θ)
    let β := θ / (1 - θ)
    θ * α = (1 - 2 * θ) * β ∧ |glowinskiDiffusionFactor θ α β z| ≤ 1 := by
  intro θ α β
  let r : ℝ := 1 / Real.sqrt 2
  have hs : 0 < Real.sqrt 2 := by positivity
  have hr : 0 < r := one_div_pos.mpr hs
  have hr₂ : r ^ 2 = 1 / 2 := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr₃ : 4 * r ≤ 3 := by nlinarith [sq_nonneg (r - 3 / 4)]
  have hr₁ : r ≤ 1 := by linarith
  have hθ : θ = 1 - r := rfl
  have hl : 1 - θ = r := by rw [hθ]; ring
  have hA : α = (2 * r - 1) / r := by
    change (1 - 2 * θ) / (1 - θ) = _
    rw [hl, hθ]
    congr 1
    ring
  have hB : β = (1 - r) / r := by
    change θ / (1 - θ) = _
    rw [hl, hθ]
  have hBA : β = r * α := by
    rw [hA, hB, ← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']
    apply (div_eq_iff hr.ne').2
    nlinarith only [hr₂]
  have hcommon : θ * α = (1 - 2 * θ) * β := by
    rw [hA, hB, hθ]
    ring
  have hother : (1 - 2 * θ) * α = (2 * r) * (θ * α) := by
    rw [hθ]
    linear_combination (2 * α) * hr₂
  have hd : 0 ≤ θ * α := by
    rw [hθ, hA]
    have hhalf : 0 ≤ 2 * r - 1 := by nlinarith [sq_nonneg (r - 1)]
    exact mul_nonneg (sub_nonneg.mpr hr₁) (div_nonneg hhalf hr.le)
  refine ⟨hcommon, ?_⟩
  let x := θ * α * z
  have hx : 0 ≤ x := mul_nonneg hd hz
  have hp : θ * β * z = r * x := by rw [hBA]; dsimp only [x]; ring
  have hq : (1 - 2 * θ) * α * z = (2 * r) * x := by rw [hother, mul_assoc]
  have hN : (1 - r * x) ^ 2 * (1 - 2 * r * x) =
      1 - 4 * r * x + (5 / 2) * x ^ 2 - r * x ^ 3 := by
    linear_combination (5 * x ^ 2 - 2 * r * x ^ 3) * hr₂
  have hD : 0 < (1 + x) ^ 2 * (1 + x) := by positivity
  unfold glowinskiDiffusionFactor splitDiffusionStageFactor
  rw [← hcommon, hp, hq, div_pow, div_mul_div_comm, abs_div, abs_of_pos hD, div_le_iff₀ hD,
    one_mul, hN, abs_le]
  have h₁ := mul_nonneg (sub_nonneg.mpr hr₃) hx
  have h₂ := mul_nonneg (sub_nonneg.mpr hr₁) (pow_nonneg hx 3)
  have h₃ : 0 ≤ r * x ^ 3 := mul_nonneg hr.le (pow_nonneg hx 3)
  have h₄ : 0 ≤ r * x := mul_nonneg hr.le hx
  constructor <;> nlinarith only [hx, sq_nonneg x, pow_nonneg hx 3, h₁, h₂, h₃, h₄]

/-- Second-order expansion on the scalar diffusion test at either of the
source's order-two parameter choices. The remainder coefficient is continuous
at the zero step. -/
theorem glowinskiDiffusionFactor_order_two {θ α β : ℝ} (hsum : α + β = 1)
    (horder : α = β ∨ θ ^ 2 - 2 * θ + 1 / 2 = 0) :
    ∃ R : ℝ → ℝ, ContinuousAt R 0 ∧
      ∀ z, (1 + θ * α * z) ≠ 0 → (1 + (1 - 2 * θ) * β * z) ≠ 0 →
        glowinskiDiffusionFactor θ α β z =
          1 - z + z ^ 2 / 2 + z ^ 3 * R z := by
  let p := θ * β
  let q := (1 - 2 * θ) * α
  let d := θ * α
  let e := (1 - 2 * θ) * β
  let D := fun z => (1 + d * z) ^ 2 * (1 + e * z)
  let N := fun z => (1 - p * z) ^ 2 * (1 - q * z)
  let P := fun z => -(p ^ 2 * q) - d ^ 2 * e + (d ^ 2 + 2 * d * e) - (2 * d + e) / 2 +
    z * (d ^ 2 * e - (d ^ 2 + 2 * d * e) / 2) - z ^ 2 * (d ^ 2 * e) / 2
  refine ⟨fun z => P z / D z, ?_, ?_⟩
  · have hP : Continuous P := by dsimp only [P]; fun_prop
    have hD : Continuous D := by dsimp only [D]; fun_prop
    exact hP.continuousAt.div hD.continuousAt (by simp [D])
  · intro z hd he
    have hD : D z ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd) he
    have hform : glowinskiDiffusionFactor θ α β z = N z / D z := by
      simp only [glowinskiDiffusionFactor, splitDiffusionStageFactor, div_pow, div_mul_div_comm]
      rfl
    rw [hform]
    rw [div_eq_iff hD, add_mul, mul_assoc (z ^ 3), div_mul_cancel₀ _ hD]
    have hβ : β = 1 - α := by linarith only [hsum]
    have hpoly : N z - ((1 - z + z ^ 2 / 2) * D z + z ^ 3 * P z) =
        (β - α) * (θ ^ 2 - 2 * θ + 1 / 2) * z ^ 2 := by
      dsimp only [N, D, P, p, q, d, e]
      rw [hβ]
      ring
    apply sub_eq_zero.mp
    rw [hpoly]
    rcases horder with h | h <;> rw [h] <;> simp

/-- The distinguished time fraction satisfies the second-order condition. -/
theorem glowinski_distinguished_theta_quadratic :
    let θ : ℝ := 1 - 1 / Real.sqrt 2
    θ ^ 2 - 2 * θ + 1 / 2 = 0 := by
  intro θ
  let r : ℝ := 1 / Real.sqrt 2
  change (1 - r) ^ 2 - 2 * (1 - r) + 1 / 2 = 0
  have hr₂ : r ^ 2 = 1 / 2 := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  nlinarith only [hr₂]

end ScalarDiffusionModes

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

/-- The variable time grid in §10.2.3, including the initial and final endpoints. -/
def IsTimeGrid {N : ℕ} (τ : ℝ) (t : Fin (N + 1) → ℝ) : Prop :=
  t 0 = 0 ∧ t (Fin.last N) = τ ∧ StrictMono t

/-- The difference of two consecutive endpoint times. -/
def timeStepSize {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  t i.succ - t i.castSucc

/-- All steps of a strictly increasing grid are positive. -/
theorem timeStepSize_pos {N : ℕ} {τ : ℝ} {t : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid τ t) (i : Fin N) : 0 < timeStepSize t i :=
  sub_pos.mpr (ht.2.2 (Fin.castSucc_lt_succ (i := i)))

/-- The endpoint acceleration used as the old rate in the trapezoidal
method. On an exact unforced solution it equals the time derivative. -/
noncomputable def classicalMomentumRate {d : ℕ} (ν : ℝ)
    (u : FlowSpace d → FlowSpace d) (p : FlowSpace d → ℝ) : FlowSpace d → FlowSpace d :=
  fun x => ν • (Δ u) x - VectorField.transportDeriv u u x - (∇ p) x

private theorem endpointRate_rearrange {E : Type*} [AddCommGroup E] {a b c d : E}
    (h : a + b - c + d = 0) : c - b - d = a := by
  apply sub_eq_zero.mp
  calc
    c - b - d - a = -(a + b - c + d) := by abel
    _ = 0 := by rw [h, neg_zero]

/-- For an exact unforced solution, the stored classical endpoint rate is
the acceleration from the momentum equation. -/
theorem classicalMomentumRate_eq_acceleration {d : ℕ} {Ω : Set (FlowSpace d)} {I : Set ℝ}
    {ν : ℝ} {u a : ℝ → FlowSpace d → FlowSpace d} {p : ℝ → FlowSpace d → ℝ}
    (h : equation_10_1 Ω I 1 ν u a 0 p) {t : ℝ} (ht : t ∈ I) :
    EqOn (classicalMomentumRate ν (u t) (p t)) (a t) Ω := by
  intro x hx
  have hm := (h.2.2 t ht x hx).1
  simp only [one_smul, Pi.zero_apply] at hm
  exact endpointRate_rearrange hm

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

/-- The derivative of spatial kinetic energy pairs the componentwise $L^2$
time derivative with the current Sobolev velocity. -/
theorem kineticEnergy_derivative {u : ℝ → StokesVelocity Ω} {t : ℝ}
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
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
      Elliptic.load_apply_inner]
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

/-- The velocity mass identifies a Sobolev velocity with its spatial
$L^2$ equivalence class, with no kernel. -/
theorem velocityToL2_injective : Function.Injective (velocityToL2 Ω) := by
  intro u v h
  apply PiLp.ext
  intro i
  apply SobolevMultiIndex.fnL_injective
  exact congrArg (fun z : VelocityL2 Ω => z i) h

/-- The stored endpoint rate in §10.2.3, expressed in Galerkin mass
pairings on the homogeneous velocity tests. -/
def IsGalerkinMomentumRate (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (ν : ℝ) (u : StokesVelocity Ω) (p : StokesPressure Ω) (a : VelocityL2 Ω) : Prop :=
  ∀ v : homogeneousVelocitySpace Ω traceD,
    ⟪a, velocityToL2 Ω v⟫_ℝ =
      -(ν * stokesVelocityForm Ω u v) - navierStokesConvection Ω E u u v +
        stokesPressureForm Ω p v

/-- The component rate in the time-slice momentum equation is the
stored rate when expressed in the velocity mass pairing. -/
theorem isGalerkinMomentumRate_of_equation_10_9
    (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (g : StokesBoundaryValues σD) (ν : ℝ) (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (a : Fin d → StokesPressure Ω) (h : equation_10_9 Ω E traceD g ν a u p) :
    IsGalerkinMomentumRate Ω E traceD ν u p (WithLp.toLp 2 a) := by
  intro v
  have hv := h.2 v
  have hpair : ⟪WithLp.toLp 2 a, velocityToL2 Ω v⟫_ℝ = navierStokesLoad Ω a v := by
    rw [PiLp.inner_apply]
    change (∑ i, ⟪a i, velocityL2Component Ω i v⟫_ℝ) = _
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
      Elliptic.load_apply_inner]
    rfl
  rw [hpair]
  linarith only [hv]

set_option maxHeartbeats 1200000 in
-- Elaborating the coupled Sobolev, pressure, and velocity mass pairings needs a larger budget.
/-- With positive viscosity and a coercive gradient energy on homogeneous
velocities, the kinetic energy of a midpoint step with compatible endpoint constraints
decreases strictly whenever its velocity changes. -/
theorem midpoint_energy_strict_of_velocity_change
    (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) {k ν : ℝ}
    (hk : 0 < k) (hν : 0 < ν)
    (old next wind : StokesVelocity Ω) (p : StokesPressure Ω)
    (htrace₀ : traceD old = 0) (htrace₁ : traceD next = 0)
    (hdiv₀ : stokesPressureForm Ω p old = 0) (hdiv₁ : stokesPressureForm Ω p next = 0)
    (hpos : ∀ v : homogeneousVelocitySpace Ω traceD, v ≠ 0 →
      0 < stokesVelocityForm Ω v v)
    (hconv : navierStokesConvection Ω E wind (thetaInterpolant (1 / 2) old next)
      (thetaInterpolant (1 / 2) old next) = 0)
    (hm : ∀ v : homogeneousVelocitySpace Ω traceD,
      k⁻¹ * velocityMassPairing Ω (next - old) v +
        navierStokesConvection Ω E wind (thetaInterpolant (1 / 2) old next) v +
        ν * stokesVelocityForm Ω (thetaInterpolant (1 / 2) old next) v -
        stokesPressureForm Ω p v = 0)
    (hne : next ≠ old) : kineticEnergy Ω next < kineticEnergy Ω old := by
  let mid := thetaInterpolant (1 / 2) old next
  have htrace : traceD mid = 0 := by simp [mid, thetaInterpolant, htrace₀, htrace₁]
  have hdiv : stokesPressureForm Ω p mid = 0 := by simp [mid, thetaInterpolant, hdiv₀, hdiv₁]
  have hmid : mid ≠ 0 := by
    intro hz
    let d := next - old
    have hd : traceD d = 0 := by simp [d, htrace₀, htrace₁]
    have hdp : stokesPressureForm Ω p d = 0 := by simp [d, hdiv₀, hdiv₁]
    have ht := hm ⟨d, hd⟩
    change k⁻¹ * velocityMassPairing Ω d d + navierStokesConvection Ω E wind mid d +
      ν * stokesVelocityForm Ω mid d - stokesPressureForm Ω p d = 0 at ht
    rw [hz] at ht
    simp only [map_zero, zero_apply, mul_zero, add_zero, hdp, sub_zero, velocityMassPairing,
      real_inner_self_eq_norm_sq] at ht
    have hzero := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left
      (inv_ne_zero hk.ne')))
    exact hne (sub_eq_zero.mp ((velocityToL2_injective Ω) (hzero.trans (map_zero _).symm)))
  have hmid' : (⟨mid, htrace⟩ : homogeneousVelocitySpace Ω traceD) ≠ 0 := by
    intro hz
    apply hmid
    exact congrArg Subtype.val hz
  have hvisc : 0 < ν * k * stokesVelocityForm Ω mid mid :=
    mul_pos (mul_pos hν hk) (hpos ⟨mid, htrace⟩ hmid')
  have hmtest := hm ⟨mid, htrace⟩
  change k⁻¹ * velocityMassPairing Ω (next - old) mid + navierStokesConvection Ω E wind mid mid +
    ν * stokesVelocityForm Ω mid mid - stokesPressureForm Ω p mid = 0 at hmtest
  rw [hconv, hdiv, add_zero, sub_zero] at hmtest
  have he := (implicit_theta_energy Ω hk le_rfl hν.le old next hmtest).1
  rw [sub_self, zero_mul, add_zero] at he
  linarith only [he, hvisc]

end WeakTimeStepping

end ElmanSilvesterWathen.Chapter10
