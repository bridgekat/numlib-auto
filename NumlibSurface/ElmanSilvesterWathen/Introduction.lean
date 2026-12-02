/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.VectorField.Euclidean
import Mathlib.Analysis.Calculus.ParametricIntegral
import Numlib.Analysis.Sobolev.Boundary.GaussGreen.TensorFlux
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# Models of incompressible fluid flow

The introduction of [elman2014finite] defines the classical local equations for homogeneous
incompressible fluids and for transport of scalar quantities. Flow takes place in a Euclidean
domain. The velocity, pressure and forcing can depend on time. The equations for steady flow
use pressure divided by the constant fluid density, while the Stokes equations also absorb
viscosity into the velocity. The equations below are interior equations evaluated pointwise.
The no-penetration condition specifies vanishing normal velocity at the boundary.
Mass balance on interior control volumes yields the continuity equation. The pressure and
Newtonian tractions yield the inviscid and viscous local momentum equations by Gauss–Green.
The incompressible Newtonian stress has divergence equal to viscosity times the Laplacian.

## Deviations from the source

* **Newtonian shear stress** (correction). With the printed definition of the strain,
  its row divergence in incompressible flow is half the vector Laplacian. The stress uses
  twice the strain so that the dynamic viscosity is the coefficient of the Laplacian.
  See `ElmanSilvesterWathen.newtonianShearStress`.
* **Fluid potential** (correction). The negative line integral gives the book's convention
  $u=-\nabla\phi$. See `ElmanSilvesterWathen.flowPotential`.

The potential-flow results are in `ElmanSilvesterWathen.PotentialFlow`.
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

open MeasureTheory TopologicalSpace in
/-- **Pressure-force identity** of [elman2014finite]. Gauss–Green identifies
the integral of the pressure gradient with the outward surface traction
before the momentum balance applies its minus sign. -/
theorem integral_gradient_eq_boundary {Ω : Opens (FlowSpace n)} (B : BoundaryData Ω)
    {p : FlowSpace n → ℝ}
    (hp : ContinuousOn p (closure (Ω : Set (FlowSpace n))))
    (hp' : ContDiffOnClosure ℝ 1 p (Ω : Set (FlowSpace n))) :
    (∫ x in (Ω : Set (FlowSpace n)), (∇ p) x) =
      ∫ x, p x • B.ν x ∂B.σ := by
  obtain ⟨_, _, Dp, hDp, hEq⟩ := contDiffOnClosure_one_iff.mp hp'
  let toGrad := (InnerProductSpace.toDual ℝ (FlowSpace n)).symm
  have hvol : IntegrableOn (∇ p) (Ω : Set (FlowSpace n)) := by
    have hG := B.integrableOn_of_continuousOn (toGrad.continuous.comp_continuousOn hDp)
    refine hG.congr ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    change toGrad (Dp x) = toGrad (fderiv ℝ p x)
    rw [hEq hx]
  have hpint : Integrable p B.σ := by
    have H := hp.integrableOn_compact (B.isBounded.isCompact_closure) (μ := B.σ)
    have hσ : B.σ.restrict (closure (Ω : Set (FlowSpace n))) = B.σ :=
      Measure.restrict_eq_self_of_ae_mem (B.ae_mem_frontier.mono fun _ h =>
        frontier_subset_closure h)
    rwa [IntegrableOn, hσ] at H
  have hsurf : Integrable (fun x => p x • B.ν x) B.σ :=
    hpint.smul_bdd 1 B.aestronglyMeasurable_ν (B.ae_norm_ν.mono fun _ h => h.le)
  ext i
  let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
  have h₁ := proj.integral_comp_comm hvol
  have h₂ := proj.integral_comp_comm hsurf
  change proj (∫ x in (Ω : Set (FlowSpace n)), (∇ p) x) =
    proj (∫ x, p x • B.ν x ∂B.σ)
  rw [← h₁, ← h₂]
  have h := B.integral_fderiv_mul_add_eq hp hp' (v := fun _ => (1 : ℝ)) continuousOn_const
    (contDiff_const.contDiffOn.contDiffOnClosure Ω.isOpen) i
  simpa only [proj, EuclideanSpace.coe_proj, gradient_apply, fderiv_const_apply, zero_apply,
    PiLp.smul_apply, smul_eq_mul, mul_one, mul_zero, integral_zero, add_zero] using h

open MeasureTheory Metric TopologicalSpace in
private theorem eq_zero_of_ball_integrals_eq_zero {Ω : Set (FlowSpace n)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hΩ : IsOpen Ω) {F : FlowSpace n → H} (hF : ContinuousOn F Ω)
    (hzero : ∀ x r, 0 < r → closedBall x r ⊆ Ω → (∫ y in ball x r, F y) = 0) :
    Set.EqOn F 0 Ω := by
  intro x hx
  by_contra hxF
  have hn : 0 < ‖F x‖ := norm_pos_iff.mpr hxF
  let c := ‖F x‖ ^ 2 / 2
  let J : H →L[ℝ] ℝ := innerSL ℝ (F x)
  have hc : 0 < c := by dsimp [c]; positivity
  have hJx : c < J (F x) := by
    change ‖F x‖ ^ 2 / 2 < ⟪F x, F x⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact half_lt_self (sq_pos_of_pos hn)
  have hcont : ContinuousAt (fun y => J (F y)) x :=
    J.continuous.continuousAt.comp (hF.continuousAt (hΩ.mem_nhds hx))
  have hpos : {y | c < J (F y)} ∈ nhds x := hcont.preimage_mem_nhds (Ioi_mem_nhds hJx)
  have hN : Ω ∩ {y | c < J (F y)} ∈ nhds x := Filter.inter_mem (hΩ.mem_nhds hx) hpos
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp hN
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hclosed : closedBall x s ⊆ Ω := fun y hy =>
    (hsmall (closedBall_subset_ball (half_lt_self hr) hy)).1
  have hlocal : ∀ y ∈ ball x s, c ≤ J (F y) := fun y hy =>
    (hsmall (ball_subset_ball (half_le_self hr.le) hy)).2.le
  have hInt : IntegrableOn F (ball x s) :=
    ((hF.mono hclosed).integrableOn_compact (isCompact_closedBall x s)).mono_set
      ball_subset_closedBall
  have hIntJ : IntegrableOn (fun y => J (F y)) (ball x s) := J.integrable_comp hInt
  have : IsFiniteMeasure (volume.restrict (ball x s)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := volume)).ne
  have hle := integral_mono_ae (integrable_const (μ := volume.restrict (ball x s)) c) hIntJ
    ((ae_restrict_mem measurableSet_ball).mono fun y hy => hlocal y hy)
  have hJI := J.integral_comp_comm hInt
  rw [hzero x s hs hclosed, map_zero] at hJI
  have hmass : 0 < volume.real (ball x s) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hs).ne' measure_ball_lt_top.ne
  change (∫ y in ball x s, c) ≤ ∫ y in ball x s, J (F y) at hle
  rw [setIntegral_const, smul_eq_mul, hJI] at hle
  exact (not_lt_of_ge hle) (mul_pos hmass hc)

open MeasureTheory in
private theorem momentumResidual_eq_zero_iff {E : Type*} [AddCommGroup E] {a b c : E} :
    a + b - c = 0 ↔ a = -b + c := by
  constructor
  · intro h
    calc
      a = (a + b - c) - b + c := by abel
      _ = -b + c := by rw [h, zero_sub]
  · intro h
    rw [h]
    abel

open MeasureTheory in
private theorem integratedMomentumResidual_eq_zero
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Measure X} {a b c : X → E} {ρ : ℝ}
    (ha : Integrable a m) (hb : Integrable b m) (hc : Integrable c m)
    (h : ρ • (∫ x, a x ∂m) = -(∫ x, b x ∂m) + ρ • (∫ x, c x ∂m)) :
    (∫ x, ρ • a x + b x - ρ • c x ∂m) = 0 := by
  have ha' : Integrable (fun x => ρ • a x) m := Integrable.smul ρ ha
  have hc' : Integrable (fun x => ρ • c x) m := Integrable.smul ρ hc
  have hadd := integral_add ha' hb
  have hsub := integral_sub (ha'.add hb) hc'
  have hA : (∫ x, ρ • a x ∂m) = ρ • ∫ x, a x ∂m := integral_smul ρ a
  have hC : (∫ x, ρ • c x ∂m) = ρ • ∫ x, c x ∂m := integral_smul ρ c
  refine hsub.trans ?_
  change (∫ x, ρ • a x + b x ∂m) - (∫ x, ρ • c x ∂m) = 0
  rw [hadd, hA, hC]
  exact momentumResidual_eq_zero_iff.mpr h

private theorem normalizeEulerMomentum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : ρ ≠ 0) {a g f : E} (h : ρ • a + g - ρ • f = 0) :
    a = -(1 / ρ) • g + f := by
  have h' : ρ • a = -g + ρ • f := momentumResidual_eq_zero_iff.mp h
  have hs := congrArg (ρ⁻¹ • ·) h'
  simpa only [smul_smul, smul_add, smul_neg, inv_mul_cancel₀ hρ, one_smul, one_div, neg_smul]
    using hs

open MeasureTheory Metric TopologicalSpace in
private theorem pointwiseEulerMomentum_of_controlVolumes {Ω : Set (FlowSpace n)}
    (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : ρ ≠ 0)
    {acc force : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (ha : ContinuousOn acc Ω) (hf : ContinuousOn force Ω)
    (hp : ContDiffOn ℝ 1 p Ω)
    (hbalance : ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      ∃ B : BoundaryData (⟨ball x r, isOpen_ball⟩ : Opens (FlowSpace n)),
        ρ • (∫ y in ball x r, acc y) =
          -(∫ y, p y • B.ν y ∂B.σ) + ρ • (∫ y in ball x r, force y)) :
    ∀ x ∈ Ω, acc x = -(1 / ρ) • (∇ p) x + force x := by
  let G := ∇ p
  let F := fun y => ρ • acc y + G y - ρ • force y
  have hG : ContinuousOn G Ω := by
    have hder : ContinuousOn (fderiv ℝ p) Ω :=
      (hp.fderiv_of_isOpen hΩ (m := 0) (by decide)).continuousOn
    exact (InnerProductSpace.toDual ℝ (FlowSpace n)).symm.continuous.comp_continuousOn hder
  have hρc : ContinuousOn (fun _ : FlowSpace n => ρ) Ω := continuousOn_const
  have haρ : ContinuousOn (fun x => ρ • acc x) Ω := hρc.smul ha
  have hfρ : ContinuousOn (fun x => ρ • force x) Ω := hρc.smul hf
  have hFc : ContinuousOn F Ω := (haρ.add hG).sub hfρ
  have hBall (x : FlowSpace n) (r : ℝ) (hr : 0 < r) (hclosed : closedBall x r ⊆ Ω) :
      (∫ y in ball x r, F y) = 0 := by
    obtain ⟨B, hB⟩ := hbalance x r hr hclosed
    have hsubset : closure (ball x r) ⊆ Ω :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall).trans hclosed
    have hpC : ContDiffOn ℝ 1 p (closure (ball x r)) := hp.mono hsubset
    have hpress : (∫ y in ball x r, G y) = ∫ y, p y • B.ν y ∂B.σ :=
      integral_gradient_eq_boundary B hpC.continuousOn (hpC.contDiffOnClosure isOpen_ball)
    have hA : IntegrableOn acc (ball x r) := B.integrableOn_of_continuousOn (ha.mono hsubset)
    have hP : IntegrableOn G (ball x r) := B.integrableOn_of_continuousOn (hG.mono hsubset)
    have hV : IntegrableOn force (ball x r) := B.integrableOn_of_continuousOn (hf.mono hsubset)
    have hvol : ρ • (∫ y in ball x r, acc y) =
        -(∫ y in ball x r, G y) + ρ • (∫ y in ball x r, force y) := by
      rw [hpress]
      exact hB
    exact integratedMomentumResidual_eq_zero (a := acc) (b := G) (c := force)
      (ρ := ρ) hA hP hV hvol
  have hF := eq_zero_of_ball_integrals_eq_zero hΩ hFc hBall
  intro x hx
  exact normalizeEulerMomentum (g := G x) (a := acc x) (f := force x) hρ (hF hx)

open MeasureTheory Metric TopologicalSpace in
/-- **Integral Euler momentum balance** of [elman2014finite]. Balance on
each interior ball with a Gauss–Green surface yields the local Euler momentum
equation. The mass equation is supplied separately. -/
theorem eulerEquations_of_momentumBalance {I : Set ℝ} {Ω : Set (FlowSpace n)}
    (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ)
    {u f : ℝ × FlowSpace n → FlowSpace n} {p : ℝ × FlowSpace n → ℝ}
    (hu : ∀ t ∈ I, ContinuousOn (convectiveDerivative u u t) Ω)
    (hf : ∀ t ∈ I, ContinuousOn (fun y => f (t, y)) Ω)
    (hp : ∀ t ∈ I, ContDiffOn ℝ 1 (fun y => p (t, y)) Ω)
    (hdiv : ∀ t ∈ I, ∀ x ∈ Ω, EuclideanSpace.div (fun y => u (t, y)) x = 0)
    (hbalance : ∀ t ∈ I, ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      ∃ B : BoundaryData (⟨ball x r, isOpen_ball⟩ : Opens (FlowSpace n)),
        ρ • (∫ y in ball x r, convectiveDerivative u u t y) =
          -(∫ y, p (t, y) • B.ν y ∂B.σ) + ρ • (∫ y in ball x r, f (t, y))) :
    EulerEquations I Ω ρ u p f := by
  intro t ht x hx
  exact ⟨pointwiseEulerMomentum_of_controlVolumes hΩ hρ.ne'
    (hu t ht) (hf t ht) (hp t ht) (hbalance t ht) x hx, hdiv t ht x hx⟩

open Filter MeasureTheory TopologicalSpace in
/-- Conditions for differentiating the mass integral of a fixed region under
the integral sign. The time derivative is locally dominated by an integrable
function of position. -/
def HasDominatedDensityDerivative (ρ : ℝ × FlowSpace n → ℝ)
    (D : Set (FlowSpace n)) (t : ℝ) : Prop :=
  ∃ S ∈ nhds t, ∃ bound : FlowSpace n → ℝ,
    (∀ᶠ s in nhds t, AEStronglyMeasurable (fun x => ρ (s, x)) (volume.restrict D)) ∧
    IntegrableOn (fun x => ρ (t, x)) D ∧
    AEStronglyMeasurable (fun x => deriv (fun s => ρ (s, x)) t) (volume.restrict D) ∧
    IntegrableOn bound D ∧
    (∀ᵐ x ∂volume.restrict D, ∀ s ∈ S,
      HasDerivAt (fun τ => ρ (τ, x)) (deriv (fun τ => ρ (τ, x)) s) s ∧
      ‖deriv (fun τ => ρ (τ, x)) s‖ ≤ bound x)

set_option maxHeartbeats 900000 in
-- Dominated differentiation and Gauss–Green use instances for the restricted volume measure.
open MeasureTheory Metric TopologicalSpace in
/-- **Conservation of mass** of [elman2014finite]. Differentiating the mass
of each fixed interior region and applying Gauss–Green to its outward mass
flux gives the local continuity equation. -/
theorem continuityEquation_of_massBalance {I : Set ℝ} {Ω : Set (FlowSpace n)}
    (hΩ : IsOpen Ω) {ρ : ℝ × FlowSpace n → ℝ} {u : ℝ × FlowSpace n → FlowSpace n}
    (hρ : ∀ t ∈ I, ContinuousOn (fun x => deriv (fun s => ρ (s, x)) t) Ω)
    (hflux : ∀ t ∈ I, ContDiffOn ℝ 1 (fun x => ρ (t, x) • u (t, x)) Ω)
    (hregular : ∀ t ∈ I, ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      HasDominatedDensityDerivative ρ (ball x r) t)
    (hbalance : ∀ t ∈ I, ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      ∃ B : BoundaryData (⟨ball x r, isOpen_ball⟩ : Opens (FlowSpace n)),
        HasDerivAt (fun s => ∫ y in ball x r, ρ (s, y))
          (-(∫ y, ⟪ρ (t, y) • u (t, y), B.ν y⟫_ℝ ∂B.σ)) t) :
    continuityEquation I Ω ρ u := by
  intro t ht
  let v := fun y => ρ (t, y) • u (t, y)
  let d := fun y => deriv (fun s => ρ (s, y)) t
  have hd : ContinuousOn d Ω := hρ t ht
  have hV : ContDiffOn ℝ 1 v Ω := hflux t ht
  have hD : ContinuousOn (fderiv ℝ v) Ω :=
    (hV.fderiv_of_isOpen hΩ (m := 0) (by decide)).continuousOn
  have hdivv : ContinuousOn (EuclideanSpace.div v) Ω := by
    change ContinuousOn (fun y => ∑ i : Fin n, fderiv ℝ v y (EuclideanSpace.single i 1) i) Ω
    refine continuousOn_finsetSum _ fun i _ => ?_
    let ei : FlowSpace n := EuclideanSpace.single i 1
    let eval := (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ (FlowSpace n) ei)
    exact eval.continuous.comp_continuousOn hD
  have h := eq_zero_of_ball_integrals_eq_zero hΩ (hd.add hdivv) (fun x r hr hclosed => by
    obtain ⟨S, hS, bound, hmeas, hInt, hderivMeas, hbound, hdiff⟩ :=
      hregular t ht x r hr hclosed
    obtain ⟨B, hB⟩ := hbalance t ht x r hr hclosed
    have htime := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hmeas hInt hderivMeas
      (hdiff.mono fun y hy s hs => (hy s hs).2) hbound
      (hdiff.mono fun y hy s hs => (hy s hs).1)
    have hsubset : closure (ball x r) ⊆ Ω :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall).trans hclosed
    have hvC : ContDiffOn ℝ 1 v (closure (ball x r)) := (hflux t ht).mono hsubset
    have hgreen : (∫ y in ball x r, EuclideanSpace.div v y) = ∫ y, ⟪v y, B.ν y⟫_ℝ ∂B.σ :=
      B.integral_div_eq v hvC.continuousOn (hvC.contDiffOnClosure isOpen_ball)
    have hdivInt := B.integrableOn_of_continuousOn (hdivv.mono hsubset)
    have hEq : (∫ y in ball x r, d y) = -(∫ y, ⟪v y, B.ν y⟫_ℝ ∂B.σ) :=
      htime.2.unique hB
    change (∫ y in ball x r, d y + EuclideanSpace.div v y) = 0
    rw [integral_add htime.1 hdivInt, hEq, hgreen, neg_add_cancel])
  exact h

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

/-- With constant viscosity, the row divergence of the Newtonian shear stress
is the vector Laplacian times viscosity on an incompressible open domain. -/
theorem newtonianShearStress_divergence {Ω : Set (FlowSpace n)} (hΩ : IsOpen Ω)
    (μ κ : ℝ) {u : FlowSpace n → FlowSpace n} (hu : ContDiffOn ℝ 2 u Ω)
    (hdiv : Set.EqOn (EuclideanSpace.div u) 0 Ω) {x : FlowSpace n} (hx : x ∈ Ω) :
    tensorDivergence (newtonianShearStress μ κ u) x = μ • Δ u x := by
  have hΩx : ∀ᶠ y in nhds x, y ∈ Ω := hΩ.mem_nhds hx
  have hStress : newtonianShearStress μ κ u =ᶠ[nhds x] (2 * μ) • strain u :=
    hΩx.mono fun _ hy => newtonianShearStress_of_divergence_eq_zero μ κ (hdiv hy)
  have hTrace : (fun y => Matrix.trace (jacobian u y)) =ᶠ[nhds x] (fun _ => (0 : ℝ)) :=
    hΩx.mono fun _ hy => hdiv hy
  have hGradient : (∇ fun y => Matrix.trace (jacobian u y)) x = 0 := by
    rw [gradient, hTrace.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, map_zero]
  have hDivergence : tensorDivergence (newtonianShearStress μ κ u) x =
      tensorDivergence ((2 * μ) • strain u) x := by
    ext i
    simp only [tensorDivergence_apply, hStress.fderiv_eq (𝕜 := ℝ)]
  rw [hDivergence, tensorDivergence_const_smul,
    tensorDivergence_strain (hu.contDiffAt (hΩ.mem_nhds hx)), hGradient, add_zero, smul_smul,
    show 2 * μ * (1 / 2) = μ by ring]

set_option maxHeartbeats 400000 in
-- Use the finite coordinate representation of the tensor-valued derivative.
/-- The Newtonian stress of a spatially $C^2$ velocity is of class $C^1$. -/
theorem contDiffOn_newtonianShearStress {Ω : Set (FlowSpace n)} (hΩ : IsOpen Ω)
    (μ κ : ℝ) {u : FlowSpace n → FlowSpace n} (hu : ContDiffOn ℝ 2 u Ω) :
    ContDiffOn ℝ 1 (fun (x : FlowSpace n) (i j : Fin n) => newtonianShearStress μ κ u x i j) Ω := by
  have hD := hu.fderiv_of_isOpen hΩ (m := 1) (by decide)
  have hJ (i j : Fin n) : ContDiffOn ℝ 1 (fun x => jacobian u x i j) Ω := by
    let Q : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
    let e : FlowSpace n := EuclideanSpace.single j 1
    change ContDiffOn ℝ 1 (Q ∘ fun x => fderiv ℝ u x e) Ω
    exact Q.contDiff.comp_contDiffOn (hD.clm_apply (contDiffOn_const (c := e)))
  have hstrain (i j : Fin n) : ContDiffOn ℝ 1 (fun x => strain u x i j) Ω := by
    simpa only [strain_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hJ i j |>.add (hJ j i)).const_smul (2⁻¹ : ℝ)
  have htrace : ContDiffOn ℝ 1 (fun x => Matrix.trace (rateOfStrain u x)) Ω := by
    change ContDiffOn ℝ 1 (fun x => ∑ i : Fin n, strain u x i i) Ω
    exact ContDiffOn.sum (fun i _ => hstrain i i)
  apply contDiffOn_pi'
  intro i
  apply contDiffOn_pi'
  intro j
  change ContDiffOn ℝ 1 (fun x => (2 * μ) * strain u x i j +
    (κ * Matrix.trace (rateOfStrain u x)) * (1 : Matrix (Fin n) (Fin n) ℝ) i j) Ω
  exact ((hstrain i j).const_smul (2 * μ)).add
    ((htrace.const_smul κ).mul contDiffOn_const)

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

open MeasureTheory Metric TopologicalSpace in
open scoped Matrix in
/-- **Viscous momentum balance** in [elman2014finite], Introduction.
The traction on every interior control volume consists of outward Newtonian
stress and inward pressure. Its balance with the material acceleration and body
force gives the local incompressible Navier–Stokes equations. -/
theorem navierStokes_of_momentumBalance {I : Set ℝ} {Ω : Set (FlowSpace n)}
    (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (μ κ : ℝ)
    {u f : ℝ × FlowSpace n → FlowSpace n} {p : ℝ × FlowSpace n → ℝ}
    (hu : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y => u (t, y)) Ω)
    (ha : ∀ t ∈ I, ContinuousOn (convectiveDerivative u u t) Ω)
    (hf : ∀ t ∈ I, ContinuousOn (fun y => f (t, y)) Ω)
    (hp : ∀ t ∈ I, ContDiffOn ℝ 1 (fun y => p (t, y)) Ω)
    (hdiv : ∀ t ∈ I, Set.EqOn (EuclideanSpace.div (fun y => u (t, y))) 0 Ω)
    (hbalance : ∀ t ∈ I, ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      let T : FlowSpace n → Fin n → Fin n → ℝ := newtonianShearStress μ κ (fun y => u (t, y))
      ∃ B : BoundaryData (⟨ball x r, isOpen_ball⟩ : Opens (FlowSpace n)),
        ρ • (∫ y in ball x r, convectiveDerivative u u t y) =
          -(∫ y, p (t, y) • B.ν y ∂B.σ) +
            (∫ y, WithLp.toLp 2 (T y *ᵥ (fun j => B.ν y j)) ∂B.σ) +
            ρ • (∫ y in ball x r, f (t, y))) :
    NavierStokesEquations I Ω ρ μ u p f := by
  intro t ht
  let T : FlowSpace n → Fin n → Fin n → ℝ := newtonianShearStress μ κ (fun y => u (t, y))
  let F := fun y => f (t, y)
  let S := tensorDivergence T
  let Ftotal := fun y => ρ⁻¹ • S y + F y
  have hT : ContDiffOn ℝ 1 T Ω := contDiffOn_newtonianShearStress hΩ μ κ (hu t ht)
  have hS : ContinuousOn S Ω := continuousOn_tensorDivergence hΩ hT
  have hρc : ContinuousOn (fun _ : FlowSpace n => ρ⁻¹) Ω := continuousOn_const
  have hscaled : ContinuousOn (fun y => ρ⁻¹ • S y) Ω := hρc.smul hS
  have hFtotal : ContinuousOn Ftotal Ω := hscaled.add (hf t ht)
  have hcontrol (x : FlowSpace n) (r : ℝ) (hr : 0 < r) (hx : closedBall x r ⊆ Ω) :
      ∃ B : BoundaryData (⟨ball x r, isOpen_ball⟩ : Opens (FlowSpace n)),
        ρ • (∫ y in ball x r, convectiveDerivative u u t y) =
          -(∫ y, p (t, y) • B.ν y ∂B.σ) + ρ • (∫ y in ball x r, Ftotal y) := by
    obtain ⟨B, hbalance⟩ := hbalance t ht x r hr hx
    have hsubset : closure (ball x r) ⊆ Ω :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall).trans hx
    have hTc : ContDiffOn ℝ 1 T (closure (ball x r)) := hT.mono hsubset
    have hSint : IntegrableOn S (ball x r) :=
      B.integrableOn_of_continuousOn (hS.mono hsubset)
    have hFint : IntegrableOn F (ball x r) :=
      B.integrableOn_of_continuousOn ((hf t ht).mono hsubset)
    have hth : (∫ y in ball x r, S y) =
        ∫ y, WithLp.toLp 2 (T y *ᵥ (fun j => B.ν y j)) ∂B.σ :=
      B.integral_tensorDivergence_eq_boundary hTc.continuousOn
        (hTc.contDiffOnClosure isOpen_ball)
    have hpull : ρ • (∫ y in ball x r, Ftotal y) =
        (∫ y in ball x r, S y) + ρ • (∫ y in ball x r, F y) := by
      change ρ • (∫ y in ball x r, ρ⁻¹ • S y + F y) = _
      have hsint : IntegrableOn (fun y => ρ⁻¹ • S y) (ball x r) := Integrable.smul ρ⁻¹ hSint
      have hsum := integral_add hsint hFint
      have hsmul : (∫ y in ball x r, ρ⁻¹ • S y) = ρ⁻¹ • ∫ y in ball x r, S y :=
        integral_smul ρ⁻¹ S
      rw [hsum, hsmul, smul_add, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    refine ⟨B, ?_⟩
    rw [hpull, hth, ← add_assoc]
    exact hbalance
  intro x hx
  have hm := pointwiseEulerMomentum_of_controlVolumes hΩ hρ.ne'
    (ha t ht) hFtotal (hp t ht) hcontrol x hx
  refine ⟨?_, hdiv t ht hx⟩
  rw [hm]
  change ρ • (-(1 / ρ) • (∇ fun y => p (t, y)) x + (ρ⁻¹ • S x + F x)) = _
  have hSx : S x = μ • (Δ fun y => u (t, y)) x :=
    newtonianShearStress_divergence hΩ μ κ (hu t ht) (hdiv t ht) hx
  simp only [one_div, smul_add, neg_smul, smul_neg, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul, one_smul, hSx, ← add_assoc]
  rfl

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
