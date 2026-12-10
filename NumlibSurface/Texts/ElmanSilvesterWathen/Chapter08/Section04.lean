/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesCellResiduals
import Numlib.Analysis.Sobolev.Boundary.Polygon.FluxResidual
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Elman, Silvester and Wathen, Section 8.4: Error analysis for enclosed flow

The pressure space is a chosen subspace of $L^2$ representing the pressure gauge. For enclosed flow
the continuous velocity space is the kernel of the full essential trace, and the conforming discrete
velocity space lies in this kernel. This material accompanies Chapter 8 of [elman2014finite].

## Deviations from the source

* The body-force functional in (8.52) is a volume integral, as in (8.10).
* The small-data uniqueness argument uses a strict margin, a load bound on the specified continuity
  kernel, and convection cancellation there.
* The small-data estimates are at a fixed viscosity.
* The localized residual uses half the sum of the two outward tractions on each interior edge
  incidence. The printed natural-boundary sign in (8.62) would need reversing to use the subtraction
  convention of (8.63) with zero datum. The enclosed case has only essential exterior edges.

## Not formalized

* Continuous existence in the full homogeneous trace kernel and realization of the convection
  bounds, cancellation, and Stokes stability on concrete domains.
* Transfer of the fixed-viscosity estimate to the unscaled gradient and pressure quotient norms.
* **Section 8.4.1, general stabilized rates and estimator reliability.** These estimates require
  mesh-uniform stability of the linearized branch and residual liftings at cell interfaces.

* **Remark 8.3, physical symmetry-breaking branches.** These require a symmetric branch with
  verified transversality and mesh-uniform augmented stability.
* **Remark 8.7, layer and corner rates for the step flow.** These require a physical finite-channel
  Blasius limit and a singular expansion for the Navier–Stokes solution.
* **Equations (8.62)–(8.63), residual localization on additional meshes.** The facet estimates need
  physical trace and lifting bounds for fitted polyhedral partitions.
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory TopologicalSpace

noncomputable section

variable {n : ℕ} (Ω : Opens (FlowSpace n)) (E : NavierStokesL4Embedding Ω)
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "c" => navierStokesConvection Ω E

/-- **Equation (8.51)** of [elman2014finite]. The viscosity-weighted
Dirichlet form and the negative pressure–divergence coupling. The coupling
takes pressure as its first argument. -/
def navierStokesEnergyForms (ν : ℝ) :
    (U →L[ℝ] U →L[ℝ] ℝ) × (P →L[ℝ] U →L[ℝ] ℝ) :=
  (ν • a, -b)

/-- **Equations (8.53)–(8.54)** of [elman2014finite]. The homogeneous
mixed equations on a specified velocity space and pressure gauge. -/
def IsEnclosedNavierStokesSolution
    {X : Submodule ℝ U} {Q : Submodule ℝ P}
    (ν : ℝ) (ℓ : U →L[ℝ] ℝ) (u : X) (p : Q) : Prop :=
  (∀ v : X, ν * a u v + c u u v - b p v = ℓ v) ∧
    ∀ q : Q, b q u = 0

/-- The homogeneous specialization of the discrete Navier–Stokes formulation. -/
theorem isEnclosedNavierStokesSolution_iff_discrete
    {X : Submodule ℝ U} {Q : Submodule ℝ P}
    (ν : ℝ) (ℓ : U →L[ℝ] ℝ) (u : X) (p : Q) :
    IsEnclosedNavierStokesSolution Ω E ν ℓ u p ↔
      IsDiscreteNavierStokes Ω E ℓ ν 0 u p := by
  simp only [IsEnclosedNavierStokesSolution, IsDiscreteNavierStokes, zero_add]

/-- **Equations (8.53)–(8.54)** of [elman2014finite]. On the physical full
homogeneous trace space, the all-$L^2$ formulation is equivalent to testing
with mean-zero pressures and replacing the pressure by its mean-zero representative. -/
theorem enclosedNavierStokes_fullTrace_meanZero_equiv
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] {B : BoundaryData Ω}
    (T : B.TraceFamily) (ν : ℝ) (ℓ : U →L[ℝ] ℝ)
    (u : (stokesBoundaryTrace Ω T Set.univ).ker) (p : P) :
    IsEnclosedNavierStokesSolution Ω E ν ℓ u (⟨p, Submodule.mem_top⟩ : (⊤ : Submodule ℝ P)) ↔
      IsEnclosedNavierStokesSolution Ω E ν ℓ u
        (⟨stokesPressureMeanZeroProjection Ω p, stokesPressureMeanZeroProjection_mem Ω p⟩ :
          stokesMeanZeroPressure Ω) := by
  have hp (v : (stokesBoundaryTrace Ω T Set.univ).ker) :
      b (stokesPressureMeanZeroProjection Ω p) v = b p v :=
    stokesPressureForm_meanZeroProjection_eq Ω p
      (stokesDivergence_integral_eq_zero_of_fullTrace Ω T v.property)
  have hu := stokesFullDirichlet_divergenceTesting_iff Ω T u.property
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨fun v => ?_, hu.mpr fun q => hd ⟨q, Submodule.mem_top⟩⟩
    simpa only [Subtype.coe_mk, hp] using hm v
  · rintro ⟨hm, hd⟩
    refine ⟨fun v => ?_, fun q => hu.mp hd q⟩
    simpa only [Subtype.coe_mk, hp] using hm v

/-- A conforming discrete velocity subspace of the homogeneous enclosure is
equivalently one on which every scalar component trace vanishes. -/
theorem enclosedNavierStokes_conforming_iff {B : BoundaryData Ω} (T : B.TraceFamily)
    (X : Submodule ℝ U) :
    X ≤ (stokesBoundaryTrace Ω T Set.univ).ker ↔
      ∀ v : X, ∀ i, T.traceL 2 ENNReal.ofNat_ne_top ((v : U) i) = 0 := by
  constructor
  · intro h v
    exact (stokesFullTrace_eq_zero_iff Ω T v).mp (h v.property)
  · intro h v hv
    exact (stokesFullTrace_eq_zero_iff Ω T v).mpr (h ⟨v, hv⟩)

/-- **Equation (8.59)** of [elman2014finite]. The Stokes part of the
mixed form with viscosity-weighted diffusion. -/
def navierStokesStokesForm (ν : ℝ) (u : U) (p : P) (v : U) (q : P) : ℝ :=
  (navierStokesEnergyForms Ω ν).1 u v +
    (navierStokesEnergyForms Ω ν).2 q u + (navierStokesEnergyForms Ω ν).2 p v

/-- The Stokes part of the Navier–Stokes form evaluates as the stated viscous and pressure pairings.
-/
@[simp] theorem navierStokesStokesForm_apply (ν : ℝ) (u : U) (p : P) (v : U) (q : P) :
    navierStokesStokesForm Ω ν u p v q = ν * a u v - b q u - b p v := by
  simp only [navierStokesStokesForm, navierStokesEnergyForms, smul_apply,
    neg_apply, smul_eq_mul, sub_eq_add_neg]

set_option maxHeartbeats 1000000 in
-- Expand both mixed rows on their respective test subspaces.
/-- **Equation (8.61)** of [elman2014finite]. The exact mixed error has the
Stokes residual and the difference of the convection terms. The comparison
pair can be any pair of ambient fields. -/
theorem equation_8_61 {X : Submodule ℝ U} {Q : Submodule ℝ P}
    {ν : ℝ} {ℓ : U →L[ℝ] ℝ} {u : X} {p : Q}
    (hu : IsEnclosedNavierStokesSolution Ω E ν ℓ u p)
    (uh : U) (ph : P) (v : X) (q : Q) :
    navierStokesStokesForm Ω ν ((u : U) - uh) ((p : P) - ph) v q +
      convectionDifference Ω E uh ((u : U) - uh) v =
      ℓ v - ν * a uh v - c uh uh v + b ph v + b q uh := by
  have hvel := hu.1 v
  have hpres := hu.2 q
  simp only [navierStokesStokesForm_apply, convectionDifference, add_sub_cancel, map_sub, sub_apply]
  linarith only [hvel, hpres]

/-- The gradient energy seminorm used in (8.55) and (8.68). -/
noncomputable abbrev navierStokesGradientNorm (u : U) : ℝ :=
  navierStokesVelocityGradientNorm Ω u

local notation "G" => navierStokesGradientNorm Ω

private theorem gradientNorm_sq (u : U) : G u ^ 2 = a u u :=
  Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω u)

/-- Testing with the velocity bounds its gradient norm by the load bound
divided by viscosity when the diagonal convection term cancels. -/
theorem enclosedNavierStokes_gradient_le {X : Submodule ℝ U} {Q : Submodule ℝ P}
    {ν F : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) {ℓ : U →L[ℝ] ℝ}
    {u : X} {p : Q} (hload : |ℓ u| ≤ F * G u)
    (hu : IsEnclosedNavierStokesSolution Ω E ν ℓ u p)
    (hcancel : c u u u = 0) : G u ≤ F / ν := by
  have hvel := hu.1 u
  rw [hcancel, hu.2 p, add_zero, sub_zero, ← gradientNorm_sq Ω] at hvel
  have hbound := (le_abs_self (ℓ u)).trans hload
  rw [← hvel] at hbound
  by_cases hzero : G u = 0
  · rw [hzero]
    exact div_nonneg hF hν.le
  · have hpos : 0 < G u := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    apply (le_div_iff₀' hν).2
    apply le_of_mul_le_mul_right _ hpos
    simpa only [pow_two, mul_assoc] using hbound

set_option maxHeartbeats 1400000 in
-- The energy comparison combines both weak momentum rows.
/-- **Lemma 8.10** of [elman2014finite], with the convection bound on all
homogeneous triples. The comparison velocity can have nonzero weak divergence. -/
theorem lemma_8_10 {X : Submodule ℝ U} {Q : Submodule ℝ P}
    {ν F Γ : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 < Γ)
    (hsmall : Γ * F ≤ ν ^ 2) {ℓ : U →L[ℝ] ℝ}
    (hload : ∀ v : X, (∀ q : Q, b q v = 0) → |ℓ v| ≤ F * G v)
    (hconv : ∀ z w v : X, |c z w v| ≤ Γ * G z * G w * G v)
    {u : X} {p : Q} (hu : IsEnclosedNavierStokesSolution Ω E ν ℓ u p)
    (hcancel : c u u u = 0) (uh v : X) :
    G u ≤ ν / Γ ∧
      |convectionDifference Ω E uh ((u : U) - (uh : U)) v| ≤
        (2 * ν + Γ * G ((u : U) - (uh : U))) * G ((u : U) - (uh : U)) * G v := by
  let e := u - uh
  have hs : Γ * G u ≤ ν := by
    have he := enclosedNavierStokes_gradient_le Ω E hν hF (hload u hu.2) hu hcancel
    calc
      Γ * G u ≤ Γ * (F / ν) := mul_le_mul_of_nonneg_left he hΓ.le
      _ = (Γ * F) / ν := by rw [mul_div_assoc]
      _ ≤ ν := (div_le_iff₀ hν).2 (by simpa only [pow_two] using hsmall)
  refine ⟨(le_div_iff₀' hΓ).2 hs, ?_⟩
  change |convectionDifference Ω E uh (e : U) v| ≤ (2 * ν + Γ * G e) * G e * G v
  have hEq : convectionDifference Ω E uh (e : U) v =
      c e u v + c u e v - c e e v := by
    have he : (uh : U) = (u : U) - (e : U) := by
      change (uh : U) = (u : U) - ((u : U) - (uh : U))
      abel
    have hsum : (uh : U) + (e : U) = u := add_sub_cancel (uh : U) (u : U)
    have hh : c uh uh v = c ((u : U) - e) ((u : U) - e) v :=
      congrArg₂ (fun x y : U => c x y v) he he
    simp only [convectionDifference, hsum, hh, map_sub, sub_apply]
    ring
  have hv : 0 ≤ G v := Real.sqrt_nonneg _
  have he : 0 ≤ G e := Real.sqrt_nonneg _
  have hc₁ := hconv e u v
  have hc₂ := hconv u e v
  have hc₃ := hconv e e v
  rw [hEq]
  calc
    _ ≤ |c e u v + c u e v| + |c e e v| := abs_sub _ _
    _ ≤ (|c e u v| + |c u e v|) + |c e e v| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (Γ * G e * G u * G v + Γ * G u * G e * G v) + Γ * G e * G e * G v :=
      add_le_add (add_le_add hc₁ hc₂) hc₃
    _ = (2 * (Γ * G u) + Γ * G e) * G e * G v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hs]) he) hv

private theorem energy_square_eq_zero {ν μ d t : ℝ} (hpos : 0 < ν - μ)
    (heq : ν * d ^ 2 + t = 0) (hle : -t ≤ μ * d ^ 2) : d ^ 2 = 0 := by
  have hn : (ν - μ) * d ^ 2 ≤ 0 := by nlinarith only [heq, hle]
  exact le_antisymm (nonpos_of_mul_nonpos_right hn hpos) (sq_nonneg _)

set_option maxHeartbeats 1400000 in
-- Reconstruct the pressure after proving equality of the velocities.
/-- A strict small-data margin yields uniqueness in the chosen mixed space.
The cancellation hypothesis is imposed on the discrete continuity kernel
when this result is used for a Galerkin pair. -/
theorem enclosedNavierStokes_smallData_unique {X : Submodule ℝ U} {Q : Submodule ℝ P}
    {ν F Γ : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hsmall : Γ * F < ν ^ 2) {ℓ : U →L[ℝ] ℝ}
    (hload : ∀ v : X, (∀ q : Q, b q v = 0) → |ℓ v| ≤ F * G v)
    (hconv : ∀ z w v : X, |c z w v| ≤ Γ * G z * G w * G v)
    (hcancel : ∀ z : X, (∀ q : Q, b q z = 0) → ∀ v : X, c z v v = 0)
    (hgrad : ∀ z : X, a z z = 0 → z = 0)
    (hpressure : ∀ q : Q, (∀ v : X, b q v = 0) → q = 0)
    {u w : X} {p r : Q}
    (hu : IsEnclosedNavierStokesSolution Ω E ν ℓ u p)
    (hw : IsEnclosedNavierStokesSolution Ω E ν ℓ w r) :
    u = w ∧ p = r := by
  let e := u - w
  have heq : (u : U) = (w : U) + (e : U) := (add_sub_cancel (w : U) (u : U)).symm
  have hC : c u u e - c w w e = c e u e := by
    have h₁ : c u u e = c (w + e : U) u e :=
      congrArg (fun x : U => c x u e) heq
    have h₂ : c w u e = c w (w + e : U) e :=
      congrArg (fun x : U => c w x e) heq
    rw [map_add, add_apply, add_apply] at h₁
    rw [map_add, add_apply, hcancel w hw.2 e, add_zero] at h₂
    linarith only [h₁, h₂]
  have hdiff : ν * a e e + c e u e = 0 := by
    have hp : b p e = 0 := by
      change b p ((u : U) - w) = 0
      rw [map_sub, hu.2 p, hw.2 p, sub_self]
    have hr : b r e = 0 := by
      change b r ((u : U) - w) = 0
      rw [map_sub, hu.2 r, hw.2 r, sub_self]
    have ha : a e e = a u e - a w e := by
      change a ((u : U) - w) e = _
      rw [map_sub, sub_apply]
    have h₁ := hu.1 e
    have h₂ := hw.1 e
    rw [hp, sub_zero] at h₁
    rw [hr, sub_zero] at h₂
    rw [ha, mul_sub]
    linarith only [h₁, h₂, hC]
  have hpos : 0 < ν - Γ * G u := by
    have h := enclosedNavierStokes_gradient_le Ω E hν hF (hload u hu.2) hu (hcancel u hu.2 u)
    apply sub_pos.mpr
    exact (mul_le_mul_of_nonneg_left h hΓ).trans_lt (by
      rw [← mul_div_assoc, div_lt_iff₀ hν, ← pow_two]
      exact hsmall)
  have hbd := (neg_le_abs (c e u e)).trans (hconv e u e)
  have hE : ν * G e ^ 2 + c e u e = 0 := by
    rw [gradientNorm_sq Ω]
    exact hdiff
  have hbd' : -c e u e ≤ (Γ * G u) * G e ^ 2 := hbd.trans_eq (by ring)
  have h0 := energy_square_eq_zero hpos hE hbd'
  have he : e = 0 := hgrad e ((gradientNorm_sq Ω (e : U)).symm.trans h0)
  have huv : u = w := sub_eq_zero.mp he
  subst w
  refine ⟨rfl, sub_eq_zero.mp (hpressure (p - r) fun v => ?_)⟩
  have h₁ := hu.1 v
  have h₂ := hw.1 v
  change b ((p : P) - r) v = 0
  rw [map_sub, sub_apply]
  linarith only [h₁, h₂]

private theorem unique_fixedPoint_closedBall {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f : V → V) {R K : ℝ} (hR : 0 ≤ R) (hK₀ : 0 ≤ K) (hK : K < 1)
    (hmap : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ R)
    (hLip : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ K * ‖x - y‖) :
    ∃! x, ‖x‖ ≤ R ∧ f x = x := by
  let S := Metric.closedBall (0 : V) R
  let k : NNReal := ⟨K, hK₀⟩
  have hz : (0 : V) ∈ S := by simpa [S] using hR
  have hf : Set.MapsTo f S S := by
    intro x hx
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using
      hmap x (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx)
  have hcontract : ContractingWith k (hf.restrict f S S) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f (x : V)) (f (y : V)) ≤ K * dist (x : V) (y : V)
    rw [dist_eq_norm, dist_eq_norm]
    exact hLip _ _
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using x.property)
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using y.property)
  obtain ⟨x, hxS, hx, _, _⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hf hz (edist_ne_top _ _)
  have hxR : ‖x‖ ≤ R := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hxS
  refine ⟨x, ⟨hxR, hx⟩, fun y hy => ?_⟩
  have h := hLip _ _ hy.1 hxR
  have heq : f x = x := hx
  rw [hy.2, heq] at h
  have hn : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private theorem diagonal_convection_norm_sub_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (C : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    {Γ : ℝ} (hC : ∀ z w, ‖C z w‖ ≤ Γ * ‖z‖ * ‖w‖) (x y : V) :
    ‖C x x - C y y‖ ≤ Γ * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have he : C x x - C y y = C (x - y) x + C y (x - y) := by
    simp only [map_sub, sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖C (x - y) x‖ + ‖C y (x - y)‖ := norm_add_le _ _
    _ ≤ Γ * ‖x - y‖ * ‖x‖ + Γ * ‖y‖ * ‖x - y‖ := add_le_add (hC _ _) (hC _ _)
    _ = _ := by ring


section GalerkinContraction

private theorem pair_fst_norm_le {X : Submodule ℝ U} {Q : Submodule ℝ P}
    (z : StokesDiscretePair Ω X Q) : ‖z.fst‖ ≤ ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L1 (x := z)]
  exact le_add_of_nonneg_right (norm_nonneg _)

set_option synthInstance.maxHeartbeats 200000 in
-- Resolve the mixed Sobolev and pressure pair instances.
set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
-- Apply the Stokes stability estimate to the difference of the responses.
private theorem stokes_response_norm_sub {X : Submodule ℝ U} {Q : Submodule ℝ P} {γ : ℝ}
    (hB : stokesBStability Ω X Q γ)
    {ℓ m : U →L[ℝ] ℝ} {x y : StokesDiscretePair Ω X Q}
    (hx : mixedStokesGalerkin Ω ℓ 0 x.fst x.snd)
    (hy : mixedStokesGalerkin Ω m 0 y.fst y.snd) :
    γ * ‖x - y‖ ≤ ‖ℓ - m‖ := by
  have hx' := (mixedStokesGalerkin_iff_mixed Ω ℓ 0 x.fst x.snd).mp hx
  have hy' := (mixedStokesGalerkin_iff_mixed Ω m 0 y.fst y.snd).mp hy
  refine (hB (x - y)).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_)
  have hxz : stokesDiscreteMixedForm Ω X Q x z = ℓ z.fst := by
    simpa only [stokesDiscreteMixedForm_apply, zero_add, stokesMixedLoad_apply]
      using hx' z.fst z.snd
  have hyz : stokesDiscreteMixedForm Ω X Q y z = m z.fst := by
    simpa only [stokesDiscreteMixedForm_apply, zero_add, stokesMixedLoad_apply]
      using hy' z.fst z.snd
  rw [map_sub, sub_apply, hxz, hyz, ← sub_apply]
  exact ((ℓ - m).le_opNorm (z.fst : U)).trans
    (mul_le_mul_of_nonneg_left (pair_fst_norm_le Ω z) (norm_nonneg _))

set_option maxHeartbeats 1000000 in
-- Unfold the scaled momentum and continuity equations on the discrete pair.
private theorem scaled_stokes_response_iff {X : Submodule ℝ U} {Q : Submodule ℝ P} {ν : ℝ}
    (hν : ν ≠ 0)
    (ℓ : U →L[ℝ] ℝ) (z : StokesDiscretePair Ω X Q) :
    mixedStokesGalerkin Ω (ℓ - (ν⁻¹ ^ 2) • c z.fst z.fst) 0 z.fst z.snd ↔
      IsEnclosedNavierStokesSolution Ω E ν ℓ (ν⁻¹ • z.fst) z.snd := by
  have hν' : ν⁻¹ ≠ 0 := inv_ne_zero hν
  unfold mixedStokesGalerkin IsEnclosedNavierStokesSolution
  simp only [zero_add, Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul, sub_apply]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun v => ?_, fun q => by rw [h₂, mul_zero]⟩
    have hv := h₁ v
    rw [← mul_assoc, mul_inv_cancel₀ hν, one_mul, ← mul_assoc, ← pow_two]
    linarith only [hv]
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun v => ?_, fun q => (mul_eq_zero.mp (h₂ q)).resolve_left hν'⟩
    have hv := h₁ v
    rw [← mul_assoc, mul_inv_cancel₀ hν, one_mul, ← mul_assoc, ← pow_two] at hv
    linarith only [hv]

set_option synthInstance.maxHeartbeats 200000 in
-- Resolve the mixed Sobolev and pressure pair instances.
set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
-- Build a contraction from the mixed Stokes response and the trilinear form.
/-- A small-data Galerkin problem has a unique solution in a specified closed
ball. The variable pairs the scaled velocity $\nu u_h$ with the physical
pressure $p_h$. The ball uses the full Sobolev and pressure sum norm.
The linear response is supplied by the Chapter 3 B-stable mixed solve. -/
theorem enclosedNavierStokes_galerkin_contraction {X : Submodule ℝ U} {Q : Submodule ℝ P}
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]
    {ν γ Γ R : ℝ} (hν : 0 < ν) (hγ : 0 < γ) (hΓ : 0 ≤ Γ) (hR : 0 ≤ R)
    (hB : stokesBStability Ω X Q γ)
    (hC : ∀ x y : U, ‖c x y‖ ≤ Γ * ‖x‖ * ‖y‖) (ℓ : U →L[ℝ] ℝ)
    (hmap : ‖ℓ‖ + (ν⁻¹ ^ 2 * Γ) * R ^ 2 ≤ γ * R)
    (hsmall : 2 * (ν⁻¹ ^ 2 * Γ) * R < γ) :
    ∃! z : StokesDiscretePair Ω X Q, ‖z‖ ≤ R ∧
      IsEnclosedNavierStokesSolution Ω E ν ℓ (ν⁻¹ • z.fst) z.snd := by
  let _ : FiniteDimensional ℝ (StokesDiscretePair Ω X Q) :=
    (WithLp.linearEquiv 1 ℝ (X × Q)).symm.finiteDimensional
  let S (g : U →L[ℝ] ℝ) : StokesDiscretePair Ω X Q :=
    Classical.choose (mixedStokes_existsUnique_of_BStability Ω X Q g 0 hγ hB).exists
  have hS (g : U →L[ℝ] ℝ) : mixedStokesGalerkin Ω g 0 (S g).fst (S g).snd :=
    Classical.choose_spec (mixedStokes_existsUnique_of_BStability Ω X Q g 0 hγ hB).exists
  have hzero : mixedStokesGalerkin Ω (0 : U →L[ℝ] ℝ) 0 (0 : X) (0 : Q) := by
    simp [mixedStokesGalerkin]
  let M := ν⁻¹ ^ 2 * Γ
  let load (z : StokesDiscretePair Ω X Q) := ℓ - (ν⁻¹ ^ 2) • c z.fst z.fst
  let step := fun z => S (load z)
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) hΓ
  have hstep (z : StokesDiscretePair Ω X Q) (hz : ‖z‖ ≤ R) : ‖step z‖ ≤ R := by
    have hg := stokes_response_norm_sub Ω hB (hS (load z)) (x := step z) (y := 0) hzero
    rw [sub_zero, sub_zero] at hg
    have hbound : ‖load z‖ ≤ ‖ℓ‖ + M * R ^ 2 := by
      have hnorm : ‖(z.fst : U)‖ ≤ R := (pair_fst_norm_le Ω z).trans hz
      calc
        _ ≤ ‖ℓ‖ + ‖(ν⁻¹ ^ 2) • c z.fst z.fst‖ := norm_sub_le _ _
        _ ≤ ‖ℓ‖ + M * R ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          apply add_le_add le_rfl
          have hC' := mul_le_mul_of_nonneg_left (hC (z.fst : U) z.fst) (sq_nonneg ν⁻¹)
          refine hC'.trans ?_
          rw [← mul_assoc, ← mul_assoc, mul_assoc (ν⁻¹ ^ 2 * Γ), ← pow_two]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hM
    exact le_of_mul_le_mul_left (hg.trans (hbound.trans hmap)) hγ
  let K := 2 * M * R / γ
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hK : K < 1 := (div_lt_one hγ).2 hsmall
  have hLip (x y : StokesDiscretePair Ω X Q) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖step x - step y‖ ≤ K * ‖x - y‖ := by
    have habs := stokes_response_norm_sub Ω hB (hS (load x)) (hS (load y))
    have hnorm : ‖load x - load y‖ ≤ (2 * M * R) * ‖x - y‖ := by
      have hC' := diagonal_convection_norm_sub_le c hC (x.fst : U) (y.fst : U)
      have hsum : ‖(x.fst : U)‖ + ‖(y.fst : U)‖ ≤ 2 * R := by
        rw [two_mul]
        exact add_le_add ((pair_fst_norm_le Ω x).trans hx) ((pair_fst_norm_le Ω y).trans hy)
      have hdiff : ‖(x.fst : U) - (y.fst : U)‖ ≤ ‖x - y‖ := pair_fst_norm_le Ω (x - y)
      have he : load x - load y = -(ν⁻¹ ^ 2 • (c x.fst x.fst - c y.fst y.fst)) := by
        dsimp only [load]
        rw [smul_sub, neg_sub]
        abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (ν⁻¹ ^ 2) * (Γ * (‖(x.fst : U)‖ + ‖(y.fst : U)‖) *
            ‖(x.fst : U) - (y.fst : U)‖) := mul_le_mul_of_nonneg_left hC' (sq_nonneg _)
        _ ≤ (ν⁻¹ ^ 2) * (Γ * (2 * R) * ‖x - y‖) := by gcongr
        _ = _ := by dsimp only [M]; ring
    apply (le_of_mul_le_mul_left _ hγ)
    calc
      _ ≤ (2 * M * R) * ‖x - y‖ := habs.trans hnorm
      _ = γ * (K * ‖x - y‖) := by dsimp only [K]; field_simp
  obtain ⟨z, hz, hu⟩ := unique_fixedPoint_closedBall step hR hK₀ hK hstep hLip
  have hiff (w : StokesDiscretePair Ω X Q) :
      step w = w ↔ IsEnclosedNavierStokesSolution Ω E ν ℓ (ν⁻¹ • w.fst) w.snd := by
    rw [← scaled_stokes_response_iff Ω E hν.ne']
    constructor
    · intro h
      have hs := hS (load w)
      change step w = w at h
      change mixedStokesGalerkin Ω (load w) 0 (step w).fst (step w).snd at hs
      rw [h] at hs
      exact hs
    · intro h
      exact (mixedStokes_existsUnique_of_BStability Ω X Q (load w) 0 hγ hB).unique (hS _) h
  exact ⟨z, ⟨hz.1, (hiff z).mp hz.2⟩, fun w hw => hu w ⟨hw.1, (hiff w).mpr hw.2⟩⟩

end GalerkinContraction

section GalerkinError

local notation "W" => U × P

set_option synthInstance.maxHeartbeats 200000 in
-- Resolve the mixed Sobolev and pressure pair instances.
set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
-- Compare the mixed residual with the approximation and convection errors.
/-- A fixed-viscosity small-data version of the quasi-optimal estimate (8.55).
The error and approximants use scaled velocities $\nu u$ and physical pressures.
The Lipschitz bound for convection on the two solutions is smaller than the
discrete Stokes stability constant. -/
theorem enclosedNavierStokes_galerkin_error_le
    {X X₀ : Submodule ℝ U} {Q Q₀ : Submodule ℝ P}
    (hX : X ≤ X₀) (hQ : Q ≤ Q₀)
    {ν γ Γ M L : ℝ} (hν : 0 < ν) (hγ : 0 < γ) (hΓ : 0 ≤ Γ) (hM₀ : 0 ≤ M)
    (hB : stokesBStability Ω X Q γ)
    (hM : ∀ e z : W, ‖stokesMixedForms Ω e z‖ ≤ M * ‖e‖ * ‖z‖)
    (hC : ∀ x y : U, ‖c x y‖ ≤ Γ * ‖x‖ * ‖y‖)
    {ℓ : U →L[ℝ] ℝ} {x : StokesDiscretePair Ω X₀ Q₀} {xh : StokesDiscretePair Ω X Q}
    (hExact : IsEnclosedNavierStokesSolution Ω E ν ℓ (ν⁻¹ • x.fst) x.snd)
    (hDiscrete : IsEnclosedNavierStokesSolution Ω E ν ℓ (ν⁻¹ • xh.fst) xh.snd)
    (hL : ν⁻¹ ^ 2 * Γ * (‖(x.fst : U)‖ + ‖(xh.fst : U)‖) ≤ L) (hsmall : L < γ)
    (v : X) (q : Q) :
    ‖(x.fst : U) - (xh.fst : U)‖ + ‖(x.snd : P) - (xh.snd : P)‖ ≤
      ((γ + M) / (γ - L)) * (‖(x.fst : U) - (v : U)‖ + ‖(x.snd : P) - (q : P)‖) := by
  let B := stokesMixedForms Ω
  let A := stokesDiscreteMixedForm Ω X Q
  let d : StokesDiscretePair Ω X Q := WithLp.toLp 1 (xh.fst - v, xh.snd - q)
  let u : U := x.fst
  let uh : U := xh.fst
  let p : P := x.snd
  let ph : P := xh.snd
  let e : W := (u - v, p - q)
  let err := ‖u - uh‖ + ‖p - ph‖
  let approx := ‖e.1‖ + ‖e.2‖
  let N := c u u - c uh uh
  have hL₀ : 0 ≤ L := (by positivity : 0 ≤ ν⁻¹ ^ 2 * Γ * (‖u‖ + ‖uh‖)).trans hL
  have hExact' := (mixedStokesGalerkin_iff_mixed Ω _ 0 x.fst x.snd).mp
    ((scaled_stokes_response_iff Ω E hν.ne' ℓ x).mpr hExact)
  have hDiscrete' := (mixedStokesGalerkin_iff_mixed Ω _ 0 xh.fst xh.snd).mp
    ((scaled_stokes_response_iff Ω E hν.ne' ℓ xh).mpr hDiscrete)
  have hres (z : StokesDiscretePair Ω X Q) :
      A d z = B e (z.fst, z.snd) + (ν⁻¹ ^ 2) * N z.fst := by
    have hx := hExact' ⟨z.fst, hX z.fst.property⟩ ⟨z.snd, hQ z.snd.property⟩
    have hh := hDiscrete' z.fst z.snd
    simp only [zero_add, stokesMixedLoad_apply, sub_apply, smul_apply, smul_eq_mul] at hx hh
    change stokesMixedForms Ω ((uh, ph) - ((v : U), (q : P))) (z.fst, z.snd) =
      stokesMixedForms Ω ((u, p) - ((v : U), (q : P))) (z.fst, z.snd) +
        (ν⁻¹ ^ 2) * (c u u - c uh uh) z.fst
    simp only [map_sub, sub_apply]
    change B (u, p) (z.fst, z.snd) = ℓ z.fst - ν⁻¹ ^ 2 * c u u z.fst at hx
    change B (uh, ph) (z.fst, z.snd) = ℓ z.fst - ν⁻¹ ^ 2 * c uh uh z.fst at hh
    change B (uh, ph) _ - _ = B (u, p) _ - _ + _
    rw [hx, hh]
    ring
  have hn : ‖(ν⁻¹ ^ 2) • N‖ ≤ L * err := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := diagonal_convection_norm_sub_le c hC u uh
    calc
      _ ≤ (ν⁻¹ ^ 2) * (Γ * (‖u‖ + ‖uh‖) * ‖u - uh‖) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (ν⁻¹ ^ 2 * Γ * (‖u‖ + ‖uh‖)) * ‖u - uh‖ := by ring
      _ ≤ L * ‖u - uh‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ L * err := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hL₀
  have he : ‖e‖ ≤ approx :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hD : γ * ‖d‖ ≤ M * approx + L * err := by
    have hC₀ : 0 ≤ M * approx + L * err := by dsimp [approx, err]; positivity
    refine (hB d).trans (ContinuousLinearMap.opNorm_le_bound _ hC₀ fun z => ?_)
    have hz : ‖((z.fst : U), (z.snd : P))‖ ≤ ‖z‖ := by
      rw [WithLp.prod_norm_eq_of_L1 (x := z)]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    rw [hres z]
    calc
      _ ≤ ‖B e (z.fst, z.snd)‖ + ‖((ν⁻¹ ^ 2) • N) z.fst‖ := norm_add_le _ _
      _ ≤ (M * ‖e‖ * ‖((z.fst : U), (z.snd : P))‖) +
          (‖(ν⁻¹ ^ 2) • N‖ * ‖(z.fst : U)‖) :=
        add_le_add (hM _ _) (((ν⁻¹ ^ 2) • N).le_opNorm _)
      _ ≤ M * approx * ‖z‖ + L * err * ‖z‖ := by
        have hfst : ‖(z.fst : U)‖ ≤ ‖z‖ := pair_fst_norm_le Ω z
        gcongr
      _ = _ := (add_mul _ _ _).symm
  have htri : err ≤ approx + ‖d‖ := by
    have hu : ‖u - uh‖ ≤ ‖e.1‖ + ‖d.fst‖ := by
      change ‖u - uh‖ ≤ ‖u - v‖ + ‖uh - v‖
      rw [show u - uh = (u - v) - (uh - v) from (sub_sub_sub_cancel_right u uh v).symm]
      exact norm_sub_le _ _
    have hp : ‖p - ph‖ ≤ ‖e.2‖ + ‖d.snd‖ := by
      change ‖p - ph‖ ≤ ‖p - q‖ + ‖ph - q‖
      rw [show p - ph = (p - q) - (ph - q) from (sub_sub_sub_cancel_right p ph q).symm]
      exact norm_sub_le _ _
    rw [WithLp.prod_norm_eq_of_L1 (x := d)]
    change ‖u - uh‖ + ‖p - ph‖ ≤ (‖e.1‖ + ‖e.2‖) + (‖d.fst‖ + ‖d.snd‖)
    linarith only [hu, hp]
  change err ≤ ((γ + M) / (γ - L)) * approx
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hsmall)]
  have h := mul_le_mul_of_nonneg_left htri hγ.le
  linarith only [h, hD]

end GalerkinError

section OpenCellResidual

open EuclideanSpace Set SobolevMultiIndex
open scoped NNReal ENNReal InnerProductSpace

variable {d : ℕ} {D : Opens (FlowSpace d)}

local notation "Vᵈ" => FlowSpace d
local notation "H₁[" D "]" => SobolevEuclidean d 1 2 D
local notation "H₂[" D "]" => SobolevEuclidean d 2 2 D
local notation "μ[" D "]" => volume.restrict (D : Set Vᵈ)
local notation "eₙ" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩

private theorem memLp_four (A : NavierStokesL4Embedding D) (w : H₁[D]) :
    MemLp (fn w) 4 μ[D] := (Lp.memLp (A.toL4 w)).ae_eq (A.ae_eq w)

private noncomputable def cellAdvection (A : NavierStokesL4Embedding D)
    (w : Fin d → H₂[D]) (i j : Fin d) : StokesPressure D :=
  (memLp_four A (stokesVelocityOfH2 D w j) |>.mul (r := 2)
    (memLp_four A (partialDeriv ℝ eₙ 2 D volume j (w i)))).toLp
      (fun x => fn (w j) x * fn (partialDeriv ℝ eₙ 2 D volume j (w i)) x)

private theorem cellAdvection_ae_eq (A : NavierStokesL4Embedding D)
    (w : Fin d → H₂[D]) (i j : Fin d) :
    (cellAdvection A w i j : Vᵈ → ℝ) =ᵐ[μ[D]]
      fun x => fn (stokesVelocityOfH2 D w j) x *
        weakDeriv (stokesVelocityOfH2 D w i) (MultiIndexLE.single j) x := by
  have he := ((memLp_four A (stokesVelocityOfH2 D w j)).mul (r := 2)
    (memLp_four A (partialDeriv ℝ eₙ 2 D volume j (w i)))).coeFn_toLp
  refine he.trans (Filter.Eventually.of_forall fun x => ?_)
  change fn (w j) x * fn (partialDeriv ℝ eₙ 2 D volume j (w i)) x = _
  rw [fn_partialDeriv]
  rfl

/-- The momentum and continuity residuals on an open cell in (8.63).
The momentum component is $f_i+\nu\Delta u_i-((u\cdot\nabla)u)_i-\partial_i p$,
and the scalar component is $\operatorname{div}u$. -/
noncomputable def navierStokesCellResiduals (A : NavierStokesL4Embedding D) (ν : ℝ)
    (f : Fin d → StokesPressure D) (w : Fin d → H₂[D]) (p : H₁[D]) :
    (Fin d → StokesPressure D) × StokesPressure D :=
  (fun i => f i + ν • sobolevLaplacianL D (w i) - (∑ j, cellAdvection A w i j) -
    weakDeriv p (MultiIndexLE.single i), stokesDivergence D (stokesVelocityOfH2 D w))

/-- The cell momentum residual is represented by the force, weak
Laplacian, weak convection, and weak pressure derivative. -/
theorem navierStokesCellResiduals_momentum_ae (A : NavierStokesL4Embedding D) (ν : ℝ)
    (f : Fin d → StokesPressure D) (w : Fin d → H₂[D]) (p : H₁[D]) (i : Fin d) :
    ((navierStokesCellResiduals A ν f w p).1 i : Vᵈ → ℝ) =ᵐ[μ[D]]
      fun x => f i x + ν * sobolevLaplacianL D (w i) x -
        (∑ j, fn (w j) x *
          weakDeriv (stokesVelocityOfH2 D w i) (MultiIndexLE.single j) x) -
        weakDeriv p (MultiIndexLE.single i) x := by
  let L := sobolevLaplacianL D (w i)
  let adv : StokesPressure D := ∑ j, cellAdvection A w i j
  let grad := weakDeriv p (MultiIndexLE.single i)
  change (↑(f i + ν • L - adv - grad) : Vᵈ → ℝ) =ᵐ[μ[D]] _
  filter_upwards [Lp.coeFn_sub (f i + ν • L - adv) grad,
    Lp.coeFn_sub (f i + ν • L) adv, Lp.coeFn_add (f i) (ν • L), Lp.coeFn_smul ν L,
    Lp.coeFn_finsetSum Finset.univ (cellAdvection A w i),
    ae_all_iff.2 (cellAdvection_ae_eq A w i)] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, Pi.add_apply, h₄, Pi.smul_apply, smul_eq_mul,
    h₅, Finset.sum_apply]
  simp only [L, grad, h₆, stokesVelocityOfH2_fn]

/-- Component $i$ of the outward traction $\nu\partial_n u-pn$ in (8.62).
The normal and the pressure trace belong to the same cell boundary data. -/
noncomputable def navierStokesOutwardTraction {B : BoundaryData D} (T : B.TraceFamily)
    (ν : ℝ) (w : Fin d → H₂[D]) (p : H₁[D]) (i : Fin d) : Lp ℝ 2 B.σ :=
  stokesOutwardTraction T ν w p i

/-- The outward traction agrees almost everywhere with the specified boundary traction. -/
theorem navierStokesOutwardTraction_ae_eq {B : BoundaryData D} (T : B.TraceFamily)
    (ν : ℝ) (w : Fin d → H₂[D]) (p : H₁[D]) (i : Fin d) :
    (navierStokesOutwardTraction T ν w p i : Vᵈ → ℝ) =ᵐ[B.σ]
      fun x => ν * T.normalTrace (w i) x - T.traceL 2 p₂ p x * B.ν x i :=
  stokesOutwardTraction_ae_eq T ν w p i

private theorem cellAdvection_pairing (A : NavierStokesL4Embedding D)
    (w : Fin d → H₂[D]) (v : H₁[D]) (i j : Fin d) :
    Elliptic.load D (cellAdvection A w i j) v =
      ∫ x in (D : Set Vᵈ), fn (stokesVelocityOfH2 D w j) x *
        weakDeriv (stokesVelocityOfH2 D w i) (MultiIndexLE.single j) x * fn v x := by
  rw [Elliptic.load_apply]
  exact integral_congr_ae ((cellAdvection_ae_eq A w i j).mono
    fun x hx => congrArg (· * fn v x) hx)

variable {I : Type*} (M : StokesElementPartition D I)
local notation "K°[" i "]" => M.cell i

/-- Restrict a scalar Sobolev test to one physical open cell of the partition. -/
noncomputable def navierStokesPartitionCellTest (i : I) (v : H₁[D]) : H₁[K°[i]] :=
  restrictL ℝ eₙ 1 2 volume (M.cell_le i) v

private theorem integral_eq_sum_cells [Fintype I] (F : Vᵈ → ℝ) (hF : Integrable F μ[D]) :
    (∫ x in (D : Set Vᵈ), F x) = ∑ i, ∫ x in (K°[i] : Set Vᵈ), F x := by
  have hμ := (Measure.restrict_congr_set M.cover).symm.trans
    (Measure.restrict_iUnion_ae M.disjoint fun i =>
      (M.cell i).isOpen.measurableSet.nullMeasurableSet)
  rw [Measure.sum_fintype] at hμ
  refine (congrArg (fun m => ∫ x, F x ∂m) hμ).trans ?_
  exact integral_finsetSum_measure fun i _ =>
    hF.mono_measure (Measure.restrict_mono (M.cell_le i) le_rfl)

variable (Acell : ∀ i : I, NavierStokesL4Embedding (M.cell i))

private theorem partitionCellMeasure_le (K : I) : μ[K°[K]] ≤ μ[D] :=
  Measure.restrict_mono (M.cell_le K) le_rfl

/-- Restrict a volume L² value to one physical open cell of the partition. -/
noncomputable def navierStokesPartitionCellL2 (K : I) (r : StokesPressure D) :
    StokesPressure K°[K] :=
  Lp.monoMeasureL (partitionCellMeasure_le M K) r

private theorem partitionCellPressure_restrict_ae (ph : StokesPressure D)
    (p : ∀ K : I, H₁[K°[K]])
    (hp : ∀ K, weakDeriv (p K) 0 = navierStokesPartitionCellL2 M K ph) (K : I) :
    (weakDeriv (p K) 0 : Vᵈ → ℝ) =ᵐ[μ[K°[K]]] ph := by
  rw [hp K]
  exact Lp.coeFn_monoMeasureL (partitionCellMeasure_le M K) ph

variable {BT : ∀ i : I, BoundaryData (M.cell i)} (T : ∀ i : I, (BT i).TraceFamily)

private noncomputable def partitionCellTractionPairing (ν : ℝ)
    (w : ∀ i, Fin d → H₂[K°[i]]) (p : ∀ i, H₁[K°[i]])
    (i : I) (k : Fin d) (v : H₁[D]) : ℝ :=
  ⟪navierStokesOutwardTraction (T i) ν (w i) (p i) k,
    (T i).traceL 2 p₂ (navierStokesPartitionCellTest M i v)⟫_ℝ

set_option maxHeartbeats 800000 in
-- Elaborate the weak derivatives and the trace on the physical open cell.
private theorem partitionCellMomentumPairing (ν : ℝ) (f : Fin d → StokesPressure D)
    (w : ∀ K : I, Fin d → H₂[K°[K]]) (p : ∀ K : I, H₁[K°[K]])
    (K : I) (i : Fin d) (v : H₁[D]) :
    let C := K°[K]
    let s := navierStokesPartitionCellTest M K v
    let r := navierStokesCellResiduals (Acell K) ν
      (fun j => navierStokesPartitionCellL2 M K (f j)) (w K) (p K)
    Elliptic.load C (navierStokesPartitionCellL2 M K (f i)) s -
        ν * Elliptic.dirichletForm C (stokesVelocityOfH2 C (w K) i) s -
        (∑ j, Elliptic.load C (cellAdvection (Acell K) (w K) i j) s) +
        ⟪weakDeriv (p K) 0, weakDeriv s (MultiIndexLE.single i)⟫_ℝ =
      Elliptic.load C (r.1 i) s -
        partitionCellTractionPairing M T ν w p K i v := by
  dsimp only
  have hG := stokesCell_viscous_pressure_green (T K) ν (w K) (p K)
    (navierStokesPartitionCellTest M K v) i
  simp only [partitionCellTractionPairing, navierStokesOutwardTraction, navierStokesCellResiduals,
    Elliptic.load_apply_inner,
    inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left] at hG ⊢
  linear_combination hG

variable [Fintype I]

private theorem partitionCellPairing_sum (r s : StokesPressure D)
    (rK sK : ∀ K : I, StokesPressure K°[K])
    (hr : ∀ K, (rK K : Vᵈ → ℝ) =ᵐ[μ[K°[K]]] r)
    (hs : ∀ K, (sK K : Vᵈ → ℝ) =ᵐ[μ[K°[K]]] s) :
    ⟪r, s⟫_ℝ = ∑ K, ⟪rK K, sK K⟫_ℝ := by
  simp only [L2.inner_eq_integral_mul]
  have hi : IntegrableOn (fun x => r x * s x) (D : Set Vᵈ) :=
    (Lp.memLp r).integrable_mul (Lp.memLp s)
  rw [integral_eq_sum_cells M _ hi]
  exact Finset.sum_congr rfl fun K _ => integral_congr_ae ((hr K).mul (hs K)).symm

private theorem partitionCellLoad_sum (f : StokesPressure D) (v : H₁[D]) :
    Elliptic.load D f v =
      ∑ K, Elliptic.load K°[K] (navierStokesPartitionCellL2 M K f)
        (navierStokesPartitionCellTest M K v) := by
  simp only [Elliptic.load_apply_inner]
  exact partitionCellPairing_sum M f (weakDeriv v 0) _ _
    (fun K => Lp.coeFn_monoMeasureL (partitionCellMeasure_le M K) f)
    (fun K => weakDeriv_restrictL (M.cell_le K) v 0)

private theorem partitionCellDiffusion_sum (u v : H₁[D]) :
    Elliptic.dirichletForm D u v =
      ∑ K, Elliptic.dirichletForm K°[K] (navierStokesPartitionCellTest M K u)
        (navierStokesPartitionCellTest M K v) := by
  simp only [Elliptic.dirichletForm_apply_inner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => partitionCellPairing_sum M _ _ _ _
    (fun K => weakDeriv_restrictL (M.cell_le K) u (MultiIndexLE.single j))
    (fun K => weakDeriv_restrictL (M.cell_le K) v (MultiIndexLE.single j))

private theorem partitionCellConvection_sum (A : NavierStokesL4Embedding D)
    (uh v : StokesVelocity D) (w : ∀ K : I, Fin d → H₂[K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesPartitionCellTest M K (uh i)) :
    navierStokesConvection D A uh uh v =
      ∑ K, ∑ i : Fin d, ∑ j : Fin d,
        Elliptic.load K°[K] (cellAdvection (Acell K) (w K) i j)
          (navierStokesPartitionCellTest M K (v i)) := by
  rw [navierStokesConvection_apply, Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg : Integrable (fun x => fn (uh j) x * weakDeriv (uh i) (MultiIndexLE.single j) x *
      fn (v i) x) μ[D] := by
    have h := ((memLp_four A (uh j)).mul (r := 2) (memLp_four A (v i))).integrable_mul
      (Lp.memLp (weakDeriv (uh i) (MultiIndexLE.single j)))
    exact h.congr (Filter.Eventually.of_forall fun x => mul_right_comm _ _ _)
  rw [integral_eq_sum_cells M _ hg]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [cellAdvection_pairing, hw K i, hw K j]
  refine integral_congr_ae ?_
  filter_upwards [fn_restrictL (M.cell_le K) (uh j),
    weakDeriv_restrictL (M.cell_le K) (uh i) (MultiIndexLE.single j),
    fn_restrictL (M.cell_le K) (v i)] with x hu hd hv
  change _ = fn (navierStokesPartitionCellTest M K (uh j)) x *
    weakDeriv (navierStokesPartitionCellTest M K (uh i)) (MultiIndexLE.single j) x *
      fn (navierStokesPartitionCellTest M K (v i)) x
  rw [show fn (navierStokesPartitionCellTest M K (uh j)) x = _ from hu,
    show weakDeriv (navierStokesPartitionCellTest M K (uh i)) (MultiIndexLE.single j) x = _ from hd,
    show fn (navierStokesPartitionCellTest M K (v i)) x = _ from hv]

private theorem partitionCellPressure_sum (ph : StokesPressure D) (v : StokesVelocity D)
    (p : ∀ K : I, H₁[K°[K]])
    (hp : ∀ K, weakDeriv (p K) 0 = navierStokesPartitionCellL2 M K ph) :
    stokesPressureForm D ph v =
      ∑ K, ∑ i : Fin d, ⟪weakDeriv (p K) 0,
        weakDeriv (navierStokesPartitionCellTest M K (v i)) (MultiIndexLE.single i)⟫_ℝ := by
  change ⟪ph, stokesDivergence D v⟫_ℝ = _
  rw [stokesDivergence_apply, inner_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => partitionCellPairing_sum M _ _ _ _
    (partitionCellPressure_restrict_ae M ph p hp)
    (fun K => weakDeriv_restrictL (M.cell_le K) (v i) (MultiIndexLE.single i))

private theorem partitionCellContinuity_sum (q : StokesPressure D) (uh : StokesVelocity D)
    (w : ∀ K : I, Fin d → H₂[K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesPartitionCellTest M K (uh i)) :
    stokesPressureForm D q uh =
      ∑ K, ⟪navierStokesPartitionCellL2 M K q, stokesDivergence K°[K]
        (stokesVelocityOfH2 K°[K] (w K))⟫_ℝ := by
  change ⟪q, stokesDivergence D uh⟫_ℝ = _
  simp only [stokesDivergence_apply, inner_sum, hw]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => partitionCellPairing_sum M _ _ _ _
    (fun K => Lp.coeFn_monoMeasureL (partitionCellMeasure_le M K) q)
    (fun K => weakDeriv_restrictL (M.cell_le K) (uh i) (MultiIndexLE.single i))

/-- The local momentum and continuity residuals with the outward traction
of each cell. The natural load enters through the ambient weak formulation. -/
noncomputable def navierStokesPartitionResidual (ν : ℝ) (f : Fin d → StokesPressure D)
    (w : ∀ i, Fin d → H₂[K°[i]]) (p : ∀ i, H₁[K°[i]])
    (v : StokesVelocity D) (q : StokesPressure D) : ℝ :=
  ∑ i, (
    let r := navierStokesCellResiduals (Acell i) ν
      (fun k => navierStokesPartitionCellL2 M i (f k)) (w i) (p i)
    (∑ k, (Elliptic.load K°[i] (r.1 k) (navierStokesPartitionCellTest M i (v k)) -
      partitionCellTractionPairing M T ν w p i k (v k))) +
        ⟪r.2, navierStokesPartitionCellL2 M i q⟫_ℝ)

set_option maxHeartbeats 1600000 in
-- Elaborating the weak derivatives and Sobolev trace restrictions needs extra heartbeats.
/-- The exact weak Navier–Stokes residual is the sum of its physical cell
volume and traction pairings on any finite open-cell partition. -/
theorem navierStokesPartitionResidual_eq_weak (A : NavierStokesL4Embedding D)
    (ν : ℝ) (f : Fin d → StokesPressure D)
    (uh v : StokesVelocity D) (ph q : StokesPressure D)
    (w : ∀ K : I, Fin d → H₂[K°[K]]) (p : ∀ K : I, H₁[K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesPartitionCellTest M K (uh i))
    (hp : ∀ K, weakDeriv (p K) 0 = navierStokesPartitionCellL2 M K ph) :
    navierStokesLoad D f v - ν * stokesVelocityForm D uh v -
        navierStokesConvection D A uh uh v + stokesPressureForm D ph v +
        stokesPressureForm D q uh =
      navierStokesPartitionResidual M Acell T ν f w p v q := by
  have hF : navierStokesLoad D f v = ∑ K, ∑ i : Fin d,
      Elliptic.load K°[K] (navierStokesPartitionCellL2 M K (f i))
        (navierStokesPartitionCellTest M K (v i)) := by
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => partitionCellLoad_sum M (f i) (v i)
  have hD : stokesVelocityForm D uh v = ∑ K, ∑ i : Fin d,
      Elliptic.dirichletForm K°[K] (stokesVelocityOfH2 K°[K] (w K) i)
        (navierStokesPartitionCellTest M K (v i)) := by
    simp only [stokesVelocityForm_apply, hw]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => partitionCellDiffusion_sum M (uh i) (v i)
  have hM := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl
    (fun K _ => Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl
      fun i _ => partitionCellMomentumPairing M Acell T ν f w p K i (v i))
  rw [hF, hD, partitionCellConvection_sum M Acell A uh v w hw,
    partitionCellPressure_sum M ph v p hp, partitionCellContinuity_sum M q uh w hw]
  simp only [navierStokesPartitionResidual, navierStokesCellResiduals,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hM
  simp only [navierStokesCellResiduals] at hM
  simp only [← Finset.mul_sum]
  have hc : (∑ K, ⟪stokesDivergence K°[K] (stokesVelocityOfH2 K°[K] (w K)),
      navierStokesPartitionCellL2 M K q⟫_ℝ) =
      ∑ K, ⟪navierStokesPartitionCellL2 M K q,
        stokesDivergence K°[K] (stokesVelocityOfH2 K°[K] (w K))⟫_ℝ :=
    Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)
  rw [hc]
  linarith only [hM]

end OpenCellResidual

section ResidualLocalization

open EuclideanSpace Set SobolevMultiIndex
open scoped NNReal ENNReal InnerProductSpace

local notation "V₂" => FlowSpace 2
local notation "H₁[" D "]" => SobolevEuclidean 2 1 2 D
local notation "H₂[" D "]" => SobolevEuclidean 2 2 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V₂)
local notation "e₂" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V₂}

variable (mesh : Triangulation D)

local notation "K°[" K "]" => mesh.Kopens K
private abbrev cellEdgeMeasure (K : mesh.elems) (e : Fin 3) : Measure V₂ :=
  edgeMeasure (K.1 e) (K.1 (e + 1))

local notation "λ[" K "," e "]" => cellEdgeMeasure mesh K e
local notation "γ[" K "]" => mesh.elemTraceL 2 p₂ K

/-- The scalar $H^1$ restriction to an open mesh cell. -/
noncomputable def navierStokesCellTest (K : mesh.elems) (v : H₁[D]) : H₁[K°[K]] :=
  restrictL ℝ e₂ 1 2 volume (mesh.Kopens_le K) v

private theorem cellMeasure_le (K : mesh.elems) : μ[K°[K]] ≤ μ[D] :=
  Measure.restrict_mono (mesh.K_subset K) le_rfl

/-- The $L^2$ restriction to an open mesh cell. -/
noncomputable def navierStokesCellL2 (K : mesh.elems) (r : StokesPressure D) :
    StokesPressure K°[K] :=
  Lp.monoMeasureL (cellMeasure_le mesh K) r

private noncomputable def cellEmbedding (K : mesh.elems) :
    NavierStokesL4Embedding K°[K] :=
  NavierStokesL4Embedding.ofExtensionTwo
    (isSobolevExtensionDomainAll_openTriangleOpens (K.1 0) (K.1 1) (K.1 2) (mesh.li K) 2)

private noncomputable def cellTraction (ν : ℝ)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (K : mesh.elems) (i : Fin 2) : V₂ → ℝ :=
  navierStokesOutwardTraction (mesh.elemTraceFamily K) ν (w K) (p K) i

private noncomputable def cellTractionPairing (ν : ℝ)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (K : mesh.elems) (i : Fin 2) (v : H₁[D]) : ℝ :=
  ⟪navierStokesOutwardTraction (mesh.elemTraceFamily K) ν (w K) (p K) i,
    (mesh.elemTraceFamily K).traceL 2 p₂ (navierStokesCellTest mesh K v)⟫_ℝ

/-- The enclosed-flow incidence jump in (8.62). Each interior incidence carries
half the sum of both outward tractions. The exterior residual is zero. -/
noncomputable def navierStokesTractionJump (ν : ℝ)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (K : mesh.elems) (e : Fin 3) (i : Fin 2) (x : V₂) : ℝ := by
  classical
  exact if h : mesh.IsBoundaryEdge K e then 0 else
    let L := (mesh.partner K e h).1
    (cellTraction mesh ν w p K i x + cellTraction mesh ν w p L i x) / 2

private theorem tractionBoundaryPairing (ν : ℝ)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (K : mesh.elems) (i : Fin 2) (v : H₁[D]) :
    cellTractionPairing mesh ν w p K i v =
      ∑ e : Fin 3, ∫ x, cellTraction mesh ν w p K i x * γ[K] v x ∂λ[K,e] := by
  let t := navierStokesOutwardTraction (mesh.elemTraceFamily K) ν (w K) (p K) i
  let s : Lp ℝ 2 (mesh.elemBoundaryData K).σ := γ[K] v
  change ⟪t, s⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, Fin.sum_univ_three]
  have hi := (Lp.memLp t).integrable_mul (Lp.memLp s)
  have h (e : Fin 3) : Integrable (fun x => t x * γ[K] v x) λ[K,e] :=
    hi.mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.1 e)
  exact integral_triangleBoundaryMeasure (h 0) (h 1) (h 2)

set_option maxHeartbeats 1000000 in
-- Elaborating the weak derivatives and Sobolev trace restrictions needs extra heartbeats.
private theorem sum_tractionJump (hI : mesh.InteriorEdgesSubset) (ν : ℝ)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (i : Fin 2) (v : H₁[D]) (hv : mesh.traceL 2 p₂ v = 0) :
    (∑ K, ∑ e : Fin 3, ∫ x, navierStokesTractionJump mesh ν w p K e i x * γ[K] v x ∂λ[K,e]) =
      ∑ K, cellTractionPairing mesh ν w p K i v := by
  classical
  let t (K : mesh.elems) := cellTraction mesh ν w p K i
  let difference (K : mesh.elems) (e : Fin 3) :=
    (∫ x, navierStokesTractionJump mesh ν w p K e i x * γ[K] v x ∂λ[K,e]) -
      ∫ x, t K x * γ[K] v x ∂λ[K,e]
  have hm (K : mesh.elems) (e : Fin 3) : MemLp (t K) 2 λ[K,e] :=
    (Lp.memLp (navierStokesOutwardTraction (mesh.elemTraceFamily K) ν (w K) (p K) i)).mono_measure
      (edgeMeasure_le_triangleBoundaryMeasure K.1 e)
  have ht (K : mesh.elems) (e : Fin 3) : MemLp (γ[K] v : V₂ → ℝ) 2 λ[K,e] :=
    (Lp.memLp (γ[K] v)).mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.1 e)
  have hInt := mesh.sum_interior_eq_zero_of_add_partner difference (fun K e L d h => by
    have hpK := (Triangulation.partner_unique h
      (mesh.isPartner_partner K e h.not_isBoundaryEdge)).1
    have hpL := (Triangulation.partner_unique h.symm
      (mesh.isPartner_partner L d h.symm.not_isBoundaryEdge)).1
    simp only [difference, navierStokesTractionJump, dite_eq_right h.not_isBoundaryEdge,
      dite_eq_right h.symm.not_isBoundaryEdge, hpK, hpL]
    have hmeasure : λ[L,d] = λ[K,e] := h.edgeMeasure_eq
    rw [hmeasure]
    have he : (γ[K] v : V₂ → ℝ) =ᵐ[λ[K,e]] (γ[L] v : V₂ → ℝ) :=
      mesh.traceL_partner_ae_eq hI p₂ h v
    have htm := ht K e
    have hsm := htm.ae_eq he
    have hq := hm K e
    have hr : MemLp (t L) 2 λ[K,e] := hmeasure ▸ hm L d
    have hhalf (g r : V₂ → ℝ) (hg : MemLp g 2 λ[K,e]) (hr : MemLp r 2 λ[K,e]) :
        MemLp (fun x => (g x + r x) / 2) 2 λ[K,e] := by
      convert (hg.add hr).const_mul ((2 : ℝ)⁻¹) using 1
      funext x
      exact div_eq_inv_mul _ _
    have h₁ : Integrable (fun x => ((t K x + t L x) / 2) * γ[K] v x) λ[K,e] :=
      (hhalf _ _ hq hr).integrable_mul htm
    have h₂ : Integrable (fun x => ((t L x + t K x) / 2) * γ[L] v x) λ[K,e] :=
      (hhalf _ _ hr hq).integrable_mul hsm
    have h₃ : Integrable (fun x => t K x * γ[K] v x) λ[K,e] := hq.integrable_mul htm
    have h₄ : Integrable (fun x => t L x * γ[L] v x) λ[K,e] := hr.integrable_mul hsm
    have heq :
        (∫ x, ((t K x + t L x) / 2) * γ[K] v x ∂λ[K,e]) +
          (∫ x, ((t L x + t K x) / 2) * γ[L] v x ∂λ[K,e]) =
        (∫ x, t K x * γ[K] v x ∂λ[K,e]) + (∫ x, t L x * γ[L] v x ∂λ[K,e]) := by
      rw [← integral_add h₁ h₂, ← integral_add h₃ h₄]
      refine integral_congr_ae (he.mono fun x hx => ?_)
      change γ[K] v x = γ[L] v x at hx
      change ((t K x + t L x) / 2) * γ[K] v x +
        ((t L x + t K x) / 2) * γ[L] v x = t K x * γ[K] v x + t L x * γ[L] v x
      rw [← hx]
      ring
    change ((∫ x, ((t K x + t L x) / 2) * γ[K] v x ∂λ[K,e]) - _) +
      ((∫ x, ((t L x + t K x) / 2) * γ[L] v x ∂λ[K,e]) - _) = _
    linarith only [heq])
  have hBoundary {K : mesh.elems} {e : Fin 3} (hb : mesh.IsBoundaryEdge K e) :
      difference K e = 0 := by
    have hz : (γ[K] v : V₂ → ℝ) =ᵐ[λ[K,e]] (0 : V₂ → ℝ) :=
      (mesh.traceL_ae_eq_triangle p₂ hb v).symm.trans
        (ae_mono (mesh.edgeMeasure_le_boundaryMeasure hb) (Lp.eq_zero_iff_ae_eq_zero.mp hv))
    have ho : (∫ x, t K x * γ[K] v x ∂λ[K,e]) = 0 := calc
      _ = ∫ _ : V₂, (0 : ℝ) ∂λ[K,e] :=
        integral_congr_ae (hz.mono fun x hx => by rw [hx]; simp)
      _ = 0 := integral_zero _ _
    change (∫ x, navierStokesTractionJump mesh ν w p K e i x * γ[K] v x ∂λ[K,e]) -
      (∫ x, t K x * γ[K] v x ∂λ[K,e]) = 0
    simp only [navierStokesTractionJump, dite_eq_left hb, zero_mul, integral_zero, ho, sub_zero]
  have htogether : (∑ K, ∑ e : Fin 3, difference K e) = 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : mesh.elems × Fin 3 => mesh.IsBoundaryEdge e.1 e.2), hInt, add_zero]
    exact Finset.sum_eq_zero fun e he => hBoundary (Finset.mem_filter.mp he).2
  simp only [difference, Finset.sum_sub_distrib, sub_eq_zero] at htogether
  simp_rw [tractionBoundaryPairing mesh]
  exact htogether

/-- The right-hand side of (8.63) on a physical triangulation. The edge sum
runs over incidences, with each interior half jump tested by the cell trace. -/
noncomputable def navierStokesLocalizedResidual (ν : ℝ) (f : Fin 2 → StokesPressure D)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (v : StokesVelocity D) (q : StokesPressure D) : ℝ :=
  ∑ K, (
    let r := navierStokesCellResiduals (cellEmbedding mesh K) ν
      (fun i => navierStokesCellL2 mesh K (f i)) (w K) (p K)
    (∑ i, (Elliptic.load K°[K] (r.1 i) (navierStokesCellTest mesh K (v i)) -
      ∑ e : Fin 3, ∫ x, navierStokesTractionJump mesh ν w p K e i x *
        γ[K] (v i) x ∂λ[K,e])) + ⟪r.2, navierStokesCellL2 mesh K q⟫_ℝ)

set_option maxHeartbeats 1600000 in
-- Elaborating the weak derivatives and Sobolev trace restrictions needs extra heartbeats.
private theorem navierStokesResidual_eq_cellTractionPairings (A : NavierStokesL4Embedding D)
    (ν : ℝ) (f : Fin 2 → StokesPressure D)
    (uh v : StokesVelocity D) (ph q : StokesPressure D)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest mesh K (uh i))
    (hp : ∀ K, weakDeriv (p K) 0 = navierStokesCellL2 mesh K ph) :
    navierStokesLoad D f v - ν * stokesVelocityForm D uh v -
        navierStokesConvection D A uh uh v + stokesPressureForm D ph v +
        stokesPressureForm D q uh =
      ∑ K, (
        let r := navierStokesCellResiduals (cellEmbedding mesh K) ν
          (fun i => navierStokesCellL2 mesh K (f i)) (w K) (p K)
        (∑ i, (Elliptic.load K°[K] (r.1 i) (navierStokesCellTest mesh K (v i)) -
          cellTractionPairing mesh ν w p K i (v i))) + ⟪r.2, navierStokesCellL2 mesh K q⟫_ℝ) := by
  exact navierStokesPartitionResidual_eq_weak (StokesElementPartition.ofTriangulation mesh)
    (cellEmbedding mesh) mesh.elemTraceFamily A ν f uh v ph q w p hw hp

/-- The ambient nonlinear residual is the sum of the physical cell momentum
and continuity residuals and the negative outward traction jumps. The proof
uses common Sobolev traces on interior edges and zero trace on exterior edges.
The comparison fields need only the displayed piecewise regularity. -/
theorem navierStokesLocalizedResidual_eq (A : NavierStokesL4Embedding D)
    (hI : mesh.InteriorEdgesSubset) (ν : ℝ) (f : Fin 2 → StokesPressure D)
    (uh v : StokesVelocity D) (ph q : StokesPressure D)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest mesh K (uh i))
    (hp : ∀ K, weakDeriv (p K) 0 = navierStokesCellL2 mesh K ph)
    (hv : ∀ i, mesh.traceL 2 p₂ (v i) = 0) :
    navierStokesLoad D f v - ν * stokesVelocityForm D uh v -
        navierStokesConvection D A uh uh v + stokesPressureForm D ph v +
        stokesPressureForm D q uh =
      navierStokesLocalizedResidual mesh ν f w p v q := by
  have hE :
      (∑ K, ∑ i : Fin 2, ∑ e : Fin 3, ∫ x,
        navierStokesTractionJump mesh ν w p K e i x * γ[K] (v i) x ∂λ[K,e]) =
      ∑ K, ∑ i : Fin 2,
        cellTractionPairing mesh ν w p K i (v i) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset mesh.elems)),
      Finset.sum_comm (s := (Finset.univ : Finset mesh.elems))]
    exact Finset.sum_congr rfl fun i _ => sum_tractionJump mesh hI ν w p i (v i) (hv i)
  rw [navierStokesResidual_eq_cellTractionPairings mesh A ν f uh v ph q w p hw hp]
  simp only [navierStokesLocalizedResidual, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hE]

/-- **Equation (8.63)** of [elman2014finite] on an enclosed planar triangulation.
The pressure may jump across cells. Each test is conforming and has zero outer
trace. The exact nonlinear convection difference stays on the left. -/
theorem equation_8_63 (A : NavierStokesL4Embedding D) (hI : mesh.InteriorEdgesSubset)
    {X : Submodule ℝ (StokesVelocity D)} {Q : Submodule ℝ (StokesPressure D)}
    {ν : ℝ} (f : Fin 2 → StokesPressure D) {u : X} {p : Q}
    (hu : IsEnclosedNavierStokesSolution D A ν (navierStokesLoad D f) u p)
    (uh : StokesVelocity D) (ph : StokesPressure D)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (r : ∀ K : mesh.elems, H₁[K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest mesh K (uh i))
    (hr : ∀ K, weakDeriv (r K) 0 = navierStokesCellL2 mesh K ph)
    (v : X) (q : Q) (hv : ∀ i, mesh.traceL 2 p₂ ((v : StokesVelocity D) i) = 0) :
    navierStokesStokesForm D ν ((u : StokesVelocity D) - uh) ((p : StokesPressure D) - ph) v q +
      convectionDifference D A uh ((u : StokesVelocity D) - uh) v =
      navierStokesLocalizedResidual mesh ν f w r v q :=
  (equation_8_61 D A hu uh ph v q).trans
    (navierStokesLocalizedResidual_eq mesh A hI ν f uh v ph q w r hw hr hv)

local notation "ΓN[" ΓD "]" => frontier (D : Set V₂) \ ΓD

/-- The contribution of every triangle to the mixed-boundary residual,
including outward traction minus the prescribed natural traction on the
exterior part that is free for the test. -/
noncomputable def navierStokesMixedLocalizedResidual (ν : ℝ) (f : Fin 2 → StokesPressure D)
    (ΓD : Set V₂) (gN : StokesBoundaryValues (mesh.boundaryData.σ.restrict ΓN[ΓD]))
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (v : StokesVelocity D) (q : StokesPressure D) : ℝ :=
  ∑ K, (
    let r := navierStokesCellResiduals (cellEmbedding mesh K) ν
      (fun i => navierStokesCellL2 mesh K (f i)) (w K) (p K)
    (∑ i, (Elliptic.load K°[K] (r.1 i) (navierStokesCellTest mesh K (v i)) -
      ∑ e : Fin 3, ∫ x, mesh.boundaryFluxResidual
        (fun L => navierStokesOutwardTraction (mesh.elemTraceFamily L) ν (w L) (p L) i)
        ΓD (gN i) K e x * γ[K] (v i) x ∂λ[K,e])) + ⟪r.2, navierStokesCellL2 mesh K q⟫_ℝ)

private theorem sum_mixedTractionResidual (hI : mesh.InteriorEdgesSubset) (ν : ℝ)
    {ΓD : Set V₂} (hΓD : MeasurableSet ΓD)
    (gN : StokesBoundaryValues (mesh.boundaryData.σ.restrict ΓN[ΓD]))
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (v : StokesVelocity D) (hv : stokesBoundaryTrace D (mesh.traceFamily hI) ΓD v = 0) :
    (∑ K, ∑ i : Fin 2, ∑ e : Fin 3, ∫ x, mesh.boundaryFluxResidual
      (fun L => navierStokesOutwardTraction (mesh.elemTraceFamily L) ν (w L) (p L) i)
      ΓD (gN i) K e x * γ[K] (v i) x ∂λ[K,e]) =
      (∑ K, ∑ i : Fin 2, cellTractionPairing mesh ν w p K i (v i)) -
        stokesWeakLoad D (stokesBoundaryTrace D (mesh.traceFamily hI) ΓN[ΓD]) gN v := by
  have htrace (i : Fin 2) :
      Lp.monoMeasureL (μ := mesh.boundaryMeasure) (ν := mesh.boundaryMeasure.restrict ΓD)
        Measure.restrict_le_self (mesh.traceL 2 p₂ (v i)) = 0 := by
    have ht := congrArg (fun z : StokesBoundaryValues (mesh.boundaryMeasure.restrict ΓD) => z i) hv
    exact ht
  have h (i : Fin 2) :=
    mesh.sum_boundaryFluxResidual_pairing hI
      (fun L => navierStokesOutwardTraction (mesh.elemTraceFamily L) ν (w L) (p L) i)
      hΓD (gN i) (v i) (htrace i)
  rw [Finset.sum_comm (s := (Finset.univ : Finset mesh.elems)),
    Finset.sum_comm (s := (Finset.univ : Finset mesh.elems))]
  have hload : stokesWeakLoad D
      (stokesBoundaryTrace D (mesh.traceFamily hI) ΓN[ΓD]) gN v =
      ∑ i : Fin 2,
        ⟪gN i, Chapter01.poissonBoundaryTrace (mesh.traceFamily hI) ΓN[ΓD] (v i)⟫_ℝ := by
    change ⟪gN, stokesBoundaryTrace D (mesh.traceFamily hI) ΓN[ΓD] v⟫_ℝ = _
    simp only [PiLp.inner_apply, stokesBoundaryTrace_apply]
  rw [hload, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

set_option maxHeartbeats 1000000 in
-- Rewriting the sum of boundary pairings elaborates dependent trace measures.
/-- The ambient residual including prescribed natural traction equals the
broken momentum, divergence, and mixed boundary traction residual pairings. -/
theorem navierStokesMixedLocalizedResidual_eq (A : NavierStokesL4Embedding D)
    (hI : mesh.InteriorEdgesSubset) (ν : ℝ) (f : Fin 2 → StokesPressure D)
    {ΓD : Set V₂} (hΓD : MeasurableSet ΓD)
    (gN : StokesBoundaryValues (mesh.boundaryData.σ.restrict ΓN[ΓD]))
    (uh v : StokesVelocity D) (ph q : StokesPressure D)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (p : ∀ K : mesh.elems, H₁[K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest mesh K (uh i))
    (hp : ∀ K, weakDeriv (p K) 0 = navierStokesCellL2 mesh K ph)
    (hv : stokesBoundaryTrace D (mesh.traceFamily hI) ΓD v = 0) :
    (navierStokesLoad D f +
      stokesWeakLoad D (stokesBoundaryTrace D (mesh.traceFamily hI) ΓN[ΓD]) gN) v -
        ν * stokesVelocityForm D uh v - navierStokesConvection D A uh uh v +
        stokesPressureForm D ph v + stokesPressureForm D q uh =
      navierStokesMixedLocalizedResidual mesh ν f ΓD gN w p v q := by
  have hR := navierStokesResidual_eq_cellTractionPairings mesh A ν f uh v ph q w p hw hp
  have hE := sum_mixedTractionResidual mesh hI ν hΓD gN w p v hv
  simp only [navierStokesMixedLocalizedResidual, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hE]
  simp only [add_apply]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hR
  linarith only [hR]

/-- **Equation (8.63)** of [elman2014finite] on physical planar triangulations
with mixed essential and natural data. The exterior residual subtracts the
prescribed traction, and the pressure may jump across shared cell sides. -/
theorem equation_8_63_mixed (A : NavierStokesL4Embedding D) (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V₂} (hΓD : MeasurableSet ΓD) {ν : ℝ}
    (f : Fin 2 → StokesPressure D)
    (gN : StokesBoundaryValues (mesh.boundaryData.σ.restrict ΓN[ΓD]))
    {gD : StokesBoundaryValues (mesh.boundaryMeasure.restrict ΓD)}
    {u : StokesVelocity D} {p : StokesPressure D}
    (hu : IsWeakNavierStokesForLoad D A
      (stokesBoundaryTrace D (mesh.traceFamily hI) ΓD) gD ν
      (navierStokesLoad D f +
        stokesWeakLoad D (stokesBoundaryTrace D (mesh.traceFamily hI) ΓN[ΓD]) gN) u p)
    (uh : StokesVelocity D) (ph : StokesPressure D)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[K°[K]]) (r : ∀ K : mesh.elems, H₁[K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest mesh K (uh i))
    (hr : ∀ K, weakDeriv (r K) 0 = navierStokesCellL2 mesh K ph)
    (v : StokesVelocity D) (q : StokesPressure D)
    (hv : stokesBoundaryTrace D (mesh.traceFamily hI) ΓD v = 0) :
    navierStokesStokesForm D ν (u - uh) (p - ph) v q +
      convectionDifference D A uh (u - uh) v =
        navierStokesMixedLocalizedResidual mesh ν f ΓD gN w r v q := by
  rw [← navierStokesMixedLocalizedResidual_eq mesh A hI ν f hΓD gN uh v ph q w r hw hr hv]
  have hvel := hu.2.1 ⟨v, hv⟩
  have hpres := hu.2.2 q
  simp only [navierStokesStokesForm_apply, convectionDifference, add_sub_cancel, map_sub, sub_apply]
  linarith only [hvel, hpres]

end ResidualLocalization

end
end ElmanSilvesterWathen.Chapter08
