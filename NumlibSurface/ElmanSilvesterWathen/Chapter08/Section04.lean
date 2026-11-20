/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Elman, Silvester and Wathen, Section 8.4: Error analysis for enclosed flow

The pressure space is a chosen subspace of $L^2$ representing the pressure gauge.
For enclosed flow the continuous velocity space is the kernel of the full essential
trace, and the conforming discrete velocity space lies in this kernel.

## Deviations from the source

* The body-force functional in (8.52) is a volume integral, as in (8.10).
* The small-data uniqueness argument uses a strict margin, a load bound on the
  specified continuity kernel, and convection cancellation there.
* The error identity precedes any localization. The small-data estimates are at a
  fixed viscosity.

## Not formalized

* Continuous existence in the full homogeneous trace kernel and realization of
  the convection bounds, cancellation, and Stokes stability on concrete domains.
* Transfer of the fixed-viscosity estimate to the unscaled gradient and pressure
  quotient norms.
* Approximation and differentiability of a general nonsingular branch, stabilized
  mesh rates, residual localization, and estimator reliability.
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

@[simp] theorem navierStokesStokesForm_apply (ν : ℝ) (u : U) (p : P) (v : U) (q : P) :
    navierStokesStokesForm Ω ν u p v q = ν * a u v - b q u - b p v := by
  simp only [navierStokesStokesForm, navierStokesEnergyForms, smul_apply,
    neg_apply, smul_eq_mul, sub_eq_add_neg]

set_option maxHeartbeats 1000000 in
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
  obtain ⟨x, hxS, hx, _, _⟩ := hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hf hz
    (edist_ne_top _ _)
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

private theorem pair_fst_norm_le {X : Submodule ℝ U} {Q : Submodule ℝ P} (z : StokesDiscretePair Ω X Q) : ‖z.fst‖ ≤ ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L1 (x := z)]
  exact le_add_of_nonneg_right (norm_nonneg _)

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem stokes_response_norm_sub {X : Submodule ℝ U} {Q : Submodule ℝ P} {γ : ℝ} (hB : stokesBStability Ω X Q γ)
    {ℓ m : U →L[ℝ] ℝ} {x y : StokesDiscretePair Ω X Q}
    (hx : mixedStokesGalerkin Ω ℓ 0 x.fst x.snd)
    (hy : mixedStokesGalerkin Ω m 0 y.fst y.snd) :
    γ * ‖x - y‖ ≤ ‖ℓ - m‖ := by
  have hx' := (mixedStokesGalerkin_iff_mixed Ω ℓ 0 x.fst x.snd).mp hx
  have hy' := (mixedStokesGalerkin_iff_mixed Ω m 0 y.fst y.snd).mp hy
  refine (hB (x - y)).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_)
  have hxz : stokesDiscreteMixedForm Ω X Q x z = ℓ z.fst := by
    simpa only [stokesDiscreteMixedForm_apply, zero_add, stokesMixedLoad_apply] using hx' z.fst z.snd
  have hyz : stokesDiscreteMixedForm Ω X Q y z = m z.fst := by
    simpa only [stokesDiscreteMixedForm_apply, zero_add, stokesMixedLoad_apply] using hy' z.fst z.snd
  rw [map_sub, sub_apply, hxz, hyz, ← sub_apply]
  exact ((ℓ - m).le_opNorm (z.fst : U)).trans
    (mul_le_mul_of_nonneg_left (pair_fst_norm_le Ω z) (norm_nonneg _))

set_option maxHeartbeats 1000000 in
private theorem scaled_stokes_response_iff {X : Submodule ℝ U} {Q : Submodule ℝ P} {ν : ℝ} (hν : ν ≠ 0)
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
set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A small-data Galerkin problem has a unique solution in a specified closed
ball. The variable pairs the scaled velocity $\nu u_h$ with the physical
pressure $p_h$. The ball uses the full Sobolev and pressure sum norm.
The linear response is supplied by the Chapter 3 B-stable mixed solve. -/
theorem enclosedNavierStokes_galerkin_contraction {X : Submodule ℝ U} {Q : Submodule ℝ P} [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]
    {ν γ Γ R : ℝ} (hν : 0 < ν) (hγ : 0 < γ) (hΓ : 0 ≤ Γ) (hR : 0 ≤ R)
    (hB : stokesBStability Ω X Q γ)
    (hC : ∀ x y : U, ‖c x y‖ ≤ Γ * ‖x‖ * ‖y‖) (ℓ : U →L[ℝ] ℝ)
    (hmap : ‖ℓ‖ + (ν⁻¹ ^ 2 * Γ) * R ^ 2 ≤ γ * R)
    (hsmall : 2 * (ν⁻¹ ^ 2 * Γ) * R < γ) :
    ∃! z : StokesDiscretePair Ω X Q, ‖z‖ ≤ R ∧ IsEnclosedNavierStokesSolution Ω E ν ℓ (ν⁻¹ • z.fst) z.snd := by
  let _ : FiniteDimensional ℝ (StokesDiscretePair Ω X Q) := (WithLp.linearEquiv 1 ℝ (X × Q)).symm.finiteDimensional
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
set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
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

end
end ElmanSilvesterWathen.Chapter08
