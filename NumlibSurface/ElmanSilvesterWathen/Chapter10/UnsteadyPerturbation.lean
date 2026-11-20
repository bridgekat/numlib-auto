/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter10.UnsteadyEnergy

/-!
# Energy decay for unsteady Navier–Stokes perturbations

The weak momentum balance for a no-slip difference and the energy inequality
give decay under a positive margin in the convection bound. On bounded $C^1$
domains the physical full trace supplies the Poincaré estimate for that difference.
-/

namespace ElmanSilvesterWathen.Chapter10

open Chapter03 Chapter08 MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
variable {σ : Measure (FlowSpace d)} (T : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)

local notation "V" => StokesVelocity Ω
local notation "D" => stokesDivergence Ω
local notation "A" => stokesVelocityForm Ω
local notation "C" => navierStokesConvection Ω E

set_option maxHeartbeats 1000000 in
-- Test the weak perturbation equation and identify its load with the kinetic derivative.
/-- A homogeneous no-slip perturbation has only the cross term with the
reference velocity in its convection energy balance. -/
theorem unsteadyPerturbation_kineticEnergy_derivative {ν s : ℝ}
    {U : V} {e : ℝ → V} {acc : Fin d → StokesPressure Ω} {q : StokesPressure Ω}
    (hweak : IsNavierStokesPerturbation Ω E T ν U (e s) acc q)
    (hU : D U = 0) (hzero : ∀ i, e s i ∈ SobolevEuclideanZero d 1 2 Ω)
    (hderiv : ∀ i, HasDerivAt (fun t => velocityL2Component Ω i (e t)) (acc i) s) :
    HasDerivAt (fun t => kineticEnergy Ω (e t))
      (-(ν * A (e s) (e s) + C (e s) U (e s))) s := by
  have he : D (e s) = 0 := inner_self_eq_zero.mp (hweak.2.2 (D (e s)))
  have hbase := unsteady_convection_cancellation Ω E hU hzero
  have hself := unsteady_convection_cancellation Ω E he hzero
  have hm := equation_8_23 Ω E T hweak
  rw [equation_8_21 Ω E, hbase, hself, zero_add, add_zero, one_mul, zero_apply] at hm
  have hload : navierStokesLoad Ω acc (e s) = -(ν * A (e s) (e s) + C (e s) U (e s)) := by
    linarith only [hm]
  rw [← hload]
  exact kineticEnergy_derivative Ω hderiv

set_option maxHeartbeats 1000000 in
-- The bound uses the time derivative of the composed spatial energy.
/-- The small-Reynolds energy comparison after (10.18) in [elman2014finite].
A homogeneous no-slip perturbation with dissipation margin $\delta$ and
Poincaré constant $L$ decays at the energy rate $2\delta/L^2$. The reference
flow may vary in time as long as the same bound holds. -/
theorem small_reynolds_perturbation_decay {ν δ L t : ℝ} (ht : 0 ≤ t)
    (hδ : 0 < δ) (hL : 0 < L) {U e : ℝ → V}
    {acc : ℝ → Fin d → StokesPressure Ω} {q : ℝ → StokesPressure Ω}
    (hcont : ContinuousOn (fun s => velocityToL2 Ω (e s)) (Icc 0 t))
    (hweak : ∀ s ∈ Ioo 0 t, IsNavierStokesPerturbation Ω E T ν (U s) (e s) (acc s) (q s))
    (hU : ∀ s ∈ Ioo 0 t, D (U s) = 0)
    (hzero : ∀ s ∈ Ioo 0 t, ∀ i, e s i ∈ SobolevEuclideanZero d 1 2 Ω)
    (hderiv : ∀ s ∈ Ioo 0 t, ∀ i,
      HasDerivAt (fun z => velocityL2Component Ω i (e z)) (acc s i) s)
    (hconv : ∀ s ∈ Ioo 0 t, |C (e s) (U s) (e s)| ≤ (ν - δ) * A (e s) (e s))
    (hpoincare : ∀ s ∈ Ioo 0 t, ‖velocityToL2 Ω (e s)‖ ≤
      L * Real.sqrt (A (e s) (e s))) :
    kineticEnergy Ω (e t) ≤ kineticEnergy Ω (e 0) * Real.exp (-(2 * δ / L ^ 2) * t) := by
  have hc : ContinuousOn (fun s => kineticEnergy Ω (e s)) (Icc 0 t) :=
    ((hcont.norm.pow 2).div_const 2)
  apply equation_10_18 ht hc (fun s hs =>
    unsteadyPerturbation_kineticEnergy_derivative Ω E T
      (hweak s hs) (hU s hs) (hzero s hs) (hderiv s hs))
  intro s hs
  have hc := (neg_abs_le (C (e s) (U s) (e s))).trans' (neg_le_neg (hconv s hs))
  have hg : 0 ≤ A (e s) (e s) := stokesVelocityForm_self_nonneg Ω (e s)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpoincare s hs) 2
  rw [mul_pow, Real.sq_sqrt hg] at hsq
  have hP := mul_le_mul_of_nonneg_left hsq (show 0 ≤ δ / L ^ 2 by positivity)
  rw [← mul_assoc, div_mul_cancel₀ δ (pow_ne_zero _ hL.ne')] at hP
  have he : 2 * δ / L ^ 2 * kineticEnergy Ω (e s) =
      δ / L ^ 2 * ‖velocityToL2 Ω (e s)‖ ^ 2 := by
    unfold kineticEnergy
    ring
  rw [he]
  nlinarith only [hc, hP]

set_option maxHeartbeats 1300000 in
-- The two time derivatives and the difference continuity use the product Sobolev instances.
/-- Two time-differentiable weak solutions with common data coincide in
velocity under the smallness bound and homogeneous no-slip difference
hypothesis. -/
theorem small_reynolds_velocity_unique {ν δ L τ t : ℝ}
    {g : ℝ → StokesBoundaryValues σ} {u w : ℝ → V}
    {aᵤ aᵥ f : ℝ → Fin d → StokesPressure Ω} {p q : ℝ → StokesPressure Ω}
    (hu : IsTimeDifferentiableWeakNavierStokes Ω E T ν τ g u aᵤ f p)
    (hw : IsTimeDifferentiableWeakNavierStokes Ω E T ν τ g w aᵥ f q)
    (ht : t ∈ Icc 0 τ) (hδ : 0 < δ) (hL : 0 < L)
    (hzero : ∀ s ∈ Ioo 0 t, ∀ i, (w s - u s) i ∈ SobolevEuclideanZero d 1 2 Ω)
    (hconv : ∀ s ∈ Ioo 0 t, let e := w s - u s
      |C e (u s) e| ≤ (ν - δ) * A e e)
    (hpoincare : ∀ s ∈ Ioo 0 t, let e := w s - u s
      ‖velocityToL2 Ω e‖ ≤ L * Real.sqrt (A e e)) :
    w t = u t := by
  let e : ℝ → V := fun s => w s - u s
  have hst {s : ℝ} (hs : s ∈ Ioo 0 t) : s ∈ Ioo 0 τ := ⟨hs.1, hs.2.trans_le ht.2⟩
  have hcomp (i : Fin d) :
      ContinuousOn (fun s => velocityL2Component Ω i (e s)) (Icc 0 t) := by
    have hi := ((hw.time_continuous i).sub (hu.time_continuous i)).mono
      (Icc_subset_Icc_right ht.2)
    change ContinuousOn (fun s => velocityL2Component Ω i (w s) -
      velocityL2Component Ω i (u s)) (Icc 0 t) at hi
    simpa only [e, map_sub] using hi
  have hcont : ContinuousOn (fun s => velocityToL2 Ω (e s)) (Icc 0 t) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => StokesPressure Ω)).symm.continuous
      |>.comp_continuousOn (continuousOn_pi.mpr hcomp)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) (i : Fin d) :
      HasDerivAt (fun z => velocityL2Component Ω i (e z)) (aᵥ s i - aᵤ s i) s := by
    have hi := (hw.time_derivative s (hst hs) i).sub (hu.time_derivative s (hst hs) i)
    change HasDerivAt (fun z => velocityL2Component Ω i (w z) -
      velocityL2Component Ω i (u z)) (aᵥ s i - aᵤ s i) s at hi
    simpa only [e, map_sub] using hi
  have hb := small_reynolds_perturbation_decay Ω E T ht.1 hδ hL hcont
    (fun s hs => unsteadyNavierStokes_sameData_perturbation Ω E T hu hw (hst hs))
    (fun s hs => hu.divergence_eq_zero (hst hs)) hzero hd hconv hpoincare
  have he₀ : velocityToL2 Ω (e 0) = 0 := by
    apply PiLp.ext
    intro i
    change velocityL2Component Ω i (w 0 - u 0) = 0
    rw [map_sub, hw.initial i, hu.initial i, sub_self]
  have ht₀ : kineticEnergy Ω (e 0) = 0 := by simp [kineticEnergy, he₀]
  rw [ht₀, zero_mul, kineticEnergy] at hb
  have hsq : ‖velocityToL2 Ω (e t)‖ ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    simpa only [zero_mul] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hb
  have hnorm := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hsq
  exact sub_eq_zero.mp ((velocityToL2_injective Ω) ((norm_eq_zero.mp hnorm).trans (map_zero _).symm))

/-- On a bounded $C^1$ domain, the physical full trace of the perturbation
supplies its homogeneous Sobolev data and a domain Poincaré constant. -/
theorem small_reynolds_perturbation_decay_c1 {n : ℕ} {G : Opens (FlowSpace (n + 1))}
    (hG : IsContDiffDomain 1 (G : Set (FlowSpace (n + 1))))
    (hb : Bornology.IsBounded (G : Set (FlowSpace (n + 1))))
    (Z : NavierStokesL4Embedding G)
    {ν δ t : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    {U e : ℝ → StokesVelocity G} {acc : ℝ → Fin (n + 1) → StokesPressure G}
    {q : ℝ → StokesPressure G}
    (hcont : ContinuousOn (fun s => velocityToL2 G (e s)) (Icc 0 t))
    (hweak : ∀ s ∈ Ioo 0 t,
      IsNavierStokesPerturbation G Z (stokesBoundaryTrace G (hG.traceFamily hb) univ)
        ν (U s) (e s) (acc s) (q s))
    (hU : ∀ s ∈ Ioo 0 t, stokesDivergence G (U s) = 0)
    (hderiv : ∀ s ∈ Ioo 0 t, ∀ i,
      HasDerivAt (fun z => velocityL2Component G i (e z)) (acc s i) s)
    (hconv : ∀ s ∈ Ioo 0 t,
      |navierStokesConvection G Z (e s) (U s) (e s)| ≤ (ν - δ) * stokesVelocityForm G (e s) (e s)) :
    ∃ L > 0, kineticEnergy G (e t) ≤ kineticEnergy G (e 0) * Real.exp (-(2 * δ / L ^ 2) * t) := by
  let trace := stokesBoundaryTrace G (hG.traceFamily hb) univ
  have hzero (v : trace.ker) : ∀ i, (v : StokesVelocity G) i ∈ SobolevEuclideanZero (n + 1) 1 2 G :=
    (stokesC1FullTrace_eq_zero_iff hG hb v).mp v.property
  obtain ⟨L, hL, hP⟩ := perturbation_poincare_of_zeroTraceComponents trace hb hzero
  exact ⟨L, hL, small_reynolds_perturbation_decay G Z trace ht hδ hL hcont hweak hU
    (fun s hs => hzero ⟨e s, (hweak s hs).1⟩) hderiv hconv
    (fun s hs => hP ⟨e s, (hweak s hs).1⟩)⟩

end ElmanSilvesterWathen.Chapter10
