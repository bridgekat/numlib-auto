/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.Analysis.Variational.Forms.LaxMilgram

/-!
# Elman, Silvester and Wathen, Chapter 8: Continuous small-data solutions for enclosed flow

This supplements §8.2 with a fixed point of the solenoidal Oseen solves and pressure recovery
through the continuous divergence inf–sup condition. The existence result uses strict smallness.
Existence at equality, existence for general forcing, and geometric proofs of the divergence inf–sup
and Sobolev convection cancellation remain open. This material accompanies Chapter 8 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory TopologicalSpace
open scoped InnerProductSpace NNReal

noncomputable section

private theorem exists_bounded_rightInverse_of_adjoint_bound
    {X Q : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (D : X →L[ℝ] Q) {γ : ℝ} (hγ : 0 < γ)
    (hD : ∀ q, γ * ‖q‖ ≤ ‖D.adjoint q‖) :
    ∃ R : Q →L[ℝ] X, Function.RightInverse R D := by
  let gram : SesqForm ℝ Q := (innerSL ℝ).bilinearComp D.adjoint D.adjoint
  have hgram : gram.IsCoerciveWith (γ ^ 2) := by
    intro q
    change γ ^ 2 * ‖q‖ ^ 2 ≤ ⟪D.adjoint q, D.adjoint q⟫_ℝ
    rw [real_inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) (hD q) 2
  obtain ⟨S, hS, _⟩ := gram.exists_solutionEquiv (sq_pos_of_pos hγ) hgram
  let R : Q →L[ℝ] X := D.adjoint.comp (S.toContinuousLinearMap.comp (innerSL ℝ))
  refine ⟨R, fun q => ?_⟩
  apply ext_inner_right ℝ
  intro s
  have hs := hS (innerSL ℝ q) s
  change ⟪D.adjoint (S (innerSL ℝ q)), D.adjoint s⟫_ℝ = ⟪q, s⟫_ℝ at hs
  exact (D.adjoint_inner_right (R q) s).symm.trans hs

private theorem adjoint_bound_of_infSup
    {X Q : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (D : X →L[ℝ] Q) {γ : ℝ}
    (hinf : ∀ q : Q, q ≠ 0 → γ ≤ ⨆ v : X, |⟪q, D v⟫_ℝ| / (‖v‖ * ‖q‖)) :
    ∀ q, γ * ‖q‖ ≤ ‖D.adjoint q‖ := by
  intro q
  by_cases hq : q = 0
  · simp [hq]
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  apply (le_div_iff₀ hqn).1
  refine (hinf q hq).trans (ciSup_le fun v => ?_)
  rw [← D.adjoint_inner_left]
  by_cases hv : v = 0
  · simp [hv, div_nonneg (norm_nonneg _) hqn.le]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply (div_le_iff₀ (mul_pos hvn hqn)).2
  calc
    _ ≤ ‖D.adjoint q‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = ‖D.adjoint q‖ / ‖q‖ * (‖v‖ * ‖q‖) := by
      field_simp

private theorem exists_riesz_pressure_of_rightInverse
    {X Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    {D : X →L[ℝ] Q} {R : Q →L[ℝ] X} (hR : Function.RightInverse R D)
    (L : X →L[ℝ] ℝ) (hL : ∀ v, D v = 0 → L v = 0) :
    ∃! p : Q, ∀ v, ⟪p, D v⟫_ℝ = L v := by
  refine ⟨SesqForm.rieszRep (L.comp R), ?_, ?_⟩
  · intro v
    have hker : D (v - R (D v)) = 0 := by rw [map_sub, hR (D v), sub_self]
    have h := hL _ hker
    rw [map_sub, sub_eq_zero] at h
    exact (SesqForm.inner_rieszRep (L.comp R) (D v)).trans h.symm
  · intro p hp
    apply ext_inner_right ℝ
    intro q
    rw [SesqForm.inner_rieszRep]
    simpa only [ContinuousLinearMap.comp_apply, hR q] using hp (R q)

section SolenoidalFixedPoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem energy_div_bound {ν F t : ℝ} (hν : 0 < ν) (hF : 0 ≤ F)
    (ht : 0 ≤ t) (h : ν * t ^ 2 ≤ F * t) : t ≤ F / ν := by
  rcases ht.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact div_nonneg hF hν.le
  · apply (le_div_iff₀ hν).2
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [h]

private theorem exists_solenoidal_oseen_fixedPoint
    (A : SesqForm ℝ V) (C : V → SesqForm ℝ V) (L : V →L[ℝ] ℝ)
    {ν F Γ α : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ) (hα : 0 < α)
    (hsmall : Γ * F < ν ^ 2) (hA : A.IsCoerciveWith α) (hsym : A.IsHermitian)
    (hsub : ∀ x y w v, C (x - y) w v = C x w v - C y w v)
    (hcancel : ∀ z v, C z v v = 0)
    (hload : ∀ v, |L v| ≤ F * Real.sqrt (A v v))
    (hconv : ∀ z w v, |C z w v| ≤
      Γ * Real.sqrt (A z z) * Real.sqrt (A w w) * Real.sqrt (A v v)) :
    ∃ u, (∀ v, ν * A u v + C u u v = L v) ∧ Real.sqrt (A u u) ≤ F / ν := by
  let G (v : V) : ℝ := Real.sqrt (A v v)
  have hsq (v : V) : G v ^ 2 = A v v :=
    Real.sq_sqrt ((mul_nonneg hα.le (sq_nonneg ‖v‖)).trans
      ((A.isCoerciveWith_real_iff α).1 hA v))
  let O (z : V) : SesqForm ℝ V := ν • A + C z
  have hO (z : V) : (O z).IsCoerciveWith (ν * α) := by
    apply ((O z).isCoerciveWith_real_iff _).2
    intro v
    change (ν * α) * ‖v‖ ^ 2 ≤ ν * A v v + C z v v
    rw [hcancel, add_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((A.isCoerciveWith_real_iff α).1 hA v) hν.le
  let T (z : V) : V := ((O z).laxMilgram L (mul_pos hν hα) (hO z)).exists.choose
  have hT (z v : V) : ν * A (T z) v + C z (T z) v = L v :=
    ((O z).laxMilgram L (mul_pos hν hα) (hO z)).exists.choose_spec v
  have hbound (z : V) : G (T z) ≤ F / ν := by
    apply energy_div_bound hν hF (Real.sqrt_nonneg _)
    rw [hsq]
    have h := hT z (T z)
    rw [hcancel, add_zero] at h
    rw [h]
    exact (le_abs_self _).trans (hload _)
  let β : ℝ≥0 := ⟨Γ * F / ν ^ 2, div_nonneg (mul_nonneg hΓ hF) (sq_nonneg _)⟩
  have hβ : β < 1 := by
    change Γ * F / ν ^ 2 < 1
    exact (div_lt_one (sq_pos_of_pos hν)).2 hsmall
  have hLip (x y : V) : G (T x - T y) ≤ (β : ℝ) * G (x - y) := by
    let e := T x - T y
    let d := x - y
    have hEq : ν * A e e = -(C d (T y) e) := by
      have h₁ := hT x e
      have h₂ := hT y e
      have h₃ : C x (T x) e - C x (T y) e = 0 := by
        rw [← sub_apply, ← map_sub]
        exact hcancel x e
      have heA : A e e = A (T x) e - A (T y) e := by
        change A (T x - T y) e = _
        rw [map_sub A, sub_apply]
      rw [heA]
      change ν * (A (T x) e - A (T y) e) = -(C (x - y) (T y) e)
      rw [hsub, mul_sub]
      linarith only [h₁, h₂, h₃]
    change G e ≤ (β : ℝ) * G d
    have h := energy_div_bound hν (mul_nonneg (mul_nonneg hΓ (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _) : 0 ≤ Γ * G d * G (T y)) (Real.sqrt_nonneg _)
      (show ν * G e ^ 2 ≤ Γ * G d * G (T y) * G e by
        rw [hsq, hEq]
        exact (neg_le_abs _).trans (hconv d (T y) e))
    calc
      G e ≤ Γ * G d * G (T y) / ν := h
      _ ≤ Γ * G d * (F / ν) / ν :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound y)
          (mul_nonneg hΓ (Real.sqrt_nonneg _))) hν.le
      _ = (β : ℝ) * G d := by
        change Γ * G d * (F / ν) / ν = (Γ * F / ν ^ 2) * G d
        ring
  let B := A.toOperator
  have hB : (B : V →ₗ[ℝ] V).IsSymmetricCoercive := by
    refine ⟨?_, α, hα, ?_⟩
    · intro x y
      change ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ
      rw [real_inner_comm _ x, A.inner_toOperator, A.inner_toOperator]
      exact (A.isHermitian_real_iff.1 hsym) x y
    · intro v
      change α * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ
      rw [A.inner_toOperator]
      exact (A.isCoerciveWith_real_iff α).1 hA v
  let _ : CompleteSpace (WithEnergy (B : V →ₗ[ℝ] V) hB) := WithEnergy.instCompleteSpace_of_continuousLinearMap hB
  let J := WithEnergy.equiv (B : V →ₗ[ℝ] V) hB
  have hJ (v : V) : ‖J v‖ = G v := by
    change Real.sqrt ⟪B v, v⟫_ℝ = Real.sqrt (A v v)
    rw [A.inner_toOperator]
  let M (x : WithEnergy (B : V →ₗ[ℝ] V) hB) := J (T (J.symm x))
  have hM : ContractingWith β M := by
    refine ⟨hβ, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖J (T (J.symm x)) - J (T (J.symm y))‖ ≤ (β : ℝ) * ‖x - y‖
    rw [← map_sub, hJ, ← J.apply_symm_apply x, ← J.apply_symm_apply y, ← map_sub, hJ]
    simpa only [LinearEquiv.symm_apply_apply] using hLip (J.symm x) (J.symm y)
  obtain ⟨x, hx, _, _⟩ := hM.exists_fixedPoint (J 0) (edist_ne_top _ _)
  have hx' : T (J.symm x) = J.symm x := by
    apply J.injective
    simpa only [J.apply_symm_apply] using hx.eq
  refine ⟨J.symm x, ?_, ?_⟩
  · intro v
    simpa only [hx'] using hT (J.symm x) v
  · simpa only [hx'] using hbound (J.symm x)

end SolenoidalFixedPoint

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
open scoped ElmanSilvesterWathen.Chapter08

variable {n : ℕ} (Ω : Opens (FlowSpace n))
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "G" => navierStokesGradientNorm Ω

variable {σD : Measure (FlowSpace n)}
variable (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)

set_option maxHeartbeats 800000 in
/-- The weak divergence on homogeneous velocities, with values in the pressure gauge. -/
def stokesDivergenceOnGauge (Q : Submodule ℝ (StokesPressure Ω))
    (hdiv : ∀ v : traceD.ker, stokesDivergence Ω v ∈ Q) : traceD.ker →L[ℝ] Q := by
  let D : traceD.ker →L[ℝ] (StokesPressure Ω) := (stokesDivergence Ω).comp traceD.ker.subtypeL
  exact D.codRestrict Q hdiv

set_option maxHeartbeats 800000 in
private theorem pressure_pairing_eq_inner {Q : Submodule ℝ (StokesPressure Ω)}
    (hdiv : ∀ v : traceD.ker, stokesDivergence Ω v ∈ Q) (q : Q) (v : traceD.ker) :
    b q v = ⟪q, stokesDivergenceOnGauge Ω traceD Q hdiv v⟫_ℝ := rfl

set_option maxHeartbeats 2500000 in
/-- The continuous divergence inf–sup condition supplies a bounded right inverse
of divergence into the chosen closed pressure gauge. -/
theorem stokesDivergenceOnGauge_exists_rightInverse {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω))) (hdiv : ∀ v : traceD.ker, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω traceD Q γ) :
    ∃ R : Q →L[ℝ] traceD.ker,
      Function.RightInverse R (stokesDivergenceOnGauge Ω traceD Q hdiv) := by
  let _ : CompleteSpace traceD.ker := traceD.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace Q := hQ.completeSpace_coe
  let D := stokesDivergenceOnGauge Ω traceD Q hdiv
  apply exists_bounded_rightInverse_of_adjoint_bound D hinf.1
  apply adjoint_bound_of_infSup D
  intro q hq
  change γ ≤ ⨆ v : traceD.ker,
    |⟪q, stokesDivergenceOnGauge Ω traceD Q hdiv v⟫_ℝ| / (‖v‖ * ‖q‖)
  simp_rw [← pressure_pairing_eq_inner Ω traceD hdiv]
  exact hinf.2 q hq

set_option maxHeartbeats 2500000 in
/-- Any continuous momentum defect vanishing on the solenoidal space has a
unique pressure representative in the gauge. -/
theorem exists_unique_pressure_of_solenoidal_annihilator {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω))) (hdiv : ∀ v : traceD.ker, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω traceD Q γ)
    (L : traceD.ker →L[ℝ] ℝ) (hL : ∀ v : traceD.ker, stokesDivergence Ω v = 0 → L v = 0) :
    ∃! p : Q, ∀ v : traceD.ker, b p v = L v := by
  let _ : CompleteSpace Q := hQ.completeSpace_coe
  obtain ⟨R, hR⟩ := stokesDivergenceOnGauge_exists_rightInverse Ω traceD hQ hdiv hinf
  simp_rw [pressure_pairing_eq_inner Ω traceD hdiv]
  exact exists_riesz_pressure_of_rightInverse hR L fun v hv =>
    hL v (congrArg Subtype.val hv)

set_option maxHeartbeats 2500000 in
/-- Under cancellation, coercivity and strict smallness, the continuous
solenoidal Stokes–Oseen inverse has a fixed point with the source energy bound. -/
theorem exists_solenoidal_navierStokes_of_smallData (E : NavierStokesL4Embedding Ω)
    {ν F Γ α : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ) (hα : 0 < α)
    (hsmall : Γ * F < ν ^ 2) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (hA : ∀ v : (solenoidalVelocitySpace Ω traceD), α * ‖v‖ ^ 2 ≤ a v v)
    (hcancel : ∀ z v : (solenoidalVelocitySpace Ω traceD), navierStokesConvection Ω E z v v = 0)
    (hload : ∀ v : (solenoidalVelocitySpace Ω traceD), |ℓ v| ≤ F * G v)
    (hconv : ∀ z w v : (solenoidalVelocitySpace Ω traceD), |navierStokesConvection Ω E z w v| ≤ Γ * G z * G w * G v) :
    ∃ u : (solenoidalVelocitySpace Ω traceD), (∀ v : (solenoidalVelocitySpace Ω traceD), ν * a u v + navierStokesConvection Ω E u u v = ℓ v) ∧
      G u ≤ F / ν := by
  let _ : CompleteSpace (solenoidalVelocitySpace Ω traceD) :=
    (traceD.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
  let A : SesqForm ℝ (solenoidalVelocitySpace Ω traceD) := (stokesVelocityForm Ω).bilinearComp (solenoidalVelocitySpace Ω traceD).subtypeL (solenoidalVelocitySpace Ω traceD).subtypeL
  let C (z : (solenoidalVelocitySpace Ω traceD)) : SesqForm ℝ (solenoidalVelocitySpace Ω traceD) :=
    (navierStokesConvection Ω E z).bilinearComp (solenoidalVelocitySpace Ω traceD).subtypeL (solenoidalVelocitySpace Ω traceD).subtypeL
  have hsub (x y w v : (solenoidalVelocitySpace Ω traceD)) : C (x - y) w v = C x w v - C y w v := by
    change navierStokesConvection Ω E ((x : StokesVelocity Ω) - y) w v =
      navierStokesConvection Ω E x w v - navierStokesConvection Ω E y w v
    simp only [map_sub, sub_apply]
  exact exists_solenoidal_oseen_fixedPoint A C (ℓ.comp (solenoidalVelocitySpace Ω traceD).subtypeL) hν hF hΓ hα hsmall
    ((A.isCoerciveWith_real_iff α).2 hA)
    (fun u v => stokesVelocityForm_symmetric Ω u v) hsub hcancel hload hconv

set_option maxHeartbeats 1200000 in
/-- A pressure gauge containing the weak divergences detects the entire
continuity equation in (8.11). The momentum equation is unchanged. -/
theorem isEnclosedNavierStokesSolution_iff_weakForLoad
    (E : NavierStokesL4Embedding Ω) {Q : Submodule ℝ (StokesPressure Ω)}
    (hdiv : ∀ v : traceD.ker, stokesDivergence Ω v ∈ Q) (ν : ℝ) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (u : traceD.ker) (p : Q) :
    IsEnclosedNavierStokesSolution Ω E ν ℓ u p ↔
      IsWeakNavierStokesForLoad Ω E traceD 0 ν ℓ u p := by
  constructor
  · intro h
    refine ⟨u.property, h.1, (navierStokes_continuity_iff Ω u).2 ?_⟩
    have hself := h.2 ⟨stokesDivergence Ω u, hdiv u⟩
    change ⟪stokesDivergence Ω u, stokesDivergence Ω u⟫_ℝ = 0 at hself
    exact inner_self_eq_zero.mp hself
  · intro h
    exact ⟨h.2.1, fun q => h.2.2 q⟩

set_option maxHeartbeats 1400000 in
/-- **Equations (8.10)–(8.17)** of [elman2014finite], strict small-data case.
On a homogeneous trace space with the stated coercivity and convection bounds,
the solenoidal fixed point recovers a unique weak pair in the prescribed closed
pressure gauge. The divergence range condition and continuous inf–sup are
explicit domain hypotheses. -/
theorem exists_weakNavierStokes_enclosed_of_smallData
    (E : NavierStokesL4Embedding Ω) {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω))) (hdiv : ∀ v : traceD.ker, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω traceD Q γ)
    {ν F Γ α : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ) (hα : 0 < α)
    (hsmall : Γ * F < ν ^ 2) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (hA : ∀ v : traceD.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hcancel : ∀ z : (solenoidalVelocitySpace Ω traceD), ∀ v : traceD.ker, navierStokesConvection Ω E z v v = 0)
    (hload : ∀ v : (solenoidalVelocitySpace Ω traceD), |ℓ v| ≤ F * G v)
    (hconv : ∀ z w v : traceD.ker, |navierStokesConvection Ω E z w v| ≤ Γ * G z * G w * G v) :
    ∃ u : traceD.ker, ∃ p : Q, IsWeakNavierStokesForLoad Ω E traceD 0 ν ℓ u p ∧
      G u ≤ F / ν ∧
      ∀ (w : traceD.ker) (r : Q), IsWeakNavierStokesForLoad Ω E traceD 0 ν ℓ w r →
        w = u ∧ r = p := by
  let toX (v : (solenoidalVelocitySpace Ω traceD)) : traceD.ker := ⟨v, v.property.1⟩
  obtain ⟨uk, huk, huG⟩ := exists_solenoidal_navierStokes_of_smallData Ω traceD E hν hF hΓ hα
    hsmall ℓ (fun v => hA (toX v)) (fun z v => hcancel z (toX v)) hload
    (fun z w v => hconv (toX z) (toX w) (toX v))
  let u := toX uk
  let L : traceD.ker →L[ℝ] ℝ :=
    (ν • (a u) + navierStokesConvection Ω E u u - ℓ).comp traceD.ker.subtypeL
  have hL (v : traceD.ker) (hv : stokesDivergence Ω v = 0) : L v = 0 := by
    change ν * a u v + navierStokesConvection Ω E u u v - ℓ v = 0
    exact sub_eq_zero.mpr (huk ⟨v, v.property, hv⟩)
  obtain ⟨p, hp, _⟩ := exists_unique_pressure_of_solenoidal_annihilator Ω traceD hQ hdiv hinf L hL
  have hu : IsEnclosedNavierStokesSolution Ω E ν ℓ u p := by
    refine ⟨fun v => ?_, (fun q => (navierStokes_continuity_iff Ω u).2 uk.property.2 q)⟩
    have hv := hp v
    change b p v = ν * a u v + navierStokesConvection Ω E u u v - ℓ v at hv
    linarith only [hv]
  refine ⟨u, p, (isEnclosedNavierStokesSolution_iff_weakForLoad Ω traceD E hdiv ν ℓ u p).1 hu,
    huG, ?_⟩
  intro w r hw
  have hw' := (isEnclosedNavierStokesSolution_iff_weakForLoad Ω traceD E hdiv ν ℓ w r).2 hw
  let toK (v : traceD.ker) (hv : ∀ q : Q, b q v = 0) : (solenoidalVelocitySpace Ω traceD) := by
    refine ⟨v, v.property, ?_⟩
    have he := hv ⟨stokesDivergence Ω v, hdiv v⟩
    change ⟪stokesDivergence Ω v, stokesDivergence Ω v⟫_ℝ = 0 at he
    exact inner_self_eq_zero.mp he
  have hgrad (v : traceD.ker) (hv : a v v = 0) : v = 0 := by
    apply norm_eq_zero.mp
    have hh := hA v
    rw [hv] at hh
    by_contra hne
    exact (not_lt_of_ge hh) (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr (fun hv => hne (by simp [hv])))))
  obtain ⟨R, hR⟩ := stokesDivergenceOnGauge_exists_rightInverse Ω traceD hQ hdiv hinf
  have hpressure (q : Q) (hq : ∀ v : traceD.ker, b q v = 0) : q = 0 := by
    have h := hq (R q)
    rw [pressure_pairing_eq_inner Ω traceD hdiv, hR q] at h
    exact inner_self_eq_zero.mp h
  exact enclosedNavierStokes_smallData_unique Ω E hν hF hΓ hsmall
    (fun v hv => by simpa only [toK] using hload (toK v hv))
    hconv
    (fun z hz v => by simpa only [toK] using hcancel (toK z hz) v)
    hgrad hpressure hw' hu

set_option maxHeartbeats 1400000 in
/-- The zero-mean representative on a bounded domain with homogeneous
$H^1_0$ velocity components. The continuous inf–sup, cancellation and
zero integral of the weak divergence are hypotheses on the domain and trace. -/
theorem exists_weakNavierStokes_meanZero_of_smallData
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (O : Set (FlowSpace (d + 1))))]
    {σ : Measure (FlowSpace (d + 1))}
    (T : StokesVelocity O →L[ℝ] StokesBoundaryValues σ)
    (E : NavierStokesL4Embedding O)
    (hO : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (hzero : ∀ v : T.ker, ∀ i, (v : StokesVelocity O) i ∈
      SobolevEuclideanZero (d + 1) 1 2 O)
    (hflux : ∀ v : T.ker, ∫ x in (O : Set (FlowSpace (d + 1))), stokesDivergence O v x = 0)
    {γ : ℝ} (hinf : continuousStokesInfSup O T (stokesMeanZeroPressure O) γ)
    {ν F Γ : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hsmall : Γ * F < ν ^ 2) (ℓ : StokesVelocity O →L[ℝ] ℝ)
    (hcancel : ∀ (z : solenoidalVelocitySpace O T) (v : T.ker),
      navierStokesConvection O E z v v = 0)
    (hload : ∀ v : solenoidalVelocitySpace O T, |ℓ v| ≤ F * navierStokesGradientNorm O v)
    (hconv : ∀ z w v : T.ker, |navierStokesConvection O E z w v| ≤
      Γ * navierStokesGradientNorm O z * navierStokesGradientNorm O w *
        navierStokesGradientNorm O v) :
    ∃ u : T.ker, ∃ p : stokesMeanZeroPressure O,
      IsWeakNavierStokesForLoad O E T 0 ν ℓ u p ∧ navierStokesGradientNorm O u ≤ F / ν ∧
      (∫ x in (O : Set (FlowSpace (d + 1))), (p : StokesPressure O) x) = 0 ∧
      ∀ (w : T.ker) (r : stokesMeanZeroPressure O),
        IsWeakNavierStokesForLoad O E T 0 ν ℓ w r → w = u ∧ r = p := by
  have hQ : IsClosed (stokesMeanZeroPressure O).carrier := by
    unfold stokesMeanZeroPressure
    exact ContinuousLinearMap.isClosed_ker _
  have hdiv (v : T.ker) : stokesDivergence O v ∈ stokesMeanZeroPressure O :=
    (mem_stokesMeanZeroPressure O _).2 (hflux v)
  obtain ⟨α, hα, hA⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hO T.ker hzero
  obtain ⟨u, p, hu, hbound, huniq⟩ :=
    exists_weakNavierStokes_enclosed_of_smallData O T E hQ hdiv hinf hν hF hΓ hα
      hsmall ℓ hA hcancel hload hconv
  exact ⟨u, p, hu, hbound, (mem_stokesMeanZeroPressure O _).1 p.property, huniq⟩

end

end ElmanSilvesterWathen.Chapter08
