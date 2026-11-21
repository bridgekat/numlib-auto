/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.OseenPicardThreshold
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesExistence

/-! # Mixed Picard iteration for enclosed steady flow -/

open Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace Topology ENNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)}
variable (T : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
variable (E : NavierStokesL4Embedding Ω)

local notation "V" => StokesVelocity Ω
local notation "X" => T.ker
local notation "K" => solenoidalVelocitySpace Ω T
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "c" => navierStokesConvection Ω E
local notation "G" => navierStokesGradientNorm Ω

set_option maxHeartbeats 600000 in
-- The pressure pairing is evaluated on the closed solenoidal subspace.
private theorem oseen_solenoidal_test {ν : ℝ} {ℓ : V →L[ℝ] ℝ} {z y : V}
    {p : StokesPressure Ω} (h : IsOseenSolution Ω E T ν ℓ 0 z y p) (v : K) :
    ν * a y v + c z y v = ℓ v := by
  have hp : b p v = 0 := by
    change ⟪p, stokesDivergence Ω (v : V)⟫_ℝ = 0
    have hd : stokesDivergence Ω (v : V) = 0 := v.property.2
    rw [hd, inner_zero_right]
  simpa only [hp, sub_zero] using h.2.1 (⟨v, v.property.1⟩ : X)

private def oseenMomentumDefect (ν : ℝ) (ℓ : V →L[ℝ] ℝ) (z y : V) : V →L[ℝ] ℝ :=
  ν • a y + c z y - ℓ

set_option maxHeartbeats 1700000 in
-- Lax–Milgram acts on the intersection of the trace and divergence kernels.
/-- Each Oseen step with a solenoidal wind has a solenoidal velocity and a
pressure in the prescribed closed gauge. -/
theorem exists_enclosedOseen_of_solenoidalWind {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ℓ : V →L[ℝ] ℝ)
    (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) (hcancel : ∀ z v : K, c z v v = 0)
    (z : K) : ∃ y : K, ∃ p : Q, IsOseenSolution Ω E T ν ℓ 0 z y p := by
  let _ : CompleteSpace K :=
    (T.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
  let A : SesqForm ℝ K := (ν • a + c z).bilinearComp (K).subtypeL (K).subtypeL
  have hA : A.IsCoerciveWith (ν * α) :=
    (A.isCoerciveWith_real_iff _).2 fun v => by
      change (ν * α) * ‖v‖ ^ 2 ≤ ν * a v v + c z v v
      rw [hcancel, add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha v) hν.le
  obtain ⟨y, hy, _⟩ := A.laxMilgram (ℓ.comp (K).subtypeL) (mul_pos hν hα) hA
  let L := (oseenMomentumDefect E ν ℓ z y).comp (X).subtypeL
  have hL (v : X) (hv : stokesDivergence Ω v = 0) : L v = 0 := by
    let vk : K := ⟨v, v.property, hv⟩
    change ν * a y v + c z y v - ℓ v = 0
    exact sub_eq_zero.mpr (hy vk)
  obtain ⟨p, hp, _⟩ := exists_unique_pressure_of_solenoidal_annihilator Ω T hQ hdiv hinf L hL
  refine ⟨y, p, y.property.1, fun v => ?_, ?_⟩
  · have h := hp v
    change b p v = ν * a y v + c z y v - ℓ v at h
    linarith only [h]
  · exact (navierStokes_continuity_iff Ω (y : V)).2 y.property.2

set_option maxHeartbeats 1700000 in
-- Pressure reconstruction uses a bounded divergence lift and the Riesz equivalence.
private theorem oseen_pressure_tendsto {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν : ℝ} {ℓ : V →L[ℝ] ℝ} {u : K} {p : Q}
    (hu : IsWeakNavierStokesForLoad Ω E T 0 ν ℓ u p)
    (U : ℕ → K) (P : ℕ → Q) (hU : Tendsto U atTop (𝓝 u))
    (hstep : ∀ k, IsOseenSolution Ω E T ν ℓ 0 (U k) (U (k + 1)) (P (k + 1))) :
    Tendsto P atTop (𝓝 p) := by
  let _ : CompleteSpace Q := hQ.completeSpace_coe
  obtain ⟨R, hR⟩ := stokesDivergenceOnGauge_exists_rightInverse Ω T hQ hdiv hinf
  let R' : Q →L[ℝ] V := (X).subtypeL.comp R
  let Pmap (zy : V × V) : Q := SesqForm.rieszRep
    ((oseenMomentumDefect E ν ℓ zy.1 zy.2).comp R')
  have hPmap : Continuous Pmap := by
    have hD : Continuous (fun zy : V × V => oseenMomentumDefect E ν ℓ zy.1 zy.2) := by
      unfold oseenMomentumDefect
      exact (((a).continuous.comp continuous_snd).const_smul ν).add
        (((c).continuous.comp continuous_fst).clm_apply continuous_snd) |>.sub continuous_const
    exact (InnerProductSpace.toDual ℝ Q).symm.continuous.comp (hD.clm_comp_const R')
  have hmeas {z y : V} {r : Q} (hr : IsOseenSolution Ω E T ν ℓ 0 z y r) :
      Pmap (z, y) = r := by
    apply ext_inner_right ℝ
    intro q
    rw [show Pmap (z, y) = SesqForm.rieszRep
      ((oseenMomentumDefect E ν ℓ z y).comp R') from rfl, SesqForm.inner_rieszRep]
    have h := hr.2.1 (R q)
    have hD : b r (R q) = ⟪r, q⟫_ℝ := by
      change ⟪r, stokesDivergenceOnGauge Ω T Q hdiv (R q)⟫_ℝ = _
      rw [hR q]
    change ν * a y (R q) + c z y (R q) - ℓ (R q) = _
    linarith only [h, hD]
  have hUp : Tendsto (fun k => U (k + 1)) atTop (𝓝 u) :=
    (tendsto_add_atTop_iff_nat 1).2 hU
  have h₁ := (K).subtypeL.continuous.continuousAt.tendsto.comp hU
  have h₂ := (K).subtypeL.continuous.continuousAt.tendsto.comp hUp
  have hlim := (hPmap.tendsto ((u : V), (u : V))).comp (h₁.prodMk_nhds h₂)
  have hp := hmeas ((isOseenSolution_self_iff Ω E T ν ℓ 0 u p).2 hu)
  rw [hp] at hlim
  apply (tendsto_add_atTop_iff_nat 1).1
  exact hlim.congr (fun k => hmeas (hstep k))

set_option maxHeartbeats 2200000 in
-- The iteration retains the exact homogeneous trace and the closed pressure gauge.
/-- Under (8.17), from every solenoidal initial velocity and every initial
pressure in the gauge there is a mixed Picard trajectory converging to the
steady velocity in H¹ and to its pressure in L². -/
theorem navierStokes_picard_trajectory_of_smallData {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν F Γ α : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ) (hα : 0 < α)
    (hsmall : Γ * F ≤ ν ^ 2) (ℓ : V →L[ℝ] ℝ)
    (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) (hcancel : ∀ z v : K, c z v v = 0)
    (hload : ∀ v : K, |ℓ v| ≤ F * G v)
    (hconv : ∀ z y v : K, |c z y v| ≤ Γ * G z * G y * G v)
    {u : K} {p : Q} (hu : IsWeakNavierStokesForLoad Ω E T 0 ν ℓ u p)
    (u₀ : K) (p₀ : Q) :
    ∃ U : ℕ → K, ∃ P : ℕ → Q,
      U 0 = u₀ ∧ P 0 = p₀ ∧
      (∀ k, IsOseenSolution Ω E T ν ℓ 0 (U k) (U (k + 1)) (P (k + 1))) ∧
      Tendsto U atTop (𝓝 u) ∧ Tendsto P atTop (𝓝 p) := by
  choose nextU nextP hnext using
    exists_enclosedOseen_of_solenoidalWind T E hQ hdiv hinf hν hα ℓ ha hcancel
  let seq : ℕ → K × Q := Nat.rec (u₀, p₀) (fun _ x => (nextU x.1, nextP x.1))
  let U (k : ℕ) := (seq k).1
  let P (k : ℕ) := (seq k).2
  have hstep (k : ℕ) : IsOseenSolution Ω E T ν ℓ 0 (U k) (U (k + 1)) (P (k + 1)) :=
    hnext (U k)
  let _ : CompleteSpace K :=
    (T.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
  let A : SesqForm ℝ K := (a).bilinearComp (K).subtypeL (K).subtypeL
  let C (z : K) : SesqForm ℝ K := (c z).bilinearComp (K).subtypeL (K).subtypeL
  have hsub (x y w v : K) : C (x - y) w v = C x w v - C y w v := by
    change c ((x : V) - y) w v = c x w v - c y w v
    simp only [map_sub, sub_apply]
  have hU := SesqForm.oseen_picard_tendsto_of_smallData A C (ℓ.comp (K).subtypeL)
    hν hF hΓ hα hsmall ((A.isCoerciveWith_real_iff α).2 ha)
    (A.isHermitian_real_iff.2 fun x y => stokesVelocityForm_symmetric Ω x y)
    hsub hcancel hload hconv u
    (oseen_solenoidal_test T E ((isOseenSolution_self_iff Ω E T ν ℓ 0 u p).2 hu))
    U (fun k => oseen_solenoidal_test T E (hstep k))
  exact ⟨U, P, rfl, rfl, hstep, hU, oseen_pressure_tendsto T E hQ hdiv hinf hu U P hU hstep⟩



set_option maxHeartbeats 900000 in
-- The initial wind need not belong to the solenoidal subtype.
/-- A first Oseen solve from a general initial wind can be prepended to
a convergent solenoidal Picard trajectory. -/
theorem navierStokes_picard_prepend_oseen {Q : Submodule ℝ (StokesPressure Ω)}
    {ν : ℝ} {ℓ : V →L[ℝ] ℝ} {u : K} {p : Q}
    (U : ℕ → K) (P : ℕ → Q)
    (hstep : ∀ k, IsOseenSolution Ω E T ν ℓ 0 (U k) (U (k + 1)) (P (k + 1)))
    (hU : Tendsto U atTop (𝓝 u)) (hP : Tendsto P atTop (𝓝 p))
    (z₀ : V) (p₀ : Q) (hfirst : IsOseenSolution Ω E T ν ℓ 0 z₀ (U 0) (P 0)) :
    ∃ u' : ℕ → V, ∃ p' : ℕ → Q,
      u' 0 = z₀ ∧ p' 0 = p₀ ∧
      (∀ k, IsOseenSolution Ω E T ν ℓ 0 (u' k) (u' (k + 1)) (p' (k + 1))) ∧
      Tendsto u' atTop (𝓝 (u : V)) ∧ Tendsto p' atTop (𝓝 p) := by
  let u' : ℕ → V
    | 0 => z₀
    | k + 1 => U k
  let p' : ℕ → Q
    | 0 => p₀
    | k + 1 => P k
  refine ⟨u', p', rfl, rfl, ?_, (tendsto_add_atTop_iff_nat 1).1 ?_,
    (tendsto_add_atTop_iff_nat 1).1 hP⟩
  · intro k
    cases k with
    | zero => exact hfirst
    | succ k => exact hstep k
  · exact (K).subtypeL.continuous.continuousAt.tendsto.comp hU

set_option maxHeartbeats 3400000 in
-- The divergence lift fixes the physical pressure gauge on the full trace space.
/-- The enclosed Picard iteration of §8.2.2 converges under (8.17),
including equality, from any homogeneous solenoidal initial velocity.
The limiting weak pair has mean-zero pressure and is unique in that gauge. -/
theorem navierStokes_picard_global_of_smallData
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (O : Set (FlowSpace (d + 1))))]
    {B : BoundaryData O} (tr : B.TraceFamily) (E₀ : NavierStokesL4Embedding O)
    (hE : IsCompactOperator E₀.toL4)
    (hO : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (hzero : (stokesBoundaryTrace O tr Set.univ).ker ≤ stokesZeroBoundaryVelocity O)
    {L : ℝ} (hL : 0 < L)
    (hlift : ∀ q : stokesMeanZeroPressure O, ∃ v : stokesZeroBoundaryVelocity O,
      stokesDivergence O v = q ∧ ‖v‖ ≤ L * ‖q‖)
    {ν : ℝ} (hν : 0 < ν) (ℓ : StokesVelocity O →L[ℝ] ℝ)
    (hsmall : optimalConvectionConstant O (stokesBoundaryTrace O tr Set.univ) E₀ *
      solenoidalForceNorm O (stokesBoundaryTrace O tr Set.univ) ℓ ≤ ν ^ 2) :
    let S := stokesBoundaryTrace O tr Set.univ
    let K₀ := solenoidalVelocitySpace O S
    let Q := stokesMeanZeroPressure O
    ∃ u : K₀, ∃ p : Q,
      IsWeakNavierStokesForLoad O E₀ S 0 ν ℓ u p ∧
      (∀ (y : K₀) (r : Q), IsWeakNavierStokesForLoad O E₀ S 0 ν ℓ y r → y = u ∧ r = p) ∧
      ∀ (u₀ : K₀) (p₀ : Q), ∃ U : ℕ → K₀, ∃ P : ℕ → Q,
        U 0 = u₀ ∧ P 0 = p₀ ∧
        (∀ k, IsOseenSolution O E₀ S ν ℓ 0 (U k) (U (k + 1)) (P (k + 1))) ∧
        Tendsto U atTop (𝓝 u) ∧ Tendsto P atTop (𝓝 p) := by
  let S := stokesBoundaryTrace O tr Set.univ
  let K₀ := solenoidalVelocitySpace O S
  let Q := stokesMeanZeroPressure O
  have hsub : stokesZeroBoundaryVelocity O ≤ S.ker :=
    stokesZeroBoundaryVelocity_le_ker_trace O tr Set.univ
  have hinf : continuousStokesInfSup O S Q (1 / L) :=
    continuousStokesInfSup_of_divergenceLift O S Q hL (fun q => by
      obtain ⟨v, hv, hnorm⟩ := hlift q
      exact ⟨Submodule.inclusion hsub v, hv, hnorm⟩)
  have hQ : IsClosed (Q : Set (StokesPressure O)) := ContinuousLinearMap.isClosed_ker _
  have hdiv (v : S.ker) : stokesDivergence O v ∈ Q :=
    (mem_stokesMeanZeroPressure O _).2
      (stokesDivergence_integral_eq_zero_of_fullTrace O tr v.property)
  obtain ⟨α, hα, ha⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hO S.ker
    (fun v => hzero v.property)
  have hak (v : K₀) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm O v v :=
    ha (⟨v, v.property.1⟩ : S.ker)
  obtain ⟨hF, hℓ⟩ := (solenoidalForceNorm_isLeast O S ℓ hα hak).1
  obtain ⟨hΓ, hc⟩ := (optimalConvectionConstant_isLeast O S E₀ hα ha).1
  have hcancel (z v : K₀) : navierStokesConvection O E₀ z v v = 0 :=
    navierStokesConvection_self_eq_zero_of_zeroTrace E₀ z
      (⟨v, hzero v.property.1⟩ : stokesZeroBoundaryVelocity O) z.property.2
  obtain ⟨w, p, hw, _⟩ := exists_weakNavierStokes_enclosed_of_compactEmbedding
    S E₀ hE hzero hQ hdiv hinf hν hα hF ℓ ha hℓ
  let u : K₀ := ⟨w, w.property, (navierStokes_continuity_iff O w).1 hw.2.2⟩
  have hu : IsWeakNavierStokesForLoad O E₀ S 0 ν ℓ u p := hw
  refine ⟨u, p, hu, ?_, ?_⟩
  · intro y r hy
    obtain ⟨he, t, hpr⟩ := equation_8_17 O E₀ tr ℓ hα hν ha hcancel hinf hsmall hy hu
    refine ⟨Subtype.ext he, ?_⟩
    have hrp := (mem_stokesMeanZeroPressure_iff_inner O (r - p : Q)).1 (r - p).property
    change ⟪stokesConstantPressure O, (r : StokesPressure O) - p⟫_ℝ = 0 at hrp
    have hpp : (r : StokesPressure O) - p = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      nth_rw 1 [hpr]
      rw [real_inner_smul_left, hrp, mul_zero]
    exact Subtype.ext (sub_eq_zero.mp hpp)
  · intro u₀ p₀
    exact navierStokes_picard_trajectory_of_smallData S E₀ hQ hdiv hinf
      hν hF hΓ hα hsmall ℓ hak hcancel hℓ
      (fun z v q => hc ⟨z, z.property.1⟩ ⟨v, v.property.1⟩ ⟨q, q.property.1⟩) hu u₀ p₀

end

end ElmanSilvesterWathen.Chapter08
