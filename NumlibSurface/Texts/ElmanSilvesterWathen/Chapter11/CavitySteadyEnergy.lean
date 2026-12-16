/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.CavityConductiveEnergy

/-!
# Elman, Silvester and Wathen, Chapter 11: Energy stability about steady states in a cavity

This module accompanies Chapter 11 of [elman2014finite]. The weak momentum and heat equations for a
perturbation from a steady cavity state with the same thermal and no-slip velocity data.
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace ENNReal NNReal

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter08 Chapter10

noncomputable section

variable {Ω : Opens (FlowSpace 2)} {B : BoundaryData Ω}

local notation "V" => FlowSpace 2
local notation "X" => StokesVelocity Ω
local notation "Y" => BoussinesqTemperature Ω
local notation "P" => StokesPressure Ω
local notation "Au" => stokesVelocityForm Ω
local notation "At" => Elliptic.dirichletForm Ω
local notation "Gu" => fun u : X => Real.sqrt (Au u u)
local notation "Gt" => fun θ : Y => Real.sqrt (At θ θ)
local notation "Bu" => cavityVerticalBuoyancy (Ω := Ω)

variable (T : B.TraceFamily) (Γ : Set V) (E : NavierStokesL4Embedding Ω)

local notation "Tu" => stokesBoundaryTrace Ω T univ
local notation "Tθ" => poissonBoundaryTrace T Γ
local notation "Cu" => navierStokesConvection Ω E
local notation "Ct" => boussinesqTemperatureConvection Ω E

/-- The weak momentum and heat equations for a perturbation from a steady
cavity state with the same thermal and no-slip velocity data. -/
def IsCavityPerturbation (ν ε : ℝ) (U e : X) (Θ θ : Y)
    (a : Fin 2 → P) (b p : P) : Prop :=
  Tu e = 0 ∧ Tθ θ = 0 ∧ stokesDivergence Ω e = 0 ∧
  (∀ v : (Tu).ker, navierStokesLoad Ω a v + ν * Au e v +
    Cu U e v + Cu e U v + Cu e e v - stokesPressureForm Ω p v = Bu θ v) ∧
  (∀ s : (Tθ).ker, ⟪b, temperatureToL2 Ω s⟫_ℝ + ε * At θ s +
    Ct U θ s + Ct e Θ s + Ct e θ s = 0)

private theorem verticalBuoyancy_abs_le (θ : Y) (v : X) :
    |Bu θ v| ≤ ‖velocityToL2 Ω v‖ * ‖temperatureToL2 Ω θ‖ := by
  have hb : Bu θ v = ⟪temperatureToL2 Ω θ, velocityL2Component Ω 1 v⟫_ℝ := by
    unfold cavityVerticalBuoyancy
    rw [boussinesqBuoyancy_apply, Fin.sum_univ_two, planeVector_zero_coord,
      planeVector_one_coord, zero_mul, one_mul, zero_add, L2.inner_eq_integral_mul]
    rfl
  rw [hb]
  have hv : ‖velocityL2Component Ω 1 v‖ ≤ ‖velocityToL2 Ω v‖ :=
    PiLp.norm_apply_le (velocityToL2 Ω v) (1 : Fin 2)
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_comm _ _))

set_option maxHeartbeats 1000000 in
-- The componentwise scalar cancellation is summed in the velocity convention.
/-- A no-slip solenoidal wind has zero kinetic convection energy on any $H^1$ velocity. -/
theorem cavityVelocityConvectionDiagonal_zero
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω) (z v : X)
    (hz : stokesDivergence Ω z = 0) (htrace : Tu z = 0) :
    Cu z v v = 0 := by
  have hsum : Cu z v v = ∑ j : Fin 2, Ct z (v j) (v j) := by
    rw [navierStokesConvection_apply]
    simp_rw [boussinesqTemperatureConvection_apply]
  rw [hsum]
  exact Finset.sum_eq_zero fun j _ =>
    boussinesqTemperatureConvection_self_of_zeroTrace T E hd z (v j) hz htrace

set_option maxHeartbeats 1700000 in
-- The weak velocity and heat rows have different physical trace test spaces.
/-- Testing the forced perturbation equations gives the buoyancy and steady-field
transport terms together with the work of the two forces. -/
theorem cavityPerturbationEnergy_derivative_of_forcedEquations
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {ν ε W : ℝ} {U : X} {Θ : Y}
    (hU : Tu U = 0) (hD : stokesDivergence Ω U = 0)
    {e : ℝ → X} {θ : ℝ → Y} {t : ℝ} {a : Fin 2 → P} {b p : P}
    (hTu : Tu (e t) = 0) (hTθ : Tθ (θ t) = 0) (hdiv : stokesDivergence Ω (e t) = 0)
    {F : X → ℝ} {H : Y → ℝ}
    (hm : ∀ v : (Tu).ker, navierStokesLoad Ω a v + ν * Au (e t) v +
      Cu U (e t) v + Cu (e t) U v + Cu (e t) (e t) v - stokesPressureForm Ω p v =
        Bu (θ t) v + F v)
    (ht : ∀ s : (Tθ).ker, ⟪b, temperatureToL2 Ω s⟫_ℝ + ε * At (θ t) s +
      Ct U (θ t) s + Ct (e t) Θ s + Ct (e t) (θ t) s = H s)
    (he : ∀ j, HasDerivAt (fun s => velocityL2Component Ω j (e s)) (a j) t)
    (hθ : HasDerivAt (fun s => temperatureToL2 Ω (θ s)) b t) :
    HasDerivAt (fun s => verticalCavityPerturbationEnergy W (e s) (θ s))
      (Bu (θ t) (e t) - Cu (e t) U (e t) - W * Ct (e t) Θ (θ t) -
        (ν * Au (e t) (e t) + W * ε * At (θ t) (θ t)) + (F (e t) + W * H (θ t))) t := by
  have hv := hm ⟨e t, hTu⟩
  have hs := ht ⟨θ t, hTθ⟩
  have hz₁ := cavityVelocityConvectionDiagonal_zero T E hd U (e t) hD hU
  have hz₂ := cavityVelocityConvectionDiagonal_zero T E hd (e t) (e t) hdiv hTu
  have hq : stokesPressureForm Ω p (e t) = 0 := by
    change ⟪p, stokesDivergence Ω (e t)⟫_ℝ = 0
    rw [hdiv, inner_zero_right]
  change navierStokesLoad Ω a (e t) + ν * Au (e t) (e t) +
    Cu U (e t) (e t) + Cu (e t) U (e t) + Cu (e t) (e t) (e t) -
      stokesPressureForm Ω p (e t) = Bu (θ t) (e t) + F (e t) at hv
  rw [hz₁, hz₂, hq, add_zero, add_zero, sub_zero] at hv
  change ⟪b, temperatureToL2 Ω (θ t)⟫_ℝ + ε * At (θ t) (θ t) +
    Ct U (θ t) (θ t) + Ct (e t) Θ (θ t) + Ct (e t) (θ t) (θ t) = H (θ t) at hs
  rw [boussinesqTemperatureConvection_self_of_zeroTrace T E hd U (θ t) hD hU,
    boussinesqTemperatureConvection_self_of_zeroTrace T E hd (e t) (θ t) hdiv hTu,
    add_zero, add_zero] at hs
  have hb : HasDerivAt (fun s => ‖temperatureToL2 Ω (θ s)‖ ^ 2 / 2)
      ⟪b, temperatureToL2 Ω (θ t)⟫_ℝ t := by
    have h := hθ.norm_sq.div_const 2
    convert h using 1
    rw [real_inner_comm]
    ring
  have hsum := (kineticEnergy_derivative Ω he).add (hb.const_mul W)
  have hm := congrArg (W * ·) hs
  rw [mul_add, mul_add, ← mul_assoc W ε] at hm
  have hder : navierStokesLoad Ω a (e t) + W * ⟪b, temperatureToL2 Ω (θ t)⟫_ℝ =
      Bu (θ t) (e t) - Cu (e t) U (e t) - W * Ct (e t) Θ (θ t) -
        (ν * Au (e t) (e t) + W * ε * At (θ t) (θ t)) + (F (e t) + W * H (θ t)) := by
    linarith only [hv, hm]
  rw [hder] at hsum
  exact hsum

set_option maxHeartbeats 1700000 in
-- The weak velocity and heat rows have different physical trace test spaces.
/-- Testing the perturbation equations retains only buoyancy and the two
terms that transport the steady fields. -/
theorem cavityPerturbationEnergy_derivative
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {ν ε W : ℝ} {U : X} {Θ : Y}
    (hU : Tu U = 0) (hD : stokesDivergence Ω U = 0)
    {e : ℝ → X} {θ : ℝ → Y} {t : ℝ} {a : Fin 2 → P} {b p : P}
    (h : IsCavityPerturbation T Γ E ν ε U (e t) Θ (θ t) a b p)
    (he : ∀ j, HasDerivAt (fun s => velocityL2Component Ω j (e s)) (a j) t)
    (hθ : HasDerivAt (fun s => temperatureToL2 Ω (θ s)) b t) :
    HasDerivAt (fun s => verticalCavityPerturbationEnergy W (e s) (θ s))
      (Bu (θ t) (e t) - Cu (e t) U (e t) - W * Ct (e t) Θ (θ t) -
        (ν * Au (e t) (e t) + W * ε * At (θ t) (θ t))) t := by
  obtain ⟨hTu, hTθ, hdiv, hm, ht⟩ := h
  have hm' := fun v => (hm v).trans (add_zero _).symm
  simpa only [mul_zero, add_zero] using
    cavityPerturbationEnergy_derivative_of_forcedEquations T Γ E hd hU hD
      (W := W) (F := fun _ => 0) (H := fun _ => 0) hTu hTθ hdiv hm' ht he hθ

set_option maxHeartbeats 1200000 in
-- Restriction to one velocity component retains its Sobolev norm.
/-- The size of the linearized thermal transport by a velocity perturbation
is bounded by the corresponding velocity convection operator. -/
theorem cavityBaseTemperatureTransport_le (Θ θ : Y) (e : X) :
    |Ct e Θ θ| ≤ ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) Θ)‖ * ‖e‖ * ‖θ‖ := by
  let Θ' : X := PiLp.single 2 (1 : Fin 2) Θ
  let θ' : X := PiLp.single 2 (1 : Fin 2) θ
  have h := ((Cu).flip Θ').le_opNorm₂ e θ'
  have he : Cu e Θ' θ' = Ct e Θ θ := by
    simpa only [Θ', θ', ite_true] using boussinesqVelocityConvection_single E e 1 1 Θ θ
  change |Cu e Θ' θ'| ≤ _ at h
  rw [he] at h
  simpa only [θ', PiLp.norm_single] using h

private theorem mass_norm_le (e : X) : ‖velocityToL2 Ω e‖ ≤ ‖e‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_weakDeriv_le (e i) 0) 2)

set_option maxHeartbeats 1900000 in
-- Combine the velocity and mixed thermal Poincaré inequalities with the production estimates.
/-- A strict steady energy margin leaves a positive fraction of the effective
dissipation after accounting for buoyancy and transport of the reference fields. -/
theorem cavitySteadyProduction_le
    {U u : X} {Θ f : Y} (hu₀ : Tu u = 0) (hf₀ : Tθ f = 0)
    {ν ε W Su St κ : ℝ} (hε : 0 < ε) (hW : 0 < W) (hSu : 0 < Su)
    (hPu : ∀ e : X, Tu e = 0 → ‖e‖ ≤ Su * Gu e)
    (hPt : ∀ θ : Y, Tθ θ = 0 → ‖θ‖ ≤ St * Gt θ)
    (hκ₀ : 0 ≤ κ) :
    let ν' := ν - ‖(Cu).flip U‖ * Su ^ 2
    0 < ν' →
    Su * St * (1 + W * ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) Θ)‖) ≤
      2 * κ * (Real.sqrt ν' * Real.sqrt (W * ε)) →
    Bu f u - Cu u U u - W * Ct u Θ f - (ν * Au u u + W * ε * At f f) ≤
      -(1 - κ) * (ν' * Gu u ^ 2 + W * ε * Gt f ^ 2) := by
  intro ν' hν' hsmall
  let x := Gu u
  let y := Gt f
  let M := ‖(Cu).flip U‖
  let N := ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) Θ)‖
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx₂ : x ^ 2 = Au u u := Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω u)
  have hy₂ : y ^ 2 = At f f := Real.sq_sqrt (Elliptic.dirichletForm_self_nonneg Ω f)
  have hu : ‖u‖ ≤ Su * x := hPu u hu₀
  have hf : ‖f‖ ≤ St * y := hPt f hf₀
  have hul : ‖velocityToL2 Ω u‖ ≤ Su * x := (mass_norm_le u).trans hu
  have hfl : ‖temperatureToL2 Ω f‖ ≤ St * y := (norm_weakDeriv_le f 0).trans hf
  have hUbound : -Cu u U u ≤ M * Su ^ 2 * x ^ 2 := by
    have hc' : |Cu u U u| ≤ M * ‖u‖ * ‖u‖ := ((Cu).flip U).le_opNorm₂ u u
    calc
      _ ≤ |Cu u U u| := neg_le_abs _
      _ ≤ M * ‖u‖ * ‖u‖ := hc'
      _ ≤ M * (Su * x) * (Su * x) := mul_le_mul
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hu (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hTbound : -Ct u Θ f ≤ N * (Su * x) * (St * y) := by
    calc
      _ ≤ |Ct u Θ f| := neg_le_abs _
      _ ≤ N * ‖u‖ * ‖f‖ := cavityBaseTemperatureTransport_le E Θ f u
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hf
        (norm_nonneg _) (by positivity)
  have hBbound : Bu f u ≤ (Su * x) * (St * y) :=
    (le_abs_self _).trans ((verticalBuoyancy_abs_le f u).trans
      (mul_le_mul hul hfl (norm_nonneg _) (mul_nonneg hSu.le hx)))
  have hcross : Bu f u - W * Ct u Θ f ≤ κ * (ν' * x ^ 2 + W * ε * y ^ 2) := by
    calc
      _ ≤ (Su * St * (1 + W * N)) * (x * y) := by
        have h := mul_le_mul_of_nonneg_left hTbound hW.le
        linarith only [hBbound, h, show (Su * St * (1 + W * N)) * (x * y) =
          (Su * x) * (St * y) + W * (N * (Su * x) * (St * y)) by ring]
      _ ≤ (2 * κ * (Real.sqrt ν' * Real.sqrt (W * ε))) * (x * y) :=
        mul_le_mul_of_nonneg_right hsmall (mul_nonneg hx hy)
      _ ≤ _ := by
        have hp₁ := Real.sq_sqrt hν'.le
        have hp₂ := Real.sq_sqrt (mul_nonneg hW.le hε.le)
        have hs₁ := sq_nonneg (Real.sqrt ν' * x - Real.sqrt (W * ε) * y)
        have hp := mul_nonneg hκ₀ hs₁
        nlinarith only [hp, congrArg (fun z => κ * z * x ^ 2) hp₁,
          congrArg (fun z => κ * z * y ^ 2) hp₂]
  change Bu f u - Cu u U u - W * Ct u Θ f - (ν * Au u u + W * ε * At f f) ≤ _
  rw [← hx₂, ← hy₂]
  have hνeq : ν = ν' + M * Su ^ 2 := by dsimp [ν', M]; ring
  rw [hνeq]
  nlinarith only [hcross, hUbound]

set_option maxHeartbeats 1900000 in
-- Steady convection enters through its operator norms and homogeneous Poincaré bounds.
/-- A strict energy margin yields exponential stability of a regular cavity
perturbation about a steady velocity and temperature. The criterion accounts
for steady convection and vertical buoyancy on the physical trace spaces. -/
theorem cavity_small_buoyancy_energy_of_steady
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {U : X} {Θ : Y}
    (hU : Tu U = 0) (hD : stokesDivergence Ω U = 0)
    {ν ε W Su St κ : ℝ} (hε : 0 < ε) (hW : 0 < W) (hSu : 0 < Su) (hSt : 0 < St)
    (hPu : ∀ e : X, Tu e = 0 → ‖e‖ ≤ Su * Gu e)
    (hPt : ∀ θ : Y, Tθ θ = 0 → ‖θ‖ ≤ St * Gt θ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1) :
    let ν' := ν - ‖(Cu).flip U‖ * Su ^ 2
    0 < ν' →
    Su * St * (1 + W * ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) Θ)‖) ≤
      2 * κ * (Real.sqrt ν' * Real.sqrt (W * ε)) →
    ∃ γ > 0, ∀ {t : ℝ} {e : ℝ → X} {θ : ℝ → Y}
      {a : ℝ → Fin 2 → P} {b p : ℝ → P},
      0 ≤ t →
      ContinuousOn (fun s => verticalCavityPerturbationEnergy W (e s) (θ s)) (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, IsCavityPerturbation T Γ E ν ε U (e s) Θ (θ s) (a s) (b s) (p s)) →
      (∀ s ∈ Ioo 0 t, ∀ j, HasDerivAt (fun r => velocityL2Component Ω j (e r)) (a s j) s) →
      (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 Ω (θ r)) (b s) s) →
      verticalCavityPerturbationEnergy W (e t) (θ t) ≤
        verticalCavityPerturbationEnergy W (e 0) (θ 0) * Real.exp (-γ * t) := by
  intro ν' hν' hsmall
  let r := min (ν' / Su ^ 2) (ε / St ^ 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let γ := 2 * (1 - κ) * r
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ, hγ, ?_⟩
  intro t e θ a b p ht hc hp he hθ
  let D (s : ℝ) := Bu (θ s) (e s) - Cu (e s) U (e s) -
    W * Ct (e s) Θ (θ s) - (ν * Au (e s) (e s) + W * ε * At (θ s) (θ s))
  refine equation_10_18 (energy := fun s => verticalCavityPerturbationEnergy W (e s) (θ s))
    (a := γ) ht hc (deriv := D) (fun s hs =>
    cavityPerturbationEnergy_derivative T Γ E hd hU hD (hp s hs) (he s hs) (hθ s hs)) ?_
  intro s hs
  let u := e s
  let f := θ s
  let x := Gu u
  let y := Gt f
  let ul := ‖velocityToL2 Ω u‖
  let fl := ‖temperatureToL2 Ω f‖
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hul : ul ≤ Su * x := (mass_norm_le u).trans (hPu u (hp s hs).1)
  have hfl : fl ≤ St * y := (norm_weakDeriv_le f 0).trans (hPt f (hp s hs).2.1)
  have hDiss : D s ≤ -(1 - κ) * (ν' * x ^ 2 + W * ε * y ^ 2) :=
    cavitySteadyProduction_le T Γ E (hp s hs).1 (hp s hs).2.1
      hε hW hSu hPu hPt hκ₀ hν' hsmall
  have hxL : r * ul ^ 2 ≤ ν' * x ^ 2 := by
    calc
      _ ≤ (ν' / Su ^ 2) * ul ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ (ν' / Su ^ 2) * (Su * x) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hul 2) (by positivity)
      _ = _ := by field_simp [hSu.ne']
  have hyL : r * fl ^ 2 ≤ ε * y ^ 2 := by
    calc
      _ ≤ (ε / St ^ 2) * fl ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (ε / St ^ 2) * (St * y) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfl 2) (by positivity)
      _ = _ := by field_simp [hSt.ne']
  have hE : r * (ul ^ 2 + W * fl ^ 2) ≤ ν' * x ^ 2 + W * ε * y ^ 2 := by
    rw [mul_add, mul_left_comm r W, mul_assoc W ε]
    exact add_le_add hxL (mul_le_mul_of_nonneg_left hyL hW.le)
  have hdecay : D s ≤ -γ * verticalCavityPerturbationEnergy W (e s) (θ s) := calc
    D s ≤ -(1 - κ) * (ν' * x ^ 2 + W * ε * y ^ 2) := hDiss
    _ ≤ -(1 - κ) * (r * (ul ^ 2 + W * fl ^ 2)) :=
      mul_le_mul_of_nonpos_left hE (by linarith only [hκ₁])
    _ = -γ * verticalCavityPerturbationEnergy W (e s) (θ s) := by
      change _ = -γ * (ul ^ 2 / 2 + W * (fl ^ 2 / 2))
      dsimp [γ]
      ring
  linarith only [hdecay]

set_option maxHeartbeats 1500000 in
-- Compact inclusion and positive physical arclength give the scalar Poincaré bound.
/-- Both cavity heating orientations have a full H¹ Poincaré inequality
on the actual no-slip velocity and mixed thermal trace spaces. -/
theorem rectangularCavity_H1Poincare {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (heating : CavityHeating) :
    let G := rectangularCavity L H
    let T := rectangularCavity_traceFamily hL hH
    let Γ := cavityThermalDirichlet L H heating
    ∃ C > 0, (∀ u : StokesVelocity G, stokesBoundaryTrace G T univ u = 0 →
      ‖u‖ ≤ C * Real.sqrt (stokesVelocityForm G u u)) ∧
      (∀ s : BoussinesqTemperature G, poissonBoundaryTrace T Γ s = 0 →
      ‖s‖ ≤ C * Real.sqrt (Elliptic.dirichletForm G s s)) := by
  intro G T Γ
  let A := rectangularCavityBoundaryData hL hH
  have hsub : heating.hotWall.face L H ⊆ Γ := subset_union_left
  have hpos : 0 < A.σ Γ := by
    apply lt_of_lt_of_le _ (measure_mono hsub)
    change 0 < rectangularCavityArclength L H (heating.hotWall.face L H)
    rw [rectangularCavityArclength_face hL hH, ENNReal.ofReal_pos]
    cases heating
    · exact hL
    · exact hH
  have hcompact : IsCompactEmbedding (temperatureToL2 G).toLinearMap := by
    let _ : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    unfold temperatureToL2
    rw [← toLpₗ_self]
    exact SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
      ((rectangularCavity_isSobolevExtensionDomainAll hL hH).isSobolevExtensionDomain 2)
      A.isBounded.measure_lt_top.ne
  have hc : Convex ℝ (G : Set V) :=
    ((convex_Ioo 0 L).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  obtain ⟨C, hC, hP⟩ := proposition_1_6 T hpos.ne' hc.isPreconnected hcompact
  refine ⟨C, hC, ?_, ?_⟩
  · intro u hu
    have hp (i : Fin 2) : ‖u i‖ ≤ C * gradNorm (u i) := by
      apply (hP (u i) ?_).2
      have hi := (stokesFullTrace_eq_zero_iff G T u).mp hu i
      change poissonBoundaryTrace T Γ (u i) = 0
      unfold poissonBoundaryTrace
      rw [ContinuousLinearMap.comp_apply, hi, map_zero]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (stokesVelocityForm_self_nonneg G u),
      PiLp.norm_sq_eq_of_L2, stokesVelocityForm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp i) 2
  · intro s hs
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, Real.sqrt_sq (gradNorm_nonneg s)]
    exact (hP s hs).2

set_option maxHeartbeats 2500000 in
-- The physical embedding and trace norms are fixed before the stability coefficients.
/-- Smooth functions are dense in the physical $H^1$ space of the rectangular cavity. -/
theorem rectangularCavity_hasSmoothDensity {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    SobolevEuclidean.HasSmoothDensity 2 2 (rectangularCavity L H) := by
  let G := rectangularCavity L H
  have hConvex : Convex ℝ (G : Set V) :=
    ((convex_Ioo 0 L).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hne : (G : Set V).Nonempty := by
    refine ⟨planeVector (L / 2) (H / 2), ?_⟩
    change (planeVector (L / 2) (H / 2)) 0 ∈ Ioo 0 L ∧
      (planeVector (L / 2) (H / 2)) 1 ∈ Ioo 0 H
    simp only [planeVector_zero_coord, planeVector_one_coord, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact Convex.hasSmoothDensity (rectangularCavityBoundaryData hL hH).isBounded hConvex hne
      ENNReal.ofNat_ne_top

set_option maxHeartbeats 2500000 in
-- Use the cavity trace spaces and the common physical H¹ stability constant.
/-- The steady-state energy stability condition on a physical rectangular
cavity, with either pair of heated walls. -/
theorem rectangularCavity_steadyDecay {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (heating : CavityHeating) :
    let G := rectangularCavity L H
    let T := rectangularCavity_traceFamily hL hH
    let Γ := cavityThermalDirichlet L H heating
    let E := cavityL4Embedding hL hH
    let c := navierStokesConvection G E
    ∃ C > 0, ∀ {ν ε W κ : ℝ} {U : StokesVelocity G} {Θ : BoussinesqTemperature G},
      0 < ε → 0 < W → 0 ≤ κ → κ < 1 →
      stokesBoundaryTrace G T univ U = 0 → stokesDivergence G U = 0 →
      let ν' := ν - ‖c.flip U‖ * C ^ 2
      0 < ν' →
      C * C * (1 + W * ‖c.flip (PiLp.single 2 (1 : Fin 2) Θ)‖) ≤
        2 * κ * (Real.sqrt ν' * Real.sqrt (W * ε)) →
      ∃ γ > 0, ∀ {t : ℝ} {e : ℝ → StokesVelocity G} {θ : ℝ → BoussinesqTemperature G}
        {a : ℝ → Fin 2 → StokesPressure G} {b p : ℝ → StokesPressure G},
        0 ≤ t →
        ContinuousOn (fun s => verticalCavityPerturbationEnergy W (e s) (θ s)) (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, IsCavityPerturbation T Γ E ν ε U (e s) Θ (θ s) (a s) (b s) (p s)) →
        (∀ s ∈ Ioo 0 t, ∀ j, HasDerivAt (fun r => velocityL2Component G j (e r)) (a s j) s) →
        (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 G (θ r)) (b s) s) →
        verticalCavityPerturbationEnergy W (e t) (θ t) ≤
          verticalCavityPerturbationEnergy W (e 0) (θ 0) * Real.exp (-γ * t) := by
  intro G T Γ E c
  obtain ⟨C, hC, hvel, htemp⟩ := rectangularCavity_H1Poincare hL hH heating
  have hd := rectangularCavity_hasSmoothDensity hL hH
  refine ⟨C, hC, fun hε hW hκ₀ hκ₁ hU hdiv => ?_⟩
  exact cavity_small_buoyancy_energy_of_steady T Γ E hd hU hdiv hε hW hC hC
    hvel htemp hκ₀ hκ₁

/-- If the convection loss is of order $\sqrt{\mathrm{Ra}}$, then at fixed
Prandtl number the effective momentum and thermal diffusion can absorb any
fixed production bound for sufficiently small Rayleigh number. -/
theorem smallRayleigh_transport_margin {Pr A B : ℝ} (hPr : 0 < Pr) (hA : 0 ≤ A) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ {Ra loss : ℝ}, 0 < Ra → Ra < δ → loss ≤ A * Real.sqrt Ra →
      let νε := equation_11_13 Ra Pr
      let ν' := νε.1 - loss
      0 < ν' ∧ B ≤ Real.sqrt ν' * Real.sqrt νε.2 := by
  let δ := min 1 (min (Real.sqrt Pr / (2 * (A + 1))) (1 / (2 * (B ^ 2 + 1))))
  refine ⟨δ, lt_min zero_lt_one (lt_min (by positivity) (by positivity)),
    min_le_left _ _, ?_⟩
  intro Ra loss hRa hRaδ hloss νε ν'
  obtain ⟨hν, hε⟩ := equation_11_13_pos hRa hPr
  have hroot := Real.sqrt_pos.2 hRa
  have hνscale : νε.1 * Real.sqrt Ra = Real.sqrt Pr := by
    dsimp only [νε, equation_11_13]
    rw [Real.sqrt_div hPr.le, div_mul_cancel₀ _ hroot.ne']
  have hνε : νε.1 * νε.2 = Ra⁻¹ := by
    dsimp only [νε, equation_11_13]
    rw [Real.sqrt_div hPr.le, Real.sqrt_mul hPr.le]
    calc
      _ = (Real.sqrt Ra * Real.sqrt Ra)⁻¹ := by
        field_simp [(Real.sqrt_pos.2 hPr).ne', hroot.ne']
      _ = _ := by rw [Real.mul_self_sqrt hRa.le]
  have hRaA : Ra ≤ Real.sqrt Pr / (2 * (A + 1)) :=
    hRaδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hloss' : loss * Real.sqrt Ra ≤ Real.sqrt Pr / 2 := calc
    _ ≤ (A * Real.sqrt Ra) * Real.sqrt Ra := mul_le_mul_of_nonneg_right hloss hroot.le
    _ = A * Ra := by rw [mul_assoc, Real.mul_self_sqrt hRa.le]
    _ ≤ _ := by
      have h := (le_div_iff₀ (show 0 < 2 * (A + 1) by positivity)).1 hRaA
      nlinarith only [h, hRa]
  have hhalf : νε.1 / 2 ≤ ν' := by
    apply (mul_le_mul_iff_of_pos_right hroot).1
    dsimp only [ν']
    rw [div_mul_eq_mul_div, sub_mul, hνscale]
    linarith only [hloss']
  have hν' : 0 < ν' := (half_pos hν).trans_le hhalf
  have hprod : 1 / (2 * Ra) ≤ ν' * νε.2 := calc
    _ = (νε.1 / 2) * νε.2 := by
      rw [div_mul_eq_mul_div, hνε]
      field_simp [hRa.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hhalf hε.le
  have hRaB : Ra ≤ 1 / (2 * (B ^ 2 + 1)) :=
    hRaδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBsq : B ^ 2 ≤ 1 / (2 * Ra) := by
    apply (le_div_iff₀ (show 0 < 2 * Ra by positivity)).2
    have h := (le_div_iff₀ (show 0 < 2 * (B ^ 2 + 1) by positivity)).1 hRaB
    nlinarith only [h, hRa]
  refine ⟨hν', ?_⟩
  rw [← Real.sqrt_mul hν'.le]
  exact Real.le_sqrt_of_sq_le (hBsq.trans hprod)

set_option maxHeartbeats 1200000 in
-- The bounds specialize the convection operator to the physical Sobolev spaces.
/-- For the lateral cavity of [elman2014finite], §11.1.2, the steady branch rates
$\|U\|_{H^1} \le K\sqrt{\mathrm{Ra}}$ and
$\|\Theta - \Theta_0\|_{H^1} \le K\,\mathrm{Ra}$ relative to a fixed reference
temperature imply exponential decay of the sum of the kinetic and thermal
perturbation energies. The Rayleigh threshold depends on the cavity, the fixed
Prandtl number, the reference temperature and the rate constant. The estimate
holds for every perturbation satisfying the homogeneous weak perturbation
equations and the stated time regularity. -/
theorem rectangularCavity_lateral_steadyDecay_smallRayleigh
    {L H Pr K : ℝ} (hL : 0 < L) (hH : 0 < H) (hPr : 0 < Pr) (hK : 0 ≤ K)
    (Θ₀ : BoussinesqTemperature (rectangularCavity L H)) :
    let G := rectangularCavity L H
    let T := rectangularCavity_traceFamily hL hH
    let Γ := cavityThermalDirichlet L H .lateral
    let E := cavityL4Embedding hL hH
    ∃ δ > 0, ∀ Ra : ℝ, 0 < Ra → Ra < δ →
      let νε := equation_11_13 Ra Pr
      ∀ {U : StokesVelocity G} {Θ : BoussinesqTemperature G},
        stokesBoundaryTrace G T univ U = 0 → stokesDivergence G U = 0 →
        ‖U‖ ≤ K * Real.sqrt Ra → ‖Θ - Θ₀‖ ≤ K * Ra →
        ∃ γ > 0, ∀ {t : ℝ} {e : ℝ → StokesVelocity G} {θ : ℝ → BoussinesqTemperature G}
          {a : ℝ → Fin 2 → StokesPressure G} {b p : ℝ → StokesPressure G},
          0 ≤ t →
          ContinuousOn (fun s => verticalCavityPerturbationEnergy 1 (e s) (θ s)) (Icc 0 t) →
          (∀ s ∈ Ioo 0 t,
            IsCavityPerturbation T Γ E νε.1 νε.2 U (e s) Θ (θ s) (a s) (b s) (p s)) →
          (∀ s ∈ Ioo 0 t, ∀ j, HasDerivAt (fun r => velocityL2Component G j (e r)) (a s j) s) →
          (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 G (θ r)) (b s) s) →
          verticalCavityPerturbationEnergy 1 (e t) (θ t) ≤
            verticalCavityPerturbationEnergy 1 (e 0) (θ 0) * Real.exp (-γ * t) := by
  intro G T Γ E
  let c := navierStokesConvection G E
  obtain ⟨C, hC, hdecay⟩ := rectangularCavity_steadyDecay hL hH .lateral
  let A := ‖c‖ * K * C ^ 2
  let B := C * C * (1 + ‖c‖ * (K + ‖Θ₀‖))
  obtain ⟨δ, hδ, hδ₁, hmargin⟩ := smallRayleigh_transport_margin (B := B) hPr
    (show 0 ≤ A by dsimp [A]; positivity)
  refine ⟨δ, hδ, ?_⟩
  intro Ra hRa hRaδ νε U Θ hU hdiv hvel htemp
  have hflip (z : StokesVelocity G) : ‖c.flip z‖ ≤ ‖c‖ * ‖z‖ := by
    simpa only [ContinuousLinearMap.opNorm_flip] using c.flip.le_opNorm z
  have hM : ‖c.flip U‖ * C ^ 2 ≤ A * Real.sqrt Ra := calc
    _ ≤ (‖c‖ * (K * Real.sqrt Ra)) * C ^ 2 :=
      mul_le_mul_of_nonneg_right
        ((hflip U).trans (mul_le_mul_of_nonneg_left hvel (norm_nonneg c))) (sq_nonneg C)
    _ = _ := by dsimp [A]; ring
  have hΘ : ‖Θ‖ ≤ K + ‖Θ₀‖ := calc
    _ = ‖(Θ - Θ₀) + Θ₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖Θ - Θ₀‖ + ‖Θ₀‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [← mul_one K]
      exact add_le_add_left (htemp.trans (mul_le_mul_of_nonneg_left
        (hRaδ.le.trans hδ₁) hK)) _
  have hN : ‖c.flip (PiLp.single 2 (1 : Fin 2) Θ)‖ ≤ ‖c‖ * (K + ‖Θ₀‖) := by
    refine (hflip _).trans ?_
    rw [PiLp.norm_single]
    exact mul_le_mul_of_nonneg_left hΘ (norm_nonneg c)
  have hQ : C * C * (1 + ‖c.flip (PiLp.single 2 (1 : Fin 2) Θ)‖) ≤ B :=
    mul_le_mul_of_nonneg_left (add_le_add_right hN 1) (mul_nonneg hC.le hC.le)
  obtain ⟨hν', hcross⟩ := hmargin hRa hRaδ hM
  refine hdecay (ν := νε.1) (ε := νε.2) (W := 1) (κ := 1 / 2)
    (equation_11_13_pos hRa hPr).2 zero_lt_one (by norm_num) (by norm_num) hU hdiv hν' ?_
  simpa only [one_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hQ.trans hcross

end
end ElmanSilvesterWathen.Chapter11
