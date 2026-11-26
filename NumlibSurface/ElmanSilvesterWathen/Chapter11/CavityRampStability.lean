/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityLateralSteady
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityRampEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter11.VerticalCavityWeakEquilibrium

/-!
# Convergence under the physical cavity temperature ramp

Regular weak solutions with the wall ramp of (11.8) in [elman2014finite] have
exponentially decaying physical velocity and temperature errors for both heating
orientations at sufficiently small Rayleigh number. Existence for the ramped
evolution remains open.
-/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter08 Chapter10 MeasureTheory Set SobolevMultiIndex
open scoped InnerProductSpace

noncomputable section

private theorem energy_le_of_rampWork {a b r κ K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hκ : κ < 1) :
    ∃ γ > 0, ∃ β > 0, ∃ C ≥ 0, ∀ {energy deriv x y : ℝ → ℝ} {t : ℝ}, 0 ≤ t →
      ContinuousOn energy (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt energy (deriv s) s) →
      (∀ s ∈ Ioo 0 t, r * energy s ≤ a * x s ^ 2 + b * y s ^ 2) →
      (∀ s ∈ Ioo 0 t, deriv s ≤ -(1 - κ) * (a * x s ^ 2 + b * y s ^ 2) +
        K * Real.exp (-10 * s) * (x s + y s)) →
      energy t ≤ energy 0 * Real.exp (-γ * t) + C * Real.exp (-β * t) := by
  let c := ((1 - κ) / 2) * min a b
  have hc : 0 < c := mul_pos (by linarith) (lt_min ha hb)
  let γ := ((1 - κ) / 2) * r
  have hγ : 0 < γ := mul_pos (by linarith) hr
  let β := min (γ / 2) 20
  have hβ : 0 < β := lt_min (half_pos hγ) (by norm_num)
  have hβγ : β < γ := (min_le_left _ _).trans_lt (half_lt_self hγ)
  let F := K ^ 2 / c
  have hF : 0 ≤ F := div_nonneg (sq_nonneg _) hc.le
  refine ⟨γ, hγ, β, hβ, F / (γ - β), div_nonneg hF (sub_nonneg.mpr hβγ.le), ?_⟩
  intro energy deriv x y t ht hcont hder hE hwork
  apply cavityEnergy_le_of_decayingForce hβγ (min_le_right _ _) hF ht hcont hder
  intro s hs
  let q := Real.exp (-10 * s)
  have hF' : c * F = K ^ 2 := by dsimp [F]; field_simp
  have hyoung (z : ℝ) : K * q * z ≤ c * z ^ 2 + F * q ^ 2 / 4 := by
    apply (mul_le_mul_iff_right₀ hc).mp
    nlinarith only [sq_nonneg (c * z - K * q / 2),
      congrArg (fun w : ℝ => w * q ^ 2) hF']
  have hm : c * (x s ^ 2 + y s ^ 2) ≤
      ((1 - κ) / 2) * (a * x s ^ 2 + b * y s ^ 2) := by
    unfold c
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hsum : K * q * (x s + y s) ≤ c * (x s ^ 2 + y s ^ 2) + F * q ^ 2 := by
    have hnon : 0 ≤ F * q ^ 2 := mul_nonneg hF (sq_nonneg _)
    linarith only [hyoung (x s), hyoung (y s), hnon,
      (mul_add (K * q) (x s) (y s)), mul_add c (x s ^ 2) (y s ^ 2)]
  have hγE : γ * energy s ≤ ((1 - κ) / 2) * (a * x s ^ 2 + b * y s ^ 2) := by
    dsimp [γ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE s hs) (by linarith)
  have hq₂ : q ^ 2 = Real.exp (-20 * s) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hh := hwork s hs
  change _ ≤ -(1 - κ) * _ + K * q * (x s + y s) at hh
  rw [← hq₂]
  linarith only [hh, hsum, hm, hγE,
    show -(1 - κ) * (a * x s ^ 2 + b * y s ^ 2) =
      -2 * (((1 - κ) / 2) * (a * x s ^ 2 + b * y s ^ 2)) by ring]

section Physical

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "G" => rectangularCavity L H
local notation "X" => StokesVelocity G
local notation "Y" => BoussinesqTemperature G
local notation "P" => StokesPressure G
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "E" => cavityL4Embedding hL hH
local notation "W" => cavityVelocityTests hL hH
local notation "Au" => stokesVelocityForm G
local notation "At" => Elliptic.dirichletForm G
local notation "Cu" => navierStokesConvection G E
local notation "Ct" => boussinesqTemperatureConvection G E
local notation "Bu" => cavityVerticalBuoyancy (Ω := G)

/-- The physical weak Boussinesq equations with no slip, the prescribed lateral
wall ramp, and zero natural heat flux on the insulated horizontal walls. -/
structure IsWeakLateralCavityRamped (ν ε t : ℝ) (u : X) (p : P) (θ : Y)
    (a : Fin 2 → P) (b : P) : Prop where
  /-- Velocity vanishes on all four walls. -/
  noSlip : u ∈ W
  /-- The spatial weak divergence vanishes. -/
  divergence : stokesDivergence G u = 0
  /-- The temperature takes the ramped Dirichlet data on the vertical walls. -/
  temperatureTrace : θ ∈ cavityTemperatureTrial hL hH (heating := .lateral)
    (cavityTemperatureDatum hL hH .lateral t)
  /-- The balance of acceleration, viscous stress, convection, pressure and buoyancy. -/
  momentum : ∀ v : W, navierStokesLoad G a v + ν * Au u v + Cu u u v -
    stokesPressureForm G p v = Bu θ v
  /-- The balance of thermal rate, diffusion and transport. -/
  heat : ∀ s : cavityTemperatureTests hL hH .lateral,
    ⟪b, temperatureToL2 G s⟫_ℝ + ε * At θ s + Ct u θ s = 0

/-- The weak ramped Boussinesq equations on a physical rectangular cavity.
The selected hot and cold walls have their prescribed temperature, and the
other walls have zero natural heat flux. -/
structure IsWeakCavityRamped (heating : CavityHeating) (ν ε t : ℝ)
    (u : X) (p : P) (θ : Y) (a : Fin 2 → P) (b : P) : Prop where
  /-- Velocity vanishes on the entire wall. -/
  noSlip : u ∈ W
  /-- The spatial weak divergence vanishes. -/
  divergence : stokesDivergence G u = 0
  /-- The hot and cold walls have their ramped trace. -/
  temperatureTrace : θ ∈ cavityTemperatureTrial hL hH (heating := heating)
    (cavityTemperatureDatum hL hH heating t)
  /-- Weak momentum balance. -/
  momentum : ∀ v : W, navierStokesLoad G a v + ν * Au u v + Cu u u v -
    stokesPressureForm G p v = Bu θ v
  /-- Weak heat balance with natural insulation. -/
  heat : ∀ s : cavityTemperatureTests hL hH heating,
    ⟪b, temperatureToL2 G s⟫_ℝ + ε * At θ s + Ct u θ s = 0

private structure IsWeakCavityRampEquilibrium (heating : CavityHeating) (ν ε : ℝ)
    (u : X) (p : P) (θ : Y) : Prop where
  noSlip : u ∈ W
  divergence : stokesDivergence G u = 0
  temperatureTrace : cavityTemperatureTrace hL hH heating θ =
    cavityTemperatureTrace hL hH heating (cavityTemperatureLiftLimit hL hH heating)
  momentum : ∀ v : W, ν * Au u v + Cu u u v - stokesPressureForm G p v = Bu θ v
  heat : ∀ s : cavityTemperatureTests hL hH heating, ε * At θ s + Ct u θ s = 0

private theorem temperatureConvection_add_wind (u v : X) (f s : Y) :
    Ct (u + v) f s = Ct u f s + Ct v f s := by
  let f' : X := PiLp.single 2 (1 : Fin 2) f
  let s' : X := PiLp.single 2 (1 : Fin 2) s
  have he (u : X) : Cu u f' s' = Ct u f s := by
    simpa only [f', s', ite_true] using boussinesqVelocityConvection_single E u 1 1 f s
  simp only [← he, map_add, add_apply]

section Heating

variable (heating : CavityHeating)

local notation "Γ" => cavityThermalDirichlet L H heating
local notation "S" => cavityTemperatureTests hL hH heating
local notation "φ" => cavityTemperatureLiftLimit hL hH heating
local notation "δ" => cavityRampTemperatureDefect hL hH heating

private theorem ramp_errors_zeroTrace
    {ν ε t : ℝ} {U u : X} {Pₛ p : P} {Θ θ : Y} {a : Fin 2 → P} {b : P}
    (hbase : IsWeakCavityRampEquilibrium hL hH heating ν ε U Pₛ Θ)
    (hu : IsWeakCavityRamped hL hH heating ν ε t u p θ a b) :
    stokesBoundaryTrace G T univ (u - U) = 0 ∧
      poissonBoundaryTrace T Γ (θ - Θ - δ t) = 0 := by
  have hU : stokesBoundaryTrace G T univ U = 0 := hbase.noSlip
  have hTu : stokesBoundaryTrace G T univ u = 0 := hu.noSlip
  have hTe : stokesBoundaryTrace G T univ (u - U) = 0 := by simp [map_sub, hTu, hU]
  have hTθ : cavityTemperatureTrace hL hH heating θ =
      cavityTemperatureDatum hL hH heating t := hu.temperatureTrace
  have hTf : poissonBoundaryTrace T Γ (θ - Θ - δ t) = 0 := by
    change cavityTemperatureTrace hL hH heating (θ - Θ - δ t) = 0
    rw [map_sub, map_sub, hTθ, hbase.temperatureTrace, cavityRampTemperatureDefect_trace, sub_self]
  exact ⟨hTe, hTf⟩

set_option maxHeartbeats 7500000 in
-- Subtract the physical steady state and the exact exponential lift in the original test spaces.
private theorem ramp_energy_derivative
    {ν ε : ℝ} {U : X} {Pₛ : P} {Θ : Y}
    (hbase : IsWeakCavityRampEquilibrium hL hH heating ν ε U Pₛ Θ)
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 G)
    {u : ℝ → X} {p : ℝ → P} {θ : ℝ → Y} {t : ℝ} {a : Fin 2 → P} {b : P}
    (hu : IsWeakCavityRamped hL hH heating ν ε t (u t) (p t) (θ t) a b)
    (he : ∀ j, HasDerivAt (fun s => velocityL2Component G j (u s)) (a j) t)
    (hf : HasDerivAt (fun s => temperatureToL2 G (θ s)) b t) :
    let e (s : ℝ) := u s - U
    let f (s : ℝ) := θ s - Θ - δ s
    let q := Real.exp (-10 * t)
    HasDerivAt (fun s => verticalCavityPerturbationEnergy 1 (e s) (f s))
      (Bu (f t) (e t) - Cu (e t) U (e t) - Ct (e t) (Θ + δ t) (f t) -
        (ν * Au (e t) (e t) + ε * At (f t) (f t)) +
        (-q * Bu φ (e t) + q * (-10 * ⟪temperatureToL2 G φ, temperatureToL2 G (f t)⟫_ℝ +
          ε * At φ (f t) + Ct U φ (f t)))) t := by
  intro e f q
  have hU : stokesBoundaryTrace G T univ U = 0 := hbase.noSlip
  obtain ⟨hTe, hTf⟩ := ramp_errors_zeroTrace hL hH heating hbase hu
  have hDe : stokesDivergence G (e t) = 0 := by simp [e, hu.divergence, hbase.divergence]
  have hsu : u t = U + e t := by simp [e]
  have hsf : θ t = Θ + δ t + f t := by dsimp [f]; abel
  let F (v : X) := -q * Bu φ v
  let J (s : Y) := q * (-10 * ⟪temperatureToL2 G φ, temperatureToL2 G s⟫_ℝ +
    ε * At φ s + Ct U φ s)
  have hM (v : W) : navierStokesLoad G a v + ν * Au (e t) v + Cu U (e t) v +
      Cu (e t) U v + Cu (e t) (e t) v - stokesPressureForm G (p t - Pₛ) v = Bu (f t) v + F v := by
    have hm := hu.momentum v
    rw [hsu, hsf] at hm
    have hD := (cavityRampTemperatureDefect_loads hL hH heating t ε E U v (f t)).1
    change Bu (δ t) v = F v at hD
    change _ = boussinesqBuoyancy G (planeVector 0 1) (Θ + δ t + f t) v at hm
    simp only [map_add, add_apply, mul_add] at hm
    change _ = Bu Θ v + Bu (δ t) v + Bu (f t) v at hm
    rw [hD] at hm
    rw [(stokesPressureForm G).map_sub (p t) Pₛ, sub_apply]
    have hs : ν * Au U v + Cu U U v - stokesPressureForm G Pₛ v = Bu Θ v :=
      hbase.momentum v
    linear_combination hm - hs
  let bd := (10 * q) • temperatureToL2 G φ
  have hHeat (s : S) : ⟪b - bd, temperatureToL2 G s⟫_ℝ + ε * At (f t) s +
      Ct U (f t) s + Ct (e t) (Θ + δ t) s + Ct (e t) (f t) s = J s := by
    have hh := hu.heat s
    rw [hsu, hsf, temperatureConvection_add_wind hL hH,
      map_add, add_apply,
      (Ct (e t)).map_add, add_apply, (Ct U).map_add,
      add_apply, (Ct U).map_add, add_apply] at hh
    have hj := (cavityRampTemperatureDefect_loads hL hH heating t ε E U (e t) s).2
    change -⟪bd, temperatureToL2 G s⟫_ℝ - ε * At (δ t) s - Ct U (δ t) s = J s at hj
    simp only [map_add, add_apply, mul_add] at hh
    rw [inner_sub_left, (Ct (e t)).map_add (Θ) (δ t), add_apply]
    have hs : ε * At Θ s + Ct U Θ s = 0 := hbase.heat s
    linear_combination hh - hs + hj
  have hae (i : Fin 2) : HasDerivAt (fun s => velocityL2Component G i (e s)) (a i) t := by
    simpa only [e, map_sub] using (he i).sub_const (velocityL2Component G i U)
  have had : HasDerivAt (fun s => temperatureToL2 G (f s)) (b - bd) t := by
    have hbd : HasDerivAt (fun s => temperatureToL2 G (δ s)) bd t :=
      cavityRampTemperatureDefect_hasDerivAt hL hH heating t
    convert (hf.sub_const (temperatureToL2 G Θ)).sub hbd using 1
    funext s
    simp only [f, map_sub, Pi.sub_apply]
  simpa only [one_mul] using cavityPerturbationEnergy_derivative_of_forcedEquations
    T Γ E hd hU hbase.divergence («W» := 1) (ν := ν) (ε := ε) (p := p t - Pₛ)
      hTe hTf hDe hM hHeat hae had

set_option maxHeartbeats 7500000 in
-- Use the steady dissipation bound with the time-dependent reference temperature Θ + δ.
private theorem ramp_energy_le
    {ν ε C : ℝ} {U : X} {Pₛ : P} {Θ : Y}
    (hbase : IsWeakCavityRampEquilibrium hL hH heating ν ε U Pₛ Θ)
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 G) (hε : 0 < ε) (hC : 0 < C)
    (hvel : ∀ v : X, stokesBoundaryTrace G T univ v = 0 →
      ‖v‖ ≤ C * Real.sqrt (Au v v))
    (htemp : ∀ f : Y, poissonBoundaryTrace T Γ f = 0 → ‖f‖ ≤ C * Real.sqrt (At f f)) :
    let ν' := ν - ‖(Cu).flip U‖ * C ^ 2
    0 < ν' →
    (∀ s : ℝ, 0 ≤ s → C * C * (1 + ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) (Θ + δ s))‖) ≤
      Real.sqrt ν' * Real.sqrt ε) →
    ∃ γ > 0, ∃ β > 0, ∃ F ≥ 0, ∀ {t : ℝ} {u : ℝ → X} {p : ℝ → P} {θ : ℝ → Y}
      {a : ℝ → Fin 2 → P} {b : ℝ → P},
      let err (s : ℝ) := verticalCavityPerturbationEnergy 1 (u s - U) (θ s - Θ - δ s)
      0 ≤ t → ContinuousOn err (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, IsWeakCavityRamped hL hH heating ν ε s (u s) (p s) (θ s) (a s) (b s)) →
      (∀ s ∈ Ioo 0 t, ∀ j, HasDerivAt (fun r => velocityL2Component G j (u r)) (a s j) s) →
      (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 G (θ r)) (b s) s) →
      err t ≤ err 0 * Real.exp (-γ * t) + F * Real.exp (-β * t) := by
  intro ν' hν' hmargin
  let m := min (ν' / C ^ 2) (ε / C ^ 2)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  let B := ‖boussinesqBuoyancy G (planeVector 0 1) φ‖
  let J := 10 * ‖temperatureToL2 G φ‖ + ε * ‖At φ‖ + ‖Ct U φ‖
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hJ₀ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨γ, hγ, β, hβ, F, hF, hbound⟩ :=
    energy_le_of_rampWork (K := C * (B + J)) hν' hε (mul_pos two_pos hm)
      (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨γ, hγ, β, hβ, F, hF, ?_⟩
  intro t u p θ a b err ht hc hstep hu hf
  let e (s : ℝ) := u s - U
  let f (s : ℝ) := θ s - Θ - δ s
  let x (s : ℝ) := Real.sqrt (Au (e s) (e s))
  let y (s : ℝ) := Real.sqrt (At (f s) (f s))
  let q (s : ℝ) := Real.exp (-10 * s)
  let D (s : ℝ) := Bu (f s) (e s) - Cu (e s) U (e s) - Ct (e s) (Θ + δ s) (f s) -
    (ν * Au (e s) (e s) + ε * At (f s) (f s)) +
    (-q s * Bu φ (e s) + q s * (-10 * ⟪temperatureToL2 G φ, temperatureToL2 G (f s)⟫_ℝ +
      ε * At φ (f s) + Ct U φ (f s)))
  refine hbound (x := x) (y := y) ht hc
    (deriv := D) (fun s hs => ramp_energy_derivative hL hH heating hbase hd
      (hstep s hs) (hu s hs) (hf s hs)) ?_ ?_
  · intro s hs
    obtain ⟨hTe, hTf⟩ := ramp_errors_zeroTrace hL hH heating hbase (hstep s hs)
    have hmass : ‖velocityToL2 G (e s)‖ ≤ ‖e s‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_weakDeriv_le (e s i) 0) 2
    have hx : ‖velocityToL2 G (e s)‖ ≤ C * x s := hmass.trans (hvel _ hTe)
    have hy : ‖temperatureToL2 G (f s)‖ ≤ C * y s :=
      (norm_weakDeriv_le (f s) 0).trans (htemp _ hTf)
    have he' (a : ℝ) (ha : 0 ≤ a) (hmin : m ≤ a / C ^ 2)
        {z w : ℝ} (hz : 0 ≤ z) (hle : z ≤ C * w) : m * z ^ 2 ≤ a * w ^ 2 := calc
      _ ≤ (a / C ^ 2) * z ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      _ ≤ (a / C ^ 2) * (C * w) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hle 2) (div_nonneg ha (sq_nonneg _))
      _ = _ := by field_simp [hC.ne']
    have hL2 := add_le_add (he' ν' hν'.le (min_le_left _ _) (norm_nonneg _) hx)
      (he' ε hε.le (min_le_right _ _) (norm_nonneg _) hy)
    change (2 * m) * (‖velocityToL2 G (e s)‖ ^ 2 / 2 +
      1 * (‖temperatureToL2 G (f s)‖ ^ 2 / 2)) ≤ _
    calc
      _ = m * ‖velocityToL2 G (e s)‖ ^ 2 + m * ‖temperatureToL2 G (f s)‖ ^ 2 := by ring
      _ ≤ _ := hL2
  · intro s hs
    obtain ⟨hTe, hTf⟩ := ramp_errors_zeroTrace hL hH heating hbase (hstep s hs)
    have hx : 0 ≤ x s := Real.sqrt_nonneg _
    have hy : 0 ≤ y s := Real.sqrt_nonneg _
    have he' : ‖e s‖ ≤ C * x s := hvel _ hTe
    have hf' : ‖f s‖ ≤ C * y s := htemp _ hTf
    have hmargin' : C * C * (1 + 1 * ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) (Θ + δ s))‖) ≤
        2 * (1 / 2) * (Real.sqrt ν' * Real.sqrt (1 * ε)) := by
      simpa only [one_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hmargin s hs.1.le
    have hprod := cavitySteadyProduction_le T Γ E hTe hTf hε zero_lt_one hC
      hvel htemp (by norm_num : (0 : ℝ) ≤ 1 / 2) hν' hmargin'
    simp only [one_mul] at hprod
    have hmom : -Bu φ (e s) ≤ B * (C * x s) := calc
      _ ≤ |Bu φ (e s)| := neg_le_abs _
      _ ≤ B * ‖e s‖ := by
        change |boussinesqBuoyancy G (planeVector 0 1) φ (e s)| ≤
          ‖boussinesqBuoyancy G (planeVector 0 1) φ‖ * ‖e s‖
        simpa only [Real.norm_eq_abs] using
          (boussinesqBuoyancy G (planeVector 0 1) φ).le_opNorm (e s)
      _ ≤ _ := mul_le_mul_of_nonneg_left he' hB₀
    have hheat :
        -10 * ⟪temperatureToL2 G φ, temperatureToL2 G (f s)⟫_ℝ +
          ε * At φ (f s) + Ct U φ (f s) ≤ J * (C * y s) := by
      have hi : -⟪temperatureToL2 G φ, temperatureToL2 G (f s)⟫_ℝ ≤
          ‖temperatureToL2 G φ‖ * ‖f s‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_weakDeriv_le (f s) 0) (norm_nonneg _)))
      have ha : At φ (f s) ≤ ‖At φ‖ * ‖f s‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (At φ).le_opNorm (f s))
      have hc' : Ct U φ (f s) ≤ ‖Ct U φ‖ * ‖f s‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (Ct U φ).le_opNorm (f s))
      have hj : -10 * ⟪temperatureToL2 G φ, temperatureToL2 G (f s)⟫_ℝ +
          ε * At φ (f s) + Ct U φ (f s) ≤ J * ‖f s‖ := by
        calc
          _ = 10 * (-⟪temperatureToL2 G φ, temperatureToL2 G (f s)⟫_ℝ) +
              ε * At φ (f s) + Ct U φ (f s) := by ring
          _ ≤ 10 * (‖temperatureToL2 G φ‖ * ‖f s‖) +
              ε * (‖At φ‖ * ‖f s‖) + ‖Ct U φ‖ * ‖f s‖ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num))
              (mul_le_mul_of_nonneg_left ha hε.le)) hc'
          _ = _ := by unfold J; ring
      exact hj.trans (mul_le_mul_of_nonneg_left hf' hJ₀)
    have hforce : -Bu φ (e s) +
        (-10 * ⟪temperatureToL2 G φ, temperatureToL2 G (f s)⟫_ℝ +
          ε * At φ (f s) + Ct U φ (f s)) ≤ (C * (B + J)) * (x s + y s) := by
      have hcross₁ := mul_nonneg (mul_nonneg hC.le hB₀) hy
      have hcross₂ := mul_nonneg (mul_nonneg hC.le hJ₀) hx
      nlinarith only [hmom, hheat, hcross₁, hcross₂]
    let Hs := -10 * ⟪temperatureToL2 G φ, temperatureToL2 G (f s)⟫_ℝ +
      ε * At φ (f s) + Ct U φ (f s)
    have hwork : -q s * Bu φ (e s) + q s * Hs ≤
        C * (B + J) * Real.exp (-10 * s) * (x s + y s) := calc
      _ = q s * (-Bu φ (e s) + Hs) := by ring
      _ ≤ q s * (C * (B + J) * (x s + y s)) :=
        mul_le_mul_of_nonneg_left hforce (Real.exp_nonneg (-10 * s))
      _ = _ := by change _ = C * (B + J) * q s * (x s + y s); ring
    exact add_le_add hprod hwork

private theorem ramp_unshifted_energy_le (u : X) (θ : Y) (t : ℝ) :
    verticalCavityPerturbationEnergy 1 u θ ≤
      2 * verticalCavityPerturbationEnergy 1 u (θ - δ t) +
        ‖temperatureToL2 G φ‖ ^ 2 * Real.exp (-20 * t) := by
  let a := ‖temperatureToL2 G (θ - δ t)‖
  let b := ‖temperatureToL2 G (δ t)‖
  have hab : ‖temperatureToL2 G θ‖ ≤ a + b := by
    have hθ : θ = (θ - δ t) + δ t := by abel
    conv_lhs => enter [1, 2]; rw [hθ]
    rw [map_add]
    exact norm_add_le _ _
  have hb := pow_le_pow_left₀ (norm_nonneg _) hab 2
  have he : (Real.exp (-10 * t)) ^ 2 = Real.exp (-20 * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hδ : b ^ 2 = ‖temperatureToL2 G φ‖ ^ 2 * Real.exp (-20 * t) := by
    calc
      _ = (Real.exp (-10 * t) * ‖temperatureToL2 G φ‖) ^ 2 := by
        simp only [b, cavityRampTemperatureDefect, map_smul, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos (Real.exp_pos _)]
      _ = _ := by rw [mul_pow, he, mul_comm]
  change ‖velocityToL2 G u‖ ^ 2 / 2 + 1 * (‖temperatureToL2 G θ‖ ^ 2 / 2) ≤
    2 * (‖velocityToL2 G u‖ ^ 2 / 2 + 1 * (a ^ 2 / 2)) + _
  nlinarith only [hb, sq_nonneg (a - b), hδ, sq_nonneg ‖velocityToL2 G u‖]

end Heating

local notation "φ" => cavityTemperatureLiftLimit hL hH CavityHeating.lateral
local notation "δ" => cavityRampTemperatureDefect hL hH CavityHeating.lateral

set_option maxHeartbeats 5200000 in
-- Choose the Rayleigh threshold before the steady state and the time interval.
/-- At a fixed positive Prandtl number, the laterally heated cavity has a
nonzero small-Rayleigh equilibrium. Every regular weak solution with the
wall ramp (11.8) satisfies a decaying bound on its squared physical $L^2$
velocity and thermal errors relative to this equilibrium. -/
theorem rectangularCavity_lateral_ramped_stability {Pr : ℝ} (hPr : 0 < Pr) :
    ∃ τ > 0, ∀ Ra : ℝ, 0 < Ra → Ra < τ →
      let νε := equation_11_13 Ra Pr
      ∃ (U : X) (Pₛ : P) (Θ : Y), IsWeakLateralCavitySteady hL hH νε.1 νε.2 U Pₛ Θ ∧ U ≠ 0 ∧
        ∃ γ > 0, ∃ β > 0, ∃ F ≥ 0,
          ∀ {t : ℝ} {u : ℝ → X} {p : ℝ → P} {θ : ℝ → Y} {a : ℝ → Fin 2 → P} {b : ℝ → P},
            let err (s : ℝ) := verticalCavityPerturbationEnergy 1 (u s - U) (θ s - Θ - δ s)
            0 ≤ t → ContinuousOn err (Icc 0 t) →
            (∀ s ∈ Ioo 0 t, IsWeakLateralCavityRamped hL hH νε.1 νε.2 s (u s) (p s) (θ s)
              (a s) (b s)) →
            (∀ s ∈ Ioo 0 t, ∀ j, HasDerivAt (fun r => velocityL2Component G j (u r)) (a s j) s) →
            (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 G (θ r)) (b s) s) →
            verticalCavityPerturbationEnergy 1 (u t - U) (θ t - Θ) ≤
              2 * (err 0 * Real.exp (-γ * t) + F * Real.exp (-β * t)) +
                ‖temperatureToL2 G φ‖ ^ 2 * Real.exp (-20 * t) := by
  obtain ⟨K, hK, τ₀, hτ₀, hsteady⟩ :=
    rectangularCavity_lateral_steady_exists_smallRayleigh hL hH hPr
  obtain ⟨C, hC, hvel, htemp⟩ := rectangularCavity_H1Poincare hL hH .lateral
  let B₀ := K + ‖cavityLateralProfileH1 hL hH‖ + ‖φ‖
  let A := ‖Cu‖ * K * C ^ 2
  let B := C * C * (1 + ‖Cu‖ * B₀)
  obtain ⟨τ₁, hτ₁, hτ₁', hmargin⟩ :=
    smallRayleigh_transport_margin (B := B) hPr (show 0 ≤ A by dsimp [A]; positivity)
  refine ⟨min τ₀ τ₁, lt_min hτ₀ hτ₁, ?_⟩
  intro Ra hRa hRaτ νε
  have hRaτ₀ : Ra < τ₀ := hRaτ.trans_le (min_le_left _ _)
  have hRaτ₁ : Ra < τ₁ := hRaτ.trans_le (min_le_right _ _)
  obtain ⟨U, Pₛ, Θ, hs, hn, hUb, hΘb⟩ := hsteady Ra hRa hRaτ₀
  refine ⟨U, Pₛ, Θ, hs, hn, ?_⟩
  let ν' := νε.1 - ‖(Cu).flip U‖ * C ^ 2
  have hflip (v : X) : ‖(Cu).flip v‖ ≤ ‖Cu‖ * ‖v‖ := by
    simpa only [ContinuousLinearMap.opNorm_flip] using (Cu).flip.le_opNorm v
  have hM : ‖(Cu).flip U‖ * C ^ 2 ≤ A * Real.sqrt Ra := calc
    _ ≤ (‖Cu‖ * (K * Real.sqrt Ra)) * C ^ 2 :=
      mul_le_mul_of_nonneg_right
        ((hflip U).trans (mul_le_mul_of_nonneg_left hUb (norm_nonneg _))) (sq_nonneg _)
    _ = _ := by dsimp [A]; ring
  obtain ⟨hν', hB⟩ := hmargin hRa hRaτ₁ hM
  have hΘ : ‖Θ‖ ≤ K + ‖cavityLateralProfileH1 hL hH‖ := calc
    _ = ‖(Θ - cavityLateralProfileH1 hL hH) + cavityLateralProfileH1 hL hH‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖Θ - cavityLateralProfileH1 hL hH‖ + ‖cavityLateralProfileH1 hL hH‖ :=
      norm_add_le _ _
    _ ≤ _ := add_le_add
      (hΘb.trans ((mul_le_mul_of_nonneg_left (hRaτ₁.le.trans hτ₁') hK.le).trans_eq (mul_one K)))
      le_rfl
  have hsmall (s : ℝ) (h₀ : 0 ≤ s) :
      C * C * (1 + ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) (Θ + δ s))‖) ≤
        Real.sqrt ν' * Real.sqrt νε.2 := by
    have he : Real.exp (-10 * s) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h₀)
    have hδ : ‖δ s‖ ≤ ‖φ‖ := by
      rw [cavityRampTemperatureDefect_norm]
      exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (one_mul _)
    have hΘδ : ‖Θ + δ s‖ ≤ B₀ :=
      (norm_add_le _ _).trans (add_le_add hΘ hδ)
    have hN : ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) (Θ + δ s))‖ ≤ ‖Cu‖ * B₀ :=
      (hflip _).trans (by
        rw [PiLp.norm_single]
        exact mul_le_mul_of_nonneg_left hΘδ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hN)
      (mul_nonneg hC.le hC.le)).trans hB
  have hbase : IsWeakCavityRampEquilibrium hL hH .lateral νε.1 νε.2 U Pₛ Θ :=
    ⟨hs.noSlip, hs.divergence, hs.temperatureTrace.trans
      (cavityLateralProfileH1_isWeak hL hH).1.symm, hs.momentum, hs.heat⟩
  obtain ⟨γ, hγ, β, hβ, F, hF, hbound⟩ := ramp_energy_le hL hH .lateral hbase
    (rectangularCavity_hasSmoothDensity hL hH) (equation_11_13_pos hRa hPr).2 hC
    hvel htemp hν' hsmall
  refine ⟨γ, hγ, β, hβ, F, hF, ?_⟩
  intro t u p θ a b err ht hcont hstep he hf
  have hstep' (s : ℝ) (hs : s ∈ Ioo 0 t) :
      IsWeakCavityRamped hL hH .lateral νε.1 νε.2 s (u s) (p s) (θ s) (a s) (b s) :=
    let h := hstep s hs
    ⟨h.noSlip, h.divergence, h.temperatureTrace, h.momentum, h.heat⟩
  exact (ramp_unshifted_energy_le hL hH .lateral (u t - U) (θ t - Θ) t).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hbound ht hcont hstep' he hf)
      (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)

section Vertical

local notation "Θv" => cavityTemperatureLiftLimit hL hH CavityHeating.vertical
local notation "δv" => cavityRampTemperatureDefect hL hH CavityHeating.vertical

set_option maxHeartbeats 5900000 in
-- The hydrostatic solution and the perturbation energy have separate pressure and thermal spaces.
/-- For a fixed positive Prandtl number and sufficiently small positive
Rayleigh number, every regular weak solution with the vertical wall ramp
(11.8) obeys an exponentially decaying squared $L^2$ error bound about the
motionless conductive equilibrium. -/
theorem rectangularCavity_vertical_ramped_stability {Pr : ℝ} (hPr : 0 < Pr) :
    ∃ τ > 0, ∀ Ra : ℝ, 0 < Ra → Ra < τ →
      let νε := equation_11_13 Ra Pr
      ∃ γ > 0, ∃ β > 0, ∃ F ≥ 0,
        ∀ {t : ℝ} {u : ℝ → X} {p : ℝ → P} {θ : ℝ → Y} {a : ℝ → Fin 2 → P} {b : ℝ → P},
          let err (s : ℝ) := verticalCavityPerturbationEnergy 1 (u s) (θ s - Θv - δv s)
          0 ≤ t → ContinuousOn err (Icc 0 t) →
          (∀ s ∈ Ioo 0 t, IsWeakCavityRamped hL hH .vertical νε.1 νε.2 s
            (u s) (p s) (θ s) (a s) (b s)) →
          (∀ s ∈ Ioo 0 t, ∀ j, HasDerivAt (fun r => velocityL2Component G j (u r)) (a s j) s) →
          (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 G (θ r)) (b s) s) →
          verticalCavityPerturbationEnergy 1 (u t) (θ t - Θv) ≤
            2 * (err 0 * Real.exp (-γ * t) + F * Real.exp (-β * t)) +
              ‖temperatureToL2 G Θv‖ ^ 2 * Real.exp (-20 * t) := by
  obtain ⟨C, hC, hvel, htemp⟩ := rectangularCavity_H1Poincare hL hH .vertical
  obtain ⟨Pₛ, hp⟩ := verticalCavity_conductive_weakMomentum hL hH
  let B := C * C * (1 + ‖Cu‖ * (‖Θv‖ + ‖Θv‖))
  obtain ⟨τ, hτ, _, hmargin⟩ :=
    smallRayleigh_transport_margin (B := B) hPr (A := 0) le_rfl
  refine ⟨τ, hτ, ?_⟩
  intro Ra hRa hRaτ νε
  obtain ⟨hν, hε⟩ := equation_11_13_pos hRa hPr
  have hbase : IsWeakCavityRampEquilibrium hL hH .vertical νε.1 νε.2 0 Pₛ Θv := by
    refine ⟨(W).zero_mem, map_zero _, rfl, ?_, ?_⟩
    · intro v
      simpa only [map_zero, zero_apply, mul_zero, add_zero, zero_add, zero_sub] using hp v
    · intro s
      have hc : Ct (0 : X) Θv s = 0 := by
        have h := boussinesqVelocityConvection_single E
          (0 : X) (1 : Fin 2) (1 : Fin 2) Θv (s : Y)
        simpa only [map_zero, zero_apply, ite_true] using h.symm
      rw [verticalCavity_conductive_weakHeat hL hH s, hc, mul_zero, zero_add]
  have hB : B ≤ Real.sqrt νε.1 * Real.sqrt νε.2 := by
    have h := hmargin (loss := 0) hRa hRaτ (by rw [zero_mul])
    simpa only [sub_zero] using h.2
  have hsmall (s : ℝ) (hs : 0 ≤ s) : C * C *
      (1 + ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) (Θv + δv s))‖) ≤
        Real.sqrt νε.1 * Real.sqrt νε.2 := by
    have he : Real.exp (-10 * s) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs)
    have hδ : ‖δv s‖ ≤ ‖Θv‖ := by
      rw [cavityRampTemperatureDefect_norm]
      exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (one_mul _)
    have hΘδ : ‖Θv + δv s‖ ≤ ‖Θv‖ + ‖Θv‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl hδ)
    have hN : ‖(Cu).flip (PiLp.single 2 (1 : Fin 2) (Θv + δv s))‖ ≤
        ‖Cu‖ * (‖Θv‖ + ‖Θv‖) := by
      have he := (Cu).flip.le_opNorm (PiLp.single 2 (1 : Fin 2) (Θv + δv s))
      rw [ContinuousLinearMap.opNorm_flip, PiLp.norm_single] at he
      exact he.trans (mul_le_mul_of_nonneg_left hΘδ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hN) (by positivity)).trans hB
  obtain ⟨γ, hγ, β, hβ, F, hF, hbound⟩ := ramp_energy_le hL hH .vertical hbase
    (rectangularCavity_hasSmoothDensity hL hH) hε hC hvel htemp
    (by simpa only [map_zero, norm_zero, zero_mul, sub_zero] using hν)
    (by simpa only [map_zero, norm_zero, zero_mul, sub_zero] using hsmall)
  refine ⟨γ, hγ, β, hβ, F, hF, ?_⟩
  intro t u p θ a b err ht hcont hstep hu hf
  have hcu : ContinuousOn
      (fun s => verticalCavityPerturbationEnergy 1 (u s - 0) (θ s - Θv - δv s)) (Icc 0 t) := by
    simpa only [sub_zero] using hcont
  have hdec := hbound ht hcu hstep hu hf
  simp only [sub_zero] at hdec
  exact (ramp_unshifted_energy_le hL hH .vertical (u t) (θ t - Θv) t).trans
    (add_le_add (mul_le_mul_of_nonneg_left hdec (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)

end Vertical

end Physical

end
end ElmanSilvesterWathen.Chapter11
