/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.SobolevConvectionFlux

/-!
# Elman, Silvester and Wathen, Chapter 11: Energy stability of the vertical conductive state

The no-slip wind cancels the thermal convection diagonal on the mixed temperature trace space. The
conductive slope fixes the coupling weight, and a strict Rayleigh bound controls the weighted
energy. This material accompanies Chapter 11 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter11

/-- A positive margin in the weighted velocity–temperature energy estimate.
The constants $C_u$ and $C_\theta$ control the two spatial Poincaré bounds. -/
theorem cavityWeightedEnergyMargin
    {ν ε H Cu Ct eu et gu gt κ cross : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hH : 0 < H)
    (hCu : 0 < Cu) (hCt : 0 < Ct)
    (heu : 0 ≤ eu) (het : 0 ≤ et) (hgu : 0 ≤ gu) (hgt : 0 ≤ gt)
    (hpu : eu ≤ Cu * gu) (hpt : et ≤ Ct * gt)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hκ : Cu * Ct ≤ κ * (Real.sqrt ν * Real.sqrt (H * ε)))
    (hcross : |cross| ≤ eu * et) :
    let r := (1 - κ) * min (ν / Cu ^ 2) (ε / Ct ^ 2)
    0 < r ∧ 2 * cross - (ν * gu ^ 2 + H * ε * gt ^ 2) ≤ -r * (eu ^ 2 + H * et ^ 2) := by
  let p := Real.sqrt ν * gu
  let q := Real.sqrt (H * ε) * gt
  have hp : p ^ 2 = ν * gu ^ 2 := by
    rw [show p = Real.sqrt ν * gu by rfl, mul_pow, Real.sq_sqrt hν.le]
  have hq : q ^ 2 = H * ε * gt ^ 2 := by
    rw [show q = Real.sqrt (H * ε) * gt by rfl, mul_pow, Real.sq_sqrt (by positivity)]
  have hdiff : 2 * p * q ≤ ν * gu ^ 2 + H * ε * gt ^ 2 := by
    rw [← hp, ← hq]
    nlinarith only [sq_nonneg (p - q)]
  have hstep : cross ≤ κ * p * q := calc
    _ ≤ |cross| := le_abs_self _
    _ ≤ eu * et := hcross
    _ ≤ (Cu * gu) * (Ct * gt) := mul_le_mul hpu hpt het (by positivity)
    _ = (Cu * Ct) * (gu * gt) := by ring
    _ ≤ (κ * (Real.sqrt ν * Real.sqrt (H * ε))) * (gu * gt) :=
      mul_le_mul_of_nonneg_right hκ (mul_nonneg hgu hgt)
    _ = _ := by dsimp [p, q]; ring
  have hcross' : 2 * cross ≤ κ * (ν * gu ^ 2 + H * ε * gt ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hdiff hκ₀
    linarith only [h, hstep, show κ * (2 * p * q) = 2 * (κ * p * q) by ring]
  let r₀ := min (ν / Cu ^ 2) (ε / Ct ^ 2)
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hu : r₀ * eu ^ 2 ≤ ν * gu ^ 2 := by
    calc
      _ ≤ (ν / Cu ^ 2) * eu ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ (ν / Cu ^ 2) * (Cu * gu) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heu hpu 2) (by positivity)
      _ = _ := by field_simp [hCu.ne']
  have ht : r₀ * et ^ 2 ≤ ε * gt ^ 2 := by
    calc
      _ ≤ (ε / Ct ^ 2) * et ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (ε / Ct ^ 2) * (Ct * gt) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ het hpt 2) (by positivity)
      _ = _ := by field_simp [hCt.ne']
  have hsum : r₀ * (eu ^ 2 + H * et ^ 2) ≤ ν * gu ^ 2 + H * ε * gt ^ 2 := by
    rw [mul_add, ← mul_left_comm H, mul_assoc H ε]
    exact add_le_add hu (mul_le_mul_of_nonneg_left ht hH.le)
  refine ⟨mul_pos (sub_pos.mpr hκ₁) hr₀, ?_⟩
  change _ ≤ -((1 - κ) * r₀) * (eu ^ 2 + H * et ^ 2)
  calc
    _ ≤ -(1 - κ) * (ν * gu ^ 2 + H * ε * gt ^ 2) := by
      linarith only [hcross', show -(1 - κ) * (ν * gu ^ 2 + H * ε * gt ^ 2) =
        κ * (ν * gu ^ 2 + H * ε * gt ^ 2) - (ν * gu ^ 2 + H * ε * gt ^ 2) by ring]
    _ ≤ -(1 - κ) * (r₀ * (eu ^ 2 + H * et ^ 2)) :=
      mul_le_mul_of_nonpos_left hsum (by linarith only [hκ₁])
    _ = _ := by ring

/-- The weighted dissipation condition holds at sufficiently small Rayleigh
number, using $\nu\epsilon = 1/\mathrm{Ra}$ from (11.13). -/
theorem exists_cavityWeightedEnergyMargin_of_smallRayleigh
    {ν ε H Cu Ct Ra : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hH : 0 < H)
    (hCu : 0 < Cu) (hCt : 0 < Ct) (hRa : 0 < Ra)
    (hDiff : ν * ε = Ra⁻¹) (hRaSmall : Ra * (Cu * Ct) ^ 2 < H) :
    ∃ κ, 0 ≤ κ ∧ κ < 1 ∧ Cu * Ct ≤ κ * (Real.sqrt ν * Real.sqrt (H * ε)) := by
  let s := Real.sqrt ν * Real.sqrt (H * ε)
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hν) (Real.sqrt_pos.mpr (mul_pos hH hε))
  have hs₂ : s ^ 2 = H / Ra := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt hν.le, Real.sq_sqrt (mul_nonneg hH.le hε.le), mul_left_comm ν,
      hDiff, div_eq_mul_inv]
  have hl : Cu * Ct < s := by
    apply (sq_lt_sq₀ (mul_nonneg hCu.le hCt.le) hs.le).mp
    rw [hs₂]
    exact (lt_div_iff₀ hRa).2 (by rwa [mul_comm])
  refine ⟨(Cu * Ct) / s, by positivity, (div_lt_one hs).2 hl, ?_⟩
  exact le_of_eq (div_mul_cancel₀ (Cu * Ct) hs.ne').symm


end ElmanSilvesterWathen.Chapter11

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter08 Chapter10

noncomputable section

variable {Ω : Opens (FlowSpace 2)} {B : BoundaryData Ω}

local notation "V" => FlowSpace 2
local notation "X" => StokesVelocity Ω
local notation "Y" => BoussinesqTemperature Ω
local notation "L" => StokesPressure Ω
local notation "μΩ" => volume.restrict (Ω : Set V)

set_option maxHeartbeats 900000 in
-- Eliminating the two flux pairings requires unfolding the nested Sobolev forms.
private theorem cavityDiagonalConvection_zero (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (z v : X) (hz : stokesDivergence Ω z = 0)
    (htr : stokesBoundaryTrace Ω T univ z = 0) :
    navierStokesConvection Ω E z v v = 0 := by
  have h₀ : navierStokesConvectionBoundaryFlux T z v v = 0 := by
    unfold navierStokesConvectionBoundaryFlux
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_
    have hj : T.traceL 2 ENNReal.ofNat_ne_top (z j) = 0 :=
      (stokesFullTrace_eq_zero_iff Ω T z).mp htr j
    rw [← integral_zero (μ := B.σ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp hj] with x hx
    change (T.traceL 2 ENNReal.ofNat_ne_top (z j)) x = 0 at hx
    rw [hx, zero_mul, zero_mul, zero_mul]
  have hd₀ : navierStokesDivergencePairing E z v v = 0 := by
    unfold navierStokesDivergencePairing
    simp only [hz, inner_zero_right, Finset.sum_const_zero]
  have he := navierStokesConvection_green_sobolev T E hd z v v
  rw [hd₀, add_zero, h₀] at he
  linarith only [he]

/-- A no-slip solenoidal wind has zero scalar thermal convection energy,
including when the scalar test has nonzero traces on insulated walls. -/
theorem boussinesqTemperatureConvection_self_of_zeroTrace (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (z : X) (θ : Y) (hz : stokesDivergence Ω z = 0)
    (htr : stokesBoundaryTrace Ω T univ z = 0) :
    boussinesqTemperatureConvection Ω E z θ θ = 0 := by
  let v : X := PiLp.single 2 (1 : Fin 2) θ
  have hr := cavityDiagonalConvection_zero T E hd z v hz htr
  simpa only [v, boussinesqVelocityConvection_single, ite_true] using hr

/-- The buoyancy pairing of temperature against the upward velocity component. -/
def cavityVerticalBuoyancy (θ : Y) (v : X) : ℝ :=
  boussinesqBuoyancy Ω (planeVector 0 1) θ v

/-- The vertical buoyancy load is the $L^2$ pairing with the vertical test component. -/
theorem cavityVerticalBuoyancy_eq_inner (θ : Y) (v : X) :
    cavityVerticalBuoyancy θ v = ⟪temperatureToL2 Ω θ, velocityL2Component Ω 1 v⟫_ℝ := by
  unfold cavityVerticalBuoyancy
  rw [boussinesqBuoyancy_apply, Fin.sum_univ_two, planeVector_zero_coord,
    planeVector_one_coord, zero_mul, one_mul, zero_add, L2.inner_eq_integral_mul]
  rfl

private theorem cavityVerticalBuoyancy_abs_le (θ : Y) (v : X) :
    |cavityVerticalBuoyancy θ v| ≤ ‖velocityToL2 Ω v‖ * ‖temperatureToL2 Ω θ‖ := by
  rw [cavityVerticalBuoyancy_eq_inner]
  have hv : ‖velocityL2Component Ω 1 v‖ ≤ ‖velocityToL2 Ω v‖ :=
    PiLp.norm_apply_le (velocityToL2 Ω v) (1 : Fin 2)
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- Transport of the vertical conductive profile is exactly minus the
vertical buoyancy coupling divided by the cavity height. -/
theorem boussinesqTemperatureConvection_conductive (E : NavierStokesL4Embedding Ω)
    (H : ℝ) (z : X) (Θ θ : Y) (hΘ : fn Θ =ᵐ[μΩ] conductiveTemperature 1 H) :
    boussinesqTemperatureConvection Ω E z Θ θ = -H⁻¹ * cavityVerticalBuoyancy θ z := by
  have hc : ContDiff ℝ 1 (conductiveTemperature 1 H) :=
    contDiff_const.sub ((EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).contDiff.mul contDiff_const)
  have hd (x : V) (j : Fin 2) :
      fderiv ℝ (conductiveTemperature 1 H) x (EuclideanSpace.single j 1) =
        if j = 1 then -H⁻¹ else 0 := by
    let l : V →L[ℝ] ℝ := EuclideanSpace.proj 1
    have h := (hasFDerivAt_const (1 / 2 : ℝ) x).sub (l.hasFDerivAt.mul_const H⁻¹)
    change HasFDerivAt (conductiveTemperature 1 H) _ x at h
    rw [h.fderiv]
    fin_cases j <;> simp [l]
  rw [boussinesqTemperatureConvection_apply, Fin.sum_univ_two, cavityVerticalBuoyancy_eq_inner,
    L2.inner_eq_integral_mul]
  have hzero : (∫ x, fn (z 0) x * weakDeriv Θ (MultiIndexLE.single 0) x * fn θ x ∂μΩ) = 0 := by
    rw [← integral_zero (μ := μΩ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hc.contDiffOn hΘ 0]
      with x hx
    rw [hx, hd, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_mul]
  rw [hzero, zero_add, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hc.contDiffOn hΘ 1]
    with x hx
  rw [hx, hd, ite_eq_left rfl]
  change fn (z 1) x * -H⁻¹ * fn θ x = -H⁻¹ * (fn θ x * fn (z 1) x)
  ring

/-- The weak perturbation equations about the vertical conductive state.
The thermal trace is imposed only on the two heated walls. -/
def IsVerticalCavityPerturbation (T : B.TraceFamily) (Γ : Set V)
    (E : NavierStokesL4Embedding Ω) (H ν ε : ℝ)
    (u : X) (θ : Y) (a : Fin 2 → L) (b p : L) : Prop :=
  let Tu := stokesBoundaryTrace Ω T univ
  let Tθ := poissonBoundaryTrace T Γ
  Tu u = 0 ∧ Tθ θ = 0 ∧ stokesDivergence Ω u = 0 ∧
    (∀ v : Tu.ker, navierStokesLoad Ω a v + ν * stokesVelocityForm Ω u v +
      navierStokesConvection Ω E u u v - stokesPressureForm Ω p v = cavityVerticalBuoyancy θ v) ∧
    (∀ s : Tθ.ker, ⟪b, temperatureToL2 Ω s⟫_ℝ + ε * Elliptic.dirichletForm Ω θ s +
      boussinesqTemperatureConvection Ω E u θ s = H⁻¹ * cavityVerticalBuoyancy s u)

/-- Weighted kinetic and thermal energy for perturbations of the conductive state. -/
def verticalCavityPerturbationEnergy (H : ℝ) (u : X) (θ : Y) : ℝ :=
  kineticEnergy Ω u + H * (‖temperatureToL2 Ω θ‖ ^ 2 / 2)

set_option maxHeartbeats 1500000 in
-- The two time derivatives and trace-restricted tests use different Hilbert spaces.
/-- Testing the conductive perturbation equations with velocity and temperature
retains two identical vertical coupling terms in the weighted energy balance. -/
theorem verticalCavityPerturbationEnergy_derivative (T : B.TraceFamily) (Γ : Set V)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {H ν ε : ℝ} (hH : 0 < H) {u : ℝ → X} {θ : ℝ → Y} {t : ℝ}
    {a : Fin 2 → L} {b p : L}
    (he : IsVerticalCavityPerturbation T Γ E H ν ε (u t) (θ t) a b p)
    (hu : ∀ j, HasDerivAt (fun s => velocityL2Component Ω j (u s)) (a j) t)
    (hθ : HasDerivAt (fun s => temperatureToL2 Ω (θ s)) b t) :
    HasDerivAt (fun s => verticalCavityPerturbationEnergy H (u s) (θ s))
      (2 * cavityVerticalBuoyancy (θ t) (u t) -
        (ν * stokesVelocityForm Ω (u t) (u t) +
          H * ε * Elliptic.dirichletForm Ω (θ t) (θ t))) t := by
  obtain ⟨hTu, hTθ, hdiv, hvel, hthermal⟩ := he
  have huTest := hvel ⟨u t, hTu⟩
  have hθTest := hthermal ⟨θ t, hTθ⟩
  change navierStokesLoad Ω a (u t) + ν * stokesVelocityForm Ω (u t) (u t) +
    navierStokesConvection Ω E (u t) (u t) (u t) - stokesPressureForm Ω p (u t) =
      cavityVerticalBuoyancy (θ t) (u t) at huTest
  change ⟪b, temperatureToL2 Ω (θ t)⟫_ℝ +
    ε * Elliptic.dirichletForm Ω (θ t) (θ t) +
      boussinesqTemperatureConvection Ω E (u t) (θ t) (θ t) =
        H⁻¹ * cavityVerticalBuoyancy (θ t) (u t) at hθTest
  have hp : stokesPressureForm Ω p (u t) = 0 := by
    change ⟪p, stokesDivergence Ω (u t)⟫_ℝ = 0
    rw [hdiv, inner_zero_right]
  rw [cavityDiagonalConvection_zero T E hd _ _ hdiv hTu, hp, add_zero, sub_zero] at huTest
  rw [boussinesqTemperatureConvection_self_of_zeroTrace T E hd _ _ hdiv hTu, add_zero] at hθTest
  have hmass : HasDerivAt (fun s => ‖temperatureToL2 Ω (θ s)‖ ^ 2 / 2)
      ⟪b, temperatureToL2 Ω (θ t)⟫_ℝ t := by
    have h := hθ.norm_sq.div_const 2
    convert h using 1
    rw [real_inner_comm]
    ring
  have hb := (kineticEnergy_derivative Ω hu).add (hmass.const_mul H)
  have hheat := congrArg (H * ·) hθTest
  have hcancel : H * (H⁻¹ * cavityVerticalBuoyancy (θ t) (u t)) =
      cavityVerticalBuoyancy (θ t) (u t) := by
    rw [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
  rw [hcancel, mul_add] at hheat
  have hD : navierStokesLoad Ω a (u t) + H * ⟪b, temperatureToL2 Ω (θ t)⟫_ℝ =
      2 * cavityVerticalBuoyancy (θ t) (u t) -
        (ν * stokesVelocityForm Ω (u t) (u t) +
          H * ε * Elliptic.dirichletForm Ω (θ t) (θ t)) := by
    rw [← mul_assoc H ε] at hheat
    linarith only [huTest, hheat]
  rw [hD] at hb
  exact hb

set_option maxHeartbeats 1600000 in
-- The energy uses physical L² embeddings for two different Sobolev spaces.
/-- For (11.10)–(11.13), sufficiently small Rayleigh number gives exponential
decay of a regular perturbation of the vertical conductive state. The
two Poincaré constants refer to the homogeneous velocity and heated-wall
test spaces. -/
theorem cavity_small_buoyancy_energy_vertical (T : B.TraceFamily) (Γ : Set V)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {H ν ε Cu Ct Ra : ℝ} (hH : 0 < H) (hν : 0 < ν) (hε : 0 < ε)
    (hCu : 0 < Cu) (hCt : 0 < Ct) (hRa : 0 < Ra)
    (hDiff : ν * ε = Ra⁻¹) (hRaSmall : Ra * (Cu * Ct) ^ 2 < H)
    (hPvel : ∀ v : X, stokesBoundaryTrace Ω T univ v = 0 →
      ‖velocityToL2 Ω v‖ ≤ Cu * Real.sqrt (stokesVelocityForm Ω v v))
    (hPtemp : ∀ s : Y, poissonBoundaryTrace T Γ s = 0 →
      ‖temperatureToL2 Ω s‖ ≤ Ct * Real.sqrt (Elliptic.dirichletForm Ω s s)) :
    ∃ γ > 0, ∀ {t : ℝ} {u : ℝ → X} {θ : ℝ → Y}
      {a : ℝ → Fin 2 → L} {b p : ℝ → L},
      0 ≤ t → ContinuousOn (fun s => verticalCavityPerturbationEnergy H (u s) (θ s)) (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, IsVerticalCavityPerturbation T Γ E H ν ε (u s) (θ s) (a s) (b s) (p s)) →
      (∀ s ∈ Ioo 0 t, ∀ j, HasDerivAt (fun r => velocityL2Component Ω j (u r)) (a s j) s) →
      (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 Ω (θ r)) (b s) s) →
      verticalCavityPerturbationEnergy H (u t) (θ t) ≤
        verticalCavityPerturbationEnergy H (u 0) (θ 0) * Real.exp (-γ * t) := by
  obtain ⟨κ, hκ₀, hκ₁, hκ⟩ :=
    exists_cavityWeightedEnergyMargin_of_smallRayleigh hν hε hH hCu hCt hRa hDiff hRaSmall
  let r := (1 - κ) * min (ν / Cu ^ 2) (ε / Ct ^ 2)
  have hr : 0 < r := mul_pos (sub_pos.mpr hκ₁) (lt_min (by positivity) (by positivity))
  refine ⟨2 * r, by positivity, ?_⟩
  intro t u θ a b p ht hc he hu hθ
  let D (s : ℝ) := 2 * cavityVerticalBuoyancy (θ s) (u s) -
    (ν * stokesVelocityForm Ω (u s) (u s) +
      H * ε * Elliptic.dirichletForm Ω (θ s) (θ s))
  refine equation_10_18 (energy := fun s => verticalCavityPerturbationEnergy H (u s) (θ s))
    (a := 2 * r) ht hc (deriv := D) (fun s hs =>
    verticalCavityPerturbationEnergy_derivative T Γ E hd hH (he s hs) (hu s hs) (hθ s hs)) ?_
  intro s hs
  have h := (cavityWeightedEnergyMargin hν hε hH hCu hCt
    (norm_nonneg (velocityToL2 Ω (u s))) (norm_nonneg (temperatureToL2 Ω (θ s)))
    (Real.sqrt_nonneg (stokesVelocityForm Ω (u s) (u s)))
    (Real.sqrt_nonneg (Elliptic.dirichletForm Ω (θ s) (θ s)))
    (hPvel (u s) (he s hs).1) (hPtemp (θ s) (he s hs).2.1) hκ₀ hκ₁ hκ
    (cavityVerticalBuoyancy_abs_le (θ s) (u s))).2
  rw [Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω (u s)),
    Real.sq_sqrt (Elliptic.dirichletForm_self_nonneg Ω (θ s))] at h
  change D s ≤ -r * (‖velocityToL2 Ω (u s)‖ ^ 2 +
    H * ‖temperatureToL2 Ω (θ s)‖ ^ 2) at h
  have hh : (2 * r) * verticalCavityPerturbationEnergy H (u s) (θ s) =
    r * (‖velocityToL2 Ω (u s)‖ ^ 2 + H * ‖temperatureToL2 Ω (θ s)‖ ^ 2) := by
    unfold verticalCavityPerturbationEnergy kineticEnergy
    ring
  rw [hh]
  linarith only [h, neg_mul r (‖velocityToL2 Ω (u s)‖ ^ 2 + H * ‖temperatureToL2 Ω (θ s)‖ ^ 2)]

set_option maxHeartbeats 1700000 in
-- Compactness and the two trace kernels use the physical arclength of the cavity.
/-- The actual no-slip velocity and heated-wall temperature spaces share a
Poincaré constant on each positive rectangle. The heated boundary already
has positive arclength along the bottom side. -/
theorem rectangularCavity_verticalPoincare {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    let G := rectangularCavity W H
    let T := rectangularCavity_traceFamily hW hH
    let Γ := cavityThermalDirichlet W H .vertical
    ∃ C > 0, (∀ u : StokesVelocity G, stokesBoundaryTrace G T univ u = 0 →
      ‖velocityToL2 G u‖ ≤ C * Real.sqrt (stokesVelocityForm G u u)) ∧
      (∀ s : BoussinesqTemperature G, poissonBoundaryTrace T Γ s = 0 →
      ‖temperatureToL2 G s‖ ≤ C * Real.sqrt (Elliptic.dirichletForm G s s)) := by
  let G := rectangularCavity W H
  let A := rectangularCavityBoundaryData hW hH
  let T := rectangularCavity_traceFamily hW hH
  let Γ := cavityThermalDirichlet W H .vertical
  have hsub : CavityWall.bottom.face W H ⊆ Γ := subset_union_left
  have hpos : 0 < A.σ Γ := by
    apply lt_of_lt_of_le _ (measure_mono hsub)
    change 0 < rectangularCavityArclength W H (CavityWall.bottom.face W H)
    rw [rectangularCavityArclength_face hW hH, ENNReal.ofReal_pos]
    exact hW
  have hcompact : IsCompactEmbedding (temperatureToL2 G).toLinearMap := by
    let _ : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    unfold temperatureToL2
    rw [← toLpₗ_self]
    exact SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
      ((rectangularCavity_isSobolevExtensionDomainAll hW hH).isSobolevExtensionDomain 2)
      A.isBounded.measure_lt_top.ne
  have hc : Convex ℝ (G : Set V) :=
    ((convex_Ioo 0 W).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  obtain ⟨C, hC, hp⟩ := proposition_1_6 T hpos.ne' hc.isPreconnected hcompact
  have hscalar (s : BoussinesqTemperature G) (hs : poissonBoundaryTrace T Γ s = 0) :
      ‖temperatureToL2 G s‖ ≤ C * gradNorm s :=
    (norm_weakDeriv_le s 0).trans (hp s hs).2
  refine ⟨C, hC, ?_, ?_⟩
  · intro u hu
    have hzero (i : Fin 2) : poissonBoundaryTrace T Γ (u i) = 0 := by
      have hi := (stokesFullTrace_eq_zero_iff G T u).mp hu i
      unfold poissonBoundaryTrace
      rw [ContinuousLinearMap.comp_apply, hi, map_zero]
    have hcomp (i : Fin 2) : ‖velocityL2Component G i u‖ ≤ C * gradNorm (u i) :=
      hscalar (u i) (hzero i)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (stokesVelocityForm_self_nonneg G u),
      PiLp.norm_sq_eq_of_L2, stokesVelocityForm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
  · intro s hs
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, Real.sqrt_sq (gradNorm_nonneg s)]
    exact hscalar s hs

set_option maxHeartbeats 1800000 in
-- The physical cavity embedding and both arclength trace kernels enter the decay theorem.
/-- A positive rectangle has a Rayleigh threshold for exponential stability
of its vertical conductive state. The weak perturbation is tested with
no-slip velocities and with temperatures zero on the heated walls. -/
theorem rectangularCavity_verticalDecay {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    let G := rectangularCavity W H
    let T := rectangularCavity_traceFamily hW hH
    let E := cavityL4Embedding hW hH
    let Γ := cavityThermalDirichlet W H .vertical
    ∃ C > 0, ∀ {ν ε Ra : ℝ}, 0 < ν → 0 < ε → 0 < Ra →
      ν * ε = Ra⁻¹ → Ra * (C * C) ^ 2 < H →
      ∃ γ > 0, ∀ {t : ℝ} {u : ℝ → StokesVelocity G} {θ : ℝ → BoussinesqTemperature G}
        {a : ℝ → Fin 2 → StokesPressure G} {b p : ℝ → StokesPressure G},
        0 ≤ t →
        ContinuousOn (fun s => verticalCavityPerturbationEnergy H (u s) (θ s)) (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, IsVerticalCavityPerturbation T Γ E H ν ε
          (u s) (θ s) (a s) (b s) (p s)) →
        (∀ s ∈ Ioo 0 t, ∀ j, HasDerivAt (fun r => velocityL2Component G j (u r)) (a s j) s) →
        (∀ s ∈ Ioo 0 t, HasDerivAt (fun r => temperatureToL2 G (θ r)) (b s) s) →
        verticalCavityPerturbationEnergy H (u t) (θ t) ≤
          verticalCavityPerturbationEnergy H (u 0) (θ 0) * Real.exp (-γ * t) := by
  intro G T E Γ
  obtain ⟨C, hC, hv, hθ⟩ := rectangularCavity_verticalPoincare hW hH
  have hc : Convex ℝ (G : Set V) :=
    ((convex_Ioo 0 W).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hne : (G : Set V).Nonempty := by
    refine ⟨planeVector (W / 2) (H / 2), ?_⟩
    change (planeVector (W / 2) (H / 2)) 0 ∈ Ioo 0 W ∧
      (planeVector (W / 2) (H / 2)) 1 ∈ Ioo 0 H
    simp only [planeVector_zero_coord, planeVector_one_coord, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 G :=
    Convex.hasSmoothDensity (rectangularCavityBoundaryData hW hH).isBounded hc hne
      ENNReal.ofNat_ne_top
  refine ⟨C, hC, fun hν hε hRa hDiff hsmall => ?_⟩
  exact cavity_small_buoyancy_energy_vertical T Γ E hd hH hν hε hC hC hRa hDiff hsmall hv hθ



end
end ElmanSilvesterWathen.Chapter11
