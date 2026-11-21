/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityConductiveEnergy

/-! # Decaying energy forcing from a ramped cavity boundary -/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter08 Chapter10

noncomputable section

section Ramp

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity L H
local notation "X" => StokesVelocity G
local notation "Y" => BoussinesqTemperature G
local notation "P" => StokesPressure G

/-- The time-independent affine lift of the limiting temperatures on the
two heated walls. -/
def cavityTemperatureLiftLimit (heating : CavityHeating) : Y :=
  toLowerOrderL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ))
    2 G volume (by decide : 1 ≤ 2) (cavityTemperatureProfileH2 hL hH heating)

/-- The decaying thermal lift needed to compare ramped boundary data to
the stationary temperature data. -/
def cavityRampTemperatureDefect (heating : CavityHeating) (t : ℝ) : Y :=
  -Real.exp (-10 * t) • cavityTemperatureLiftLimit hL hH heating

/-- The lift in (11.8) differs from the steady lift by its explicit
exponentially decaying component. -/
theorem cavityTemperatureLift_sub_limit (heating : CavityHeating) (t : ℝ) :
    cavityTemperatureLift hL hH heating t - cavityTemperatureLiftLimit hL hH heating =
      cavityRampTemperatureDefect hL hH heating t := by
  change (boundaryRamp 10 t) • cavityTemperatureLiftLimit hL hH heating -
    cavityTemperatureLiftLimit hL hH heating = _
  let φ := cavityTemperatureLiftLimit hL hH heating
  calc
    (boundaryRamp 10 t) • φ - φ = (boundaryRamp 10 t) • φ - (1 : ℝ) • φ := by
      rw [one_smul]
    _ = _ := by
      rw [← sub_smul]
      simp [boundaryRamp, cavityRampTemperatureDefect, φ]

/-- The correction has exactly the trace difference between the ramped
thermal datum and its limiting value. -/
theorem cavityRampTemperatureDefect_trace (heating : CavityHeating) (t : ℝ) :
    cavityTemperatureTrace hL hH heating (cavityRampTemperatureDefect hL hH heating t) =
      cavityTemperatureDatum hL hH heating t -
        cavityTemperatureTrace hL hH heating (cavityTemperatureLiftLimit hL hH heating) := by
  rw [← cavityTemperatureLift_sub_limit hL hH heating t, map_sub]
  rfl

/-- The time derivative of the thermal lift difference in the spatial L² space. -/
theorem cavityRampTemperatureDefect_hasDerivAt (heating : CavityHeating) (t : ℝ) :
    HasDerivAt (fun s => temperatureToL2 G (cavityRampTemperatureDefect hL hH heating s))
      ((10 * Real.exp (-10 * t)) • temperatureToL2 G (cavityTemperatureLiftLimit hL hH heating))
      t := by
  have h := ((hasDerivAt_boundaryRamp 10 t).smul_const
    (temperatureToL2 G (cavityTemperatureLiftLimit hL hH heating))).sub_const
      (temperatureToL2 G (cavityTemperatureLiftLimit hL hH heating))
  convert h using 1
  funext s
  rw [← cavityTemperatureLift_sub_limit hL hH heating s, map_sub]
  change _ = boundaryRamp 10 s • temperatureToL2 G (cavityTemperatureLiftLimit hL hH heating) - _
  exact congrArg (· - temperatureToL2 G (cavityTemperatureLiftLimit hL hH heating))
    ((temperatureToL2 G).map_smul (boundaryRamp 10 s) (cavityTemperatureLiftLimit hL hH heating))

/-- The spatial norm of the boundary correction has the exact decay factor. -/
theorem cavityRampTemperatureDefect_norm (heating : CavityHeating) (t : ℝ) :
    ‖cavityRampTemperatureDefect hL hH heating t‖ =
      Real.exp (-10 * t) * ‖cavityTemperatureLiftLimit hL hH heating‖ := by
  simp only [cavityRampTemperatureDefect, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (Real.exp_pos _)]

set_option maxHeartbeats 1100000 in
-- All lift terms are paired in the original thermal or velocity test spaces.
/-- The lifted momentum and heat forcing terms share one exponential ramp
factor. The heat row also retains the time derivative of the affine lift. -/
theorem cavityRampTemperatureDefect_loads (heating : CavityHeating) (t ε : ℝ)
    (E : NavierStokesL4Embedding G) (z v : X) (s : Y) :
    let φ := cavityTemperatureLiftLimit hL hH heating
    let δ := cavityRampTemperatureDefect hL hH heating t
    let rate := Real.exp (-10 * t)
    cavityVerticalBuoyancy δ v = -rate * cavityVerticalBuoyancy φ v ∧
    -⟪(10 * rate) • temperatureToL2 G φ, temperatureToL2 G s⟫_ℝ -
        ε * Elliptic.dirichletForm G δ s - boussinesqTemperatureConvection G E z δ s =
      rate * (-10 * ⟪temperatureToL2 G φ, temperatureToL2 G s⟫_ℝ +
        ε * Elliptic.dirichletForm G φ s + boussinesqTemperatureConvection G E z φ s) := by
  intro φ δ rate
  have hδ : δ = -rate • φ := rfl
  rw [hδ]
  constructor
  · change boussinesqBuoyancy G (planeVector 0 1) (-rate • φ) v =
      -rate * boussinesqBuoyancy G (planeVector 0 1) φ v
    simp [smul_eq_mul]
  · simp only [real_inner_smul_left, map_smul, smul_apply, smul_eq_mul]
    ring

end Ramp

/-- An energy inequality with an exponentially decaying forcing term gives
an explicit sum of two decaying exponentials. This estimate includes the
resonant case by using a decay exponent below the dissipation rate. -/
theorem cavityEnergy_le_of_decayingForce {energy deriv : ℝ → ℝ}
    {γ β rate F t : ℝ} (hγ : β < γ) (hrate : β ≤ rate) (hF : 0 ≤ F)
    (ht : 0 ≤ t) (hc : ContinuousOn energy (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt energy (deriv s) s)
    (hineq : ∀ s ∈ Ioo 0 t, deriv s + γ * energy s ≤ F * Real.exp (-rate * s)) :
    energy t ≤ energy 0 * Real.exp (-γ * t) + (F / (γ - β)) * Real.exp (-β * t) := by
  let K := F / (γ - β)
  have hK : 0 ≤ K := div_nonneg hF (sub_nonneg.mpr hγ.le)
  let f (s : ℝ) := K * Real.exp (-β * s)
  have hf : Continuous f := continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hfd (s : ℝ) : HasDerivAt f (-β * f s) s := by
    have h := (((hasDerivAt_id s).const_mul (-β)).exp.const_mul K)
    convert h using 1
    · rfl
    · change -β * (K * Real.exp (-β * s)) = K * (Real.exp (-β * s) * (-β * 1))
      ring
  have hfactor : (γ - β) * K = F := by
    dsimp [K]
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hγ.ne')]
  have hineq' (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (deriv s - (-β * f s)) + γ * (energy s - f s) ≤ 0 := by
    have hscl : -rate * s ≤ -β * s := mul_le_mul_of_nonneg_right (neg_le_neg hrate) hs.1.le
    have hcompare := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hscl) hF
    have hh : (γ - β) * f s = F * Real.exp (-β * s) := by
      dsimp [f]
      rw [← mul_assoc, hfactor]
    linarith only [hineq s hs, hcompare, hh]
  have hE := equation_10_18 ht (hc.sub hf.continuousOn)
    (fun s hs => (hd s hs).sub (hfd s)) hineq'
  change energy t - f t ≤ (energy 0 - f 0) * Real.exp (-γ * t) at hE
  have hf0 : f 0 = K := by simp [f]
  rw [hf0] at hE
  have htmp := mul_nonneg hK (Real.exp_pos (-γ * t)).le
  change _ ≤ energy 0 * Real.exp (-γ * t) + f t
  rw [sub_mul] at hE
  linarith only [hE, htmp]

end
end ElmanSilvesterWathen.Chapter11
