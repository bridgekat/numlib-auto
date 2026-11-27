/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityRampStability
import NumlibSurface.ElmanSilvesterWathen.Chapter11.VerticalCavityRampExistence

/-! # Decay of the physical vertically ramped cavity trajectory -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter10 Set

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "G" => rectangularCavity L H
local notation "X" => StokesVelocity G
local notation "Y" => BoussinesqTemperature G
local notation "P" => StokesPressure G
local notation "Θv" => cavityTemperatureLiftLimit hL hH CavityHeating.vertical
local notation "δv" => cavityRampTemperatureDefect hL hH CavityHeating.vertical

set_option maxHeartbeats 2000000 in
-- Specialize the physical energy estimate to the constructed motionless branch.
/-- **Section 11.1**, after (11.13) of [elman2014finite]. For sufficiently
small positive Rayleigh number the vertically heated rectangle has a
motionless weak trajectory from zero temperature with the exact wall
ramp. Its squared spatial $L^2$ distance to the conductive equilibrium
decays exponentially. -/
theorem rectangularCavity_vertical_ramped_exists_exponentialDecay {Pr : ℝ} (hPr : 0 < Pr) :
    ∃ τ > 0, ∀ Ra : ℝ, 0 < Ra → Ra < τ →
      let νε := equation_11_13 Ra Pr
      ∃ (p : ℝ → P) (θ : ℝ → Y) (b : ℝ → P) (C α : ℝ),
        IsVerticalCavityRampEvolution hL hH νε.1 νε.2 p θ b ∧ 0 ≤ C ∧ 0 < α ∧
          ∀ t : ℝ, 0 ≤ t →
            ‖temperatureToL2 G (θ t - Θv)‖ ^ 2 ≤ C * Real.exp (-α * t) := by
  obtain ⟨σ, hσ, hexists⟩ := rectangularCavity_vertical_ramped_exists_smallRayleigh hL hH hPr
  obtain ⟨τ, hτ, hstable⟩ := rectangularCavity_vertical_ramped_stability hL hH hPr
  refine ⟨min σ τ, lt_min hσ hτ, fun Ra hRa hsmall => ?_⟩
  obtain ⟨p, θ, b, hsolution⟩ := hexists Ra hRa (lt_of_lt_of_le hsmall (min_le_left _ _))
  obtain ⟨γ, _, β, hβ, F, hF, hbound⟩ := hstable Ra hRa
    (lt_of_lt_of_le hsmall (min_le_right _ _))
  let C := 2 * (2 * F + ‖temperatureToL2 G Θv‖ ^ 2)
  let α := min β 20
  refine ⟨p, θ, b, C, α, hsolution, by dsimp [C]; positivity,
    lt_min hβ (by norm_num), ?_⟩
  intro t ht
  let err (s : ℝ) := verticalCavityPerturbationEnergy 1 (0 : X) (θ s - Θv - δv s)
  have hzero (q : Y) : verticalCavityPerturbationEnergy 1 (0 : X) q =
      ‖temperatureToL2 G q‖ ^ 2 / 2 := by
    simp [verticalCavityPerturbationEnergy, kineticEnergy]
  have hdefect : Continuous (fun s => temperatureToL2 G (δv s)) :=
    continuous_iff_continuousAt.mpr
      (fun s => (cavityRampTemperatureDefect_hasDerivAt hL hH .vertical s).continuousAt)
  have herr : ContinuousOn err (Icc 0 t) := by
    have hsubset : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hs => hs.1
    have hθ := hsolution.continuousTemperature.mono hsubset
    have hconst := continuousOn_const (s := Icc 0 t) (c := temperatureToL2 G Θv)
    have h := ((hθ.sub hconst).sub hdefect.continuousOn).norm.pow 2
    simpa only [err, hzero, map_sub, Pi.sub_apply, Pi.pow_apply] using h.div_const 2
  have herr₀ : err 0 = 0 := by
    simp [err, hzero, hsolution.initialTemperature, cavityRampTemperatureDefect]
  have hhalf := hbound (t := t) (u := fun _ => 0) (p := p) (θ := θ)
    (a := fun _ _ => 0) (b := b) ht herr
    (fun s hs => hsolution.weak s hs.1)
    (fun s _ j => by simpa only [map_zero] using hasDerivAt_const s (0 : P))
    (fun s hs => hsolution.temperatureRate s hs.1)
  change _ ≤ 2 * (err 0 * _ + _) + _ at hhalf
  rw [hzero, herr₀, zero_mul, zero_add] at hhalf
  have hβexp : Real.exp (-β * t) ≤ Real.exp (-α * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left β 20)) ht)
  have h20exp : Real.exp (-20 * t) ≤ Real.exp (-α * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right β 20)) ht)
  have h := hhalf.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβexp hF) (by norm_num))
    (mul_le_mul_of_nonneg_left h20exp (sq_nonneg _)))
  calc
    ‖temperatureToL2 G (θ t - Θv)‖ ^ 2 = 2 * (‖temperatureToL2 G (θ t - Θv)‖ ^ 2 / 2) := by
      ring
    _ ≤ 2 * (2 * (F * Real.exp (-α * t)) + ‖temperatureToL2 G Θv‖ ^ 2 * Real.exp (-α * t)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = C * Real.exp (-α * t) := by dsimp [C]; ring

end ElmanSilvesterWathen.Chapter11
