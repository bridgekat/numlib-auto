/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.AugmentedGradDiv
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PressureGradient

/-!
# Elman, Silvester and Wathen, Chapter 9: Physical gradient and boundary pairing of the fractional-step mass correction

This module accompanies Chapter 9 of [elman2014finite]. For a conforming pressure representative,
the fractional-step mass correction pairs with each discrete velocity test as the weak pressure
gradient minus the pressure and normal-velocity pairing on the natural boundary.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter10 Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {BD : BoundaryData Ω}
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
variable {X : Submodule ℝ (StokesVelocity Ω)} {P : Submodule ℝ (StokesPressure Ω)}

set_option maxHeartbeats 1600000 in
-- The same coefficient Riesz equation represents both the split correction and the weak pairing.
/-- For a conforming pressure representative, the fractional-step mass
correction pairs with each discrete velocity test as the weak pressure
gradient minus the pressure and normal-velocity pairing on the natural
boundary. -/
theorem fractionalStepMassCorrection_pairing
    (T : BD.TraceFamily) {ΓN : Set (FlowSpace d)} (hΓN : MeasurableSet ΓN)
    (φ : Basis n ℝ X) (ψ : Basis m ℝ P) (p : m → ℝ)
    (pH : SobolevEuclidean d 1 2 Ω) (hp : weakDeriv pH 0 = (ψ.equivFun.symm p : StokesPressure Ω))
    (hD : ∀ w : X, pressureGradientNormalTrace T ΓNᶜ w = 0) (w : X) :
    let Q := unsteadyVelocityMass Ω φ
    let B := (stokesMatrixForms Ω φ ψ 0).divergence
    let z := Q⁻¹ *ᵥ (Bᵀ *ᵥ p)
    unsteadyVelocityMassForm Ω (φ.equivFun.symm z) w =
      pressureGradientForm Ω pH w - pressureGradientBoundaryForm T ΓN pH w := by
  intro Q B z
  have hR := (discreteGradient_coefficients Ω φ ψ p z).2 rfl (φ.equivFun w)
  rw [LinearEquiv.symm_apply_apply] at hR
  have hg := pressureGradientForm_green T hΓN pH (w : StokesVelocity Ω) (hD w)
  change pressureGradientForm Ω pH w =
    -stokesPressureForm Ω (weakDeriv pH 0) w + pressureGradientBoundaryForm T ΓN pH w at hg
  rw [hp] at hg
  rw [hR, hg, add_sub_cancel_right]

set_option maxHeartbeats 1400000 in
-- The natural-boundary term vanishes for impermeable velocity tests.
/-- For impermeable tests the split mass correction is the velocity-space
$L^2$ projection of the physical weak pressure gradient. -/
theorem fractionalStepMassCorrection_projectedGradient
    (T : BD.TraceFamily) (φ : Basis n ℝ X) (ψ : Basis m ℝ P) (p : m → ℝ)
    (pH : SobolevEuclidean d 1 2 Ω) (hp : weakDeriv pH 0 = (ψ.equivFun.symm p : StokesPressure Ω))
    (hN : ∀ w : X, pressureGradientNormalTrace T univ w = 0) (w : X) :
    let Q := unsteadyVelocityMass Ω φ
    let B := (stokesMatrixForms Ω φ ψ 0).divergence
    let z := Q⁻¹ *ᵥ (Bᵀ *ᵥ p)
    unsteadyVelocityMassForm Ω (φ.equivFun.symm z) w = pressureGradientForm Ω pH w := by
  have hD (w : X) : pressureGradientNormalTrace T (∅ : Set (FlowSpace d))ᶜ w = 0 :=
    Eq.mpr (congrArg (fun Γ : Set (FlowSpace d) => pressureGradientNormalTrace T Γ w = 0)
      (compl_empty : (∅ : Set (FlowSpace d))ᶜ = univ)) (hN w)
  simpa only [pressureGradientBoundaryForm_apply, setIntegral_empty, sub_zero] using
    (fractionalStepMassCorrection_pairing T MeasurableSet.empty φ ψ p pH hp hD w)

end

end ElmanSilvesterWathen.Chapter09
