/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepDiscreteProjection
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepWeakNeumann

/-!
# Elman, Silvester and Wathen, Chapter 9: Spatial stability of the mass correction for a conforming pressure

This module accompanies Chapter 9 of [elman2014finite]. A conforming pressure couples to velocities
by the physical mass pairing of its weak gradient.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter10 Matrix Module Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {BD : BoundaryData Ω}
local notation "U" => StokesVelocity Ω
local notation "H" => SobolevEuclidean d 1 2 Ω

/-- A conforming pressure couples to velocities by the physical mass pairing
of its weak gradient. -/
theorem fractionalStepWeakGradient_massPairing (q : H) (w : U) :
    pressureGradientForm Ω q w = ⟪fractionalStepWeakGradient Ω q, velocityToL2 Ω w⟫_ℝ := by
  rw [pressureGradientForm_apply, PiLp.inner_apply]
  rfl

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
variable {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}

/-- The velocity represented by the mass-inverse transpose-divergence correction. -/
def fractionalStepMassCorrection (φ : Basis n ℝ X) (ψ : Basis m ℝ Y) (p : m → ℝ) : X :=
  φ.equivFun.symm ((unsteadyVelocityMass Ω φ)⁻¹ *ᵥ
    ((stokesMatrixForms Ω φ ψ 0).divergenceᵀ *ᵥ p))

set_option maxHeartbeats 1800000 in
-- Use the orthogonality against the difference of discrete velocities.
/-- Every conforming $H^1$ pressure has a best mass correction on an
impermeable discrete velocity space. -/
theorem fractionalStepMassCorrection_bestApproxWeak
    (T : BD.TraceFamily) (φ : Basis n ℝ X) (ψ : Basis m ℝ Y) (p : m → ℝ)
    (q : H) (hp : weakDeriv q 0 = (ψ.equivFun.symm p : StokesPressure Ω))
    (hN : ∀ w : X, pressureGradientNormalTrace T univ w = 0) (w : X) :
    ‖fractionalStepWeakGradient Ω q - velocityToL2 Ω (fractionalStepMassCorrection φ ψ p)‖ ≤
      ‖fractionalStepWeakGradient Ω q - velocityToL2 Ω w‖ := by
  let z := fractionalStepMassCorrection φ ψ p
  let g := fractionalStepWeakGradient Ω q
  let I := velocityToL2 Ω
  have ho (r : X) : ⟪g - I z, I r⟫_ℝ = 0 := by
    have h := fractionalStepMassCorrection_projectedGradient T φ ψ p q hp hN r
    change unsteadyVelocityMassForm Ω z r = pressureGradientForm Ω q r at h
    rw [unsteadyVelocityMassForm_eq_pairing, velocityMassPairing,
      fractionalStepWeakGradient_massPairing] at h
    change ⟪I z, I r⟫_ℝ = ⟪g, I r⟫_ℝ at h
    rw [inner_sub_left, h, sub_self]
  have hz : I (↑(w - z) : U) = I w - I z := (I).map_sub _ _
  have hortho := ho (w - z)
  rw [hz] at hortho
  have hw : g - I w = (g - I z) - (I w - I z) := by abel
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖g - I z‖ ^ 2 ≤ ‖g - I w‖ ^ 2
  conv_rhs => rw [hw, norm_sub_sq_real, hortho, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

set_option maxHeartbeats 2400000 in
-- Apply the inverse bound only to the difference of two actual finite-element functions.
/-- An inverse inequality transfers an $L^2$ approximation of the pressure
gradient to a bound for the $H^1$ norm of the actual mass correction. -/
theorem fractionalStepMassCorrection_sobolev_le_of_approximant
    (T : BD.TraceFamily) (φ : Basis n ℝ X) (ψ : Basis m ℝ Y) (p : m → ℝ)
    (q : H) (hp : weakDeriv q 0 = (ψ.equivFun.symm p : StokesPressure Ω))
    (hN : ∀ w : X, pressureGradientNormalTrace T univ w = 0)
    {L : ℝ} (hL : 0 ≤ L) (hInv : ∀ w : X, ‖w‖ ≤ L * ‖velocityToL2 Ω w‖)
    (w : X) :
    ‖fractionalStepMassCorrection φ ψ p‖ ≤
      ‖w‖ + 2 * L * ‖fractionalStepWeakGradient Ω q - velocityToL2 Ω w‖ := by
  let z := fractionalStepMassCorrection φ ψ p
  let I := velocityToL2 Ω
  let g := fractionalStepWeakGradient Ω q
  have he : ‖g - I z‖ ≤ ‖g - I w‖ :=
    fractionalStepMassCorrection_bestApproxWeak T φ ψ p q hp hN w
  have hDiff : I (↑(z - w) : U) = I z - I w := I.map_sub _ _
  have hMass : ‖I (↑(z - w) : U)‖ ≤ 2 * ‖g - I w‖ := calc
    ‖I (↑(z - w) : U)‖ = ‖(I z - g) + (g - I w)‖ := by
      rw [hDiff]
      congr 1
      abel
    _ ≤ ‖I z - g‖ + ‖g - I w‖ := norm_add_le _ _
    _ ≤ ‖g - I w‖ + ‖g - I w‖ := add_le_add ((norm_sub_rev _ _).le.trans he) le_rfl
    _ = 2 * ‖g - I w‖ := (two_mul _).symm
  calc
    ‖z‖ = ‖w + (z - w)‖ := by rw [add_sub_cancel]
    _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ ‖w‖ + L * (2 * ‖g - I w‖) :=
      add_le_add le_rfl ((hInv (z - w)).trans (mul_le_mul_of_nonneg_left hMass hL))
    _ = _ := by rw [← mul_assoc, mul_comm L 2]

end

end ElmanSilvesterWathen.Chapter09
