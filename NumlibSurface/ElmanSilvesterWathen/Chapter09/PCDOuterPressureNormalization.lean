/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterEnergyNorms
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-! # Viscous residual coordinates for PCD pressure transport -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {m : Type*} [Fintype m] [DecidableEq m]

local macro "energyNorm" ppSpace A:term:max ppSpace x:term:max : term =>
  `(√($x ⬝ᵥ ($A *ᵥ $x)))

set_option maxHeartbeats 2700000 in
-- Use one physical pressure mass in the inverse factor and in the residual scale.
/-- A mass-norm perturbation bound for the ordered pressure transport
gives the corresponding operator norm bound for the normalized inverse
PCD pressure block. -/
theorem pcdOuterNormalizedPressure_inv_sub_one_norm_le
    {Q Ap Fp : Matrix m m ℝ} (hQ : Q.PosDef) (hAp : IsUnit Ap) (hFp : IsUnit Fp)
    {ν k : ℝ} (hν : 0 < ν) (hk : 0 ≤ k)
    (hT : ∀ x, energyNorm Q ((Ap⁻¹ * Fp - ν • 1) *ᵥ x) ≤ k * energyNorm Q x) :
    let P₀ := ν⁻¹ • Q
    let P := pressureConvectionDiffusionPreconditioner Q Fp Ap
    ‖CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀ - 1‖ ≤ k / ν := by
  intro P₀ P
  let R := CFC.sqrt P₀
  let N := Ap⁻¹ * Fp - ν • 1
  have hP₀ := hQ.smul (inv_pos.mpr hν)
  have hR : IsUnit R := (pcdOuterSqrt_spec hP₀).1
  have hRd := (isUnit_iff_isUnit_det _).mp hR
  have hscalar : Q = ν • P₀ := by
    change Q = ν • (ν⁻¹ • Q)
    rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  have hi : (ν • P₀)⁻¹ = ν⁻¹ • P₀⁻¹ :=
    Matrix.inv_smul' P₀ (Units.mk0 ν hν.ne') ((isUnit_iff_isUnit_det _).mp hP₀.isUnit)
  have hR₂ : R⁻¹ * R⁻¹ = P₀⁻¹ := (pcdOuterInverseSqrt_spec hP₀).2.2.2
  have hQR : Q⁻¹ * R = ν⁻¹ • R⁻¹ := by
    rw [hscalar, hi, Matrix.smul_mul, ← hR₂, Matrix.mul_assoc,
      nonsing_inv_mul R hRd, Matrix.mul_one]
  have hp : P⁻¹ = Ap⁻¹ * Fp * Q⁻¹ :=
    pressureConvectionDiffusionPreconditioner_inv Q Fp Ap hQ.isUnit hFp hAp
  have hsplit : Ap⁻¹ * Fp = ν • 1 + N := by
    dsimp only [N]
    abel
  have ht : R * ((Ap⁻¹ * Fp) * R⁻¹) = ν • 1 + R * N * R⁻¹ := by
    rw [← Matrix.mul_assoc, hsplit, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_nonsing_inv R hRd]
  have hcor : R * P⁻¹ * R - 1 = ν⁻¹ • (R * N * R⁻¹) := by
    rw [hp, Matrix.mul_assoc, Matrix.mul_assoc (Ap⁻¹ * Fp), hQR, Matrix.mul_smul,
      Matrix.mul_smul, ht, smul_add, smul_smul,
      inv_mul_cancel₀ hν.ne', one_smul, add_sub_cancel_left]
  have hs : ‖R * N * R⁻¹‖ ≤ k := by
    apply pcdOuterNormalizedTransport_norm_le hP₀ N hk
    intro x
    rw [pcdOuterEnergyNorm_smul Q _ (inv_nonneg.mpr hν.le),
      pcdOuterEnergyNorm_smul Q x (inv_nonneg.mpr hν.le), mul_left_comm k]
    exact mul_le_mul_of_nonneg_left (hT x) (Real.sqrt_nonneg _)
  change ‖R * P⁻¹ * R - 1‖ ≤ _
  rw [hcor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν.le), div_eq_mul_inv, mul_comm _ ν⁻¹]
  exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hν.le)

end

end ElmanSilvesterWathen.Chapter09
