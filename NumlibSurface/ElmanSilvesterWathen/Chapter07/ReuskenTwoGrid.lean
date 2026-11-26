/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Multigrid.AveragedSmoothing
import NumlibSurface.ElmanSilvesterWathen.Chapter07.ReuskenApproximation

/-! # Quantitative two-grid reduction for the horizontal modes -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

private theorem reuskenJacobi_residual_bound (n k : ℕ) {γ α b : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 < α) (hb : 0 < b) :
    let A := α • reuskenTridiagonal γ n + b • (1 : Matrix (Fin n) (Fin n) ℝ)
    let S := 1 - (1 / (2 * (α + b))) • A
    ‖A * S ^ k‖ ≤ 2 * (α + b) * (1 / Real.sqrt (k + 1)) := by
  intro A S
  let T := reuskenTridiagonal γ n
  let B := (α / (α + b)) • (1 - T)
  have hs : 0 < α + b := add_pos hα hb
  have hscale : 0 ≤ α / (α + b) := div_nonneg hα.le hs.le
  have hB : ‖B‖ ≤ 1 := by
    rw [show B = _ from rfl, norm_smul, Real.norm_of_nonneg hscale]
    have hq : α / (α + b) ≤ 1 := (div_le_one₀ hs).2 (le_add_of_nonneg_right hb.le)
    simpa only [one_mul] using
      mul_le_mul hq (reusken_offdiag_norm γ n hγ₀ hγ₁) (norm_nonneg _) zero_le_one
  have hc : (α + b) • (1 - B) = A := by
    change (α + b) • (1 - (α / (α + b)) • (1 - T)) = α • T + b • 1
    have h : (α + b) * (α / (α + b)) = α := by field_simp
    rw [smul_sub, smul_smul, h, smul_sub, add_smul]
    abel
  have hD : 1 - S = (1 / 2 : ℝ) • (1 - B) := by
    change 1 - (1 - (1 / (2 * (α + b))) • A) = _
    rw [sub_sub_cancel, ← hc, smul_smul]
    congr 1
    field_simp
  have hS : S = (1 / 2 : ℝ) • (1 + B) := by
    calc
      _ = 1 - (1 - S) := (sub_sub_cancel _ _).symm
      _ = _ := by rw [hD, smul_sub, smul_add]; module
  have hpow : ‖(1 - S) * S ^ k‖ ≤ 1 / Real.sqrt (k + 1) := by
    rw [hS]
    exact Multigrid.averagedMatrixContraction_residual_bound B hB k
  have hA : A = (2 * (α + b)) • (1 - S) := by
    rw [hD, smul_smul, show 2 * (α + b) * (1 / 2) = α + b by ring, hc]
  calc
    ‖A * S ^ k‖ = ‖(2 * (α + b)) • ((1 - S) * S ^ k)‖ := by
      rw [← Matrix.smul_mul, ← hA]
    _ ≤ _ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (α + b))]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem reusken_shift_product_le {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    (2 / α) * min 1 (2 * α / b) * (2 * (α + b)) ≤ 12 := by
  by_cases h : b ≤ 2 * α
  · calc
      _ ≤ (2 / α) * 1 * (2 * (α + b)) := by gcongr; exact min_le_left _ _
      _ = 4 * (α + b) / α := by field_simp; ring
      _ ≤ 12 := (div_le_iff₀ hα).2 (by linarith)
  · calc
      _ ≤ (2 / α) * (2 * α / b) * (2 * (α + b)) := by gcongr; exact min_le_right _ _
      _ = 8 * (α + b) / b := by field_simp; ring
      _ ≤ 12 := (div_le_iff₀ hb).2 (by linarith [le_of_not_ge h])

/-- For every positive modal shift, the actual semicoarsening two-grid
matrix with half-damped Jacobi presweeps has Euclidean operator norm at
most $12/sqrt{k+1}$. The estimate is independent of the grid dimension,
the normalized advection weight, and the ratio between the shift and
horizontal diffusion–convection scale. -/
theorem semicoarseningConvectionDiffusion_twoGrid_1d (n k : ℕ) {γ α b : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 < α) (hb : 0 < b) :
    let J := semicoarseningHorizontalInjection n
    let T := reuskenTridiagonal γ (2 * n + 1)
    let H := 2 • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) - T
    let R := (1 / 2 : ℝ) • (J * H)
    let P := H * Jᵀ
    let A := α • T + b • 1
    let Ac := α • (R * T * P) + b • 1
    let S := 1 - (1 / (2 * (α + b))) • A
    ‖(1 - P * Ac⁻¹ * R * A) * S ^ k‖ ≤ 12 / Real.sqrt (k + 1) := by
  intro J T H R P A Ac S
  let D := A⁻¹ - P * Ac⁻¹ * R
  obtain ⟨hu, _, hD⟩ := reusken_scaledMode_bound n hγ₀ hγ₁ hα hb
  change IsUnit A at hu
  change ‖D‖ ≤ _ at hD
  have hd : D * A = 1 - P * Ac⁻¹ * R * A := by
    rw [show D = _ from rfl, Matrix.sub_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu)]
  have hs : ‖A * S ^ k‖ ≤ 2 * (α + b) * (1 / Real.sqrt (k + 1)) :=
    reuskenJacobi_residual_bound (2 * n + 1) k hγ₀ hγ₁ hα hb
  have hh : 0 ≤ (2 / α) * min 1 (2 * α / b) := by positivity
  rw [← hd, Matrix.mul_assoc]
  calc
    _ ≤ ‖D‖ * ‖A * S ^ k‖ := l2_opNorm_mul _ _
    _ ≤ _ * (2 * (α + b) * (1 / Real.sqrt (k + 1))) :=
      mul_le_mul hD hs (norm_nonneg _) hh
    _ ≤ _ := by
      rw [← mul_assoc, show 12 / Real.sqrt (k + 1) = 12 * (1 / Real.sqrt (k + 1)) by ring]
      exact mul_le_mul_of_nonneg_right (reusken_shift_product_le hα hb) (by positivity)

end

end ElmanSilvesterWathen.Chapter07
