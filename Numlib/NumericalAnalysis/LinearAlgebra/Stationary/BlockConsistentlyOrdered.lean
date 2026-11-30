/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.Block
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.ConsistentlyOrdered

/-!
# A block Gauss–Seidel spectral radius identity
-/

open Stationary
open scoped ENNReal

namespace Matrix

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β]
local notation "Mat" => Matrix ι ι ℂ

private theorem splitting_mem_spectrum_iff {A : Mat} (s : Splitting A) (z : ℂ) :
    z ∈ spectrum ℂ s.iterationOperator ↔ ¬ IsUnit (z • s.m - s.n) := by
  have hm : s.m * s.iterationOperator = s.n := by
    rw [s.iterationOperator_eq, Ring.mul_inverse_cancel_left _ _ s.isUnit]
  have h : s.m * (z • (1 : Mat) - s.iterationOperator) = z • s.m - s.n := by
    rw [mul_sub, mul_smul_comm, mul_one, hm]
  obtain ⟨m, hm⟩ := s.isUnit
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← h, ← hm, Units.isUnit_units_mul]

private theorem blockIteration_mem_spectrum_sq_iff
    (π : ι → β) (A : Mat) (hD : IsUnit (blockDiagPart π A)) (c : β → ℕ)
    (hL : ∀ i j, π j < π i → A i j ≠ 0 → c (π i) = c (π j) + 1)
    (hU : ∀ i j, π i < π j → A i j ≠ 0 → c (π j) = c (π i) + 1)
    {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 ∈ spectrum ℂ (blockGaussSeidelSplitting π A hD).iterationOperator ↔
      z ∈ spectrum ℂ (blockJacobiSplitting π A hD).iterationOperator := by
  let d (i : ι) := z ^ c (π i)
  have hd (i : ι) : d i ≠ 0 := pow_ne_zero _ hz
  let S : Matˣ :=
    { val := diagonal d
      inv := diagonal fun i => (d i)⁻¹
      val_inv := by simp [diagonal_mul_diagonal, hd, diagonal_one]
      inv_val := by simp [diagonal_mul_diagonal, hd, diagonal_one] }
  let D := blockDiagPart π A
  let L := blockStrictLower π A
  let U := blockStrictUpper π A
  have hP : z ^ 2 • (D + L) + U = z • ((S : Mat) * (z • D + (L + U)) * ((S⁻¹ : Matˣ) : Mat)) := by
    ext i j
    change (z ^ 2 • (D + L) + U) i j =
      (z • (diagonal d * (z • D + (L + U)) * diagonal (fun k => (d k)⁻¹))) i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul]
    rcases lt_trichotomy (π i) (π j) with hij | hij | hji
    · simp only [D, L, U, blockDiagPart_apply, blockStrictLower_apply, blockStrictUpper_apply,
        hij, ne_of_lt hij, not_lt_of_ge hij.le, ite_false, ite_true, zero_add, mul_zero]
      by_cases h : A i j = 0
      · simp [h]
      · simp only [d, hU i j hij h, pow_succ]
        field_simp [pow_ne_zero (c (π i)) hz]
    · simp only [D, L, U, blockDiagPart_apply, blockStrictLower_apply, blockStrictUpper_apply,
        hij, lt_irrefl, ite_true, ite_false, add_zero]
      have hdeq : d i = d j := congrArg (fun k => z ^ c k) hij
      rw [← hdeq]
      field_simp [hd i]
    · simp only [D, L, U, blockDiagPart_apply, blockStrictLower_apply, blockStrictUpper_apply,
        hji, ne_of_gt hji, not_lt_of_ge hji.le, ite_false, ite_true, zero_add, add_zero, mul_zero]
      by_cases h : A i j = 0
      · simp [h]
      · simp only [d, hL i j hji h, pow_succ]
        field_simp [pow_ne_zero (c (π j)) hz]
  rw [splitting_mem_spectrum_iff, splitting_mem_spectrum_iff, blockGaussSeidelSplitting_n,
    blockJacobiSplitting_n, sub_neg_eq_add, sub_neg_eq_add]
  change ¬ IsUnit (z ^ 2 • (D + L) + U) ↔ ¬ IsUnit (z • D + (L + U))
  rw [hP, ← Units.smul_mk0 hz, isUnit_smul_iff, Units.isUnit_mul_units, Units.isUnit_units_mul]

/-- For a line block ordering with nonzero off-diagonal blocks only
between consecutive lines, the Gauss–Seidel radius is the square of
the Jacobi radius. The labels may also describe a consistently ordered
permutation of the lines. -/
theorem blockGaussSeidel_spectralRadius_eq_sq_of_labelling
    (π : ι → β) (A : Mat) (hD : IsUnit (blockDiagPart π A)) (c : β → ℕ)
    (hL : ∀ i j, π j < π i → A i j ≠ 0 → c (π i) = c (π j) + 1)
    (hU : ∀ i j, π i < π j → A i j ≠ 0 → c (π j) = c (π i) + 1) :
    spectralRadius ℂ (blockGaussSeidelSplitting π A hD).iterationOperator =
      spectralRadius ℂ (blockJacobiSplitting π A hD).iterationOperator ^ 2 := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    ENNReal.iSup₂_pow_of_ne_zero _ two_ne_zero]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun l hl => ?_
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l (n := 2) (by norm_num)
      have hz : z ≠ 0 := fun h => hl0 (by simp [h])
      have hmem := (blockIteration_mem_spectrum_sq_iff π A hD c hL hU hz).mp hl
      exact le_iSup₂_of_le z hmem (by simp)
  · refine iSup₂_le fun z hzmem => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hmem := (blockIteration_mem_spectrum_sq_iff π A hD c hL hU hz).mpr hzmem
      exact le_iSup₂_of_le (z ^ 2) hmem (by simp)

end Matrix
