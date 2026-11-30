/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.Block
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.RegularSplitting

/-!
# Coercive line blocks and regular block Gauss–Seidel splittings
-/

namespace Matrix

section Quadratic

variable {n β : Type*} [Fintype n] [DecidableEq n] [DecidableEq β]

/-- A real matrix with a positive quadratic form on every nonzero vector has
invertible principal diagonal blocks for every block partition. -/
theorem blockDiagPart_isUnit_of_positive_quadratic (p : n → β) (A : Matrix n n ℝ)
    (hA : ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) :
    IsUnit (blockDiagPart p A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hDv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  let w (j : n) := if p j = p i then v j else 0
  have hw : w ≠ 0 := by
    intro h
    have he := congrFun h i
    exact hi (by simpa only [w, ite_eq_left rfl, Pi.zero_apply] using he)
  have hzero : w ⬝ᵥ (A *ᵥ w) = 0 := by
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : p j = p i
    · have hAv : (A *ᵥ w) j = (blockDiagPart p A *ᵥ v) j := by
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : p k = p i
        · simp [w, hk, blockDiagPart_apply, hj]
        · have hki : p i ≠ p k := fun h => hk h.symm
          simp [w, hk, blockDiagPart_apply, hj, hki]
      rw [hAv, hDv, Pi.zero_apply, mul_zero]
    · simp [w, hj]
  exact (hA w hw).ne' hzero

end Quadratic

section Regular

variable {n β : Type*} [Fintype n] [DecidableEq n] [LinearOrder β]

omit [Fintype n] [DecidableEq n] in
/-- The forward line factor keeps exactly the diagonal and all earlier
lines of the assembled operator. -/
theorem blockLowerFactor_apply (p : n → β) (A : Matrix n n ℝ) (i j : n) :
    (blockDiagPart p A + blockStrictLower p A) i j =
      if p j ≤ p i then A i j else 0 := by
  rcases lt_trichotomy (p j) (p i) with h | h | h
  · simp [blockDiagPart_apply, blockStrictLower_apply, h, ne_of_gt h, h.le]
  · simp [blockDiagPart_apply, blockStrictLower_apply, h]
  · simp [blockDiagPart_apply, blockStrictLower_apply, ne_of_lt h, not_le_of_gt h,
      not_lt_of_ge h.le]

/-- Block Gauss–Seidel is a regular splitting of an M-matrix for every
linear ordering of the blocks. -/
theorem blockGaussSeidelSplitting_regular_of_isMMatrix {A : Matrix n n ℝ}
    (p : n → β) (hD : IsUnit (blockDiagPart p A)) (hA : A.IsMMatrix) :
    (blockGaussSeidelSplitting p A hD).IsRegular := by
  let M := blockDiagPart p A + blockStrictLower p A
  have hle : A ≤ₑ M := by
    intro i j
    rw [show M i j = _ from blockLowerFactor_apply p A i j]
    split_ifs with h
    · exact le_rfl
    · exact hA.isZMatrix i j (fun e => h (e ▸ le_rfl))
  have hZ : M.IsZMatrix := by
    intro i j hij
    rw [show M i j = _ from blockLowerFactor_apply p A i j]
    split_ifs
    · exact hA.isZMatrix i j hij
    · exact le_rfl
  have hM := hA.of_entrywiseLE hle hZ
  refine ⟨?_, ?_⟩
  · change (Ring.inverse M).EntrywiseNonneg
    rw [← nonsing_inv_eq_ringInverse]
    exact hM.inv_entrywiseNonneg
  · intro i j
    change 0 ≤ M i j - A i j
    exact sub_nonneg.mpr (hle i j)

/-- The spectral radius of the forward block iteration for an M-matrix is
strictly below one. -/
theorem blockGaussSeidelSplitting_complexSpectralRadius_lt_one_of_isMMatrix
    {A : Matrix n n ℝ} (p : n → β) (hD : IsUnit (blockDiagPart p A))
    (hA : A.IsMMatrix) :
    (blockGaussSeidelSplitting p A hD).iterationOperator.complexSpectralRadius < 1 :=
  (blockGaussSeidelSplitting_regular_of_isMMatrix p hD hA)
    |>.complexSpectralRadius_lt_one_of_isMMatrix hA

end Regular

end Matrix
