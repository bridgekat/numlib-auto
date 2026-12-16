/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.SparseIntegerMargin
import Numlib.Analysis.Matrix.PseudoinverseBounds

/-!
# Ye, Section 5.3.2: Sparse width bounds for the Moore–Penrose inverse

For integer matrices, the entries of an inverse and the norm of the Moore–Penrose inverse are
bounded by powers of two whose exponents are the total binary width of the nonzero entries. These
bounds serve the integer-data part of Theorem 5.10 of [ye1997interior].

## Main results

* `Ye.inverse_integer_entry_le_sparseWidth`: the bound on the entries of an inverse.
* `Ye.pinv_integer_norm_le_sparseWidth`: the bound on the norm of the Moore–Penrose inverse.
-/

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Ye

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]

private theorem one_le_abs_realDet_of_integer (A : Matrix k k ℤ)
    (h : (A.map (Int.castRingHom ℝ)).det ≠ 0) :
    1 ≤ |(A.map (Int.castRingHom ℝ)).det| := by
  have he : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  rw [he] at h ⊢
  have hz : A.det ≠ 0 := by exact_mod_cast h
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)

private theorem updateUnitRow_width (A : Matrix k k ℤ) (i j : k) :
    (∑ r, ∑ c, sparseIntegerWidth ((A.updateRow j (Pi.single i 1)) r c)) ≤
      (∑ r, ∑ c, sparseIntegerWidth (A r c)) + 1 := by
  let v : k → ℤ := Pi.single i 1
  have hs : ∑ c, sparseIntegerWidth (v c) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro c _ hc
      simp [v, Pi.single_eq_of_ne hc]
    · simp
  have hw (r : k) :
      (∑ c, sparseIntegerWidth ((A.updateRow j v) r c)) ≤
        (∑ c, sparseIntegerWidth (A r c)) + if r = j then 1 else 0 := by
    by_cases hr : r = j
    · subst r
      rw [Matrix.updateRow_self, hs, ite_eq_left rfl]
      omega
    · rw [Matrix.updateRow_ne hr, ite_eq_right hr, add_zero]
  refine (Finset.sum_le_sum fun r _ ↦ hw r).trans_eq ?_
  rw [Finset.sum_add_distrib]
  simp

/-- Each inverse entry of a nonsingular integer matrix is bounded by
a power of two whose exponent is one plus the nonzero entry width. -/
theorem inverse_integer_entry_le_sparseWidth (A : Matrix k k ℤ)
    (h : (A.map (Int.castRingHom ℝ)).det ≠ 0) (i j : k) :
    |(A.map (Int.castRingHom ℝ))⁻¹ i j| ≤
      2 ^ ((∑ r, ∑ c, sparseIntegerWidth (A r c)) + 1) := by
  let R := A.map (Int.castRingHom ℝ)
  let U := A.updateRow j (Pi.single i 1)
  have hU : U.map (Int.castRingHom ℝ) = R.updateRow j (Pi.single i 1) := by
    rw [show U = A.updateRow j (Pi.single i 1) from rfl, Matrix.map_updateRow]
    congr 1
    funext t
    by_cases ht : t = i <;> simp [ht]
  have ha : |R.adjugate i j| ≤ 2 ^ ((∑ r, ∑ c, sparseIntegerWidth (A r c)) + 1) := by
    rw [Matrix.adjugate_apply, ← hU]
    have hnum := abs_det_le_pow_sum_sparseIntegerWidth U
      (Function.Embedding.refl k) (Function.Embedding.refl k)
    have hnum' : |(U.map (Int.castRingHom ℝ)).det| ≤
        (2 : ℝ) ^ (∑ r, ∑ c, sparseIntegerWidth (U r c)) := by simpa only
      [Function.Embedding.coe_refl, submatrix_id_id] using hnum
    exact hnum'.trans (pow_le_pow_right₀ (by norm_num) (updateUnitRow_width A i j))
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr h
  have hv : R⁻¹ i j = R.det⁻¹ * R.adjugate i j := by
    rw [Matrix.nonsing_inv_apply _ hunit]
    change (↑hunit.unit⁻¹ : ℝ) * R.adjugate i j = _
    rw [Units.val_inv_eq_inv_val, hunit.unit_spec]
  change |R⁻¹ i j| ≤ _
  rw [hv, abs_mul, abs_inv]
  have hd : |R.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_abs_realDet_of_integer A h)
  calc
    _ ≤ 1 * |R.adjugate i j| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ ≤ _ := by simpa using ha

/-- The Euclidean pseudoinverse norm of a real-cast integer matrix is
bounded by its rank times the sparse inverse-minor bound. -/
theorem pinv_integer_norm_le_sparseWidth [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℤ) :
    let R := A.map (Int.castRingHom ℝ)
    ‖R.pinv‖ ≤ (R.rank : ℝ) * 2 ^ ((∑ i, ∑ j, sparseIntegerWidth (A i j)) + 1) := by
  classical
  let R := A.map (Int.castRingHom ℝ)
  obtain ⟨r, c, hd⟩ := R.exists_det_submatrix_ne_zero
  let Z := A.submatrix r c
  let T := R.submatrix r c
  have he : Z.map (Int.castRingHom ℝ) = T := rfl
  have hwidth : (∑ i, ∑ j, sparseIntegerWidth (Z i j)) ≤
      ∑ i, ∑ j, sparseIntegerWidth (A i j) := by
    let e : Fin R.rank ↪ n := ⟨c, R.injective_of_det_submatrix_ne_zero_right hd⟩
    let f : Fin R.rank ↪ m := ⟨r, R.injective_of_det_submatrix_ne_zero_left hd⟩
    calc
      _ ≤ ∑ i : Fin R.rank, ∑ j : n, sparseIntegerWidth (A (f i) j) := by
        apply Finset.sum_le_sum
        intro i _
        change (∑ j : Fin R.rank, sparseIntegerWidth (A (f i) (e j))) ≤ _
        rw [← Finset.sum_map (f := fun j ↦ sparseIntegerWidth (A (f i) j))]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := by
        rw [← Finset.sum_map (f := fun i ↦ ∑ j, sparseIntegerWidth (A i j))]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hentry (i j : Fin R.rank) :
      ‖T⁻¹ i j‖ ≤ (2 : ℝ) ^ ((∑ i, ∑ j, sparseIntegerWidth (A i j)) + 1) := by
    rw [Real.norm_eq_abs, ← he]
    refine (inverse_integer_entry_le_sparseWidth Z (he.symm ▸ hd) i j).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hwidth 1)
  refine (R.norm_pinv_le_norm_inv_maximalMinor hd).trans ?_
  have hM := l2_opNorm_le_sqrt_card_mul_of_forall_norm_le T⁻¹ (by positivity) hentry
  rw [lpOpNorm_two, Fintype.card_fin, ← pow_two,
    Real.sqrt_sq (by positivity : 0 ≤ (R.rank : ℝ))] at hM
  exact hM

end Ye
