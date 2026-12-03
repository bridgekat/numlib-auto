/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Numlib.Analysis.Variational.Inequality.Complementarity.MixedPZero

/-!
# Column-monotone pairs

The determinant of the difference of the two matrices expands over the
column representatives. Column monotonicity makes this difference
nonsingular, so at least one representative has a nonsingular matrix.
-/

open Matrix
open scoped Matrix

namespace Complementarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The column representative takes columns of the first matrix on the
given set and columns of the second matrix elsewhere. -/
def columnRepresentative (A B : Matrix ι ι ℝ) (s : Finset ι) : Matrix ι ι ℝ :=
  fun i j ↦ if j ∈ s then A i j else B i j

/-- A column representative and its complement produce the same block
image when the two input coordinates are exchanged on the complementary set. -/
theorem mulVec_columnRepresentative_add (A B : Matrix ι ι ℝ) (s : Finset ι)
    (u v : ι → ℝ) :
    columnRepresentative A B s *ᵥ u + columnRepresentative B A s *ᵥ v =
      A *ᵥ s.piecewise u v + B *ᵥ s.piecewise v u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ s <;> simp [columnRepresentative, Finset.piecewise, hj, add_comm]

/-- Exchanging the two input coordinates preserves their total pairing. -/
theorem sum_piecewise_mul_piecewise (s : Finset ι) (u v : ι → ℝ) :
    (∑ j, s.piecewise u v j * s.piecewise v u j) = ∑ j, u j * v j := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj, mul_comm]

/-- A column-monotone pair admits a nonsingular column representative. -/
theorem exists_det_ne_zero_columnRepresentative {A B : Matrix ι ι ℝ}
    (h : IsColumnMonotonePair A.toLin' B.toLin') :
    ∃ s : Finset ι, (columnRepresentative A B s).det ≠ 0 := by
  have hdiff : (A - B).det ≠ 0 := by
    intro hz
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hk : A.toLin' v + B.toLin' (-v) = 0 := by
      rw [Matrix.sub_mulVec] at hv0
      simpa only [Matrix.toLin'_apply, Matrix.mulVec_neg, sub_eq_add_neg] using hv0
    have hsum := h v (-v) hk
    change 0 ≤ ∑ i, v i * (-v i) at hsum
    have hpos : 0 < ∑ i, v i ^ 2 := by
      apply Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra! hn
        exact hv (funext hn)
      exact ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
    simp_rw [mul_neg, ← pow_two, Finset.sum_neg_distrib, neg_nonneg] at hsum
    exact hpos.not_ge hsum
  by_contra! hall
  apply hdiff
  rw [← Matrix.det_transpose (A - B), Matrix.transpose_sub, sub_eq_add_neg]
  let D := Matrix.detRowAlternating (n := ι) (R := ℝ)
  change D ((fun j i ↦ A i j) + (fun j i ↦ -B i j)) = 0
  rw [D.map_add_univ]
  apply Finset.sum_eq_zero
  intro s _
  let q (j : ι) : ℝ := if j ∈ s then 1 else -1
  have he : Matrix.of (s.piecewise A.transpose (-B.transpose)) =
      diagonal q * (columnRepresentative A B s).transpose := by
    ext j i
    rw [Matrix.diagonal_mul]
    by_cases hj : j ∈ s <;> simp [columnRepresentative, Finset.piecewise, q, hj]
  change (Matrix.of (s.piecewise A.transpose (-B.transpose))).det = 0
  rw [he, Matrix.det_mul, Matrix.det_transpose, hall s, mul_zero]

/-- Eliminating the first block of a nonsingular representative preserves
the column-monotone condition exactly when the resulting square map
has nonnegative quadratic form. -/
theorem isColumnMonotonePair_iff_of_det_ne_zero {A B : Matrix ι ι ℝ}
    {s : Finset ι} (hdet : (columnRepresentative A B s).det ≠ 0) :
    IsColumnMonotonePair A.toLin' B.toLin' ↔
      ∀ v : ι → ℝ,
        0 ≤ ∑ i, ((-(columnRepresentative A B s)⁻¹ *
          columnRepresentative B A s) *ᵥ v) i * v i := by
  let E := columnRepresentative A B s
  let F := columnRepresentative B A s
  have hunit : IsUnit E.det := isUnit_iff_ne_zero.mpr hdet
  have hker (u v : ι → ℝ) (huv : E *ᵥ u + F *ᵥ v = 0) :
      u = (-E⁻¹ * F) *ᵥ v := by
    have he : E *ᵥ u = -(F *ᵥ v) := eq_neg_of_add_eq_zero_left huv
    calc
      u = (E⁻¹ * E) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = E⁻¹ *ᵥ (E *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (-E⁻¹ * F) *ᵥ v := by
        rw [he, Matrix.mulVec_neg, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have hpair (u v : ι → ℝ) : (∑ j, s.piecewise u v j * s.piecewise v u j) = ∑ j, u j * v j :=
    sum_piecewise_mul_piecewise _ _ _
  constructor
  · intro h v
    let u := (-E⁻¹ * F) *ᵥ v
    have hu : E *ᵥ u + F *ᵥ v = 0 := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul, Matrix.neg_mulVec, neg_add_cancel]
    have hsum : A.toLin' (s.piecewise u v) + B.toLin' (s.piecewise v u) = 0 := by
      simpa only [Matrix.toLin'_apply, ← mulVec_columnRepresentative_add] using hu
    have hh := h _ _ hsum
    rwa [hpair] at hh
  · intro h u v hsum
    let u' := s.piecewise u v
    let v' := s.piecewise v u
    have hswap : E *ᵥ u' + F *ᵥ v' = A *ᵥ u + B *ᵥ v := by
      rw [show E *ᵥ u' + F *ᵥ v' =
          A *ᵥ s.piecewise u' v' + B *ᵥ s.piecewise v' u' from
        mulVec_columnRepresentative_add A B s u' v']
      congr 2 <;> funext j <;> by_cases hj : j ∈ s <;>
        simp [u', v', Finset.piecewise, hj]
    have hsum' : E *ᵥ u' + F *ᵥ v' = 0 := by
      rw [hswap]
      simpa only [Matrix.toLin'_apply] using hsum
    have he := hker u' v' hsum'
    have hnon : 0 ≤ ∑ j, u' j * v' j := by rw [he]; exact h v'
    exact (hpair u v) ▸ hnon

/-- Column monotonicity is equivalent to the existence of a nonsingular
representative whose elimination matrix has nonnegative quadratic form. -/
theorem isColumnMonotonePair_iff_exists_nonneg_quadratic {A B : Matrix ι ι ℝ} :
    IsColumnMonotonePair A.toLin' B.toLin' ↔
      ∃ s : Finset ι, (columnRepresentative A B s).det ≠ 0 ∧
        ∀ v : ι → ℝ,
          0 ≤ ∑ i, ((-(columnRepresentative A B s)⁻¹ *
            columnRepresentative B A s) *ᵥ v) i * v i := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := exists_det_ne_zero_columnRepresentative h
    exact ⟨s, hs, (isColumnMonotonePair_iff_of_det_ne_zero hs).mp h⟩
  · rintro ⟨s, hs, h⟩
    exact (isColumnMonotonePair_iff_of_det_ne_zero hs).mpr h

end Complementarity
