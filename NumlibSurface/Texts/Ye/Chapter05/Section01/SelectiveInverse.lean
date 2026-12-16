/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section03.LineSearch
import NumlibSurface.Texts.Ye.Chapter05.Section01

/-!
# Ye, Section 5.1: Exact inverse maintenance for selective diagonal scaling

Resetting one coordinate of the diagonal scale $D$ changes the normal matrix $AD^2A^T$ by a rank-one
matrix, so its inverse is updated by the Sherman–Morrison formula, as in Section 5.1 of
[ye1997interior]. This module defines the normal matrix of a scale and the cached update, and proves
that a list of updates produces the inverse of the new normal matrix.

## Main definitions

* `Ye.selectiveNormalMatrix`: the normal matrix $AD^2A^T$ of a retained scale.
* `Ye.selectiveNormalInverseUpdates`: one Sherman–Morrison update for each reset coordinate.

## Main results

* `Ye.selectiveNormalInverseUpdates_spec`: the updates reset exactly the listed coordinates, and the
  updated cache is the inverse of the new normal matrix.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The normal matrix associated with a retained diagonal scale. -/
def selectiveNormalMatrix (A : Matrix m n ℝ) (d : n → ℝ) : Matrix m m ℝ :=
  A * diagonal d * diagonal d * Aᵀ

omit [Fintype m] [DecidableEq m] in
/-- Changing one squared diagonal scale gives a rank-one change of the
normal matrix. -/
theorem selectiveNormalMatrix_update (A : Matrix m n ℝ) (d : n → ℝ) (i : n) (x : ℝ) :
    selectiveNormalMatrix A (Function.update d i x) =
      selectiveNormalMatrix A d + (x ^ 2 - d i ^ 2) • vecMulVec (Aᵀ i) (Aᵀ i) := by
  ext j k
  have hsum (e : n → ℝ) :
      selectiveNormalMatrix A e j k = ∑ l, A j l * e l ^ 2 * A k l := by
    unfold selectiveNormalMatrix
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsum, Matrix.add_apply, hsum, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  have he :
      (∑ l, A j l * (Function.update d i x l) ^ 2 * A k l) -
        ∑ l, A j l * d l ^ 2 * A k l =
        (x ^ 2 - d i ^ 2) * (Aᵀ i j * Aᵀ i k) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [Function.update_self, Matrix.transpose_apply]
      ring
    · intro l _ hl
      rw [Function.update_of_ne hl, sub_self]
  linarith only [he]

/-- Sherman–Morrison evaluation using just the cached inverse and one
column of the LP matrix. -/
noncomputable def selectiveNormalInverseUpdate (A : Matrix m n ℝ) (d : n → ℝ)
    (K : Matrix m m ℝ) (i : n) (x : ℝ) : Matrix m m ℝ :=
  let v := Aᵀ i
  let u := (x ^ 2 - d i ^ 2) • v
  K - (1 / (1 + v ⬝ᵥ (K *ᵥ u))) • vecMulVec (K *ᵥ u) (v ᵥ* K)

private theorem rankOne_inverse_denominator_ne_zero {G : Matrix m m ℝ}
    {u v : m → ℝ} (hG : IsUnit G) (hnew : IsUnit (G + vecMulVec u v)) :
    1 + v ⬝ᵥ (G⁻¹ *ᵥ u) ≠ 0 := by
  intro h
  let w := G⁻¹ *ᵥ u
  have hw : G *ᵥ w = u := Matrix.mulVec_nonsing_inv_mulVec hG _
  have hprod : (G + vecMulVec u v) *ᵥ w = 0 := by
    rw [Matrix.add_mulVec, hw, vecMulVec_mulVec, IsCentralScalar.op_smul_eq_smul]
    calc
      _ = (1 + v ⬝ᵥ w) • u := by rw [add_smul, one_smul]
      _ = 0 := by rw [show 1 + v ⬝ᵥ w = 0 from h, zero_smul]
  have he : w = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hnew
    rw [hprod, mulVec_zero]
  change 1 + v ⬝ᵥ w = 0 at h
  rw [he, dotProduct_zero, add_zero] at h
  exact one_ne_zero h

/-- The cached rank-one update is the inverse of the new normal matrix.
Positive retained scales ensure the denominator is nonzero for both
updates and downdates. -/
theorem selectiveNormalInverseUpdate_eq_inverse (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {d : n → ℝ} (hd : ∀ j, 0 < d j)
    (K : Matrix m m ℝ) (hK : K = (selectiveNormalMatrix P.A d)⁻¹)
    (i : n) {x : ℝ} (hx : 0 < x) :
    selectiveNormalInverseUpdate P.A d K i x =
      (selectiveNormalMatrix P.A (Function.update d i x))⁻¹ := by
  let G := selectiveNormalMatrix P.A d
  let v := P.Aᵀ i
  let u := (x ^ 2 - d i ^ 2) • v
  have hG : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_lpScaledGram_det_of_linearIndependent P hA hd)
  have hd' : ∀ j, 0 < Function.update d i x j := by
    intro j
    by_cases hj : j = i
    · subst j; simpa only [Function.update_self] using hx
    · simpa only [Function.update_of_ne hj] using hd j
  have hnew : IsUnit (selectiveNormalMatrix P.A (Function.update d i x)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_lpScaledGram_det_of_linearIndependent P hA hd')
  have he : selectiveNormalMatrix P.A (Function.update d i x) = G + vecMulVec u v := by
    rw [selectiveNormalMatrix_update]
    change G + (x ^ 2 - d i ^ 2) • vecMulVec v v = G + vecMulVec ((x ^ 2 - d i ^ 2) • v) v
    rw [smul_vecMulVec]
  rw [he] at hnew ⊢
  have hnonzero := rankOne_inverse_denominator_ne_zero hG hnew
  change K - (1 / (1 + v ⬝ᵥ (K *ᵥ u))) • vecMulVec (K *ᵥ u) (v ᵥ* K) =
    (G + vecMulVec u v)⁻¹
  rw [hK]
  exact (Matrix.inv_add_vecMulVec hG hnonzero).symm

/-- Apply exactly one cached inverse update for each listed coordinate,
replacing its current scale by the corresponding entry of $x$. -/
noncomputable def selectiveNormalInverseUpdates (A : Matrix m n ℝ) (x : n → ℝ) :
    List n → ((n → ℝ) × Matrix m m ℝ) → ((n → ℝ) × Matrix m m ℝ)
  | [], q => q
  | i :: rest, q =>
      selectiveNormalInverseUpdates A x rest
        (Function.update q.1 i (x i), selectiveNormalInverseUpdate A q.1 q.2 i (x i))

/-- The list of cache updates resets precisely its listed scales, and the
updated cache represents the resulting normal matrix. -/
theorem selectiveNormalInverseUpdates_spec (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {x : n → ℝ} (hx : ∀ i, 0 < x i) (J : List n)
    {d : n → ℝ} (hd : ∀ i, 0 < d i) {K : Matrix m m ℝ}
    (hK : K = (selectiveNormalMatrix P.A d)⁻¹) :
    let q := selectiveNormalInverseUpdates P.A x J (d, K)
    (∀ i, q.1 i = if i ∈ J then x i else d i) ∧
      q.2 = (selectiveNormalMatrix P.A q.1)⁻¹ := by
  induction J generalizing d K with
  | nil => exact ⟨by simp [selectiveNormalInverseUpdates], hK⟩
  | cons i J ih =>
    let d' := Function.update d i (x i)
    have hd' (j : n) : 0 < d' j := by
      by_cases hj : j = i
      · subst j; simpa only [d', Function.update_self] using hx i
      · simpa only [d', Function.update_of_ne hj] using hd j
    have hK' := selectiveNormalInverseUpdate_eq_inverse P hA hd K hK i (hx i)
    obtain ⟨he, hspec⟩ := ih (d := d') hd' hK'
    refine ⟨fun j ↦ ?_, hspec⟩
    change (selectiveNormalInverseUpdates P.A x J (d', _)).1 j =
      if j ∈ i :: J then x j else d j
    rw [he]
    by_cases hj : j ∈ J
    · simp only [hj, List.mem_cons, or_true, ite_true]
    · by_cases hij : j = i
      · subst j
        simp only [hj, ite_false, List.mem_cons, true_or, ite_true, d', Function.update_self]
      · simp only [hj, hij, List.mem_cons, false_or, ite_false, d',
          Function.update_of_ne hij]

end Ye
