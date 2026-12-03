/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.StrongCoherentOrientation
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Schur complements of signed active KKT matrices
-/

open Matrix Set
open scoped Matrix

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- The indices with a nonzero multiplier. -/
noncomputable def multiplierSupport (ell : M) : Finset ι :=
  Finset.univ.filter fun i => ell i ≠ 0

omit [DecidableEq ι] in
/-- Membership means that the multiplier coordinate is nonzero. -/
@[simp] theorem mem_multiplierSupport {ell : M} {i : ι} :
    i ∈ multiplierSupport ell ↔ ell i ≠ 0 := by
  classical
  simp [multiplierSupport]

private def extraRows (a : ι → E) (S J : Finset ι) : Matrix ↥(J \ S) (κ ⊕ S) ℝ :=
  Matrix.fromCols (fun i j => a i j) 0

/-- The Schur complement of the signed KKT matrix on the mandatory rows
inside the signed KKT matrix on the larger active block. -/
noncomputable def signedKKTComplement (B : Matrix κ κ ℝ) (a : ι → E) (S J : Finset ι) :
    Matrix ↥(J \ S) ↥(J \ S) ℝ :=
  let A := extraRows a S J
  A * (signedKKTMatrix (J := S) B a)⁻¹ * Aᵀ

omit [Fintype ι] in
/-- An entry of the Schur complement pairs the two selected extra rows
through the inverse of the mandatory signed KKT block. -/
theorem signedKKTComplement_apply (B : Matrix κ κ ℝ) (a : ι → E)
    (S J : Finset ι) (i j : ↥(J \ S)) :
    signedKKTComplement B a S J i j =
      ∑ k : κ ⊕ S, (∑ l : κ ⊕ S,
        Sum.elim (a i) 0 l * (signedKKTMatrix (J := S) B a)⁻¹ l k) * Sum.elim (a j) 0 k := by
  simp only [signedKKTComplement, Matrix.mul_apply, Matrix.transpose_apply, extraRows]
  rfl

private def splitRows {S J : Finset ι} (hSJ : S ⊆ J) :
    ((κ ⊕ S) ⊕ ↥(J \ S)) ≃ (κ ⊕ J) :=
  let eD : ↥(J \ S : Finset ι) ≃ ↥((J : Set ι) \ (S : Set ι)) :=
    Set.equivOfEq (by simp)
  (Equiv.sumAssoc κ S ↥(J \ S)).trans (Equiv.sumCongr (Equiv.refl κ)
    ((Equiv.sumCongr (Equiv.refl S) eD).trans (Equiv.Set.sumDiffSubset hSJ)))

omit [Fintype ι] in
/-- The signed determinant factors into the mandatory KKT determinant
and the determinant of its Schur complement on the extra rows. -/
theorem det_signedKKTMatrix_eq_mul_det_complement
    (B : Matrix κ κ ℝ) (a : ι → E) {S J : Finset ι} (hSJ : S ⊆ J)
    (hB : IsUnit (signedKKTMatrix (J := S) B a)) :
    (signedKKTMatrix (J := J) B a).det =
      (signedKKTMatrix (J := S) B a).det * (signedKKTComplement B a S J).det := by
  classical
  let T := signedKKTMatrix (J := S) B a
  let D := extraRows a S J
  let e := splitRows (κ := κ) hSJ
  have hblock : (signedKKTMatrix (J := J) B a).submatrix e e =
      Matrix.fromBlocks T Dᵀ (-D) 0 := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [e, splitRows, T, D, signedKKTMatrix, extraRows, Matrix.fromBlocks, Matrix.fromCols] <;>
      rfl
  rw [← det_submatrix_equiv_self e, hblock]
  let _ : Invertible T := hB.invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.neg_mul, zero_sub, neg_neg]
  rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
private theorem support_isSCOCBlock {I : Set ι} {a : ι → E} {f : E} {ell : M}
    (hell : ell ∈ inequalityMultiplierSet I a f)
    (hind : LinearIndependent ℝ (fun i : multiplierSupport ell => a i)) :
    isSCOCBlock I a f (multiplierSupport ell) ell := by
  refine ⟨?_, hind, hell, fun i hi => ?_⟩
  · intro i hi
    by_contra hn
    exact (mem_multiplierSupport.mp hi) (hell.2.1 i hn)
  · exact not_ne_iff.mp (fun h => hi (mem_multiplierSupport.mpr h))

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
private theorem support_subset_of_isSCOCBlock {I : Set ι} {a : ι → E} {f : E}
    {J : Finset ι} {ell : M} (h : isSCOCBlock I a f J ell) : multiplierSupport ell ⊆ J := by
  intro i hi
  by_contra hn
  exact (mem_multiplierSupport.mp hi) (h.2.2.2 i hn)

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
private theorem independent_support_of_isSCOCBlock {I : Set ι} {a : ι → E} {f : E}
    {J : Finset ι} {ell : M} (h : isSCOCBlock I a f J ell) :
    LinearIndependent ℝ (fun i : multiplierSupport ell => a i) :=
  h.2.1.comp (Set.inclusion (support_subset_of_isSCOCBlock h)) (Set.inclusion_injective _)

/-- Strong coherent orientation is equivalent to the common determinant
sign on independent multiplier supports and positive Schur determinants
for all independent blocks containing a support. -/
theorem hasStrongCoherentOrientation_iff_signedKKTComplement
    (I : Set ι) (a : ι → E) (f : E) (B : M → Matrix κ κ ℝ) :
    HasStrongCoherentOrientation I a f B ↔
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ell ∈ inequalityMultiplierSet I a f,
        LinearIndependent ℝ (fun i : multiplierSupport ell => a i) →
          0 < σ * (signedKKTMatrix (J := multiplierSupport ell) (B ell) a).det) ∧
      ∀ J ell, isSCOCBlock I a f J ell →
        0 < (signedKKTComplement (B ell) a (multiplierSupport ell) J).det := by
  have hfact (σ : ℝ) (J : Finset ι) (ell : M) (h : isSCOCBlock I a f J ell)
      (hd : 0 < σ * (signedKKTMatrix (J := multiplierSupport ell) (B ell) a).det) :
      σ * (signedKKTMatrix (J := J) (B ell) a).det =
        (σ * (signedKKTMatrix (J := multiplierSupport ell) (B ell) a).det) *
          (signedKKTComplement (B ell) a (multiplierSupport ell) J).det := by
    have hu : IsUnit (signedKKTMatrix (J := multiplierSupport ell) (B ell) a) :=
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (ne_of_gt hd)))
    rw [det_signedKKTMatrix_eq_mul_det_complement _ _ (support_subset_of_isSCOCBlock h) hu,
      mul_assoc]
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨⟨σ, hσ, fun ell hell hind => h _ ell (support_isSCOCBlock hell hind)⟩,
      fun J ell hj => ?_⟩
    have hd := h _ ell (support_isSCOCBlock hj.2.2.1 (independent_support_of_isSCOCBlock hj))
    have he := h J ell hj
    rw [hfact _ _ _ hj hd] at he
    exact pos_of_mul_pos_right he hd.le
  · rintro ⟨⟨σ, hσ, h⟩, hC⟩
    refine ⟨σ, hσ, fun J ell hj => ?_⟩
    have hd := h ell hj.2.2.1 (independent_support_of_isSCOCBlock hj)
    rw [hfact _ _ _ hj hd]
    exact mul_pos hd (hC J ell hj)

end Constrained
