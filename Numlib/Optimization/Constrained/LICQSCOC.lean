/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.SignedKKTSchur
import Numlib.LinearAlgebra.Matrix.PrincipalSchurSigns

/-!
# LICQ and the positive principal minors of a signed KKT Schur complement
-/

open Matrix Set
open scoped Matrix

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

omit [Fintype ι] in
/-- If the signed KKT matrix is nonsingular, its active constraint
gradient family is linearly independent. -/
theorem linearIndependent_of_isUnit_signedKKTMatrix {J : Finset ι} (B : Matrix κ κ ℝ)
    (a : ι → E) (hB : IsUnit (signedKKTMatrix (J := J) B a)) :
    LinearIndependent ℝ (fun i : J => a i) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  let w : κ ⊕ J → ℝ := Sum.elim 0 c
  have hw : signedKKTMatrix (J := J) B a *ᵥ w = 0 := by
    funext j
    cases j with
    | inl k =>
      have h := congrArg (fun v : E => v k) hc
      simpa [signedKKTMatrix, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.transpose, mul_comm] using h
    | inr j =>
      simp [signedKKTMatrix, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hzero : w = 0 := (mulVec_injective_iff_isUnit.mpr hB) (by simpa using hw)
  exact congrFun hzero (Sum.inr i)

omit [Fintype ι] in
private theorem determinant_signedKKTComplement_subset
    (B : Matrix κ κ ℝ) (a : ι → E) {S J A : Finset ι}
    (e : ↥(J \ S) → ↥(A \ S)) (he : ∀ i, (e i : ι) = i) :
    signedKKTComplement B a S J = (signedKKTComplement B a S A).submatrix e e := by
  ext i j
  simp only [signedKKTComplement_apply, Matrix.submatrix_apply, he]

omit [Fintype ι] in
/-- Restricting the extra KKT rows selects a principal submatrix of the
full Schur complement. All principal submatrices arise in this way. -/
theorem hasPositivePrincipalMinors_signedKKTComplement_iff
    (B : Matrix κ κ ℝ) (a : ι → E) {S A : Finset ι} (hSA : S ⊆ A) :
    (∀ T : Finset ↥(A \ S), 0 <
      ((signedKKTComplement B a S A).submatrix (Subtype.val : T → ↥(A \ S))
        Subtype.val).det) ↔
      ∀ J : Finset ι, S ⊆ J → J ⊆ A → 0 < (signedKKTComplement B a S J).det := by
  constructor
  · intro h J _ hJA
    let e : ↥(J \ S) → ↥(A \ S) :=
      fun i => ⟨i, Finset.mem_sdiff.mpr ⟨hJA (Finset.mem_sdiff.mp i.2).1,
        (Finset.mem_sdiff.mp i.2).2⟩⟩
    let T : Finset ↥(A \ S) := Finset.univ.image e
    let eT : ↥(J \ S) ≃ T := Equiv.ofBijective
      (fun i => ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun i j hij => Subtype.ext
          (congrArg (fun k : T => (k.1 : ι)) hij),
        fun k => by
          obtain ⟨i, _, h⟩ := Finset.mem_image.mp k.2
          exact ⟨i, Subtype.ext h⟩⟩
    rw [determinant_signedKKTComplement_subset B a e (fun _ => rfl)]
    have hdet := det_submatrix_equiv_self eT
      ((signedKKTComplement B a S A).submatrix (Subtype.val : T → ↥(A \ S)) Subtype.val)
    rw [show ((signedKKTComplement B a S A).submatrix e e).det = _ from hdet]
    exact h T
  · intro h T
    let J : Finset ι := S ∪ T.image (fun i => i.1)
    have hSA' : S ⊆ J := Finset.subset_union_left
    have hJA : J ⊆ A := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hSA hi
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_sdiff.mp j.2).1
    let e : T ≃ ↥(J \ S) := Equiv.ofBijective
      (fun i => ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩)), (Finset.mem_sdiff.mp i.1.2).2⟩⟩)
      ⟨fun i j hij => Subtype.ext (Subtype.ext (congrArg (fun u : ↥(J \ S) => (u : ι)) hij)),
        fun j => by
          obtain ⟨hj, hnot⟩ := Finset.mem_sdiff.mp j.2
          have hj' := (Finset.mem_union.mp hj).resolve_left hnot
          obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hj'
          exact ⟨⟨i, hi⟩, Subtype.ext h⟩⟩
    let k : ↥(J \ S) → ↥(A \ S) :=
      fun i => ⟨i, Finset.mem_sdiff.mpr ⟨hJA (Finset.mem_sdiff.mp i.2).1,
        (Finset.mem_sdiff.mp i.2).2⟩⟩
    have hd := det_submatrix_equiv_self e (signedKKTComplement B a S J)
    have heq : (signedKKTComplement B a S J).submatrix e e =
        (signedKKTComplement B a S A).submatrix (Subtype.val : T → ↥(A \ S)) Subtype.val := by
      rw [determinant_signedKKTComplement_subset B a k (fun _ => rfl)]
      rfl
    rw [heq] at hd
    rw [hd]
    exact h J hSA' hJA

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
/-- Independence of the active gradients makes the stationary inequality multiplier unique. -/
theorem eq_multiplier_of_linearIndependent {A : Finset ι} {a : ι → E} {f : E}
    {ell μ : M} (hell : ell ∈ inequalityMultiplierSet A a f)
    (hμ : μ ∈ inequalityMultiplierSet A a f)
    (hind : LinearIndependent ℝ (fun i : A => a i)) : μ = ell := by
  classical
  have hsum (z : M) (hz : z ∈ inequalityMultiplierSet A a f) :
      ∑ i : A, z i • a i = -f := by
    change (∑ i ∈ A.attach, z i • a i) = -f
    rw [Finset.sum_attach A (fun i => z i • a i)]
    have he : ∑ i ∈ A, z i • a i = ∑ i, z i • a i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [hz.2.1 i hi])
    rw [he]
    exact eq_neg_of_add_eq_zero_right hz.2.2
  have hzero : ∑ i : A, (μ i - ell i) • a i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hsum _ hμ, hsum _ hell, sub_self]
  ext i
  by_cases hi : i ∈ A
  · exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ hzero ⟨i, hi⟩)
  · exact (hμ.2.1 i hi).trans (hell.2.1 i hi).symm

/-- The support KKT block is nonsingular and its Schur complement on all
remaining active rows is a P-matrix if and only if LICQ and SCOC hold. -/
theorem isUnit_and_hasPositivePrincipalMinors_iff_licq_scoc (A : Finset ι) (a : ι → E)
    (f : E) (B : M → Matrix κ κ ℝ) (ell : M) (hell : ell ∈ inequalityMultiplierSet A a f) :
    let S := multiplierSupport ell
    let C := signedKKTComplement (B ell) a S A
    (IsUnit (signedKKTMatrix (J := S) (B ell) a) ∧ ∀ T : Finset ↥(A \ S), 0 <
      (C.submatrix (Subtype.val : T → ↥(A \ S)) Subtype.val).det) ↔
      LinearIndependent ℝ (fun i : A => a i) ∧ HasStrongCoherentOrientation A a f B := by
  classical
  let S := multiplierSupport ell
  let C := signedKKTComplement (B ell) a S A
  let D := signedKKTMatrix (J := S) (B ell) a
  have hSA : S ⊆ A := by
    intro i hi
    by_contra hn
    exact (mem_multiplierSupport.mp hi) (hell.2.1 i hn)
  dsimp only
  rw [hasPositivePrincipalMinors_signedKKTComplement_iff (B ell) a hSA]
  constructor
  · rintro ⟨hD, hC⟩
    have hA : IsUnit (signedKKTMatrix (J := A) (B ell) a) := by
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        det_signedKKTMatrix_eq_mul_det_complement _ _ hSA hD]
      exact mul_ne_zero (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hD))
        (ne_of_gt (hC _ hSA Finset.Subset.rfl))
    have hind := linearIndependent_of_isUnit_signedKKTMatrix _ _ hA
    have hdet : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hD)
    refine ⟨hind, ?_⟩
    let σ : ℝ := if 0 < D.det then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split <;> simp
    have hsign : 0 < σ * D.det := by
      dsimp only [σ]
      split
      · rwa [one_mul]
      · rename_i hn
        rw [neg_one_mul, neg_pos]
        exact lt_of_le_of_ne (le_of_not_gt hn) hdet
    refine ⟨σ, hσ, fun J μ hJ => ?_⟩
    have e := eq_multiplier_of_linearIndependent hell hJ.2.2.1 hind
    subst μ
    have hSJ : S ⊆ J := by
      intro i hi
      by_contra hn
      exact (mem_multiplierSupport.mp hi) (hJ.2.2.2 i hn)
    have hJA : J ⊆ A := hJ.1
    rw [det_signedKKTMatrix_eq_mul_det_complement _ _ hSJ hD, ← mul_assoc]
    exact mul_pos hsign (hC J hSJ hJA)
  · rintro ⟨hind, σ, hσ, hs⟩
    have hj (J : Finset ι) (hSJ : S ⊆ J) (hJA : J ⊆ A) :
        isSCOCBlock A a f J ell :=
      ⟨hJA, hind.comp (Set.inclusion hJA) (Set.inclusion_injective _), hell,
        fun i hi => not_ne_iff.mp (fun hn => hi (hSJ (mem_multiplierSupport.mpr hn)))⟩
    have hsign := hs S ell (hj S Finset.Subset.rfl hSA)
    have hD : IsUnit D := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (right_ne_zero_of_mul (ne_of_gt hsign)))
    refine ⟨hD, fun J hSJ hJA => ?_⟩
    have hJ := hs J ell (hj J hSJ hJA)
    rw [det_signedKKTMatrix_eq_mul_det_complement _ _ hSJ hD, ← mul_assoc] at hJ
    exact pos_of_mul_pos_right hJ hsign.le

end Constrained
