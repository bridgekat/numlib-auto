/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.PrincipalSchurSigns

/-!
# Principal minors of an entire Schur complement
-/

namespace Matrix

variable {ι : Type*} [DecidableEq ι]

private theorem det_submatrix_principalSchur (M : Matrix ι ι ℝ) (P Z : Finset ι)
    (T : Finset Z) :
    ((M.principalSchur P Z).submatrix (Subtype.val : T → Z) Subtype.val).det =
      (M.principalSchur P (T.map ⟨Subtype.val, Subtype.val_injective⟩)).det := by
  let e : T ≃ T.map ⟨Subtype.val, Subtype.val_injective⟩ := Finset.equivMap
    (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := T)
  have he (i : T) : (e i : ι) = ((i : Z) : ι) := rfl
  have hmat : (M.principalSchur P Z).submatrix (Subtype.val : T → Z) Subtype.val =
      (M.principalSchur P (T.map ⟨Subtype.val, Subtype.val_injective⟩)).submatrix e e := by
    ext i j
    simp only [principalSchur, submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, he]
  rw [hmat, det_submatrix_equiv_self]

/-- A free principal block is nonsingular with a P Schur complement exactly
when every principal extension indexed by the second block has the same
strict determinant sign as the free block. -/
theorem isUnit_and_hasPositivePrincipalMinors_principalSchur_iff_det_products
    (M : Matrix ι ι ℝ) (P Z : Finset ι) (hPZ : Disjoint P Z) :
    let B : Matrix P P ℝ := M.submatrix Subtype.val Subtype.val
    (IsUnit B ∧ ∀ T : Finset Z,
      0 < ((M.principalSchur P Z).submatrix (Subtype.val : T → Z) Subtype.val).det) ↔
      ∀ J ⊆ Z, 0 < B.det *
        (M.submatrix (Subtype.val : (P ∪ J : Finset ι) → ι) Subtype.val).det := by
  classical
  dsimp only
  let B : Matrix P P ℝ := M.submatrix Subtype.val Subtype.val
  have hJ (J : Finset ι) (hJ : J ⊆ Z) : (P ∪ J) \ P = J := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun hi => ⟨Or.inr hi, fun hP => Finset.disjoint_left.mp hPZ hP (hJ hi)⟩⟩
  have hfactor (hB : IsUnit B) (J : Finset ι) (hJZ : J ⊆ Z) :
      0 < B.det * (M.submatrix (Subtype.val : (P ∪ J : Finset ι) → ι) Subtype.val).det ↔
        0 < (M.principalSchur P J).det := by
    rw [det_principal_eq_det_mul_det_principalSchur M P _ Finset.subset_union_left hB,
      hJ J hJZ, ← mul_assoc]
    have hpos : 0 < B.det * B.det :=
      mul_self_pos.mpr ((isUnit_iff_isUnit_det B).mp hB).ne_zero
    exact ⟨fun h => pos_of_mul_pos_right h hpos.le, mul_pos hpos⟩
  constructor
  · rintro ⟨hB, hP⟩ J hJZ
    apply (hfactor hB J hJZ).mpr
    let T : Finset Z := Finset.univ.filter fun i => (i : ι) ∈ J
    have hT : T.map ⟨Subtype.val, Subtype.val_injective⟩ = J := by
      ext i
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj, he⟩ => he ▸ hj, fun hi => ⟨⟨i, hJZ hi⟩, hi, rfl⟩⟩
    have h := hP T
    rwa [det_submatrix_principalSchur, hT] at h
  · intro h
    have hdet : B.det ≠ 0 := by
      have hp := h ∅ (Finset.empty_subset _)
      rw [Finset.union_empty] at hp
      exact left_ne_zero_of_mul hp.ne'
    have hB : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
    refine ⟨hB, fun T => ?_⟩
    rw [det_submatrix_principalSchur]
    exact (hfactor hB _ (fun i hi => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.property)).mp (h _ (fun i hi => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact j.property))

end Matrix
