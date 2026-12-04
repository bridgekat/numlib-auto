/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.EndpointStability
import Numlib.LinearAlgebra.Matrix.PrincipalSchurMinors

/-!
# Schur complements of selected mixed complementarity rows
-/

open Matrix

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]

/-- The selected mixed determinants have a common strict sign exactly
when the free block is nonsingular and its Schur complement on the
biactive variables has positive principal minors. -/
theorem selectedDet_products_iff_principalSchur
    (A : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) (P Z : Finset ι) (hPZ : Disjoint P Z) :
    let G := indexSet κ P
    let W := Z.map Function.Embedding.inr
    (∀ J ⊆ Z, 0 < selectedDet A P * selectedDet A (P ∪ J)) ↔
      (IsUnit (A.submatrix (Subtype.val : G → κ ⊕ ι) (Subtype.val : G → κ ⊕ ι)) ∧
        ∀ T : Finset W,
          0 < ((A.principalSchur G W).submatrix (Subtype.val : T → W) Subtype.val).det) := by
  classical
  dsimp only
  let G := indexSet κ P
  let W := Z.map (Function.Embedding.inr : ι ↪ κ ⊕ ι)
  have hGW : Disjoint G W := by
    apply Finset.disjoint_left.mpr
    intro i hG hW
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hW
    exact Finset.disjoint_left.mp hPZ (by simpa [G, indexSet] using hG) hj
  have hSchur := isUnit_and_hasPositivePrincipalMinors_principalSchur_iff_det_products A G W hGW
  dsimp only at hSchur
  rw [hSchur]
  have hindex (J : Finset ι) :
      indexSet κ (P ∪ J) = G ∪ J.map Function.Embedding.inr := by
    ext i
    cases i <;> simp [G, indexSet]
  have hdet (J : Finset ι) :
      selectedDet A (P ∪ J) =
        (A.submatrix (Subtype.val : (G ∪ J.map Function.Embedding.inr : Finset (κ ⊕ ι)) → κ ⊕ ι)
          Subtype.val).det :=
    congrArg (fun S : Finset (κ ⊕ ι) =>
      (A.submatrix (Subtype.val : S → κ ⊕ ι) Subtype.val).det) (hindex J)
  constructor
  · intro H J hJW
    let I := J.preimage Sum.inr Sum.inr_injective.injOn
    have hI : I ⊆ Z := by
      intro i hi
      have hj : Sum.inr i ∈ W := hJW (Finset.mem_preimage.mp hi)
      simpa [W] using hj
    have he : I.map (Function.Embedding.inr : ι ↪ κ ⊕ ι) = J := by
      ext (i | i)
      · have hn : Sum.inl i ∉ J := fun hi => by simpa [W] using hJW hi
        simp [I, hn]
      · simp [I]
    change 0 < selectedDet A P *
      (A.submatrix (Subtype.val : (G ∪ J : Finset (κ ⊕ ι)) → κ ⊕ ι) Subtype.val).det
    have HH := H I hI
    rw [hdet] at HH
    exact (congrArg (fun T : Finset (κ ⊕ ι) => 0 < selectedDet A P *
      (A.submatrix (Subtype.val : (G ∪ T : Finset (κ ⊕ ι)) → κ ⊕ ι) Subtype.val).det)
        he) ▸ HH
  · intro H J hJ
    have hsub : J.map (Function.Embedding.inr : ι ↪ κ ⊕ ι) ⊆ W :=
      Finset.map_subset_map.mpr hJ
    rw [hdet]
    exact H _ hsub

end Complementarity.KKT
