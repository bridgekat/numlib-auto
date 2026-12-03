/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ExtendedStrongStability
import Numlib.LinearAlgebra.Matrix.SaddlePoint
import Numlib.LinearAlgebra.Matrix.LeastSquares

/-!
# Extended strong stability from positive definiteness on the null space
-/

open Matrix Set

namespace Complementarity.KKT

variable {n e ι c : Type*} [Fintype n] [Fintype e] [Fintype ι] [Fintype c]
  [DecidableEq n] [DecidableEq e] [DecidableEq ι] [DecidableEq c]

/-- The equality gradients and the selected inequality gradients. -/
def constraintRows (B : Matrix e n ℝ) (C : Matrix ι n ℝ) (S : Finset ι) :
    Matrix (e ⊕ S) n ℝ :=
  Matrix.of fun i => i.elim (fun j => B j) (fun j => C j)

private def border (Q : Matrix n n ℝ) (A : Matrix c n ℝ) : Matrix (n ⊕ c) (n ⊕ c) ℝ :=
  fromBlocks Q Aᵀ (-A) 0

omit [Fintype ι] in
/-- Simultaneously permuting rows and columns expresses the retained KKT
determinant as the determinant of one bordered matrix. -/
theorem selectedDet_eq_bordered (Q : Matrix n n ℝ) (B : Matrix e n ℝ) (C : Matrix ι n ℝ)
    (S : Finset ι) :
    selectedDet (saddleMatrix Q B C) S = (border Q (constraintRows B C S)).det := by
  classical
  let f : n ⊕ (e ⊕ S) → (n ⊕ e) ⊕ ι :=
    Sum.elim (fun i => Sum.inl (Sum.inl i))
      (Sum.elim (fun j => Sum.inl (Sum.inr j)) (fun j => Sum.inr j))
  have hf : Function.Injective f := by
    rintro (i | j | j) (k | l | l) he
    all_goals
      simp only [f, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, Subtype.coe_inj] at he ⊢
    all_goals exact he
  let u (i : n ⊕ (e ⊕ S)) : indexSet (n ⊕ e) S := ⟨f i, by
    rcases i with i | i | i
    · simp [f, indexSet]
    · simp [f, indexSet]
    · simp [f, indexSet]⟩
  let p : n ⊕ (e ⊕ S) ≃ indexSet (n ⊕ e) S :=
    Equiv.ofBijective u ⟨fun _ _ he => hf (congrArg Subtype.val he), by
      intro i
      obtain ⟨(j | j) | j, hj⟩ := i
      · exact ⟨Sum.inl j, rfl⟩
      · exact ⟨Sum.inr (Sum.inl j), rfl⟩
      · have h : j ∈ S := by simpa [indexSet] using hj
        exact ⟨Sum.inr (Sum.inr ⟨j, h⟩), rfl⟩⟩
  unfold selectedDet
  rw [← det_submatrix_equiv_self p]
  congr 1
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;> rfl

omit [DecidableEq n] [DecidableEq c] in
private theorem dotProduct_self_positive {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  classical
  have he : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext fun i => h i)
  obtain ⟨i, hi⟩ := he
  apply Finset.sum_pos'
  · exact fun j _ => mul_self_nonneg (v j)
  · exact ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private theorem border_isUnit_of_kernel_positive {Q : Matrix n n ℝ} {A : Matrix c n ℝ}
    (hQ : ∀ v, A *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v))
    (hA : Function.Injective Aᵀ.mulVec) : IsUnit (border Q A) := by
  rw [isUnit_iff_mulVec_sumElim]
  intro v w hvw
  obtain ⟨h₁, h₂⟩ := (fromBlocks_mulVec_sumElim_eq_zero_iff Q Aᵀ (-A) 0 v w).mp hvw
  have hv : A *ᵥ v = 0 := by simpa only [neg_mulVec, zero_mulVec, add_zero, neg_eq_zero] using h₂
  have hs : v ⬝ᵥ (Q *ᵥ v) = 0 := by
    have he := congrArg (fun x => v ⬝ᵥ x) h₁
    rw [dotProduct_add, dotProduct_transpose_mulVec, hv, dotProduct_zero, add_zero,
      dotProduct_zero] at he
    exact he
  have hv₀ : v = 0 := by
    by_contra h
    exact (hQ v hv h).ne' hs
  refine ⟨hv₀, hA ?_⟩
  simpa [hv₀] using h₁

private theorem border_det_positive {Q : Matrix n n ℝ} {A : Matrix c n ℝ}
    (hQ : ∀ v, A *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v))
    (hA : LinearIndependent ℝ A.row) : 0 < (border Q A).det := by
  have hinj : Function.Injective Aᵀ.mulVec := Matrix.mulVec_injective_iff.mpr hA
  let M (t : ℝ) := (border ((1 - t) • Q + t • 1) A).det
  have hnonzero (t : ℝ) (ht : t ∈ Icc 0 1) : M t ≠ 0 := by
    have hu : IsUnit (border ((1 - t) • Q + t • 1) A) := by
      refine border_isUnit_of_kernel_positive ?_ hinj
      intro v hv hv₀
      rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h₁ := hQ v hv hv₀
      have h₂ := dotProduct_self_positive hv₀
      rcases lt_or_eq_of_le ht.1 with ht₀ | ht₀
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h₁.le) (mul_pos ht₀ h₂)
      · simpa only [← ht₀, sub_zero, one_mul, zero_mul, add_zero] using h₁
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hI : 0 < M 1 := by
    change 0 < (border ((1 - 1 : ℝ) • Q + (1 : ℝ) • 1) A).det
    simp only [sub_self, zero_smul, one_smul, zero_add, border]
    rw [Matrix.det_fromBlocks_one₁₁, zero_sub, Matrix.neg_mul, neg_neg]
    have h := Matrix.posDef_self_mul_conjTranspose_of_linearIndependent hA
    change (A * Aᴴ).PosDef at h
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos
  have hcont : Continuous M := by
    unfold M border
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    cases i <;> cases j <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> fun_prop
  by_contra! hn
  have hzero : M 0 ≤ 0 := by simpa [M] using hn
  obtain ⟨t, ht, ht₀⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn ⟨hzero, hI.le⟩
  exact hnonzero _ ht ht₀

private theorem border_det_nonneg {Q : Matrix n n ℝ} {A : Matrix c n ℝ}
    (hQ : ∀ v, A *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)) : 0 ≤ (border Q A).det := by
  by_cases hA : LinearIndependent ℝ A.row
  · exact (border_det_positive hQ hA).le
  · have hn : ¬ IsUnit (border Q A) := by
      intro hu
      have hi := (ranks_of_isUnit_fromBlocks_transpose_zero hu).1
      have ht : Aᵀ.rank = Fintype.card c := by rwa [rank_transpose]
      exact hA (mulVec_injective_iff.mp (mulVec_injective_iff_rank_eq_card.mpr ht))
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hn
    rw [hn]

omit [Fintype e] [Fintype ι] [DecidableEq n] [DecidableEq e] [DecidableEq ι] in
private theorem constraintRows_kernel_of_subset {B : Matrix e n ℝ} {C : Matrix ι n ℝ}
    {S T : Finset ι} (hST : S ⊆ T) {v : n → ℝ} (hT : constraintRows B C T *ᵥ v = 0) :
    constraintRows B C S *ᵥ v = 0 := by
  funext i
  rcases i with i | i
  · exact congrFun hT (Sum.inl i)
  · exact congrFun hT (Sum.inr ⟨i, hST i.property⟩)

omit [Fintype ι] in
/-- Linear independence of the fully active rows and positive definiteness on the
mandatory null space imply the Extended Strong Stability Condition. -/
theorem extendedStrongStability_of_nullspace_positive {Q : Matrix n n ℝ}
    {B : Matrix e n ℝ} {C : Matrix ι n ℝ} {P Z R : Finset ι}
    (hInd : LinearIndependent ℝ (constraintRows B C (P ∪ Z)).row)
    (hQ : ∀ v, constraintRows B C P *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)) :
    HasExtendedStrongStability (saddleMatrix Q B C) P Z R := by
  classical
  have hPos (J : Finset ι) (hJ : J ⊆ Z) : 0 < selectedDet (saddleMatrix Q B C) (P ∪ J) := by
    rw [selectedDet_eq_bordered]
    apply border_det_positive
    · exact fun v hv => hQ v (constraintRows_kernel_of_subset Finset.subset_union_left hv)
    · let f : e ⊕ (P ∪ J : Finset ι) → e ⊕ (P ∪ Z : Finset ι) :=
        Sum.map id fun i => ⟨i, Finset.union_subset_union_right hJ i.property⟩
      have hf : Function.Injective f := by
        rintro (i | i) (j | j) h₁
        all_goals
          simp only [f, Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
            Sum.inl_ne_inr, Sum.inr_ne_inl, Subtype.ext_iff] at h₁ ⊢
        all_goals exact h₁
      have he : (constraintRows B C (P ∪ J)).row =
          (constraintRows B C (P ∪ Z)).row ∘ f := by
        funext i
        cases i <;> rfl
      rw [he]
      exact hInd.comp f hf
  have hNonneg (J : Finset ι) : 0 ≤ selectedDet (saddleMatrix Q B C) (P ∪ J) := by
    rw [selectedDet_eq_bordered]
    exact border_det_nonneg
      (fun v hv => hQ v (constraintRows_kernel_of_subset Finset.subset_union_left hv))
  refine ⟨fun J hJ => mul_pos ?_ (hPos J hJ), fun J _ J' _ => mul_nonneg (hNonneg J) (hNonneg J')⟩
  simpa only [Finset.union_empty] using hPos ∅ (Finset.empty_subset Z)

end Complementarity.KKT
