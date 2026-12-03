/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ExtendedStrongStability
import Numlib.Optimization.FischerBurmeister.Clarke

/-!
# Endpoint Fischer–Burmeister matrices at complementary pairs
-/

open Matrix Numlib.Optimization Set

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The endpoint weights select the slack row for the specified indices. -/
noncomputable def vertexWeights (S : Finset ι) (i : ι) : ℝ × ℝ :=
  if i ∈ S then (0, -1) else (-1, 0)

private noncomputable def signMatrix : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

private theorem signMatrix_det_ne_zero : (signMatrix (κ := κ) (ι := ι)).det ≠ 0 := by
  unfold signMatrix
  rw [det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  rintro (j | j) _ <;> simp

private theorem rowModel_vertex_det (M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) (S : Finset ι) :
    (rowModel M (vertexWeights S)).det = (signMatrix (κ := κ) (ι := ι)).det * selectedDet M S := by
  classical
  let a : κ ⊕ ι → ℝ := Sum.elim (fun _ => 0) (fun i => -(vertexWeights S i).1)
  let b : κ ⊕ ι → ℝ := Sum.elim (fun _ => 1) (fun i => -(vertexWeights S i).2)
  have he : diagonal a + diagonal b * M =
      Matrix.of ((indexSet κ S).piecewise M.row (1 : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ).row) := by
    ext i j
    rw [Matrix.add_apply, diagonal_mul]
    cases i with
    | inl k => simp [a, b, indexSet, Finset.piecewise, diagonal_apply]
    | inr i =>
      by_cases hi : i ∈ S
      · simp [a, b, indexSet, vertexWeights, hi, Finset.piecewise, diagonal_apply]
      · simp [a, b, indexSet, vertexWeights, hi, Finset.piecewise, diagonal_apply, Matrix.one_apply]
  change (signMatrix * (diagonal a + diagonal b * M)).det = _
  rw [he, det_mul, det_piecewise_one_eq_submatrix_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem complementary_cases {g l : ι → ℝ}
    (h : ∀ i, fischerBurmeister (l i) (-g i) = 0) (i : ι) :
    (g i = 0 ∧ 0 < l i) ∨ (g i < 0 ∧ l i = 0) ∨ (g i = 0 ∧ l i = 0) := by
  obtain ⟨hl, hg, hmul⟩ := fischerBurmeister_eq_zero_iff.mp (h i)
  rcases lt_or_eq_of_le hl with hl' | hl'
  · have he := (mul_eq_zero.mp hmul).resolve_left hl'.ne'
    exact Or.inl ⟨by linarith only [he], hl'⟩
  · rcases lt_or_eq_of_le hg with hg' | hg'
    · exact Or.inr (Or.inl ⟨neg_pos.mp hg', hl'.symm⟩)
    · exact Or.inr (Or.inr ⟨by linarith only [hg'], hl'.symm⟩)

private theorem residual_eq_empty {g l : ι → ℝ}
    (h : ∀ i, fischerBurmeister (l i) (-g i) = 0) : residual g l = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i
  rcases complementary_cases h i with ⟨hg, hl⟩ | ⟨hg, hl⟩ | ⟨hg, hl⟩
  · simp [residual, positive, hg, hl]
  · simp [residual, inactive, hg, hl]
  · simp [residual, biactive, hg, hl]

/-- The vertex weights are admissible at complementary inputs when the selection
extends the positive multipliers by a subset of the biactive indices. -/
theorem vertexWeights_admissible {g l : ι → ℝ} (h : ∀ i, fischerBurmeister (l i) (-g i) = 0)
    (J : Finset ι) (hJ : J ⊆ biactive g l) (i : ι) :
    IsFischerBurmeisterWeights (l i, -g i) (vertexWeights (positive g l ∪ J) i) := by
  classical
  rcases complementary_cases h i with ⟨hg, hl⟩ | ⟨hg, hl⟩ | ⟨hg, hl⟩
  · have hm : i ∈ positive g l ∪ J :=
      Finset.mem_union_left _ (by simpa [positive] using And.intro hg hl)
    refine ⟨by norm_num [vertexWeights, hm], fun _ => ?_⟩
    simp [vertexWeights, hm, fischerBurmeisterWeights, fischerBurmeisterRadius, hg,
      Real.sqrt_sq hl.le, hl.ne']
  · have hng : g i ≠ 0 := hg.ne
    have hm : i ∉ positive g l ∪ J := by
      intro hi
      have hz : i ∉ biactive g l := by simp [biactive, hng]
      exact (Finset.mem_union.mp hi).elim
        (fun he => by simp [positive, hng, hl] at he) (fun he => hz (hJ he))
    refine ⟨by norm_num [vertexWeights, hm], fun _ => ?_⟩
    have he : √(g i ^ 2) = -g i := by rw [Real.sqrt_sq_eq_abs, abs_of_neg hg]
    simp [vertexWeights, hm, fischerBurmeisterWeights, fischerBurmeisterRadius, hl, he, hng]
  · by_cases hi : i ∈ positive g l ∪ J
    · exact ⟨by norm_num [vertexWeights, hi], fun h => (h (by simp [hg, hl])).elim⟩
    · exact ⟨by norm_num [vertexWeights, hi], fun h => (h (by simp [hg, hl])).elim⟩

private theorem admissible_weight_combination {p u v : ℝ × ℝ}
    (hu : IsFischerBurmeisterWeights p u) (hv : IsFischerBurmeisterWeights p v)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    IsFischerBurmeisterWeights p ((1 - t) • u + t • v) := by
  have h1t := sub_nonneg.mpr ht.2
  have hc := convex_clarkeJacobianWithin
    (fischerBurmeisterLinear_mem_clarkeJacobianWithin hu)
    (fischerBurmeisterLinear_mem_clarkeJacobianWithin hv) h1t ht.1 (by ring)
  obtain ⟨w, hw, he⟩ := clarkeJacobianWithin_fischerBurmeister_subset hc
  have h₁ := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) he
  have h₂ := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) he
  simp only [add_apply, smul_apply, fischerBurmeisterLinear_apply, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  have hEq : (1 - t) • u + t • v = w := Prod.ext h₁ h₂
  rwa [← hEq] at hw

private theorem continuous_det_interpolate (M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ)
    (u v : ι → ℝ × ℝ) :
    Continuous (fun t : ℝ => (rowModel M (fun i => (1 - t) • u i + t • v i)).det) := by
  unfold rowModel
  apply Continuous.matrix_det
  apply Continuous.matrix_mul continuous_const
  apply Continuous.add
  · apply continuous_matrix
    intro i j
    by_cases h : i = j
    · rw [h]
      cases j <;> simp only [diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr,
        Prod.fst_add, Prod.smul_fst, smul_eq_mul] <;> fun_prop
    · simp only [diagonal_apply_ne _ h]
      exact continuous_const
  · apply Continuous.matrix_mul _ continuous_const
    apply continuous_matrix
    intro i j
    by_cases h : i = j
    · rw [h]
      cases j <;> simp only [diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul] <;> fun_prop
    · simp only [diagonal_apply_ne _ h]
      exact continuous_const

private theorem product_pos_of_continuous_nonzero {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) : 0 < f 0 * f 1 := by
  rcases lt_or_gt_of_ne (hf 0 (by norm_num)) with h₀ | h₀
  · have h₁ : f 1 < 0 := by
      by_contra! hn
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h₀.le, hn⟩
      exact hf _ ht he
    exact mul_pos_of_neg_of_neg h₀ h₁
  · have h₁ : 0 < f 1 := by
      by_contra! hn
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn ⟨hn, h₀.le⟩
      exact hf _ ht he
    exact mul_pos h₀ h₁

/-- Compatible nonzero determinant signs among all vertex selections
imply extended strong stability at complementary inputs. -/
theorem extendedStrongStability_of_vertex_products
    {M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ} {g l : ι → ℝ}
    (h : ∀ i, fischerBurmeister (l i) (-g i) = 0)
    (hProd : ∀ J ⊆ biactive g l, ∀ J' ⊆ biactive g l,
      0 < (rowModel M (vertexWeights (positive g l ∪ J))).det *
        (rowModel M (vertexWeights (positive g l ∪ J'))).det) :
    HasExtendedStrongStability M (positive g l) (biactive g l) (residual g l) := by
  rw [residual_eq_empty h]
  have hsign (J J' : Finset ι) (hJ : J ⊆ biactive g l) (hJ' : J' ⊆ biactive g l) :
      0 < selectedDet M (positive g l ∪ J) * selectedDet M (positive g l ∪ J') := by
    have hprod := hProd J hJ J' hJ'
    rw [rowModel_vertex_det, rowModel_vertex_det] at hprod
    have hc : 0 ≤ (signMatrix (κ := κ) (ι := ι)).det ^ 2 := sq_nonneg _
    by_contra! hn
    have he := mul_nonpos_of_nonneg_of_nonpos hc hn
    nlinarith only [hprod, he]
  refine ⟨fun J hJ => ?_, fun J hJ J' hJ' =>
    (hsign J J' (by simpa only [Finset.union_empty] using hJ)
      (by simpa only [Finset.union_empty] using hJ')).le⟩
  simpa only [Finset.union_empty] using hsign ∅ J (Finset.empty_subset _) hJ

/-- At a complementary point, nonsingularity of the entire Fischer–Burmeister
row family implies the extended strong stability condition. Endpoint
determinants differ from the selected determinants by a common nonzero factor. -/
theorem extendedStrongStability_of_all_rowModels_isUnit
    {M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ} {g l : ι → ℝ}
    (h : ∀ i, fischerBurmeister (l i) (-g i) = 0)
    (hUnit : ∀ w : ι → ℝ × ℝ, (∀ i, IsFischerBurmeisterWeights (l i, -g i) (w i)) →
      IsUnit (rowModel M w)) :
    HasExtendedStrongStability M (positive g l) (biactive g l) (residual g l) := by
  refine extendedStrongStability_of_vertex_products h fun J hJ J' hJ' => ?_
  have hprod := product_pos_of_continuous_nonzero
    (continuous_det_interpolate M (vertexWeights (positive g l ∪ J))
      (vertexWeights (positive g l ∪ J')))
    (fun t ht => ((Matrix.isUnit_iff_isUnit_det _).mp
      (hUnit _ (fun i => admissible_weight_combination
        (vertexWeights_admissible h J hJ i) (vertexWeights_admissible h J' hJ' i) ht))).ne_zero)
  simpa only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] using hprod

end Complementarity.KKT
