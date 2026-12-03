/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.PrincipalSchur
import Numlib.Optimization.FischerBurmeister.Estimates

/-!
# Extended strong stability for Fischer–Burmeister KKT matrices
-/

open Matrix Numlib.Optimization

namespace Complementarity.KKT

variable {κ ι n e : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The mandatory coordinates and the selected complementarity coordinates. -/
def indexSet (κ : Type*) [Fintype κ] (S : Finset ι) : Finset (κ ⊕ ι) :=
  Finset.univ.disjSum S

omit [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
@[simp] private theorem inl_mem_indexSet (S : Finset ι) (i : κ) :
    Sum.inl i ∈ indexSet κ S := by simp [indexSet]

omit [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
@[simp] private theorem inr_mem_indexSet (S : Finset ι) (i : ι) :
    Sum.inr i ∈ indexSet κ S ↔ i ∈ S := by simp [indexSet]

/-- Determinant retaining every mandatory coordinate and just the chosen inequalities. -/
noncomputable def selectedDet (M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) (S : Finset ι) : ℝ :=
  (M.submatrix (Subtype.val : indexSet κ S → κ ⊕ ι) Subtype.val).det

/-- Extended strong stability compares all determinants for biactive choices
against the determinant with no biactive rows. The remaining pairs have
compatible signs, allowing a zero determinant when residual rows are included. -/
def HasExtendedStrongStability (M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) (P Z R : Finset ι) : Prop :=
  (∀ J ⊆ Z, 0 < selectedDet M P * selectedDet M (P ∪ J)) ∧
    ∀ J ⊆ Z ∪ R, ∀ J' ⊆ Z ∪ R, 0 ≤ selectedDet M (P ∪ J) * selectedDet M (P ∪ J')

/-- The bordered Lagrangian Jacobian before the complementarity rows are weighted. -/
def saddleMatrix (Q : Matrix n n ℝ) (B : Matrix e n ℝ) (C : Matrix ι n ℝ) :
    Matrix ((n ⊕ e) ⊕ ι) ((n ⊕ e) ⊕ ι) ℝ :=
  Matrix.of fun r s =>
    match r, s with
    | .inl (.inl i), .inl (.inl j) => Q i j
    | .inl (.inl i), .inl (.inr j) => B j i
    | .inl (.inl i), .inr j => C j i
    | .inl (.inr i), .inl (.inl j) => -B i j
    | .inr i, .inl (.inl j) => -C i j
    | _, _ => 0

/-- Binding inequalities with a positive multiplier. -/
noncomputable def positive (g l : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => g i = 0 ∧ 0 < l i

/-- Binding inequalities with a zero multiplier. -/
noncomputable def biactive (g l : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => g i = 0 ∧ l i = 0

/-- Strictly slack inequalities with a zero multiplier. -/
noncomputable def inactive (g l : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => g i < 0 ∧ l i = 0

/-- Inequalities whose slack and multiplier fail the scalar complementarity condition. -/
noncomputable def residual (g l : ι → ℝ) : Finset ι :=
  Finset.univ \ (positive g l ∪ biactive g l ∪ inactive g l)

/-- The Fischer–Burmeister weighted rows. Each pair lists the multiplier
coefficient first and the slack coefficient second. -/
noncomputable def rowModel (M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) (w : ι → ℝ × ℝ) :
    Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
  diagonal (Sum.elim (fun _ => 1) (fun _ => -1)) *
    (diagonal (Sum.elim (fun _ => 0) (fun i => -(w i).1)) +
      diagonal (Sum.elim (fun _ => 1) (fun i => -(w i).2)) * M)

private theorem unit_weightedRows_of_signs {M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ}
    {P Z R : Finset ι} (hM : HasExtendedStrongStability M P Z R)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hP : ∀ i ∈ P, a i = 0)
    (hZero : ∀ i, a i = 0 → i ∈ P ∪ Z)
    (hB : ∀ i, 0 < b i → i ∈ P ∪ (Z ∪ R))
    (hrow : ∀ i, 0 < a i ∨ 0 < b i) :
    IsUnit (diagonal (Sum.elim (fun _ => 0) a) +
      diagonal (Sum.elim (fun _ => 1) b) * M) := by
  classical
  let aa : κ ⊕ ι → ℝ := Sum.elim (fun _ => 0) a
  let bb : κ ⊕ ι → ℝ := Sum.elim (fun _ => 1) b
  have hsign (s : Finset (κ ⊕ ι)) (hbS : ∀ j ∈ s, 0 < bb j)
      (haS : ∀ j ∉ s, 0 < aa j) :
      0 ≤ selectedDet M P * (M.submatrix (Subtype.val : s → κ ⊕ ι) Subtype.val).det := by
    let T : Finset ι := Finset.univ.filter fun i => Sum.inr i ∈ s
    let J := T \ P
    have hPsub : P ⊆ T := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      have h := haS (Sum.inr i) hn
      change 0 < a i at h
      rw [hP i hi] at h
      exact (lt_irrefl _ h)
    have hJ : J ⊆ Z ∪ R := by
      intro i hi
      obtain ⟨ht, hp⟩ := Finset.mem_sdiff.mp hi
      have hbpos : 0 < b i := hbS (Sum.inr i) ((Finset.mem_filter.mp ht).2)
      exact (Finset.mem_union.mp (hB i hbpos)).resolve_left hp
    have hTJ : P ∪ J = T := Finset.union_sdiff_of_subset hPsub
    have hs : s = indexSet κ T := by
      ext j
      rcases j with i | i
      · have h : Sum.inl i ∈ s := by
          by_contra hi
          exact (lt_irrefl (0 : ℝ)) (haS _ hi)
        simp [h]
      · simp [T]
    rw [hs]
    change 0 ≤ selectedDet M P * selectedDet M T
    rw [← hTJ]
    simpa only [Finset.union_empty] using
      hM.2 ∅ (Finset.empty_subset _) J hJ
  apply isUnit_diagonal_add_diagonal_mul_of_principalSigns _ aa bb (indexSet κ P)
    (fun j => by cases j with | inl i => exact le_rfl | inr i => exact ha i)
    (fun j => by cases j with | inl i => exact zero_le_one | inr i => exact hb i) hsign
  let T : Finset ι := Finset.univ.filter fun i => a i = 0
  let J := T \ P
  have hPsub : P ⊆ T := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP i hi⟩
  have hJ : J ⊆ Z := by
    intro i hi
    obtain ⟨ht, hp⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp (hZero i ((Finset.mem_filter.mp ht).2))).resolve_left hp
  refine ⟨indexSet κ T, ?_, ?_, ?_⟩
  · rintro (i | i) hi
    · exact zero_lt_one
    · have h := (Finset.mem_filter.mp ((inr_mem_indexSet T i).mp hi)).2
      exact (hrow i).resolve_left (by simp [h])
  · rintro (i | i) hi
    · exact (hi (inl_mem_indexSet T i)).elim
    · have hn : a i ≠ 0 := by
        intro he
        exact hi ((inr_mem_indexSet T i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
      exact lt_of_le_of_ne (ha i) hn.symm
  · change 0 < selectedDet M P * selectedDet M T
    rw [← Finset.union_sdiff_of_subset hPsub]
    exact hM.1 J hJ

private theorem fst_zero_mem {g l : ι → ℝ} {w : ι → ℝ × ℝ}
    (hw : ∀ i, IsFischerBurmeisterWeights (l i, -g i) (w i)) {i : ι} (hi : (w i).1 = 0) :
    i ∈ positive g l ∪ biactive g l := by
  classical
  have hd := (hw i).1
  rw [hi, zero_add, one_pow] at hd
  have h₂ : (w i).2 + 1 = 0 := by nlinarith only [hd, sq_nonneg ((w i).2 + 1)]
  have hlambda := congrArg Prod.fst (hw i).radius_smul
  have hg := congrArg Prod.snd (hw i).radius_smul
  change fischerBurmeisterRadius (l i, -g i) * ((w i).1 + 1) = l i at hlambda
  change fischerBurmeisterRadius (l i, -g i) * ((w i).2 + 1) = -g i at hg
  rw [hi, zero_add, mul_one] at hlambda
  rw [h₂, mul_zero] at hg
  have hg₀ : g i = 0 := by linarith only [hg]
  have hlambda₀ : 0 ≤ l i := hlambda ▸ fischerBurmeisterRadius_nonneg _
  rcases lt_or_eq_of_le hlambda₀ with hp | hz
  · exact Finset.mem_union_left _ (by simp [positive, hg₀, hp])
  · exact Finset.mem_union_right _ (by simp [biactive, hg₀, hz.symm])

omit [DecidableEq ι] in
private theorem fst_zero_of_positive {g l : ι → ℝ} {w : ι → ℝ × ℝ}
    (hw : ∀ i, IsFischerBurmeisterWeights (l i, -g i) (w i)) {i : ι}
    (hi : i ∈ positive g l) : (w i).1 = 0 := by
  classical
  obtain ⟨hg, hl⟩ : g i = 0 ∧ 0 < l i := by simpa [positive] using hi
  have hn : (l i, -g i) ≠ (0 : ℝ × ℝ) := by simp [hg, hl.ne']
  rw [(hw i).2 hn]
  norm_num [fischerBurmeisterWeights, fischerBurmeisterRadius, hg, Real.sqrt_sq hl.le, hl.ne']

omit [DecidableEq ι] in
private theorem snd_zero_of_inactive {g l : ι → ℝ} {w : ι → ℝ × ℝ}
    (hw : ∀ i, IsFischerBurmeisterWeights (l i, -g i) (w i)) {i : ι}
    (hi : i ∈ inactive g l) : (w i).2 = 0 := by
  classical
  obtain ⟨hg, hl⟩ : g i < 0 ∧ l i = 0 := by simpa [inactive] using hi
  have hn : (l i, -g i) ≠ (0 : ℝ × ℝ) := by simp [hl, hg.ne]
  rw [(hw i).2 hn]
  have he : √(g i ^ 2) = -g i := by
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hg]
  simp [fischerBurmeisterWeights, fischerBurmeisterRadius, hl, he, hg.ne]

/-- Extended strong stability makes every admissible Fischer–Burmeister KKT
row model nonsingular. -/
theorem isUnit_rowModel_of_extendedStrongStability
    {M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ} {g l : ι → ℝ} {w : ι → ℝ × ℝ}
    (hM : HasExtendedStrongStability M (positive g l) (biactive g l) (residual g l))
    (hw : ∀ i, IsFischerBurmeisterWeights (l i, -g i) (w i)) :
    IsUnit (rowModel M w) := by
  classical
  unfold rowModel
  apply IsUnit.mul
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [det_diagonal]
      apply isUnit_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      cases j <;> simp)
  · refine unit_weightedRows_of_signs hM
      (fun i => neg_nonneg.mpr (hw i).bounds.1)
      (fun i => neg_nonneg.mpr (hw i).bounds.2.1)
      (fun i h => neg_eq_zero.mpr (fst_zero_of_positive hw h))
      (fun i hi => fst_zero_mem hw (neg_eq_zero.mp hi)) ?_ ?_
    · intro i hi
      by_contra hn
      have hp : i ∉ positive g l := fun h => hn (Finset.mem_union_left _ h)
      have hz : i ∉ biactive g l := fun h =>
        hn (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hr : i ∉ residual g l := fun h =>
        hn (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      have hi' : i ∈ inactive g l := by simpa [residual, hp, hz] using hr
      rw [snd_zero_of_inactive hw hi', neg_zero] at hi
      exact (lt_irrefl _ hi)
    · intro i
      have hr := (hw i).1
      have ha := (hw i).bounds.1
      have hb := (hw i).bounds.2.1
      by_contra! h
      have ha' : (w i).1 = 0 := le_antisymm ha (by linarith only [h.1])
      have hb' : (w i).2 = 0 := le_antisymm hb (by linarith only [h.2])
      rw [ha', hb'] at hr
      norm_num at hr

end Complementarity.KKT
