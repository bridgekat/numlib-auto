/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.SingularValues
import NumlibSurface.Texts.Ye.Chapter09.Section03.ApproximateLinearization

/-!
# Ye, Section 9.3.3: Reordering the maximal feasible support

Coordinates with a surviving complementarity partner remain paired.
An unpaired survivor goes into the additional variable block, and
recovery reinserts zeros at the deleted positions.
-/

open Matrix

namespace Ye

variable {m n d : Type*}

/-- The original complementarity indices with two positive coordinates. -/
abbrev GlcpPhaseIPaired (p : GlcpPotentialPoint n d) :=
  {i : n // 0 < p.1 i ∧ 0 < p.2.1 i}

/-- Positive primal coordinates whose slack partners are deleted. -/
abbrev GlcpPhaseIPrimalOnly (p : GlcpPotentialPoint n d) :=
  {i : n // 0 < p.1 i ∧ ¬ 0 < p.2.1 i}

/-- Positive slack coordinates whose primal partners are deleted. -/
abbrev GlcpPhaseISlackOnly (p : GlcpPotentialPoint n d) :=
  {i : n // ¬ 0 < p.1 i ∧ 0 < p.2.1 i}

/-- Additional coordinates retained by Phase I. -/
abbrev GlcpPhaseIRetainedFree (p : GlcpPotentialPoint n d) :=
  {i : d // 0 < p.2.2 i}

/-- The reduced extra block includes both unpaired original blocks. -/
abbrev GlcpPhaseIFree (p : GlcpPotentialPoint n d) :=
  GlcpPhaseIPrimalOnly p ⊕ GlcpPhaseISlackOnly p ⊕ GlcpPhaseIRetainedFree p

private def glcpPhaseIPrimalIndex (p : GlcpPotentialPoint n d) :
    GlcpPhaseIPaired p ⊕ GlcpPhaseIPrimalOnly p → n :=
  Sum.elim Subtype.val Subtype.val

private def glcpPhaseISlackIndex (p : GlcpPotentialPoint n d) :
    GlcpPhaseIPaired p ⊕ GlcpPhaseISlackOnly p → n :=
  Sum.elim Subtype.val Subtype.val

private theorem glcpPhaseIPrimalIndex_injective (p : GlcpPotentialPoint n d) :
    Function.Injective (glcpPhaseIPrimalIndex p) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change i.val = j.val at h
    exact (j.property.2 (h ▸ i.property.2)).elim
  · change i.val = j.val at h
    exact (i.property.2 (h.symm ▸ j.property.2)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

private theorem glcpPhaseISlackIndex_injective (p : GlcpPotentialPoint n d) :
    Function.Injective (glcpPhaseISlackIndex p) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change i.val = j.val at h
    exact (j.property.1 (h ▸ i.property.1)).elim
  · change i.val = j.val at h
    exact (i.property.1 (h.symm ▸ j.property.1)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- Restrict a coefficient block to the surviving paired indices. -/
def glcpPhaseIPairedMatrix (p : GlcpPotentialPoint n d) (M : Matrix m n ℝ) :
    Matrix m (GlcpPhaseIPaired p) ℝ := M.submatrix id Subtype.val

/-- Collect the retained and promoted extra columns in the new block. -/
def glcpPhaseIFreeMatrix (p : GlcpPotentialPoint n d) (A B : Matrix m n ℝ) (C : Matrix m d ℝ) :
    Matrix m (GlcpPhaseIFree p) ℝ :=
  fromCols (A.submatrix id (Subtype.val : GlcpPhaseIPrimalOnly p → n))
    (fromCols (B.submatrix id (Subtype.val : GlcpPhaseISlackOnly p → n))
      (C.submatrix id (Subtype.val : GlcpPhaseIRetainedFree p → d)))

/-- **§9.3.3** of [ye1997interior]. Select paired and additional
coordinates in the reduced system. -/
def glcpPhaseIFaceRestrict (p w : GlcpPotentialPoint n d) :
    GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p) :=
  (fun i ↦ w.1 i.val, fun i ↦ w.2.1 i.val,
    Sum.elim (fun i ↦ w.1 i.val) (Sum.elim (fun i ↦ w.2.1 i.val) (fun i ↦ w.2.2 i.val)))

/-- **§9.3.3** of [ye1997interior]. Put the retained coordinates back
in their original blocks and reinsert zeros elsewhere. -/
noncomputable def glcpPhaseIFaceRecover (p : GlcpPotentialPoint n d)
    (w : GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p)) : GlcpPotentialPoint n d :=
  (Function.extend (glcpPhaseIPrimalIndex p) (Sum.elim w.1 (fun i ↦ w.2.2 (Sum.inl i))) 0,
    Function.extend (glcpPhaseISlackIndex p)
      (Sum.elim w.2.1 (fun i ↦ w.2.2 (Sum.inr (Sum.inl i)))) 0,
    Function.extend Subtype.val (fun i ↦ w.2.2 (Sum.inr (Sum.inr i))) 0)

open Classical in
/-- Recovering a primal coordinate uses its paired or promoted value and
inserts zero when the original coordinate is absent from the face. -/
theorem glcpPhaseIFaceRecover_primal_eq (p : GlcpPotentialPoint n d)
    (w : GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p)) (i : n) :
    (glcpPhaseIFaceRecover p w).1 i =
      if hx : 0 < p.1 i then
        if hs : 0 < p.2.1 i then w.1 ⟨i, hx, hs⟩ else w.2.2 (.inl ⟨i, hx, hs⟩)
      else 0 := by
  classical
  by_cases hx : 0 < p.1 i
  · rw [dite_eq_left hx]
    by_cases hs : 0 < p.2.1 i
    · rw [dite_eq_left hs]
      exact (glcpPhaseIPrimalIndex_injective p).extend_apply _ _ (.inl ⟨i, hx, hs⟩)
    · rw [dite_eq_right hs]
      exact (glcpPhaseIPrimalIndex_injective p).extend_apply _ _ (.inr ⟨i, hx, hs⟩)
  · rw [dite_eq_right hx]
    change Function.extend (glcpPhaseIPrimalIndex p) (Sum.elim w.1 _) 0 i = 0
    apply Function.extend_apply'
    rintro ⟨j | j, hj⟩
    · exact hx (hj ▸ j.property.1)
    · exact hx (hj ▸ j.property.1)

open Classical in
/-- Recovering a slack coordinate uses its paired or promoted value and
inserts zero when the original coordinate is absent from the face. -/
theorem glcpPhaseIFaceRecover_slack_eq (p : GlcpPotentialPoint n d)
    (w : GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p)) (i : n) :
    (glcpPhaseIFaceRecover p w).2.1 i =
      if hs : 0 < p.2.1 i then
        if hx : 0 < p.1 i then w.2.1 ⟨i, hx, hs⟩ else w.2.2 (.inr (.inl ⟨i, hx, hs⟩))
      else 0 := by
  classical
  by_cases hs : 0 < p.2.1 i
  · rw [dite_eq_left hs]
    by_cases hx : 0 < p.1 i
    · rw [dite_eq_left hx]
      exact (glcpPhaseISlackIndex_injective p).extend_apply _ _ (.inl ⟨i, hx, hs⟩)
    · rw [dite_eq_right hx]
      exact (glcpPhaseISlackIndex_injective p).extend_apply _ _ (.inr ⟨i, hx, hs⟩)
  · rw [dite_eq_right hs]
    change Function.extend (glcpPhaseISlackIndex p) (Sum.elim w.2.1 _) 0 i = 0
    apply Function.extend_apply'
    rintro ⟨j | j, hj⟩
    · exact hs (hj ▸ j.property.2)
    · exact hs (hj ▸ j.property.2)

private theorem extend_zero_nonneg {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (v : α → ℝ) : 0 ≤ Function.extend f v 0 ↔ 0 ≤ v := by
  constructor
  · intro h i
    simpa only [hf.extend_apply, Pi.zero_apply] using h (f i)
  · intro h i
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      simpa only [hf.extend_apply, Pi.zero_apply] using h j
    · rw [Function.extend_apply' _ _ _ hi]

variable [Fintype n] [Fintype d]

open Classical in
/-- **§9.3.3** of [ye1997interior]. The surviving blocks satisfy the
reduced constraints exactly when their recovery is originally feasible. -/
theorem glcpPhaseIFace_feasible_iff (p : GlcpPotentialPoint n d)
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ)
    (w : GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p)) :
    w ∈ glcpFeasible (glcpPhaseIPairedMatrix p A) (glcpPhaseIPairedMatrix p B)
      (glcpPhaseIFreeMatrix p A B C) q ↔
        glcpPhaseIFaceRecover p w ∈ glcpFeasible A B C q := by
  let wx := fun i : GlcpPhaseIPrimalOnly p ↦ w.2.2 (Sum.inl i)
  let ws := fun i : GlcpPhaseISlackOnly p ↦ w.2.2 (Sum.inr (Sum.inl i))
  let wz := fun i : GlcpPhaseIRetainedFree p ↦ w.2.2 (Sum.inr (Sum.inr i))
  let Ax := A.submatrix id (Subtype.val : GlcpPhaseIPrimalOnly p → n)
  let Bs := B.submatrix id (Subtype.val : GlcpPhaseISlackOnly p → n)
  let Cz := C.submatrix id (Subtype.val : GlcpPhaseIRetainedFree p → d)
  let u := glcpPhaseIFaceRecover p w
  have hx : A *ᵥ u.1 = glcpPhaseIPairedMatrix p A *ᵥ w.1 + Ax *ᵥ wx := by
    change A *ᵥ Function.extend (glcpPhaseIPrimalIndex p) (Sum.elim w.1 wx) 0 = _
    have hcols : A.submatrix id (glcpPhaseIPrimalIndex p) =
        fromCols (glcpPhaseIPairedMatrix p A) Ax := by
      ext i j
      cases j <;> rfl
    rw [← Function.comp_id (A *ᵥ _),
      ← submatrix_mulVec_eq_comp_mulVec_extend _ _ (glcpPhaseIPrimalIndex_injective p),
      hcols, fromCols_mulVec_sumElim]
  have hs : B *ᵥ u.2.1 = glcpPhaseIPairedMatrix p B *ᵥ w.2.1 + Bs *ᵥ ws := by
    change B *ᵥ Function.extend (glcpPhaseISlackIndex p) (Sum.elim w.2.1 ws) 0 = _
    have hcols : B.submatrix id (glcpPhaseISlackIndex p) =
        fromCols (glcpPhaseIPairedMatrix p B) Bs := by
      ext i j
      cases j <;> rfl
    rw [← Function.comp_id (B *ᵥ _),
      ← submatrix_mulVec_eq_comp_mulVec_extend _ _ (glcpPhaseISlackIndex_injective p),
      hcols, fromCols_mulVec_sumElim]
  have hz : C *ᵥ u.2.2 = Cz *ᵥ wz :=
    (submatrix_mulVec_eq_comp_mulVec_extend C id Subtype.val_injective wz).symm
  have he : glcpPhaseIFreeMatrix p A B C *ᵥ w.2.2 = Ax *ᵥ wx + Bs *ᵥ ws + Cz *ᵥ wz := by
    change fromCols Ax (fromCols Bs Cz) *ᵥ w.2.2 = _
    rw [fromCols_mulVec, fromCols_mulVec]
    exact (add_assoc _ _ _).symm
  have hn :
      0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ↔ 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 := by
    change _ ↔
      0 ≤ Function.extend (glcpPhaseIPrimalIndex p) (Sum.elim w.1 wx) 0 ∧
      0 ≤ Function.extend (glcpPhaseISlackIndex p) (Sum.elim w.2.1 ws) 0 ∧
      0 ≤ Function.extend Subtype.val wz 0
    rw [extend_zero_nonneg (glcpPhaseIPrimalIndex_injective p),
      extend_zero_nonneg (glcpPhaseISlackIndex_injective p),
      extend_zero_nonneg Subtype.val_injective]
    constructor
    · rintro ⟨hxw, hsw, hzw⟩
      refine ⟨?_, ?_, fun i ↦ hzw (Sum.inr (Sum.inr i))⟩
      · rintro (i | i)
        · exact hxw i
        · exact hzw (Sum.inl i)
      · rintro (i | i)
        · exact hsw i
        · exact hzw (Sum.inr (Sum.inl i))
    · rintro ⟨hxw, hsw, hzw⟩
      refine ⟨fun i ↦ hxw (Sum.inl i), fun i ↦ hsw (Sum.inl i), ?_⟩
      rintro (i | (i | i))
      · exact hxw (Sum.inr i)
      · exact hsw (Sum.inr i)
      · exact hzw i
  change (_ = q ∧ 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2) ↔
    (A *ᵥ u.1 + B *ᵥ u.2.1 + C *ᵥ u.2.2 = q ∧ 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2)
  rw [hx, hs, hz, he, hn]
  abel_nf

private theorem extend_eq_of_zero_outside {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (u : β → ℝ) (h : ∀ i, (¬ ∃ j, f j = i) → u i = 0) :
    Function.extend f (u ∘ f) (0 : β → ℝ) = u := by
  funext i
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [hf.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ hi, h i hi]
    rfl

/-- **§9.3.3** of [ye1997interior]. Recovery of every feasible triple
is exact when restriction uses a maximal feasible support. -/
theorem glcpPhaseIFaceRecover_restrict {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {p w : GlcpPotentialPoint n d} (hp : p ∈ glcpFeasible A B C q)
    (hmax : ∀ i, glcpPotentialCoordinates p i = 0 →
      ∀ z ∈ glcpFeasible A B C q, glcpPotentialCoordinates z i = 0)
    (hw : w ∈ glcpFeasible A B C q) :
    glcpPhaseIFaceRecover p (glcpPhaseIFaceRestrict p w) = w := by
  let v := glcpPhaseIFaceRestrict p w
  have hx :
      Sum.elim v.1 (fun j ↦ v.2.2 (Sum.inl j)) = w.1 ∘ glcpPhaseIPrimalIndex p := by
    funext j
    cases j <;> rfl
  have hs :
      Sum.elim v.2.1 (fun j ↦ v.2.2 (Sum.inr (Sum.inl j))) = w.2.1 ∘ glcpPhaseISlackIndex p := by
    funext j
    cases j <;> rfl
  have hx₀ (i : n) (hi : ¬ ∃ j, glcpPhaseIPrimalIndex p j = i) : w.1 i = 0 := by
    have hpos : ¬ 0 < p.1 i := by
      intro hxi
      by_cases hsi : 0 < p.2.1 i
      · exact hi ⟨Sum.inl ⟨i, hxi, hsi⟩, rfl⟩
      · exact hi ⟨Sum.inr ⟨i, hxi, hsi⟩, rfl⟩
    exact hmax (Sum.inl i) (le_antisymm (not_lt.mp hpos) (hp.2.1 i)) w hw
  have hs₀ (i : n) (hi : ¬ ∃ j, glcpPhaseISlackIndex p j = i) : w.2.1 i = 0 := by
    have hpos : ¬ 0 < p.2.1 i := by
      intro hsi
      by_cases hxi : 0 < p.1 i
      · exact hi ⟨Sum.inl ⟨i, hxi, hsi⟩, rfl⟩
      · exact hi ⟨Sum.inr ⟨i, hxi, hsi⟩, rfl⟩
    exact hmax (Sum.inr (Sum.inl i)) (le_antisymm (not_lt.mp hpos) (hp.2.2.1 i)) w hw
  have hz₀ (i : d) (hi : ¬ ∃ j : GlcpPhaseIRetainedFree p, j.val = i) : w.2.2 i = 0 := by
    have hpos : ¬ 0 < p.2.2 i := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
    exact hmax (Sum.inr (Sum.inr i)) (le_antisymm (not_lt.mp hpos) (hp.2.2.2 i)) w hw
  apply Prod.ext
  · change Function.extend (glcpPhaseIPrimalIndex p)
      (Sum.elim v.1 (fun j ↦ v.2.2 (Sum.inl j))) 0 = _
    rw [hx]
    exact extend_eq_of_zero_outside (glcpPhaseIPrimalIndex_injective p) _ hx₀
  · apply Prod.ext
    · change Function.extend (glcpPhaseISlackIndex p)
        (Sum.elim v.2.1 (fun j ↦ v.2.2 (Sum.inr (Sum.inl j)))) 0 = _
      rw [hs]
      exact extend_eq_of_zero_outside (glcpPhaseISlackIndex_injective p) _ hs₀
    · exact extend_eq_of_zero_outside Subtype.val_injective _ hz₀

open Classical in
/-- **§9.3.3** of [ye1997interior]. A maximal feasible point restricts
to a strictly feasible point with all surviving coordinates positive. -/
theorem glcpPhaseIFaceRestrict_interior {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {p : GlcpPotentialPoint n d} (hp : p ∈ glcpFeasible A B C q)
    (hmax : ∀ i, glcpPotentialCoordinates p i = 0 →
      ∀ z ∈ glcpFeasible A B C q, glcpPotentialCoordinates z i = 0) :
    glcpInteriorStart (glcpPhaseIPairedMatrix p A) (glcpPhaseIPairedMatrix p B)
      (glcpPhaseIFreeMatrix p A B C) q (glcpPhaseIFaceRestrict p p) := by
  refine ⟨(glcpPhaseIFace_feasible_iff p A B C q _).2 ?_,
    fun i ↦ i.property.1, fun i ↦ i.property.2, ?_⟩
  · rw [glcpPhaseIFaceRecover_restrict hp hmax hp]
    exact hp
  · rintro (i | (i | i))
    · exact i.property.1
    · exact i.property.2
    · exact i.property

omit [Fintype d] in
open Classical in
private theorem glcpPhaseIFace_pairing (p : GlcpPotentialPoint n d)
    (u v : GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p)) :
    (glcpPhaseIFaceRecover p u).1 ⬝ᵥ (glcpPhaseIFaceRecover p v).2.1 = u.1 ⬝ᵥ v.2.1 := by
  classical
  let active := fun i : n ↦ 0 < p.1 i ∧ 0 < p.2.1 i
  let I := Finset.univ.filter active
  let f := fun i ↦ (glcpPhaseIFaceRecover p u).1 i * (glcpPhaseIFaceRecover p v).2.1 i
  change (∑ i, f i) = ∑ i, u.1 i * v.2.1 i
  calc
    _ = ∑ i ∈ I, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro i _ hi
      have hi' : ¬ (0 < p.1 i ∧ 0 < p.2.1 i) := by simpa [I, active] using hi
      by_cases hxi : 0 < p.1 i
      · have hsi : ¬ 0 < p.2.1 i := fun h ↦ hi' ⟨hxi, h⟩
        have hnone : ¬ ∃ j, glcpPhaseISlackIndex p j = i := by
          rintro ⟨(j | j), rfl⟩
          · exact hsi j.property.2
          · exact hsi j.property.2
        have hz : (glcpPhaseIFaceRecover p v).2.1 i = 0 := by
          change Function.extend (glcpPhaseISlackIndex p) _ (0 : n → ℝ) i = _
          rw [Function.extend_apply' _ _ _ hnone, Pi.zero_apply]
        dsimp only [f]
        rw [hz, mul_zero]
      · have hnone : ¬ ∃ j, glcpPhaseIPrimalIndex p j = i := by
          rintro ⟨(j | j), rfl⟩
          · exact hxi j.property.1
          · exact hxi j.property.1
        have hz : (glcpPhaseIFaceRecover p u).1 i = 0 := by
          change Function.extend (glcpPhaseIPrimalIndex p) _ (0 : n → ℝ) i = _
          rw [Function.extend_apply' _ _ _ hnone, Pi.zero_apply]
        dsimp only [f]
        rw [hz, zero_mul]
    _ = _ := by
      rw [Finset.sum_subtype (p := active) I (fun i ↦ by simp [I])]
      apply Finset.sum_congr rfl
      intro i _
      have hx : (glcpPhaseIFaceRecover p u).1 i.val = u.1 i :=
        (glcpPhaseIPrimalIndex_injective p).extend_apply _ (0 : n → ℝ) (Sum.inl i)
      have hs : (glcpPhaseIFaceRecover p v).2.1 i.val = v.2.1 i :=
        (glcpPhaseISlackIndex_injective p).extend_apply _ (0 : n → ℝ) (Sum.inl i)
      dsimp only [f]
      rw [hx, hs]

omit [Fintype d] in
open Classical in
/-- **§9.3.3** of [ye1997interior]. Rearranging the blocks preserves
the complementarity objective after recovery. -/
theorem glcpPhaseIFace_objective (p : GlcpPotentialPoint n d)
    (u : GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p)) :
    glcpObjective (glcpPhaseIFaceRecover p u) = glcpObjective u :=
  glcpPhaseIFace_pairing p u u

omit [Fintype d] in
open Classical in
/-- **§9.3.3** of [ye1997interior]. The linearized primal objectives
are also preserved for every pair of recovered vectors. -/
theorem glcpPhaseIFace_linearizedObjective (p : GlcpPotentialPoint n d)
    (u v : GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p)) :
    glcpLinearizedObjective (glcpPhaseIFaceRecover p u) (glcpPhaseIFaceRecover p v) =
      glcpLinearizedObjective u v := by
  unfold glcpLinearizedObjective
  rw [dotProduct_comm (glcpPhaseIFaceRecover p u).2.1,
    glcpPhaseIFace_pairing p v u, glcpPhaseIFace_pairing p u v, dotProduct_comm v.1 u.2.1]

end Ye
