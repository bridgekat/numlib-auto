/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Ye, Section 7.3.2: Kernel and range identities for a monotone matrix

For a matrix $M$ with nonnegative quadratic form, partitioned by two supports as in (7.21) of
[ye1997interior], the first diagonal block and its transpose have the same kernel, and two
bordered block matrices have the same range.

## Main results

* Lemma 7.9, `Ye.lemma_7_9`: $M_{PP}x_P=0$ if and only if $M_{PP}^Tx_P=0$, and then
  $(M_{ZP}+M_{PZ}^T)x_P=0$.
* Lemma 7.10, `Ye.lemma_7_10`: the two bordered matrices have the same range.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {p z : Type*} [Fintype p] [Fintype z]

private theorem monotone_symm_mulVec_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {v : n → ℝ}
    (hv : v ⬝ᵥ M *ᵥ v = 0) : (M + Mᵀ) *ᵥ v = 0 := by
  have hsymm (u : n → ℝ) : u ⬝ᵥ (M + Mᵀ) *ᵥ u = 2 * (u ⬝ᵥ M *ᵥ u) := by
    rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec]
    ring
  have hP : (M + Mᵀ).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, add_comm])
    (fun u ↦ by rw [star_trivial, hsymm]; positivity [hM u])
  exact hP.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial, hsymm, hv, mul_zero])

/-- **Lemma 7.9** of [ye1997interior]. The first diagonal block of a matrix with
nonnegative quadratic form has the same kernel as its transpose. In this
kernel, the symmetric part of the opposite off-diagonal block also vanishes. -/
theorem lemma_7_9 (M : Matrix (p ⊕ z) (p ⊕ z) ℝ)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (x : p → ℝ) :
    (M.toBlocks₁₁ *ᵥ x = 0 ↔ M.toBlocks₁₁ᵀ *ᵥ x = 0) ∧
    (M.toBlocks₁₁ *ᵥ x = 0 → (M.toBlocks₂₁ + M.toBlocks₁₂ᵀ) *ᵥ x = 0) := by
  let v := Sum.elim x (0 : z → ℝ)
  have hquad : v ⬝ᵥ M *ᵥ v = x ⬝ᵥ M.toBlocks₁₁ *ᵥ x := by
    dsimp only [v]
    rw [← fromBlocks_toBlocks M, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [toBlocks_fromBlocks₁₁, Sum.elim_comp_inl, Sum.elim_comp_inr,
      mulVec_zero, add_zero, zero_dotProduct]
  have hblocks (h : v ⬝ᵥ M *ᵥ v = 0) :
      M.toBlocks₁₁ *ᵥ x + M.toBlocks₁₁ᵀ *ᵥ x = 0 ∧
        (M.toBlocks₂₁ + M.toBlocks₁₂ᵀ) *ᵥ x = 0 := by
    have hker := monotone_symm_mulVec_eq_zero hM h
    rw [add_mulVec, ← fromBlocks_toBlocks M, fromBlocks_transpose] at hker
    simp only [v, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      mulVec_zero, add_zero] at hker
    constructor
    · funext j
      simpa only [Pi.add_apply, Sum.elim_inl, Pi.zero_apply] using congrFun hker (.inl j)
    · rw [add_mulVec]
      funext j
      simpa only [Pi.add_apply, Sum.elim_inr, Pi.zero_apply] using congrFun hker (.inr j)
  have hleft (h : M.toBlocks₁₁ *ᵥ x = 0) : v ⬝ᵥ M *ᵥ v = 0 := by
    rw [hquad, h, dotProduct_zero]
  have hright (h : M.toBlocks₁₁ᵀ *ᵥ x = 0) : v ⬝ᵥ M *ᵥ v = 0 := by
    rw [hquad, ← dotProduct_transpose_mulVec, h, dotProduct_zero]
  exact ⟨⟨fun h ↦ by simpa only [h, zero_add] using (hblocks (hleft h)).1,
    fun h ↦ by simpa only [h, add_zero] using (hblocks (hright h)).1⟩,
    fun h ↦ (hblocks (hleft h)).2⟩

/-- **Lemma 7.10** of [ye1997interior]. These bordered matrices have the same
range because their transposes have the same null space. -/
theorem lemma_7_10 [DecidableEq z] (M : Matrix (p ⊕ z) (p ⊕ z) ℝ)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) :
    LinearMap.range (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 (1 : Matrix z z ℝ)).mulVecLin =
      LinearMap.range (fromBlocks M.toBlocks₁₁ᵀ M.toBlocks₂₁ᵀ 0 (-1 : Matrix z z ℝ)).mulVecLin := by
  let A := fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 (1 : Matrix z z ℝ)
  let B := fromBlocks M.toBlocks₁₁ᵀ M.toBlocks₂₁ᵀ 0 (-1 : Matrix z z ℝ)
  have hker (w : p ⊕ z → ℝ) : Aᵀ *ᵥ w = 0 ↔ Bᵀ *ᵥ w = 0 := by
    let x := w ∘ Sum.inl
    let y := w ∘ Sum.inr
    have hw : Sum.elim x y = w := by funext j; cases j <;> rfl
    have ha : Aᵀ *ᵥ w = Sum.elim (M.toBlocks₁₁ᵀ *ᵥ x) (M.toBlocks₁₂ᵀ *ᵥ x + y) := by
      rw [← hw]
      simp only [A, fromBlocks_transpose, transpose_zero, transpose_one, fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, one_mulVec]
    have hb : Bᵀ *ᵥ w = Sum.elim (M.toBlocks₁₁ *ᵥ x) (M.toBlocks₂₁ *ᵥ x - y) := by
      rw [← hw]
      simp only [B, fromBlocks_transpose, transpose_zero, transpose_neg, transpose_one,
        transpose_transpose, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        zero_mulVec, add_zero, neg_mulVec, one_mulVec, sub_eq_add_neg]
    have hzero {u : p → ℝ} {v : z → ℝ} : Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 := by
      exact ⟨fun h ↦ ⟨funext fun j ↦ congrFun h (.inl j), funext fun j ↦ congrFun h (.inr j)⟩,
        by rintro ⟨rfl, rfl⟩; funext j; cases j <;> rfl⟩
    rw [ha, hb, hzero, hzero]
    obtain ⟨hdiag, hcross⟩ := lemma_7_9 M hM x
    constructor
    · rintro ⟨h, h'⟩
      have h0 := hdiag.mpr h
      have he := hcross h0
      rw [add_mulVec] at he
      rw [add_comm] at he
      exact ⟨h0, sub_eq_zero.mpr (add_left_cancel (he.trans h'.symm))⟩
    · rintro ⟨h, h'⟩
      have he := hcross h
      rw [add_mulVec, sub_eq_zero.mp h', add_comm] at he
      exact ⟨hdiag.mp h, he⟩
  ext b
  change (∃ u, A *ᵥ u = b) ↔ (∃ u, B *ᵥ u = b)
  rw [linear_system_iff_theorem_1_8, linear_system_iff_theorem_1_8]
  simp only [hker]

end Ye
