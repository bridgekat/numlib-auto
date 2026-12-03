/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.PrincipalSchur

/-!
# A diagonal nonsingularity criterion for P₀ matrices
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A P₀ matrix is characterized by nonsingularity of every diagonal
sum with positive identity factors and nonnegative matrix factors. -/
theorem hasNonnegPrincipalMinors_iff_isUnit_diagonal_add_diagonal_mul (M : Matrix ι ι ℝ) :
    M.HasNonnegPrincipalMinors ↔
      ∀ a b : ι → ℝ, (∀ i, 0 < a i) → (∀ i, 0 ≤ b i) →
        IsUnit (diagonal a + diagonal b * M) := by
  constructor
  · intro h a b ha hb
    have he : (M.submatrix (Subtype.val : (∅ : Finset ι) → ι) Subtype.val).det = 1 :=
      det_isEmpty
    apply isUnit_diagonal_add_diagonal_mul_of_principalSigns M a b ∅ (fun i ↦ (ha i).le) hb
    · intro s _ _
      rw [he, one_mul]
      exact h s
    · refine ⟨∅, by simp, fun i _ ↦ ha i, ?_⟩
      rw [he, one_mul]
      exact zero_lt_one
  · intro h
    rw [hasNonnegPrincipalMinors_iff_mulVec_sign]
    intro x hx
    by_contra! hn
    let b (i : ι) := if x i = 0 then 0 else -x i / (M *ᵥ x) i
    have hb (i : ι) : 0 ≤ b i := by
      by_cases hi : x i = 0
      · simp [b, hi]
      · rw [show b i = -x i / (M *ᵥ x) i by simp [b, hi]]
        have hmul : 0 < (-x i) * (M *ᵥ x) i := by rw [neg_mul]; exact neg_pos.mpr (hn i hi)
        have hm : (M *ᵥ x) i ≠ 0 := right_ne_zero_of_mul hmul.ne'
        have he : -x i / (M *ᵥ x) i = (-x i) * (M *ᵥ x) i / ((M *ᵥ x) i) ^ 2 := by
          field_simp
        rw [he]
        exact (div_pos hmul (sq_pos_of_ne_zero hm)).le
    let N := diagonal (fun _ : ι ↦ (1 : ℝ)) + diagonal b * M
    have hu : IsUnit N := h _ b (fun _ ↦ zero_lt_one) hb
    have hNx : N *ᵥ x = 0 := by
      ext i
      rw [show N = _ from rfl, add_mulVec, ← mulVec_mulVec, Pi.add_apply,
        mulVec_diagonal, mulVec_diagonal, one_mul]
      change x i + b i * (M *ᵥ x) i = 0
      by_cases hi : x i = 0
      · simp [b, hi]
      · have hm : (M *ᵥ x) i ≠ 0 := right_ne_zero_of_mul (hn i hi).ne
        rw [show b i = -x i / (M *ᵥ x) i by simp [b, hi], div_mul_cancel₀ _ hm]
        exact add_neg_cancel _
    exact hx ((mulVec_injective_iff_isUnit.mpr hu) (by simpa using hNx))

/-- Positive principal minors on the support of the matrix-row factors
suffice for a diagonal sum to be nonsingular. -/
theorem isUnit_diagonal_add_diagonal_mul_of_posPrincipalMinors_on_support
    (M : Matrix ι ι ℝ) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hrow : ∀ i, 0 < a i ∨ 0 < b i)
    (hpos : ∀ s : Finset ι, (∀ i ∈ s, 0 < b i) →
      0 < (M.submatrix (Subtype.val : s → ι) Subtype.val).det) :
    IsUnit (diagonal a + diagonal b * M) := by
  have he : (M.submatrix (Subtype.val : (∅ : Finset ι) → ι) Subtype.val).det = 1 :=
    det_isEmpty
  apply isUnit_diagonal_add_diagonal_mul_of_principalSigns M a b ∅ ha hb
  · intro s hs _
    rw [he, one_mul]
    exact (hpos s hs).le
  · let s := Finset.univ.filter fun i ↦ a i = 0
    have hs (i : ι) (hi : i ∈ s) : 0 < b i :=
      (hrow i).resolve_left (fun h ↦ h.ne' (Finset.mem_filter.mp hi).2)
    have ht (i : ι) (hi : i ∉ s) : 0 < a i :=
      lt_of_le_of_ne (ha i) fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
    exact ⟨s, hs, ht, by simpa only [he, one_mul] using hpos s hs⟩

end Matrix
