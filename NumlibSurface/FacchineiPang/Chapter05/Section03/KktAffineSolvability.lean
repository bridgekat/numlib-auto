/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.PMatrixSolvability
import Numlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Unique solvability of the affine KKT shifts
-/

open Matrix Complementarity

namespace FacchineiPang.Chapter05

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The algebraic **Corollary 5.3.22(b) ⇔ (d)** of [facchinei2003finite].
The free variable includes the primal and equality rows and the positive
multipliers. The second variable carries the degenerate inequality
multipliers, whose slack uses the negative gradient. -/
theorem corollary_5_3_22_b_iff_d
    (B : Matrix κ κ ℝ) (D : Matrix ι κ ℝ) (E : Matrix κ ι ℝ) :
    (IsUnit B ∧ ∀ S : Finset ι,
        0 < ((D * B⁻¹ * E).submatrix (Subtype.val : S → ι) Subtype.val).det) ↔
      ∀ (q : κ → ℝ) (r : ι → ℝ), ∃! p : (κ → ℝ) × (ι → ℝ),
        q + B *ᵥ p.1 + E *ᵥ p.2 = 0 ∧ ∀ i,
          0 ≤ p.2 i ∧ r i + (D *ᵥ p.1) i ≤ 0 ∧ p.2 i * (r i + (D *ᵥ p.1) i) = 0 := by
  let C := D * B⁻¹ * E
  let f (q : κ → ℝ) (y : ι → ℝ) := -(B⁻¹ *ᵥ (q + E *ᵥ y))
  let g (q : κ → ℝ) (r : ι → ℝ) := -r + (D * B⁻¹) *ᵥ q
  have hf (hB : IsUnit B) (q : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) :
      q + B *ᵥ x + E *ᵥ y = 0 ↔ x = f q y := by
    have he : q + B *ᵥ x + E *ᵥ y = B *ᵥ x + (q + E *ᵥ y) := by abel
    rw [he]
    constructor
    · intro h
      have hsolve := nonsing_inv_mulVec_eq hB (eq_neg_of_add_eq_zero_left h)
      simpa only [f, mulVec_neg] using hsolve.symm
    · rintro rfl
      dsimp only [f]
      rw [mulVec_neg, mulVec_nonsing_inv_mulVec hB, neg_add_cancel]
  have hD (q : κ → ℝ) (r y : ι → ℝ) (i : ι) :
      -(r i + (D *ᵥ f q y) i) = g q r i + (C *ᵥ y) i := by
    dsimp only [f, g, C]
    simp only [mulVec_neg, Pi.neg_apply, mulVec_add, Pi.add_apply, mulVec_mulVec]
    rw [Matrix.mul_assoc]
    ring
  have hsol (q : κ → ℝ) (r y : ι → ℝ) :
      (∀ i, 0 ≤ y i ∧ r i + (D *ᵥ f q y) i ≤ 0 ∧ y i * (r i + (D *ᵥ f q y) i) = 0) ↔
      ∀ i, 0 ≤ y i ∧ 0 ≤ g q r i + (C *ᵥ y) i ∧ y i * (g q r i + (C *ᵥ y) i) = 0 := by
    simp only [← hD, neg_nonneg, mul_neg, neg_eq_zero]
  constructor
  · rintro ⟨hB, hP⟩ q r
    obtain ⟨y, hy, hu⟩ := (hasPositivePrincipalMinors_iff_existsUnique_linear C).mp hP (g q r)
    refine ⟨(f q y, y), ⟨(hf hB q (f q y) y).mpr rfl, (hsol q r y).mpr hy⟩, ?_⟩
    rintro ⟨x, u⟩ ⟨hx, hp⟩
    change q + B *ᵥ x + E *ᵥ u = 0 at hx
    have he := (hf hB q x u).mp hx
    change ∀ i, 0 ≤ u i ∧ r i + (D *ᵥ x) i ≤ 0 ∧ u i * (r i + (D *ᵥ x) i) = 0 at hp
    rw [he] at hp
    rw [hu u ((hsol q r u).mp hp)] at he ⊢
    exact Prod.ext he rfl
  · intro h
    have hB : IsUnit B := by
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hz
      obtain ⟨x, hx, hBx⟩ := (exists_mulVec_eq_zero_iff (M := B)).mpr hz
      let r (i : ι) := -max ((D *ᵥ x) i) 0
      obtain ⟨p, _, hp⟩ := h 0 r
      have hx0 : ((x, 0) : (κ → ℝ) × (ι → ℝ)) = p := hp (x, 0) (by
        refine ⟨by simp [hBx], fun i => ?_⟩
        refine ⟨le_rfl, ?_, by simp⟩
        change -max ((D *ᵥ x) i) 0 + (D *ᵥ x) i ≤ 0
        linarith only [le_max_left ((D *ᵥ x) i) 0])
      have h00 : ((0, 0) : (κ → ℝ) × (ι → ℝ)) = p :=
        hp (0, 0) ⟨by simp, fun i => by simp [r]⟩
      exact hx (congrArg Prod.fst (hx0.trans h00.symm))
    refine ⟨hB, (hasPositivePrincipalMinors_iff_existsUnique_linear C).mpr fun s => ?_⟩
    have hg : g 0 (-s) = s := by simp [g]
    obtain ⟨⟨x, y⟩, ⟨he, hy⟩, hu⟩ := h 0 (-s)
    change 0 + B *ᵥ x + E *ᵥ y = 0 at he
    have hfxy := (hf hB 0 x y).mp he
    refine ⟨y, ?_, fun u hu' => ?_⟩
    · have hy' : ∀ i, 0 ≤ y i ∧ (-s) i + (D *ᵥ x) i ≤ 0 ∧
          y i * ((-s) i + (D *ᵥ x) i) = 0 := hy
      rw [hfxy] at hy'
      simpa only [hg] using (hsol 0 (-s) y).mp hy'
    · have hsys := (hsol 0 (-s) u).mpr (by simpa only [hg] using hu')
      exact congrArg Prod.snd (hu (f 0 u, u) ⟨(hf hB 0 (f 0 u) u).mpr rfl, hsys⟩)

end FacchineiPang.Chapter05
