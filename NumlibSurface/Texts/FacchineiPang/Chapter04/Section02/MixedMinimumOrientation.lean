/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Numlib.Analysis.Calculus.PiecewiseAffine.Selection
import Numlib.LinearAlgebra.Matrix.PrincipalMinors
import Numlib.LinearAlgebra.Matrix.Block.SchurComplement

/-!
# Mixed minimum map orientation

The determinant on any sign branch is the determinant of the free block
times a principal minor of its Schur complement. The converse uses that
the switching map reaches every strict sign region.
-/

open Matrix Set

namespace FacchineiPang.Chapter04

variable {m n : ℕ}
local notation "U" => Fin m
local notation "V" => Fin n
local notation "E" => EuclideanSpace ℝ (U ⊕ V)
local notation "H" => EuclideanSpace ℝ V

/-- The mixed minimum map in **Proposition 4.2.10** of [facchinei2003finite]. -/
noncomputable def mixedLinearMinMap (M : Matrix (U ⊕ V) (U ⊕ V) ℝ) (x : E) : E :=
  WithLp.toLp 2 fun j => match j with
    | Sum.inl i => M.toEuclideanLin x (Sum.inl i)
    | Sum.inr i => min (x (Sum.inr i)) (M.toEuclideanLin x (Sum.inr i))

private theorem continuous_mixedLinearMinMap (M : Matrix (U ⊕ V) (U ⊕ V) ℝ) :
    Continuous (mixedLinearMinMap M) := by
  apply (PiLp.continuous_toLp 2 (fun _ : U ⊕ V => ℝ)).comp
  apply continuous_pi
  rintro (i | i)
  · exact (PiLp.continuous_apply 2 _ _).comp M.toEuclideanLin.continuous_of_finiteDimensional
  · exact (PiLp.continuous_apply 2 _ _).min
      ((PiLp.continuous_apply 2 _ _).comp M.toEuclideanLin.continuous_of_finiteDimensional)

private def mask (s : Finset V) : Matrix V V ℝ :=
  diagonal fun i => if i ∈ s then 1 else 0

private noncomputable def mixedSelection (A : Matrix U U ℝ) (B : Matrix U V ℝ)
    (C : Matrix V U ℝ) (D : Matrix V V ℝ) (s : Finset V) : Matrix (U ⊕ V) (U ⊕ V) ℝ :=
  fromBlocks A B (mask s * C) (mask s * D + (1 - mask s))

private theorem mixedSelection_mulVec_inl (A : Matrix U U ℝ) (B : Matrix U V ℝ)
    (C : Matrix V U ℝ) (D : Matrix V V ℝ) (s : Finset V) (x : U ⊕ V → ℝ) (i : U) :
    (mixedSelection A B C D s *ᵥ x) (Sum.inl i) = (fromBlocks A B C D *ᵥ x) (Sum.inl i) := by
  simp [mixedSelection, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private theorem mixedSelection_mulVec_inr (A : Matrix U U ℝ) (B : Matrix U V ℝ)
    (C : Matrix V U ℝ) (D : Matrix V V ℝ) (s : Finset V) (x : U ⊕ V → ℝ) (i : V) :
    (mixedSelection A B C D s *ᵥ x) (Sum.inr i) =
      if i ∈ s then (fromBlocks A B C D *ᵥ x) (Sum.inr i) else x (Sum.inr i) := by
  have hM (j : U ⊕ V) : mixedSelection A B C D s (Sum.inr i) j =
      if i ∈ s then fromBlocks A B C D (Sum.inr i) j
      else (1 : Matrix (U ⊕ V) _ _) (Sum.inr i) j := by
    rcases j with j | j
    · by_cases hi : i ∈ s <;> simp [mixedSelection, diagonal_mul, mask, hi]
    · by_cases hi : i ∈ s
      · simp only [hi, ite_true, mixedSelection, fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.sub_apply, mask, diagonal_mul, one_mul]
        rw [diagonal_apply]
        by_cases he : i = j
        · subst j
          simp [hi]
        · simp [he]
      · simp only [hi, ite_false, mixedSelection, fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.sub_apply, mask, diagonal_mul, zero_mul, zero_add]
        rw [diagonal_apply]
        by_cases he : i = j
        · subst j
          simp [hi]
        · simp [he]
  by_cases hi : i ∈ s
  · simp [Matrix.mulVec, dotProduct, hM, hi]
  · rw [ite_eq_right hi, show x (Sum.inr i) = ((1 : Matrix (U ⊕ V) (U ⊕ V) ℝ) *ᵥ x) (Sum.inr i) by
      rw [one_mulVec]]
    simp [Matrix.mulVec, dotProduct, hM, hi]

private theorem eq_mixedSelection_of_switch (A : Matrix U U ℝ) (B : Matrix U V ℝ)
    (C : Matrix V U ℝ) (D : Matrix V V ℝ) (s : Finset V) (x : E)
    (hs : ∀ i, if i ∈ s then (fromBlocks A B C D).toEuclideanLin x (Sum.inr i) ≤ x (Sum.inr i)
      else x (Sum.inr i) ≤ (fromBlocks A B C D).toEuclideanLin x (Sum.inr i)) :
    mixedLinearMinMap (fromBlocks A B C D) x = (mixedSelection A B C D s).toEuclideanLin x := by
  apply PiLp.ext
  rintro (i | i)
  · exact (mixedSelection_mulVec_inl A B C D s x.ofLp i).symm
  · change min (x (Sum.inr i)) ((fromBlocks A B C D).toEuclideanLin x (Sum.inr i)) =
      (mixedSelection A B C D s *ᵥ x.ofLp) (Sum.inr i)
    rw [mixedSelection_mulVec_inr]
    have hi' := hs i
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi] at hi' ⊢
      exact min_eq_right hi'
    · rw [ite_eq_right hi] at hi' ⊢
      exact min_eq_left hi'

private theorem det_mixedSelection (A : Matrix U U ℝ) (B : Matrix U V ℝ)
    (C : Matrix V U ℝ) (D : Matrix V V ℝ) (hA : IsUnit A) (s : Finset V) :
    (mixedSelection A B C D s).det =
      A.det * ((D - C * A⁻¹ * B).submatrix (Subtype.val : s → V) Subtype.val).det := by
  let _ := hA.invertible
  rw [mixedSelection, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 1
  let N := D - C * A⁻¹ * B
  have hN : mask s * D + (1 - mask s) - mask s * C * A⁻¹ * B =
      Matrix.of (s.piecewise N.row (1 : Matrix V V ℝ).row) := by
    rw [show mask s * D + (1 - mask s) - mask s * C * A⁻¹ * B =
      mask s * N + (1 - mask s) by simp [N, Matrix.mul_sub, Matrix.mul_assoc]; abel]
    ext i j
    rw [Matrix.add_apply, Matrix.sub_apply, mask, diagonal_mul]
    by_cases hi : i ∈ s
    · simp only [Matrix.of_apply, Finset.piecewise, hi, ite_true, one_mul, Matrix.row]
      rw [diagonal_apply]
      by_cases h : i = j
      · subst j
        simp [hi]
      · simp [h]
    · simp only [Matrix.of_apply, Finset.piecewise, hi, ite_false, zero_mul, zero_add, Matrix.row]
      rw [diagonal_apply]
      by_cases h : i = j
      · subst j
        simp [hi]
      · simp [h]
  rw [hN, det_piecewise_one_eq_submatrix_det]

/-- **Proposition 4.2.10** of [facchinei2003finite]. The Schur condition is
sufficient, and it is also necessary when the lower switching map is
surjective. This hypothesis ensures that every row selection occurs. -/
theorem proposition_4_2_10 (A : Matrix U U ℝ) (B : Matrix U V ℝ)
    (C : Matrix V U ℝ) (D : Matrix V V ℝ) :
    let M := fromBlocks A B C D
    let Q := IsUnit A ∧ ∀ s : Finset V,
      0 < ((D - C * A⁻¹ * B).submatrix (Subtype.val : s → V) Subtype.val).det
    let P := IsCoherentlyOriented (mixedLinearMinMap M)
    let T : E → H := fun x =>
      WithLp.toLp 2 fun i => x (Sum.inr i) - M.toEuclideanLin x (Sum.inr i)
    (Q → P) ∧ (Function.Surjective T → P → Q) := by
  classical
  dsimp only
  let M := fromBlocks A B C D
  let p (s : Finset V) :=
    (mixedSelection A B C D s).toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap
  have hdet (s : Finset V) : (p s).toAffineMap.linear.det = (mixedSelection A B C D s).det := by
    change (mixedSelection A B C D s).toEuclideanLin.det = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  constructor
  · rintro ⟨hA, hQ⟩
    refine ⟨continuous_mixedLinearMinMap M, Finset.univ.image p, fun x => ?_, ?_⟩
    · let s := Finset.univ.filter fun i : V => M.toEuclideanLin x (Sum.inr i) ≤ x (Sum.inr i)
      refine ⟨p s, Finset.mem_image_of_mem _ (Finset.mem_univ s),
        eq_mixedSelection_of_switch A B C D s x fun i => ?_⟩
      have hmem : i ∈ s ↔ M.toEuclideanLin x (Sum.inr i) ≤ x (Sum.inr i) := by
        dsimp only [s]
        rw [Finset.mem_filter]
        exact and_iff_right (Finset.mem_univ _)
      by_cases hi : i ∈ s
      · exact ite_eq_left hi ▸ hmem.mp hi
      · exact ite_eq_right hi ▸ le_of_not_ge (mt hmem.mpr hi)
    · have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hA).ne_zero
      rcases lt_or_gt_of_ne hd with hn | hp
      · right
        intro q hq
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hq
        rw [hdet, det_mixedSelection A B C D hA]
        exact mul_neg_of_neg_of_pos hn (hQ s)
      · left
        intro q hq
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hq
        rw [hdet, det_mixedSelection A B C D hA]
        exact mul_pos hp (hQ s)
  · rintro hsurj ⟨_, S, hS, hsgn⟩
    have hmem (s : Finset V) : p s ∈ S := by
      let W : Set E := {x | ∀ i, if i ∈ s then M.toEuclideanLin x (Sum.inr i) < x (Sum.inr i)
        else x (Sum.inr i) < M.toEuclideanLin x (Sum.inr i)}
      have hWo : IsOpen W := by
        have he : W = ⋂ i : V, {x : E | if i ∈ s then
            M.toEuclideanLin x (Sum.inr i) < x (Sum.inr i)
            else x (Sum.inr i) < M.toEuclideanLin x (Sum.inr i)} := by
          ext x
          simp [W]
        rw [he]
        apply isOpen_iInter_of_finite
        intro i
        have hl : Continuous (fun x : E => x (Sum.inr i)) := PiLp.continuous_apply 2 _ _
        have hr := hl.comp M.toEuclideanLin.continuous_of_finiteDimensional
        by_cases hi : i ∈ s
        · simpa only [hi, ite_true, Function.comp_apply] using (isOpen_lt hr hl)
        · simpa only [hi, ite_false, Function.comp_apply] using (isOpen_lt hl hr)
      have hWn : W.Nonempty := by
        obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 fun i : V => if i ∈ s then 1 else -1)
        refine ⟨x, fun i => ?_⟩
        have hi := congrArg (fun y : H => y i) hx
        change x (Sum.inr i) - M.toEuclideanLin x (Sum.inr i) = (if i ∈ s then 1 else -1) at hi
        by_cases hh : i ∈ s <;> simp only [hh, ite_true, ite_false] at hi ⊢ <;> linarith
      apply (p s).mem_finset_of_eqOn_open hWo hWn
      intro x hx
      obtain ⟨q, hq, hval⟩ := hS x
      have he := eq_mixedSelection_of_switch A B C D s x fun i => by
        have hi := hx i
        by_cases hh : i ∈ s <;> simp only [hh, ite_true, ite_false] at hi ⊢ <;> exact hi.le
      exact ⟨q, hq, he.symm.trans hval⟩
    have he : (p ∅).toAffineMap.linear.det = A.det := by
      rw [hdet]
      have hzero : mask (∅ : Finset V) = 0 := by ext i j; simp [mask]
      rw [mixedSelection, hzero]
      simp only [Matrix.zero_mul, sub_zero, zero_add, det_fromBlocks_zero₂₁, det_one, mul_one]
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [← he]
      rcases hsgn with hp | hn
      · exact (hp _ (hmem ∅)).ne'
      · exact (hn _ (hmem ∅)).ne))
    refine ⟨hA, fun s => ?_⟩
    rcases hsgn with hp | hn
    · have h₀ := hp _ (hmem ∅)
      have hs := hp _ (hmem s)
      rw [he] at h₀
      rw [hdet, det_mixedSelection A B C D hA] at hs
      exact pos_of_mul_pos_right hs h₀.le
    · have h₀ := hn _ (hmem ∅)
      have hs := hn _ (hmem s)
      rw [he] at h₀
      rw [hdet, det_mixedSelection A B C D hA] at hs
      exact pos_of_mul_neg_right hs h₀.le

end FacchineiPang.Chapter04
