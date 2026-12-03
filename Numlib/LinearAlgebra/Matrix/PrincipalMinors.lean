/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Nonnegative principal minors and P₀ matrices
-/

open scoped BigOperators
open Set

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every principal minor of a real matrix is nonnegative. -/
def HasNonnegPrincipalMinors (M : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, 0 ≤ (M.submatrix (Subtype.val : s → ι) Subtype.val).det

private theorem det_add_pos_diagonal (M : Matrix ι ι ℝ) (hM : M.HasNonnegPrincipalMinors)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) : 0 < (M + diagonal a).det := by
  classical
  let D := detRowAlternating (n := ι) (R := ℝ)
  change 0 < D (fun i => M i + diagonal a i)
  change 0 < D ((fun i => M i) + (fun i => diagonal a i))
  rw [D.map_add_univ]
  have hterm (s : Finset ι) :
      D (s.piecewise M (diagonal a)) =
        (∏ i, if i ∈ s then 1 else a i) * (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
    let b (i : ι) := if i ∈ s then 1 else a i
    have he : Matrix.of (s.piecewise M (diagonal a)) =
        diagonal b * Matrix.of (s.piecewise M (1 : Matrix ι ι ℝ)) := by
      ext i j
      rw [diagonal_mul]
      by_cases hi : i ∈ s
      · simp [Finset.piecewise, b, hi]
      · simp only [Finset.piecewise, hi, ite_false, Matrix.of_apply, b, diagonal_apply]
        rw [Matrix.one_apply]
        split <;> simp
    change (Matrix.of (s.piecewise M (diagonal a))).det = _
    rw [he, det_mul, det_diagonal]
    have hd := det_piecewise_one_eq_submatrix_det M s
    change (∏ i, b i) * (Matrix.of (s.piecewise M.row (1 : Matrix ι ι ℝ).row)).det = _
    rw [hd]
  refine Finset.sum_pos' (fun s _ => ?_) ⟨∅, by simp, ?_⟩
  · rw [hterm]
    apply mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (hM s)
    split
    · exact zero_le_one
    · exact (ha i).le
  · rw [hterm]
    simp only [Finset.notMem_empty, ite_false, coe_det_isEmpty, Function.const_apply, mul_one]
    exact Finset.prod_pos fun i _ => ha i

/-- If all principal minors are nonnegative, adding the identity gives a
strictly positive determinant. -/
theorem det_one_add_pos_of_hasNonnegPrincipalMinors {M : Matrix ι ι ℝ}
    (hM : M.HasNonnegPrincipalMinors) : 0 < (1 + M).det := by
  rw [add_comm, ← diagonal_one]
  exact det_add_pos_diagonal M hM (fun _ => one_pos)

omit [Fintype ι] in
private theorem HasNonnegPrincipalMinors.submatrix {M : Matrix ι ι ℝ}
    (hM : M.HasNonnegPrincipalMinors) (s : Finset ι) :
    (M.submatrix (Subtype.val : s → ι) Subtype.val).HasNonnegPrincipalMinors := by
  classical
  intro t
  let u : Finset ι := t.image Subtype.val
  let e : t ≃ u := Equiv.ofBijective
    (fun i => ⟨i.val.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩)
    ⟨fun i j h => Subtype.ext (Subtype.ext (congrArg (fun z : u => (z : ι)) h)), fun i => by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp i.property
      exact ⟨⟨j, hj⟩, Subtype.ext hji⟩⟩
  have he : (M.submatrix (Subtype.val : s → ι) Subtype.val).submatrix
      (Subtype.val : t → s) Subtype.val =
      (M.submatrix (Subtype.val : u → ι) Subtype.val).submatrix e e := rfl
  rw [he, det_submatrix_equiv_self]
  exact hM u

private theorem minkernel_support (M : Matrix ι ι ℝ) (hM : M.HasNonnegPrincipalMinors)
    {x : ι → ℝ} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ 0 ≤ x i * (M *ᵥ x) i := by
  classical
  by_contra! h
  let S := Finset.univ.filter (fun i => x i ≠ 0)
  let y : S → ℝ := fun i => x i
  let B : Matrix S S ℝ := M.submatrix Subtype.val Subtype.val
  have hxS (i : S) : x i ≠ 0 := (Finset.mem_filter.mp i.property).2
  have hy : y ≠ 0 := by
    intro hn
    apply hx
    funext i
    by_cases hi : x i = 0
    · exact hi
    · exact congrFun hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hrestrict (i : S) : (B *ᵥ y) i = (M *ᵥ x) i := by
    change (∑ j : S, M i j * x j) = ∑ j, M i j * x j
    rw [Finset.sum_coe_sort (s := S) (f := fun j => M i j * x j)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hzero : x j = 0 := by simpa [S] using hj
    rw [hzero, mul_zero]
  let a (i : S) := - (M *ᵥ x) i / x i
  have ha (i : S) : 0 < a i := by
    have hn := h i (hxS i)
    have hprod : 0 < (-(M *ᵥ x) i) * x i := by nlinarith only [hn]
    have hsq : 0 < (x i) ^ 2 := sq_pos_of_ne_zero (hxS i)
    have he : a i = ((-(M *ᵥ x) i) * x i) / (x i) ^ 2 := by
      dsimp only [a]
      field_simp
    rw [he]
    exact div_pos hprod hsq
  have hBy : (B + diagonal a) *ᵥ y = 0 := by
    funext i
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal, hrestrict]
    change (M *ᵥ x) i + a i * x i = 0
    dsimp only [a]
    rw [div_mul_cancel₀ _ (hxS i), add_neg_cancel]
  exact hy (eq_zero_of_mulVec_eq_zero (det_add_pos_diagonal B (hM.submatrix S) ha).ne' hBy)

omit [DecidableEq ι] in
private theorem principal_sign_of_sign {M : Matrix ι ι ℝ} (s : Finset ι)
    (h : ∀ x : ι → ℝ, x ≠ 0 → ∃ i, x i ≠ 0 ∧ 0 ≤ x i * (M *ᵥ x) i)
    (y : s → ℝ) (hy : y ≠ 0) :
    ∃ i, y i ≠ 0 ∧ 0 ≤ y i * ((M.submatrix Subtype.val Subtype.val : Matrix s s ℝ) *ᵥ y) i := by
  classical
  let x (i : ι) := if hi : i ∈ s then y ⟨i, hi⟩ else 0
  have hxi (i : s) : x i = y i := by simp [x, i.property]
  have hx : x ≠ 0 := by
    intro hn
    apply hy
    funext i
    exact (hxi i).symm.trans (congrFun hn i)
  obtain ⟨i, hi, hp⟩ := h x hx
  have his : i ∈ s := by
    by_contra hn
    exact hi (by simp [x, hn])
  let j : s := ⟨i, his⟩
  have he : ((M.submatrix Subtype.val Subtype.val : Matrix s s ℝ) *ᵥ y) j =
      (M *ᵥ x) i := by
    change (∑ k : s, M i k * y k) = ∑ k, M i k * x k
    simp_rw [← hxi]
    rw [Finset.sum_coe_sort (s := s) (f := fun k => M i k * x k)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp [x, hk]
  exact ⟨j, hxi j ▸ hi, by rw [he, ← hxi j]; exact hp⟩

private theorem det_nonneg_of_sign (M : Matrix ι ι ℝ)
    (h : ∀ x : ι → ℝ, x ≠ 0 → ∃ i, x i ≠ 0 ∧ 0 ≤ x i * (M *ᵥ x) i) :
    0 ≤ M.det := by
  classical
  let p (t : ℝ) := (t • M + (1 - t) • 1).det
  have hlin : Continuous (fun t : ℝ => t • M + (1 - t) • (1 : Matrix ι ι ℝ)) := by fun_prop
  have hc : Continuous p := hlin.matrix_det
  have hp (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : p t ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    obtain ⟨i, hi, hMi⟩ := h x hx
    have he := congrFun hzero i
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul] at he
    have h₁ := mul_nonneg ht.1 hMi
    have h₂ := mul_pos (sub_pos.mpr ht.2) (sq_pos_of_ne_zero hi)
    have he' := congrArg (fun z : ℝ => x i * z) he
    change x i * (t * (M *ᵥ x) i + (1 - t) * x i) = x i * 0 at he'
    nlinarith only [h₁, h₂, he']
  have hpbase : p 0 = 1 := by simp [p]
  have hp1 : p 1 = M.det := by simp [p]
  by_contra! hneg
  have hcon : IsConnected (p '' Icc (0 : ℝ) 1) :=
    (isConnected_Icc zero_le_one).image _ hc.continuousOn
  have hp0 : (0 : ℝ) ∈ p '' Icc (0 : ℝ) 1 :=
    hcon.isPreconnected.ordConnected.out
      (show p 1 ∈ p '' Icc (0 : ℝ) 1 from ⟨1, by simp, rfl⟩)
      (show p 0 ∈ p '' Icc (0 : ℝ) 1 from ⟨0, by simp, rfl⟩)
      (by simp [hpbase, hp1, hneg.le])
  obtain ⟨t, ht, hzero⟩ := hp0
  have ht1 : t ≠ 1 := fun he => hneg.ne (by simpa [he, hp1] using hzero)
  exact hp t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ hzero

/-- A real matrix has nonnegative principal minors if and only if it has
the P₀ coordinate sign property. -/
theorem hasNonnegPrincipalMinors_iff_mulVec_sign (M : Matrix ι ι ℝ) :
    M.HasNonnegPrincipalMinors ↔
      ∀ x : ι → ℝ, x ≠ 0 → ∃ i, x i ≠ 0 ∧ 0 ≤ x i * (M *ᵥ x) i := by
  refine ⟨fun h x hx => minkernel_support M h hx, fun h s => ?_⟩
  exact det_nonneg_of_sign _ (principal_sign_of_sign s h)

end Matrix
