/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.PrincipalSchur
import Numlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Signed principal determinants and Schur complements
-/

open Set Topology

namespace Matrix

variable {ι : Type*} [DecidableEq ι]

/-- Positive determinants of all degenerate Schur subblocks, together
with nonsingularity of the free block, are equivalent to the corresponding
principal extensions of the free block having a common nonzero sign. -/
theorem principalSchur_positive_iff_principalSigns (A : Matrix ι ι ℝ)
    (g b : Finset ι) (hgb : Disjoint g b) :
    ((IsUnit (A.submatrix (Subtype.val : g → ι) Subtype.val : Matrix g g ℝ)) ∧
      ∀ t ⊆ b, 0 < (A.principalSchur g t).det) ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : Finset ι, g ⊆ s → s ⊆ g ∪ b →
        0 < σ * (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  let D (s : Finset ι) := (A.submatrix (Subtype.val : s → ι) Subtype.val).det
  constructor
  · rintro ⟨hU, hP⟩
    have hD : D g ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
    have hs (s : Finset ι) (hgs : g ⊆ s) (hsb : s ⊆ g ∪ b) : 0 < (A.principalSchur g (s \ g)).det :=
      hP _ (fun i hi => (Finset.mem_union.mp (hsb (Finset.mem_sdiff.mp hi).1)).resolve_left
        (Finset.mem_sdiff.mp hi).2)
    rcases lt_or_gt_of_ne hD with hn | hp
    · refine ⟨-1, Or.inr rfl, fun s hgs hsb => ?_⟩
      change 0 < -1 * D s
      dsimp only [D]
      rw [neg_one_mul, det_principal_eq_det_mul_det_principalSchur A g s hgs hU]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hn (hs s hgs hsb))
    · refine ⟨1, Or.inl rfl, fun s hgs hsb => ?_⟩
      change 0 < 1 * D s
      dsimp only [D]
      rw [one_mul, det_principal_eq_det_mul_det_principalSchur A g s hgs hU]
      exact mul_pos hp (hs s hgs hsb)
  · rintro ⟨σ, _, h⟩
    have hp : 0 < σ * D g := h g (Finset.Subset.refl _) Finset.subset_union_left
    have hU : IsUnit (A.submatrix (Subtype.val : g → ι) Subtype.val : Matrix g g ℝ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hp.ne'))
    refine ⟨hU, fun t ht => ?_⟩
    have hD : 0 < σ * D (g ∪ t) :=
      h _ Finset.subset_union_left (Finset.union_subset_union (Finset.Subset.refl _) ht)
    have he : (g ∪ t) \ g = t := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun hi => ⟨Or.inr hi,
        fun hg => Finset.disjoint_left.mp hgb hg (ht hi)⟩⟩
    dsimp only [D] at hp hD
    rw [det_principal_eq_det_mul_det_principalSchur A g (g ∪ t) Finset.subset_union_left hU,
      he, ← mul_assoc] at hD
    exact pos_of_mul_pos_right hD hp.le

/-- Nonnegative principal minors of a restricted block are the ambient
nonnegative principal minors indexed by its subsets. -/
theorem hasNonnegPrincipalMinors_submatrix_iff (A : Matrix ι ι ℝ) (S : Finset ι) :
    (A.submatrix (Subtype.val : S → ι) Subtype.val).HasNonnegPrincipalMinors ↔
      ∀ T ⊆ S, 0 ≤ (A.submatrix (Subtype.val : T → ι) Subtype.val).det := by
  classical
  have hd (t : Finset S) :
      ((A.submatrix (Subtype.val : S → ι) Subtype.val).submatrix
        (Subtype.val : t → S) Subtype.val).det =
          (A.submatrix (Subtype.val : t.image Subtype.val → ι) Subtype.val).det := by
    let s := t.image Subtype.val
    let e : t ≃ s := Equiv.ofBijective
      (fun i => ⟨i.val.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩)
      ⟨fun i j h => Subtype.ext (Subtype.ext (congrArg (fun z : s => (z : ι)) h)), fun i => by
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp i.property
        exact ⟨⟨j, hj⟩, Subtype.ext hji⟩⟩
    change ((A.submatrix (Subtype.val : s → ι) Subtype.val).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self]
  constructor
  · intro h T hT
    let t : Finset S := Finset.univ.filter (fun i : S => (i : ι) ∈ T)
    have he : t.image Subtype.val = T := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
      · intro hi
        exact Finset.mem_image.mpr ⟨⟨i, hT hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hh := h t
    rwa [hd t, he] at hh
  · intro h t
    rw [hd t]
    exact h _ (fun i hi => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property)

/-- A matrix has positive principal minors precisely when every nonzero vector
has a coordinate whose product with the corresponding image is positive. -/
theorem hasPositivePrincipalMinors_iff_mulVec_sign [Fintype ι] (A : Matrix ι ι ℝ) :
    (∀ S : Finset ι, 0 < (A.submatrix (Subtype.val : S → ι) Subtype.val).det) ↔
      ∀ v : ι → ℝ, v ≠ 0 → ∃ i, 0 < v i * (A *ᵥ v) i := by
  constructor
  · intro h v hv
    let p (S : Finset ι) (t : ℝ) :=
      ((A - t • (1 : Matrix ι ι ℝ)).submatrix (Subtype.val : S → ι) Subtype.val).det
    have hp (S : Finset ι) : Continuous (p S) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      change Continuous (fun t : ℝ => A i j - t * (1 : Matrix ι ι ℝ) i j)
      fun_prop
    have hnear (S : Finset ι) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < p S t :=
      continuousAt_const.eventually_lt (hp S).continuousAt (by simpa [p] using h S)
    have hnear' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ S, 0 < p S t :=
      (Filter.eventually_all.mpr hnear).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hp⟩ := (hpos.and hnear').exists
    obtain ⟨i, hi, hvi⟩ := (hasNonnegPrincipalMinors_iff_mulVec_sign _).mp
      (show (A - t • (1 : Matrix ι ι ℝ)).HasNonnegPrincipalMinors from fun S => (hp S).le) v hv
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hvi
    have hstrict : 0 < t * (v i * v i) := mul_pos ht (mul_self_pos.mpr hi)
    refine ⟨i, ?_⟩
    nlinarith only [hvi, hstrict]
  · intro h S
    have hA : A.HasNonnegPrincipalMinors :=
      (hasNonnegPrincipalMinors_iff_mulVec_sign A).mpr fun v hv => by
        obtain ⟨i, hi⟩ := h v hv
        exact ⟨i, left_ne_zero_of_mul hi.ne', hi.le⟩
    refine lt_of_le_of_ne (hA S) ?_
    intro hdet
    let B : Matrix S S ℝ := A.submatrix Subtype.val Subtype.val
    obtain ⟨u, hu, hz⟩ := (exists_mulVec_eq_zero_iff (M := B)).mpr hdet.symm
    let v (i : ι) := if hi : i ∈ S then u ⟨i, hi⟩ else 0
    have hv : v ≠ 0 := by
      intro he
      apply hu
      funext i
      simpa only [v, dite_eq_left i.property, Pi.zero_apply] using congrFun he i.val
    obtain ⟨i, hP⟩ := h v hv
    have hi : i ∈ S := by
      by_contra hn
      simp [v, hn] at hP
    have hrestr : (A *ᵥ v) i = (B *ᵥ u) ⟨i, hi⟩ := by
      change (∑ j, A i j * v j) = ∑ j : S, A i j * u j
      calc
        _ = ∑ j ∈ S, A i j * v j := (Finset.sum_subset (Finset.subset_univ S)
          (fun j _ hj => by simp [v, hj])).symm
        _ = _ := by
          rw [← Finset.sum_coe_sort (s := S) (f := fun j => A i j * v j)]
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [v]
          rw [dite_eq_left j.property]
    rw [hrestr, hz, Pi.zero_apply, mul_zero] at hP
    exact (lt_irrefl _ hP)

end Matrix
