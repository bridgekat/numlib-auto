/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.PrincipalMinors
import Numlib.LinearAlgebra.Matrix.Semicopositive

/-!
# Principal-minor and semicopositivity implications

Source: [facchinei2003finite], Volume II, §9.1.2.
-/

open Filter Matrix Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "V" => Fin n → ℝ

/-- Proposition 9.1.17(a)–(c). Nonnegative quadratic values imply the
P₀ condition, and the P₀ condition implies semicopositivity. -/
theorem proposition_9_1_17_weak_implications (M : Matrix (Fin n) (Fin n) ℝ) :
    ((∀ x : V, 0 ≤ x ⬝ᵥ (M *ᵥ x)) → M.HasNonnegPrincipalMinors) ∧
    (M.HasNonnegPrincipalMinors → ∀ x : V, x ≠ 0 → (∀ i, 0 ≤ x i) →
      ∃ i, 0 < x i ∧ 0 ≤ (M *ᵥ x) i) := by
  constructor
  · intro h
    apply (M.hasNonnegPrincipalMinors_iff_mulVec_sign).mpr
    intro x hx
    by_contra! hn
    have hneg (i : Fin n) : 0 ≤ -(x i * (M *ᵥ x) i) := by
      by_cases hi : x i = 0
      · simp [hi]
      · exact neg_nonneg.mpr (hn i hi).le
    have hex : ∃ i, x i ≠ 0 := by
      by_contra! hzero
      exact hx (funext hzero)
    obtain ⟨i, hi⟩ := hex
    have hsum := Finset.sum_pos' (fun j _ ↦ hneg j)
      ⟨i, Finset.mem_univ i, neg_pos.mpr (hn i hi)⟩
    rw [Finset.sum_neg_distrib] at hsum
    exact (neg_pos.mp hsum).not_ge (h x)
  · intro h x hx hxpos
    obtain ⟨i, hi, hiM⟩ := (M.hasNonnegPrincipalMinors_iff_mulVec_sign).mp h x hx
    have hip := lt_of_le_of_ne (hxpos i) hi.symm
    exact ⟨i, hip, nonneg_of_mul_nonneg_right hiM hip⟩

/-- Proposition 9.1.17(a′) implies (b′). A principal block cannot have
a nonzero kernel when the quadratic form is positive on nonzero vectors. -/
theorem proposition_9_1_17_pos_def_implies_p (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ x : V, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    ∀ s : Finset (Fin n), 0 < (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  classical
  have hweak := (proposition_9_1_17_weak_implications M).1 (fun x ↦ by
    obtain rfl | hx := eq_or_ne x 0
    · simp
    · exact (h x hx).le)
  intro s
  apply lt_of_le_of_ne (hweak s)
  intro hdet
  let B : Matrix s s ℝ := M.submatrix Subtype.val Subtype.val
  obtain ⟨y, hy, hBy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show B.det = 0 from hdet.symm)
  let x (i : Fin n) := if hi : i ∈ s then y ⟨i, hi⟩ else 0
  have hx : x ≠ 0 := fun hzero ↦ hy (funext fun i ↦ by
    simpa [x, i.property] using congrFun hzero i.val)
  have hmul (i : s) : (M *ᵥ x) i = (B *ᵥ y) i := by
    change (∑ j : Fin n, M i j * x j) = ∑ j : s, M i j * y j
    have hxi (j : s) : x j = y j := by simp [x, j.property]
    simp_rw [← hxi]
    rw [Finset.sum_coe_sort (s := s) (f := fun j ↦ M i j * x j)]
    exact (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by simp [x, hj])).symm
  have he : x ⬝ᵥ (M *ᵥ x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · rw [hmul ⟨i, hi⟩, hBy, Pi.zero_apply, mul_zero]
    · simp [x, hi]
  exact (h x hx).ne' he

/-- Proposition 9.1.17(b′) implies (c′). A small negative diagonal shift
retains all principal signs, yielding strict semicopositivity of the original matrix. -/
theorem proposition_9_1_17_p_implies_strictly_semicopositive
    (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ s : Finset (Fin n), 0 < (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det) :
    ∀ x : V, x ≠ 0 → (∀ i, 0 ≤ x i) → ∃ i, 0 < x i ∧ 0 < (M *ᵥ x) i := by
  let B (t : ℝ) := M - t • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hc : Continuous B := continuous_const.sub (continuous_id.smul continuous_const)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), (B t).HasNonnegPrincipalMinors := by
    apply Filter.eventually_all.mpr
    intro s
    let f (t : ℝ) := ((B t).submatrix (Subtype.val : s → Fin n) Subtype.val).det
    have hf : Continuous f := (hc.matrix_submatrix _ _).matrix_det
    have hf0 : 0 < f 0 := by simpa [f, B] using h s
    exact (hf.continuousAt.eventually (isOpen_Ioi.mem_nhds (show f 0 ∈ Ioi 0 from hf0))).mono
      fun _ ht ↦ ht.le
  have he' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (B t).HasNonnegPrincipalMinors :=
    he.filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hBt⟩ := (hlt.and he').exists
  intro x hx hxpos
  obtain ⟨i, hi, hBi⟩ := (proposition_9_1_17_weak_implications (B t)).2 hBt x hx hxpos
  change 0 ≤ ((M - t • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) i at hBi
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hBi
  exact ⟨i, hi, (mul_pos ht hi).trans_le (sub_nonneg.mp hBi)⟩

/-- Proposition 9.1.17. Positive (semi)definiteness is expressed by the
quadratic form, allowing nonsymmetric matrices. In the S₀ condition the
principal blocks are nonempty, since S₀ requires a nonzero witness. -/
theorem proposition_9_1_17 (M : Matrix (Fin n) (Fin n) ℝ) :
    ((∀ x : V, 0 ≤ x ⬝ᵥ (M *ᵥ x)) → M.HasNonnegPrincipalMinors) ∧
    (M.HasNonnegPrincipalMinors → M.IsSemicopositive) ∧
    (M.IsSemicopositive ↔ ∀ s : Finset (Fin n), s.Nonempty →
      (M.submatrix (Subtype.val : s → Fin n) Subtype.val : Matrix s s ℝ).IsSZero) ∧
    ((∀ x : V, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) →
      ∀ s : Finset (Fin n), 0 < (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det) ∧
    ((∀ s : Finset (Fin n), 0 < (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det) →
      M.IsStrictlySemicopositive) ∧
    (M.IsStrictlySemicopositive ↔ ∀ s : Finset (Fin n),
      (M.submatrix (Subtype.val : s → Fin n) Subtype.val : Matrix s s ℝ).IsS) :=
  ⟨(proposition_9_1_17_weak_implications M).1, (proposition_9_1_17_weak_implications M).2,
    M.isSemicopositive_iff_principal_isSZero, proposition_9_1_17_pos_def_implies_p M,
    proposition_9_1_17_p_implies_strictly_semicopositive M,
    M.isStrictlySemicopositive_iff_principal_isS⟩

end FacchineiPang.Chapter09
