/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthDuality

/-!
# Ye, Section 9.1: Irreducibility of von Neumann growth models

Assumption 9.3 in the available OCR text of [ye1997interior] says
“(proper) subset” without excluding the empty set. Assumption 9.2
then makes the literal condition impossible. The nonempty proper
subset interpretation gives the asserted implication to Assumption 9.4.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*}

/-- Under Assumption 9.2 the empty set of rows and all columns give a
certificate against the literal quantifiers of Assumption 9.3. -/
theorem not_growthIrreducible_of_noZeroOutputRow [Nonempty m]
    {A B : Matrix m n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hrow : growthNoZeroOutputRow B) : ¬ growthIrreducible A B := by
  intro h
  apply h
  refine ⟨∅, univ, ?_, ?_, fun i _ => ?_⟩
  · exact empty_ne_univ
  · simp
  · obtain ⟨j, hj⟩ := hrow i
    exact ⟨j, mem_univ j, lt_of_le_of_ne (hB i j) hj.symm⟩

/-- Assumption 9.3 of [ye1997interior] interpreted with a nonempty proper
subset of goods. The excluded row set must contain a good omitted from the
activity. -/
def growthIrreducibleNonempty (A B : Matrix m n ℝ) : Prop :=
  ¬ ∃ (S : Set m) (T : Set n), S.Nonempty ∧ S ≠ univ ∧
    (∀ i ∈ S, ∀ j ∈ T, A i j = 0) ∧ (∀ i ∉ S, ∃ j ∈ T, 0 < B i j)

variable [Fintype n]

/-- The nonempty proper subset interpretation of Assumption 9.3 ensures
positive activity at every normalized intensity feasible at a positive factor.
Rows with zero activity would give the excluded subset and the active
columns would give its reducibility certificate. -/
theorem growthIrreducibleNonempty_positive_activity
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : growthNoZeroInputColumn A) (hirr : growthIrreducibleNonempty A B)
    {γ : ℝ} (hγ : 0 < γ) {y : n → ℝ} (hy : y ∈ growthLevelSet A B γ) :
    ∀ i, 0 < ((B + A) *ᵥ y) i := by
  let S : Set m := {i | ((B + A) *ᵥ y) i = 0}
  let T : Set n := {j | 0 < y j}
  have hA0 (i : m) : 0 ≤ (A *ᵥ y) i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hy.2.1 j)
  have hB0 (i : m) : 0 ≤ (B *ᵥ y) i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hy.2.1 j)
  have hπ (i : m) : ((B + A) *ᵥ y) i = (B *ᵥ y) i + (A *ᵥ y) i := by
    rw [add_mulVec]
    rfl
  have hπ0 (i : m) : 0 ≤ ((B + A) *ᵥ y) i := by
    rw [hπ]
    exact add_nonneg (hB0 i) (hA0 i)
  have hT : T.Nonempty := by
    by_contra he
    have h : ∀ j, y j = 0 := fun j =>
      le_antisymm (le_of_not_gt (fun hj => he ⟨j, hj⟩)) (hy.2.1 j)
    have hs := hy.1
    simp only [h, Finset.sum_const_zero, zero_ne_one] at hs
  intro i
  by_contra! hi
  have hS : S.Nonempty := ⟨i, le_antisymm hi (hπ0 i)⟩
  have hproper : S ≠ univ := by
    obtain ⟨j, hj⟩ := hT
    obtain ⟨k, hk⟩ := hcol j
    have hAk : 0 < (A *ᵥ y) k :=
      (mul_pos (lt_of_le_of_ne (hA k j) hk.symm) hj).trans_le
        (Finset.single_le_sum (fun l _ => mul_nonneg (hA k l) (hy.2.1 l)) (Finset.mem_univ j))
    have hp : 0 < ((B + A) *ᵥ y) k := by
      rw [hπ]
      exact add_pos_of_nonneg_of_pos (hB0 k) hAk
    intro hall
    have hz : k ∈ S := hall.symm ▸ mem_univ k
    exact hp.ne' hz
  apply hirr
  refine ⟨S, T, hS, hproper, ?_, ?_⟩
  · intro k hk j hj
    have hzero : (A *ᵥ y) k = 0 := by
      change ((B + A) *ᵥ y) k = 0 at hk
      rw [hπ] at hk
      exact le_antisymm (by linarith only [hk, hB0 k]) (hA0 k)
    have hle : A k j * y j ≤ (A *ᵥ y) k :=
      Finset.single_le_sum (fun l _ => mul_nonneg (hA k l) (hy.2.1 l)) (Finset.mem_univ j)
    have hp := le_antisymm (hle.trans_eq hzero) (mul_nonneg (hA k j) (hy.2.1 j))
    exact (mul_eq_zero.mp hp).resolve_right (show 0 < y j from hj).ne'
  · intro k hk
    have hpk : 0 < ((B + A) *ᵥ y) k := lt_of_le_of_ne (hπ0 k) (Ne.symm hk)
    have hBpos : 0 < (B *ᵥ y) k := by
      have hf := hy.2.2 k
      rw [sub_mulVec, smul_mulVec] at hf
      change 0 ≤ (B *ᵥ y) k - γ * (A *ᵥ y) k at hf
      rw [hπ] at hpk
      by_contra! hb
      have hApos : 0 < (A *ᵥ y) k := by linarith only [hb, hpk]
      exact (mul_pos hγ hApos).not_ge (by linarith only [hb, hf])
    by_contra! hn
    have hz (j : n) : B k j * y j = 0 := by
      rcases (hy.2.1 j).eq_or_lt with he | he
      · rw [← he, mul_zero]
      · rw [le_antisymm (hn j he) (hB k j), zero_mul]
    have hs : (B *ᵥ y) k = 0 := by
      change (∑ j, B k j * y j) = 0
      simp only [hz, Finset.sum_const_zero]
    exact hBpos.ne' hs

variable [Nonempty n]

/-- The corrected Assumption 9.3 implies Assumption 9.4 at an attained
optimum under the standing no-zero row and column conditions. -/
theorem growthPositiveOptimalActivity_of_irreducibleNonempty [Finite m]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : growthNoZeroInputColumn A) (hrow : growthNoZeroOutputRow B)
    (hirr : growthIrreducibleNonempty A B)
    {γstar : ℝ} (hγ : IsGreatest (growthFactors A B) γstar) :
    growthPositiveOptimalActivity A B γstar := by
  obtain ⟨u, hu⟩ := strictGrowthLevelSet_nonempty_of_nonpos hA hB hrow le_rfl
  have hpos : 0 < γstar := lt_growthFactor_of_strictLevel hγ hu
  obtain ⟨y, hy⟩ := mem_growthFactors_iff_level_nonempty.mp hγ.1
  exact ⟨y, hy, growthIrreducibleNonempty_positive_activity hA hB hcol hirr hpos hy⟩

/-- Irreducibility with nonempty proper row sets rules out overlap of the
primal and dual growth factors. -/
theorem growthDualFactor_eq_growthFactor_of_irreducibleNonempty [Fintype m] [Nonempty m]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : growthNoZeroInputColumn A) (hrow : growthNoZeroOutputRow B)
    (hirr : growthIrreducibleNonempty A B)
    {γstar ηstar : ℝ} (hγ : IsGreatest (growthFactors A B) γstar)
    (hη : IsLeast (dualGrowthFactors A B) ηstar) : ηstar = γstar :=
  growthDualFactor_eq_growthFactor_of_positiveActivity hA hB hrow hγ hη
    (growthPositiveOptimalActivity_of_irreducibleNonempty hA hB hcol hrow hirr hγ)

end Ye
