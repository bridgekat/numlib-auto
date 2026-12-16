/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Ye, Section 5.3.1: Skew-symmetric linear programs

Proposition 5.5 of [ye1997interior]: for a skew-symmetric matrix $\tilde A$ and
$\tilde b = -\tilde c$, the program $\min \tilde c^T\tilde u$ subject to
$\tilde A\tilde u \ge \tilde b$, $\tilde u \ge 0$ is equivalent to its dual. This module writes the
program in standard form with a surplus vector and proves the proposition.

## Main definitions

* §5.3.1, `Ye.skewSymmetricProgram`: the skew-symmetric program in standard form.

## Main results

* Proposition 5.5, `Ye.proposition_5_5`: the program and its dual have the same feasible set, the
  two objectives sum to zero at each feasible point, and if the feasible set is nonempty both
  optimal values are zero and attained.
-/

namespace Ye

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **§5.3.1** of [ye1997interior]. The standard form of minimizing $c^Tu$
subject to $Au\ge -c$ and $u\ge0$, with a nonnegative surplus vector. -/
def skewSymmetricProgram (A : Matrix n n ℝ) (c : n → ℝ) : LinearProgram n (n ⊕ n) :=
  ⟨fromCols A (-(1 : Matrix n n ℝ)), -c, Sum.elim c 0⟩

/-- The inequality-form primal feasible set of the skew-symmetric program. -/
def skewSymmetricPrimalFeasible (A : Matrix n n ℝ) (c : n → ℝ) : Set (n → ℝ) :=
  {u | -c ≤ A *ᵥ u ∧ 0 ≤ u}

/-- The inequality-form dual feasible set of the program. -/
def skewSymmetricDualFeasible (A : Matrix n n ℝ) (c : n → ℝ) : Set (n → ℝ) :=
  {y | Aᵀ *ᵥ y ≤ c ∧ 0 ≤ y}

/-- The nonnegative surplus vector is determined by the original primal point. -/
theorem skewSymmetricProgram_primalFeasible (A : Matrix n n ℝ) (c u v : n → ℝ) :
    Sum.elim u v ∈ (skewSymmetricProgram A c).primalFeasible ↔
      u ∈ skewSymmetricPrimalFeasible A c ∧ v = A *ᵥ u + c := by
  rw [LinearProgram.mem_primalFeasible]
  change (fromCols A (-(1 : Matrix n n ℝ)) *ᵥ Sum.elim u v = -c ∧ 0 ≤ Sum.elim u v) ↔ _
  rw [fromCols_mulVec_sumElim, neg_mulVec, one_mulVec, ← sub_eq_add_neg]
  constructor
  · rintro ⟨h, hpos⟩
    have hv : v = A *ᵥ u + c := by
      have he := sub_eq_iff_eq_add.mp h
      rw [he]
      abel
    refine ⟨⟨fun i ↦ ?_, fun i ↦ hpos (Sum.inl i)⟩, hv⟩
    have hi : 0 ≤ v i := hpos (Sum.inr i)
    rw [hv, Pi.add_apply] at hi
    exact (neg_le_iff_add_nonneg).mpr hi
  · rintro ⟨⟨ha, hu⟩, rfl⟩
    refine ⟨by abel, fun i ↦ ?_⟩
    cases i with
    | inl i => exact hu i
    | inr i =>
      change 0 ≤ (A *ᵥ u) i + c i
      exact (neg_le_iff_add_nonneg).mp (ha i)

/-- The projected dual system is $A^Ty\le c$ and $y\ge0$. -/
theorem skewSymmetricProgram_dualFeasible (A : Matrix n n ℝ) (c y : n → ℝ) :
    (∃ w, (y, w) ∈ (skewSymmetricProgram A c).dualFeasible) ↔
      y ∈ skewSymmetricDualFeasible A c := by
  have hl (i : n) : ((fromCols A (-(1 : Matrix n n ℝ)))ᵀ *ᵥ y) (Sum.inl i) = (Aᵀ *ᵥ y) i := rfl
  have hr (i : n) : ((fromCols A (-(1 : Matrix n n ℝ)))ᵀ *ᵥ y) (Sum.inr i) = -y i := by
    change (((-(1 : Matrix n n ℝ))ᵀ) *ᵥ y) i = -y i
    simp [neg_mulVec]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have he := congrFun hw.1 (Sum.inl i)
      change ((fromCols A (-(1 : Matrix n n ℝ)))ᵀ *ᵥ y) (Sum.inl i) + w (Sum.inl i) = c i at he
      rw [hl] at he
      have hp : 0 ≤ w (Sum.inl i) := hw.2 _
      linarith only [he, hp]
    · have he := congrFun hw.1 (Sum.inr i)
      change ((fromCols A (-(1 : Matrix n n ℝ)))ᵀ *ᵥ y) (Sum.inr i) + w (Sum.inr i) = 0 at he
      rw [hr] at he
      have hp : 0 ≤ w (Sum.inr i) := hw.2 _
      change 0 ≤ y i
      linarith only [he, hp]
  · rintro ⟨hy, hpos⟩
    refine ⟨Sum.elim (c - Aᵀ *ᵥ y) y, funext fun i ↦ ?_, fun i ↦ ?_⟩
    · cases i with
      | inl i =>
        change ((fromCols A (-(1 : Matrix n n ℝ)))ᵀ *ᵥ y) (Sum.inl i) + (c - Aᵀ *ᵥ y) i = c i
        rw [hl, Pi.sub_apply]
        abel
      | inr i =>
        change ((fromCols A (-(1 : Matrix n n ℝ)))ᵀ *ᵥ y) (Sum.inr i) + y i = 0
        rw [hr, neg_add_cancel]
    · cases i with
      | inl i => exact sub_nonneg.mpr (hy i)
      | inr i => exact hpos i

omit [DecidableEq n] in
/-- **Proposition 5.5** of [ye1997interior]. The skew-symmetric program and
its inequality-form dual have the same feasible set. Their objective values
at the same point sum to zero. If the common feasible set is nonempty,
both optimal objective values are zero and are attained. -/
theorem proposition_5_5 (A : Matrix n n ℝ) (c : n → ℝ) (hA : Aᵀ = -A) :
    skewSymmetricPrimalFeasible A c = skewSymmetricDualFeasible A c ∧
      (∀ u, c ⬝ᵥ u + (-c) ⬝ᵥ u = 0) ∧
      ((skewSymmetricPrimalFeasible A c).Nonempty →
        ∃ u ∈ skewSymmetricPrimalFeasible A c, c ⬝ᵥ u = 0 ∧
          IsMinOn (c ⬝ᵥ ·) (skewSymmetricPrimalFeasible A c) u ∧
          IsMaxOn ((-c) ⬝ᵥ ·) (skewSymmetricDualFeasible A c) u) := by
  classical
  have heq : skewSymmetricPrimalFeasible A c = skewSymmetricDualFeasible A c := by
    ext y
    change (-c ≤ A *ᵥ y ∧ 0 ≤ y) ↔ (Aᵀ *ᵥ y ≤ c ∧ 0 ≤ y)
    rw [hA, neg_mulVec]
    apply and_congr_left'
    constructor
    · intro h i
      change -(A *ᵥ y) i ≤ c i
      have hi : -c i ≤ (A *ᵥ y) i := h i
      linarith only [hi]
    · intro h i
      change -c i ≤ (A *ᵥ y) i
      have hi : -(A *ᵥ y) i ≤ c i := h i
      linarith only [hi]
  have hobj (u : n → ℝ) : c ⬝ᵥ u + (-c) ⬝ᵥ u = 0 := by
    rw [neg_dotProduct, add_neg_cancel]
  have hnonneg {u : n → ℝ} (hu : u ∈ skewSymmetricPrimalFeasible A c) : 0 ≤ c ⬝ᵥ u := by
    have hzero : u ⬝ᵥ (A *ᵥ u) = 0 := by
      have he : u ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ u) := by
        rw [dotProduct_transpose_mulVec, dotProduct_comm]
      rw [hA, neg_mulVec, dotProduct_neg] at he
      linarith only [he]
    have hle : (-c) ⬝ᵥ u ≤ (A *ᵥ u) ⬝ᵥ u := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hu.1 i) (hu.2 i)
    rw [neg_dotProduct, dotProduct_comm (A *ᵥ u), hzero] at hle
    exact neg_nonpos.mp hle
  refine ⟨heq, hobj, ?_⟩
  rintro ⟨u₀, hu₀⟩
  let P := skewSymmetricProgram A c
  have hp : P.primalFeasible.Nonempty :=
    ⟨_, (skewSymmetricProgram_primalFeasible A c u₀ _).mpr ⟨hu₀, rfl⟩⟩
  have hd : P.dualFeasible.Nonempty := by
    rw [heq] at hu₀
    obtain ⟨w, hw⟩ := (skewSymmetricProgram_dualFeasible A c u₀).mpr hu₀
    exact ⟨(u₀, w), hw⟩
  obtain ⟨z, hz, ys, hys, hv⟩ := P.lp_duality_theorem_1_13 hp hd
  let u := z ∘ Sum.inl
  let w := z ∘ Sum.inr
  have hz' : Sum.elim u w = z := by
    funext i
    cases i <;> rfl
  have hu : u ∈ skewSymmetricPrimalFeasible A c :=
    ((skewSymmetricProgram_primalFeasible A c u w).mp (hz' ▸ hz.1)).1
  have hys' : ys.1 ∈ skewSymmetricPrimalFeasible A c :=
    heq ▸ (skewSymmetricProgram_dualFeasible A c ys.1).mp ⟨ys.2, hys.1⟩
  have hpr : P.primalObjective z = c ⬝ᵥ u := by
    change Sum.elim c 0 ⬝ᵥ z = c ⬝ᵥ u
    rw [← hz', sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
  have hdu : P.dualObjective ys = (-c) ⬝ᵥ ys.1 := rfl
  rw [hpr, hdu, neg_dotProduct] at hv
  have huv : c ⬝ᵥ u = 0 := le_antisymm (hv ▸ neg_nonpos.mpr (hnonneg hys')) (hnonneg hu)
  refine ⟨u, hu, huv, isMinOn_iff.mpr fun z hz ↦ ?_, isMaxOn_iff.mpr fun y hy ↦ ?_⟩
  · exact huv ▸ hnonneg hz
  · rw [neg_dotProduct, neg_dotProduct, huv, neg_zero]
    exact neg_nonpos.mpr (hnonneg (heq ▸ hy))

end Ye
