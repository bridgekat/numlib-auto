/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section01.Initialization

/-!
# Ye, Section 8.1.1: Extending the primal iterate by one slab

Appending the reciprocal half-width in both new coordinates retains
strict primal feasibility. The normalized objective increases by two,
and the potential decrease relative to the canonical initialization
is preserved [ye1997interior].
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye.NestedPolytopes

variable {m : Type*} [Fintype m] {n k : ℕ} (P : NestedPolytopes m n)

/-- Append the new slab's reciprocal half-width in both new coordinates. -/
noncomputable def extendPrimal (hk : k + 1 ≤ n) (x : Fin k × Bool → ℝ) :
    Fin (k + 1) × Bool → ℝ :=
  fun j => Fin.snoc (α := fun _ : Fin (k + 1) => ℝ) (fun i => x (i, j.2))
    (P.halfWidth (Fin.castLE hk (Fin.last k)))⁻¹ j.1

/-- The extended vector keeps the old coordinates of the first $k$ slabs. -/
@[simp]
theorem extendPrimal_castSucc (hk : k + 1 ≤ n) (x : Fin k × Bool → ℝ)
    (j : Fin k) (b : Bool) :
    P.extendPrimal hk x (j.castSucc, b) = x (j, b) := by
  simp [extendPrimal]

/-- Both coordinates of the new slab equal its reciprocal half-width. -/
@[simp]
theorem extendPrimal_last (hk : k + 1 ≤ n) (x : Fin k × Bool → ℝ) (b : Bool) :
    P.extendPrimal hk x (Fin.last k, b) = (P.halfWidth (Fin.castLE hk (Fin.last k)))⁻¹ := by
  simp [extendPrimal]

/-- The columns of the first $k$ slabs are unchanged when a slab is appended. -/
@[simp]
theorem slabMatrix_castSucc (hk : k + 1 ≤ n) (i : m) (j : Fin k) (b : Bool) :
    P.slabMatrix hk i (j.castSucc, b) = P.slabMatrix (Nat.le_of_succ_le hk) i (j, b) :=
  rfl

/-- The right-hand sides of the first $k$ slabs are unchanged when a slab is appended. -/
@[simp]
theorem slabRhs_castSucc (hk : k + 1 ≤ n) (j : Fin k) (b : Bool) :
    P.slabRhs hk (j.castSucc, b) = P.slabRhs (Nat.le_of_succ_le hk) (j, b) :=
  rfl

/-- Extending the canonical initialization gives the canonical
initialization for the larger prefix. -/
theorem extendPrimal_initialPrimal (hk : k + 1 ≤ n) :
    P.extendPrimal hk (P.initialPrimal (Nat.le_of_succ_le hk)) = P.initialPrimal hk := by
  funext p
  rcases p with ⟨j, b⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [P.extendPrimal_last]
    rfl
  · rw [P.extendPrimal_castSucc]
    rfl

/-- The two new columns cancel at the appended vector. -/
theorem extendPrimal_mulVec (hk : k + 1 ≤ n) (x : Fin k × Bool → ℝ) :
    P.slabMatrix hk *ᵥ P.extendPrimal hk x = P.slabMatrix (Nat.le_of_succ_le hk) *ᵥ x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ b : Bool, P.slabMatrix hk i (Fin.last k, b) *
      (P.halfWidth (Fin.castLE hk (Fin.last k)))⁻¹) = 0 := by
    simp [slabMatrix]
  simp only [P.extendPrimal_castSucc, P.slabMatrix_castSucc, P.extendPrimal_last, hlast,
    add_zero]

/-- A feasible primal point stays feasible after adding the two
reciprocal half-width coordinates. -/
theorem extendPrimal_mem_primalCone {ε : ℝ} (hε : P.HasMargin ε) (hk : k + 1 ≤ n)
    {x : Fin k × Bool → ℝ}
    (hx : x ∈ primalAnalyticCone (P.slabMatrix (Nat.le_of_succ_le hk))) :
    P.extendPrimal hk x ∈ primalAnalyticCone (P.slabMatrix hk) := by
  refine ⟨(P.extendPrimal_mulVec hk x).trans hx.1, ?_⟩
  rintro ⟨j, b⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [P.extendPrimal_last]
    exact inv_pos.mpr (hε.1.trans_le (hε.le_halfWidth _))
  · rw [P.extendPrimal_castSucc]
    exact hx.2 (i, b)

/-- The appended pair contributes exactly two to the objective. -/
theorem extendPrimal_objective {ε : ℝ} (hε : P.HasMargin ε) (hk : k + 1 ≤ n)
    (x : Fin k × Bool → ℝ) :
    P.slabRhs hk ⬝ᵥ P.extendPrimal hk x =
      P.slabRhs (Nat.le_of_succ_le hk) ⬝ᵥ x + 2 := by
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [P.slabRhs_castSucc, P.extendPrimal_castSucc]
  congr 1
  · rw [dotProduct, Fintype.sum_prod_type]
  · let j := Fin.castLE hk (Fin.last k)
    have hw : 0 < P.halfWidth j := hε.1.trans_le (hε.le_halfWidth j)
    simp only [Fintype.sum_bool, P.extendPrimal_last, slabRhs, ite_true, Bool.false_eq_true,
      ite_false]
    change P.upper j * (P.halfWidth j)⁻¹ + -P.lower j * (P.halfWidth j)⁻¹ = 2
    rw [← add_mul, ← sub_eq_add_neg, show P.upper j - P.lower j = 2 * P.halfWidth j by
      unfold halfWidth; ring, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]

private theorem extendPrimal_logSum (hk : k + 1 ≤ n) (x : Fin k × Bool → ℝ) :
    dualAnalyticPotential (P.extendPrimal hk x) =
      dualAnalyticPotential x + 2 * Real.log (P.halfWidth (Fin.castLE hk (Fin.last k)))⁻¹ := by
  unfold dualAnalyticPotential
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  simp only [P.extendPrimal_castSucc, P.extendPrimal_last, Fintype.sum_bool, two_mul]

/-- The potential reduction already obtained at level $k$ is exactly
the corresponding reduction at the initialized level $k+1$. -/
theorem extendPrimal_potential_difference {ε : ℝ} (hε : P.HasMargin ε) (hk : k + 1 ≤ n)
    {x : Fin k × Bool → ℝ} (hx : P.slabRhs (Nat.le_of_succ_le hk) ⬝ᵥ x = 2 * (k : ℝ)) :
    P.potential hk (P.extendPrimal hk x) - P.potential hk (P.initialPrimal hk) =
      P.potential (Nat.le_of_succ_le hk) x -
        P.potential (Nat.le_of_succ_le hk) (P.initialPrimal (Nat.le_of_succ_le hk)) := by
  rw [← P.extendPrimal_initialPrimal hk]
  unfold potential primalAnalyticPotential
  rw [P.extendPrimal_objective hε hk x, hx,
    P.extendPrimal_objective hε hk (P.initialPrimal (Nat.le_of_succ_le hk)),
    P.initialPrimal_objective hε (Nat.le_of_succ_le hk),
    P.extendPrimal_logSum hk x, P.extendPrimal_logSum]
  ring

end Ye.NestedPolytopes
