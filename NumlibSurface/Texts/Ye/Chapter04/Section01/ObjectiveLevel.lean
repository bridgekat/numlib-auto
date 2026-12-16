/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import NumlibSurface.Texts.Ye.Chapter01.Section03
import NumlibSurface.Texts.Ye.Chapter02.Section02

/-!
# Ye, Sections 4.1–4.2: Objective-level inequalities

The augmented system of [ye1997interior] represents the dual objective lower bound
as one or more slacks. The corresponding primal variables satisfy homogeneous equations.

## Main definitions

* `Ye.lpObjectiveLevelMatrix` augments $A$ by copies of the column $-b$.
* `Ye.lpObjectiveLevelCost` augments $c$ by the matching copies of $-z$.

## Main results

* `Ye.polytopeSlack_lpObjectiveLevel` gives the original and added slack coordinates.
* `Ye.primalInterior_of_lpObjectiveLevel` dehomogenizes a positive augmented primal vector.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- **Sections 4.1–4.2** of [ye1997interior]. Augment $A$ by a copy of the column
$-b$ for every extra index. -/
def lpObjectiveLevelMatrix (P : LinearProgram m n) (k : Type*) : Matrix m (n ⊕ k) ℝ :=
  Matrix.fromCols P.A (Matrix.of fun i _ ↦ -P.b i)

/-- The augmented cost vector pairs the original cost with a copy of $-z$ for
each copy of the lower-bound inequality. -/
def lpObjectiveLevelCost (P : LinearProgram m n) (k : Type*) (z : ℝ) : (n ⊕ k) → ℝ :=
  Sum.elim P.c (fun _ ↦ -z)

omit [Fintype m] in
/-- The extended matrix adds the contribution of the repeated objective-level columns. -/
theorem lpObjectiveLevelMatrix_mulVec (P : LinearProgram m n) (u : (n ⊕ k) → ℝ) :
    lpObjectiveLevelMatrix P k *ᵥ u = P.A *ᵥ (fun i ↦ u (.inl i)) -
      (∑ j : k, u (.inr j)) • P.b := by
  ext i
  simp only [mulVec, dotProduct, lpObjectiveLevelMatrix, Fintype.sum_sum_type,
    fromCols_apply_inl, fromCols_apply_inr, of_apply, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
  rw [mul_comm (P.b i)]

omit [Fintype m] in
/-- The extended cost splits into the original objective and the threshold contribution. -/
theorem lpObjectiveLevelCost_dotProduct (P : LinearProgram m n) (z : ℝ) (u : (n ⊕ k) → ℝ) :
    lpObjectiveLevelCost P k z ⬝ᵥ u =
      P.primalObjective (fun i ↦ u (.inl i)) - z * ∑ j : k, u (.inr j) := by
  simp only [lpObjectiveLevelCost, LinearProgram.primalObjective, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum, sub_eq_add_neg]

omit [Fintype n] [Fintype k] in
/-- The slacks of the extended polytope include one objective slack for each repeated column. -/
theorem polytopeSlack_lpObjectiveLevel (P : LinearProgram m n) (z : ℝ) (y : m → ℝ) :
    polytopeSlack (lpObjectiveLevelMatrix P k) (lpObjectiveLevelCost P k z) y =
      Sum.elim (polytopeSlack P.A P.c y) (fun _ ↦ P.b ⬝ᵥ y - z) := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    simp [lpObjectiveLevelMatrix, lpObjectiveLevelCost, polytopeSlack, mulVec, dotProduct,
      Finset.sum_neg_distrib]
    ring

omit [Fintype n] [Fintype k] in
/-- The objective-level polytope uses a single lower bound on the dual objective,
regardless of the positive number of copies of the corresponding inequality. -/
theorem mem_analyticPolytope_lpObjectiveLevel [Nonempty k] (P : LinearProgram m n)
    {z : ℝ} {y : m → ℝ} :
    y ∈ analyticPolytope (lpObjectiveLevelMatrix P k) (lpObjectiveLevelCost P k z) ↔
      y ∈ analyticPolytope P.A P.c ∧ z ≤ P.b ⬝ᵥ y := by
  simp only [mem_analyticPolytope, polytopeSlack_lpObjectiveLevel, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, forall_const, sub_nonneg]

omit [Fintype n] [Fintype k] in
/-- Strict feasibility of the objective-level polytope is positivity of the original
slacks and of the objective slack. -/
theorem mem_strictAnalyticPolytope_lpObjectiveLevel [Nonempty k] (P : LinearProgram m n)
    {z : ℝ} {y : m → ℝ} :
    y ∈ strictAnalyticPolytope (lpObjectiveLevelMatrix P k) (lpObjectiveLevelCost P k z) ↔
      y ∈ strictAnalyticPolytope P.A P.c ∧ z < P.b ⬝ᵥ y := by
  simp only [mem_strictAnalyticPolytope, polytopeSlack_lpObjectiveLevel, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, forall_const, sub_pos]

omit [Fintype m] [Fintype n] [Fintype k] in
/-- Augmentation preserves row independence because it retains all original columns. -/
theorem linearIndependent_lpObjectiveLevelMatrix (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) :
    LinearIndependent ℝ (lpObjectiveLevelMatrix P k) := by
  exact LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ Sum.inl) hA

omit [Fintype m] in
/-- A positive augmented primal vector dehomogenizes by the sum of its added coordinates.
For the repeated fit of Section 4.2, this is $n$ times any of those coordinates. -/
theorem primalInterior_of_lpObjectiveLevel [Nonempty k] (P : LinearProgram m n)
    {u : (n ⊕ k) → ℝ} (hker : lpObjectiveLevelMatrix P k *ᵥ u = 0)
    (hpos : ∀ j, 0 < u j) :
    (fun j ↦ u (.inl j) / ∑ i : k, u (.inr i)) ∈ P.primalInterior := by
  let t := ∑ i : k, u (.inr i)
  have ht : 0 < t := Finset.sum_pos (fun i _ ↦ hpos (.inr i)) Finset.univ_nonempty
  rw [lpObjectiveLevelMatrix_mulVec, sub_eq_zero] at hker
  refine P.mem_primalInterior.mpr ⟨?_, fun j ↦ div_pos (hpos (.inl j)) ht⟩
  have hscale : (fun j ↦ u (.inl j) / t) = t⁻¹ • (fun j ↦ u (.inl j)) := by
    funext j
    simp [div_eq_inv_mul]
  rw [hscale, mulVec_smul, hker, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

end Ye
