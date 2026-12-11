/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Block
import Numlib.Analysis.Variational.Inequality.Product.Semicopositive
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Coercivity

/-!
# Semicopositive matrices

Section 3.5.1 of [facchinei2003finite] defines semicopositivity relative to a
block decomposition, and proves it for a block matrix with a nonnegative
upper coupling and an identity lower diagonal block.
-/

open Set Matrix

namespace FacchineiPang.Chapter03

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Definition 3.5.2(a)** of [facchinei2003finite]. The matrix is represented as the
linear map on the Euclidean block product. -/
abbrev definition_3_5_2_a (K : ∀ i, Set (Blocks i)) (A : Profile →ₗ[ℝ] Profile) : Prop :=
  ProductVI.IsSemicopositiveOn A (equation_3_5_1 K)

/-- **Definition 3.5.2(b)** of [facchinei2003finite]. The maximum block pairing
is positive precisely when some block pairing is positive. -/
abbrev definition_3_5_2_b (K : ∀ i, Set (Blocks i)) (A : Profile →ₗ[ℝ] Profile) : Prop :=
  ProductVI.IsStrictlySemicopositiveOn A (equation_3_5_1 K)

private abbrev scalarOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  ProductVI.feasible (fun _ : ι => Ici (0 : ℝ))

/-- **Lemma 3.5.5** of [facchinei2003finite]. A strictly semicopositive leading
block and a nonnegative upper coupling give strict semicopositivity of the
block matrix with lower identity block. The lower left block is arbitrary. -/
theorem lemma_3_5_5 {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin m) (Fin n) ℝ)
    (hA : ProductVI.IsStrictlySemicopositiveOn A.toEuclideanLin (scalarOrthant (Fin n)))
    (hB : ∀ i j, 0 ≤ B i j) :
    ProductVI.IsStrictlySemicopositiveOn (fromBlocks A B Q 1).toEuclideanLin
      (scalarOrthant (Fin n ⊕ Fin m)) := by
  intro z hz hz0
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => z (.inl i))
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => z (.inr i))
  have hx : x ∈ scalarOrthant (Fin n) := fun i => hz (.inl i)
  have hy : y ∈ scalarOrthant (Fin m) := fun i => hz (.inr i)
  have hl (i : Fin n) : (fromBlocks A B Q 1).toEuclideanLin z (.inl i) =
      A.toEuclideanLin x i + B.toEuclideanLin y i := by
    change ((fromBlocks A B Q 1) *ᵥ z.ofLp) (.inl i) = (A *ᵥ x.ofLp) i + (B *ᵥ y.ofLp) i
    rw [fromBlocks_mulVec]
    rfl
  have hr (i : Fin m) : (fromBlocks A B Q 1).toEuclideanLin z (.inr i) =
      Q.toEuclideanLin x i + y i := by
    change ((fromBlocks A B Q 1) *ᵥ z.ofLp) (.inr i) = (Q *ᵥ x.ofLp) i + y i
    rw [fromBlocks_mulVec, one_mulVec]
    rfl
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := by
      intro hy0
      apply hz0
      ext (i | i)
      · exact congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) hx0
      · exact congrArg (fun y : EuclideanSpace ℝ (Fin m) => y i) hy0
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra! hall
      exact hy0 (by ext j; exact hall j)
    refine ⟨.inr i, ?_⟩
    rw [hr, hx0, map_zero, PiLp.zero_apply, zero_add, Real.inner_apply]
    change 0 < y i * y i
    exact mul_pos (lt_of_le_of_ne (hy i) hi.symm) (lt_of_le_of_ne (hy i) hi.symm)
  · obtain ⟨i, hi⟩ := hA hx hx0
    refine ⟨.inl i, ?_⟩
    rw [hl, inner_add_left]
    refine add_pos_of_pos_of_nonneg hi ?_
    rw [Real.inner_apply]
    have hBy : 0 ≤ B.toEuclideanLin y i := by
      change 0 ≤ ∑ j, B i j * y j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hy j)
    exact mul_nonneg hBy (hx i)

end FacchineiPang.Chapter03
