/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.LeastSquares.Constrained
import Numlib.NumericalLinearAlgebra.Direct.DenseCompatibleSolve

/-!
# Ye, Section 5.2.2: Counted constrained least squares with dependent equations

Exercise 5.3 of [ye1997interior] asks for the projection of Section 5.2.2 when $A_P$ does not have
full row rank. This module solves an equality-constrained least-squares problem by elimination on
its augmented system, which is consistent whenever the constraints are, without a rank assumption,
at cubic cost.

## Main definitions

* `Matrix.denseCompatibleLeastSquares`: the counted solver.

## Main results

* `Matrix.denseCompatibleLeastSquares_exists`: a consistent problem has a counted solution.
* `Matrix.denseCompatibleLeastSquares_operations_le`: the work is cubic in the dimensions.
-/

open WithLp
open scoped Matrix RealInnerProductSpace

namespace Matrix

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

open scoped Classical in
/-- The augmented least-squares system is consistent whenever its equality
right-hand side is feasible. No rank assumption on the constraints is needed. -/
theorem exists_augmentedLSE_mulVec_eq_of_compatible
    (A : Matrix m n ℝ) (B : Matrix p n ℝ) (b : m → ℝ) {d : p → ℝ}
    (hd : ∃ z, B *ᵥ z = d) :
    ∃ w, augmentedLSE A B *ᵥ w = Sum.elim (0 : n → ℝ) (Sum.elim b d) := by
  classical
  let G := augmentedLSE A B
  let rhs := Sum.elim (0 : n → ℝ) (Sum.elim b d)
  have hG : Gᵀ = G := by
    unfold G augmentedLSE
    simp only [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_one,
      transpose_zero, transpose_fromCols, transpose_fromRows, transpose_transpose]
  have hrange : (LinearMap.ker G.toEuclideanLin)ᗮ = G.toEuclideanLin.range := by
    rw [LinearMap.orthogonal_ker, ← toEuclideanLin_transpose_eq_adjoint, hG]
  obtain ⟨z, hz⟩ := hd
  suffices hm : (toLp 2 rhs : EuclideanSpace ℝ _) ∈ G.toEuclideanLin.range from
    let ⟨w, hw⟩ := hm
    ⟨ofLp w, congrArg ofLp hw⟩
  rw [← hrange, Submodule.mem_orthogonal]
  intro w hw
  let x (i : n) := w.ofLp (.inl i)
  let r (i : m) := w.ofLp (.inr (.inl i))
  let y (i : p) := w.ofLp (.inr (.inr i))
  have hsplit : (Sum.elim x (Sum.elim r y) : n ⊕ (m ⊕ p) → ℝ) = w.ofLp := by
    ext (i | i | i) <;> rfl
  have hGker : G *ᵥ w.ofLp = 0 := congrArg ofLp (LinearMap.mem_ker.mp hw)
  rw [← hsplit] at hGker
  change augmentedLSE A B *ᵥ Sum.elim x (Sum.elim r y) = 0 at hGker
  rw [augmentedLSE_mulVec] at hGker
  have h1 : Aᵀ *ᵥ r + Bᵀ *ᵥ y = 0 := by
    funext i
    have h := congrFun hGker (.inl i)
    change (Aᴴ *ᵥ r + Bᴴ *ᵥ y) i = 0 at h
    simpa only [conjTranspose_eq_transpose_of_trivial, Pi.zero_apply] using h
  have h2 : A *ᵥ x + r = 0 := funext fun i ↦ congrFun hGker (.inr (.inl i))
  have h3 : B *ᵥ x = 0 := funext fun i ↦ congrFun hGker (.inr (.inr i))
  have hx : A *ᵥ x = -r := eq_neg_of_add_eq_zero_left h2
  have hr : r = 0 := by
    have h := congrArg (fun v ↦ x ⬝ᵥ v) h1
    rw [dotProduct_add, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec,
      hx, h3, dotProduct_zero, add_zero, dotProduct_neg, dotProduct_zero, neg_eq_zero,
      dotProduct_self_eq_norm_sq] at h
    have he : (toLp 2 r : EuclideanSpace ℝ m) = 0 := norm_eq_zero.mp ((sq_eq_zero_iff.mp h))
    exact congrArg ofLp he
  have hy : Bᵀ *ᵥ y = 0 := by rw [hr, mulVec_zero, zero_add] at h1; exact h1
  have hyd : d ⬝ᵥ y = 0 := by
    rw [← hz, dotProduct_comm, ← dotProduct_transpose_mulVec, hy, dotProduct_zero]
  have hto : (toLp 2 w.ofLp : EuclideanSpace ℝ _) = w := by simp
  rw [← hto, ← hsplit, EuclideanSpace.inner_toLp_toLp]
  simpa [star_trivial, rhs, hr, dotProduct, Fintype.sum_sum_type] using hyd

open scoped Classical in
/-- Solve equality-constrained least squares by compatible dense elimination
of the augmented system, without requiring independent constraint rows. -/
noncomputable def denseCompatibleLeastSquares (A : Matrix m n ℝ) (B : Matrix p n ℝ)
    (b : m → ℝ) (d : p → ℝ) : Option (n → ℝ) × ℕ :=
  let out := denseCompatibleSolve (augmentedLSE A B) (Sum.elim (0 : n → ℝ) (Sum.elim b d))
  (out.1.map (fun w ↦ w ∘ Sum.inl), out.2)

/-- A compatible constrained problem has a counted least-squares solution. -/
theorem denseCompatibleLeastSquares_exists [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix p n ℝ) (b : m → ℝ) {d : p → ℝ}
    (hd : ∃ z, B *ᵥ z = d) :
    ∃ x, (denseCompatibleLeastSquares A B b d).1 = some x ∧
      IsLSESolution A (toLp 2 b) B (toLp 2 d) (toLp 2 x) := by
  classical
  let rhs := Sum.elim (0 : n → ℝ) (Sum.elim b d)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
    ((denseCompatibleSolve_isSome_iff (augmentedLSE A B) rhs).mpr
      (exists_augmentedLSE_mulVec_eq_of_compatible A B b hd))
  let x := w ∘ Sum.inl
  refine ⟨x, ?_, ?_⟩
  · change ((denseCompatibleSolve (augmentedLSE A B) rhs).1.map _) = _
    rw [hw]
    rfl
  have h := denseCompatibleSolve_correct hw
  have he : Sum.elim x (Sum.elim (w ∘ Sum.inr ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inr)) = w := by
    ext (i | i | i) <;> rfl
  apply isLSESolution_of_augmented
  rwa [he]

/-- The arithmetic work is cubic in the sum of the three block dimensions. -/
theorem denseCompatibleLeastSquares_operations_le {D : ℕ}
    (A : Matrix m n ℝ) (B : Matrix p n ℝ) (b : m → ℝ) (d : p → ℝ)
    (hD : Fintype.card n + Fintype.card m + Fintype.card p ≤ D) (hD₁ : 1 ≤ D) :
    (denseCompatibleLeastSquares A B b d).2 ≤ 24 * D ^ 3 := by
  have hcard : Fintype.card (n ⊕ (m ⊕ p)) ≤ D := by
    simpa [Fintype.card_sum, add_assoc] using hD
  exact denseCompatibleSolve_operations_le _ _ hcard hcard hD₁

end Matrix
