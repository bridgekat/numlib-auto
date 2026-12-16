/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DenseNonsingularSolve
import NumlibSurface.Texts.Ye.Chapter04.Section04.SymmetricStep

/-!
# Ye, Section 5.2.2: Dense arithmetic for the Newton direction of Algorithm 4.5

The operation count of Theorem 5.4 of [ye1997interior] for the predictor–corrector algorithm
(Algorithm 4.5) needs the cost of one Newton direction. This module computes the symmetric Newton
direction from the weighted normal equations with a counted dense solve, proves that it agrees with
the reference direction, and bounds its cost by $40n^3$ unit operations.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private noncomputable def lpDenseNewtonGram (A : Matrix m n ℝ) (x s : n → ℝ) : Matrix m m ℝ :=
  let d := fun j ↦ x j / s j
  (Matrix.of fun i j ↦ A i j * d j) * Aᵀ

omit [Fintype m] in
private theorem lpDenseNewtonGram_eq [DecidableEq n]
    (A : Matrix m n ℝ) (x s : n → ℝ) :
    lpDenseNewtonGram A x s = A * diagonal (fun j ↦ x j / s j) * Aᵀ := by
  have h : (Matrix.of fun (i : m) (j : n) ↦ A i j * (x j / s j)) =
      A * diagonal (fun j ↦ x j / s j) := by
    ext i j
    rw [mul_diagonal]
    rfl
  exact congrArg (· * Aᵀ) h

/-- Prepare the weighted normal system and solve it once for the multiplier step.
The scalar charge includes forming the normal system and recovering all directions. -/
noncomputable def lpDenseSymmetricNewtonDirection (A : Matrix m n ℝ)
    (x s : n → ℝ) (target : ℝ) : Option (PrimalDualAnalyticNewtonDirections m n) × ℕ :=
  let G := lpDenseNewtonGram A x s
  let b := A *ᵥ (fun i ↦ target / s i - x i)
  let out := denseNonsingularSolve G b
  let result := out.1.map fun v ↦
    let dy := -v
    let ds := -(Aᵀ *ᵥ dy)
    ⟨(fun i ↦ (target - x i * s i - x i * ds i) / s i), dy, ds⟩
  let M := Fintype.card m
  let N := Fintype.card n
  (result, out.2 + (2 * M ^ 2 * N + 5 * M * N + 9 * N + M))

/-- On an interior state with independent rows, the counted solve computes the
same symmetric Newton direction as the reference formula. -/
theorem lpDenseSymmetricNewtonDirection_eq [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A) (x s : n → ℝ)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (target : ℝ) :
    (lpDenseSymmetricNewtonDirection A x s target).1 =
      some (symmetricNewtonDirection A x s target) := by
  let G := lpDenseNewtonGram A x s
  let b := A *ᵥ (fun i ↦ target / s i - x i)
  have hG : G.PosDef := by
    have hA' : LinearIndependent ℝ Aᵀᵀ := by simpa only [transpose_transpose] using hA
    simpa only [G, lpDenseNewtonGram_eq, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose] using
      (Matrix.posDef_conjTranspose_mul_diagonal_mul hA' (fun i ↦ div_pos (hx i) (hs i)))
  obtain ⟨y, hy, hsolve⟩ := denseNonsingularSolve_correct G b
    (Matrix.mulVec_injective_iff_isUnit.2 hG.isUnit)
  have he : G⁻¹ *ᵥ b = y := by
    rw [← hsolve, mulVec_mulVec, nonsing_inv_mul _ (G.isUnit_iff_isUnit_det.mp hG.isUnit),
      one_mulVec]
  have hb : b = A *ᵥ (fun i ↦ target / s i) - A *ᵥ x := by
    change A *ᵥ ((fun i ↦ target / s i) - x) = _
    rw [mulVec_sub]
  unfold lpDenseSymmetricNewtonDirection symmetricNewtonDirection
  dsimp only
  change (denseNonsingularSolve G b).1.map _ = _
  rw [hy, ← he, hb]
  simp only [G, lpDenseNewtonGram_eq, Option.map_some]

/-- Dense preparation and the counted Newton solve use at most forty cubic units
of work, including all scalar divisions and the recovered coordinates. -/
theorem lpDenseSymmetricNewtonDirection_operations_le (A : Matrix m n ℝ)
    (x s : n → ℝ) (target : ℝ) (hm : Fintype.card m ≤ Fintype.card n) (hn : 1 ≤ Fintype.card n) :
    (lpDenseSymmetricNewtonDirection A x s target).2 ≤ 40 * (Fintype.card n) ^ 3 := by
  let M := Fintype.card m
  let N := Fintype.card n
  have h := denseNonsingularSolve_operations_le (lpDenseNewtonGram A x s)
    (A *ᵥ fun i ↦ target / s i - x i)
  have h₀ : M ^ 3 ≤ N ^ 3 := by gcongr
  have h₁ : M ^ 2 * N ≤ N ^ 3 := by rw [pow_succ _ 2]; gcongr
  have h₂ : M * N ≤ N ^ 2 := by rw [pow_two]; gcongr
  have h₃ : N ≤ N ^ 2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left N hn
  have h₄ : N ^ 2 ≤ N ^ 3 := by
    simpa only [pow_succ _ 2, mul_one] using Nat.mul_le_mul_left (N ^ 2) hn
  change (denseNonsingularSolve (lpDenseNewtonGram A x s)
    (A *ᵥ fun i ↦ target / s i - x i)).2 + (2 * M ^ 2 * N + 5 * M * N + 9 * N + M) ≤ 40 * N ^ 3
  linarith only [h, hm, h₀, h₁, h₂, h₃, h₄]

end Ye
