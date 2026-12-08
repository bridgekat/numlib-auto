import Mathlib.Algebra.Order.Star.Real
import Numlib.NumericalLinearAlgebra.Direct.DensePositiveSolve
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Counted dense linear solves with nonsingular square coefficients
-/

open scoped Matrix

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem reindexedMulVec_apply (e : ι ≃ κ) (A : Matrix ι ι ℝ)
    (x : κ → ℝ) (i : ι) :
    (A.submatrix e.symm e.symm *ᵥ x) (e i) = (A *ᵥ (x ∘ e)) i := by
  simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
  rw [← e.sum_comp (fun j ↦ A i (e.symm j) * x j)]
  simp only [Equiv.symm_apply_apply, Function.comp_apply]

/-- Solve a nonsingular system by positive-pivot elimination on the normal
matrix. The cost charges the Gram product and the transformed right-hand side. -/
noncomputable def denseNonsingularSolve (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    Option (ι → ℝ) × ℕ :=
  let N := Fintype.card ι
  let e := Fintype.equivFin ι
  let B := A.submatrix e.symm e.symm
  let c := Bᵀ *ᵥ (b ∘ e.symm)
  let out := densePositiveSolve 1 N (Bᵀ * B) (fun i _ ↦ c i)
  (out.1.map (fun Y i ↦ Y (e i) 0), out.2 + (2 * N ^ 3 + 2 * N ^ 2))

/-- For a nonsingular matrix, the counted solve returns a solution to the
original equations. -/
theorem denseNonsingularSolve_correct (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : Function.Injective A.mulVec) :
    ∃ x, (denseNonsingularSolve A b).1 = some x ∧ A *ᵥ x = b := by
  let N := Fintype.card ι
  let e := Fintype.equivFin ι
  let B := A.submatrix e.symm e.symm
  have he (x : Fin N → ℝ) (i : ι) : (B *ᵥ x) (e i) = (A *ᵥ (x ∘ e)) i :=
    reindexedMulVec_apply e A x i
  have hB : Function.Injective B.mulVec := by
    intro x y hxy
    have h : A *ᵥ (x ∘ e) = A *ᵥ (y ∘ e) := by
      funext i
      rw [← he, ← he]
      exact congrFun hxy (e i)
    exact e.surjective.injective_comp_right (hA h)
  let V := Bᵀ * B
  let c := Bᵀ *ᵥ (b ∘ e.symm)
  let rhs : Matrix (Fin N) (Fin 1) ℝ := fun i _ ↦ c i
  have hV : V.PosDef := by simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self B hB
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp
    ((densePositiveSolve_isSome_iff hV.1.isSymm rhs).2 hV)
  let v : Fin N → ℝ := fun i ↦ Y i 0
  have hv : V *ᵥ v = c := by
    funext i
    exact congrFun (congrFun (densePositiveSolve_correct hY) i) 0
  have ht : Function.Injective Bᵀ.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_transpose B).mpr (mulVec_injective_iff_isUnit.mp hB))
  have hb : B *ᵥ v = b ∘ e.symm := ht (by simpa only [V, ← mulVec_mulVec] using hv)
  refine ⟨v ∘ e, ?_, ?_⟩
  · change (densePositiveSolve 1 N V rhs).1.map _ = _
    rw [hY]
    rfl
  · funext i
    rw [← he, hb]
    simp

/-- The counted square solve costs at most eighteen times the cube of the
dimension. -/
theorem denseNonsingularSolve_operations_le (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    (denseNonsingularSolve A b).2 ≤ 18 * (Fintype.card ι) ^ 3 := by
  let N := Fintype.card ι
  let e := Fintype.equivFin ι
  let B := A.submatrix e.symm e.symm
  let V := Bᵀ * B
  let c := Bᵀ *ᵥ (b ∘ e.symm)
  let rhs : Matrix (Fin N) (Fin 1) ℝ := fun i _ ↦ c i
  change (densePositiveSolve 1 N V rhs).2 + (2 * N ^ 3 + 2 * N ^ 2) ≤ _
  have h := densePositiveSolve_operations_le N 1 V rhs
  by_cases hn : 1 ≤ N
  · have hN₂ : N ^ 2 ≤ N ^ 3 := by nlinarith only [Nat.mul_le_mul_left (N ^ 2) hn]
    have hN₁ : N ≤ N ^ 2 := by nlinarith only [Nat.mul_le_mul_left N hn]
    nlinarith only [h, hN₂, hN₁]
  · have hN₀ : N = 0 := by omega
    have hz : 3 * N ^ 3 + 5 * N ^ 2 * 1 + N + (2 * N ^ 3 + 2 * N ^ 2) ≤ 18 * N ^ 3 := by
      rw [hN₀]
      norm_num
    exact (Nat.add_le_add_right h _).trans hz

end Matrix
