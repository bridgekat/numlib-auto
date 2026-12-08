/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A rectangular Gaussian elimination step

Eliminating a single pivot in a rectangular linear system leaves its Schur complement
on the remaining rows and columns. The pivot equation uniquely extends every solution
of the smaller system by back-substitution.
-/

namespace Matrix

variable {m n K : Type*} [Field K]

/-- The rectangular system remaining after using entry $(p,q)$ as a pivot. -/
def pivotComplement (A : Matrix m n K) (p : m) (q : n) :
    Matrix {i : m // i ≠ p} {j : n // j ≠ q} K :=
  of fun i j ↦ A i j - (A i q / A p q) * A p j

/-- The right-hand side after subtracting the appropriate multiple of the pivot row. -/
def pivotRhs (A : Matrix m n K) (b : m → K) (p : m) (q : n) :
    {i : m // i ≠ p} → K :=
  fun i ↦ b i - (A i q / A p q) * b p

variable [Fintype n] [DecidableEq n]

private theorem sum_restrict_eq_mulVec_sub (A : Matrix m n K) (x : n → K) (p : m) (q : n) :
    (∑ j : {j : n // j ≠ q}, A p j * x j) = (A *ᵥ x) p - A p q * x q := by
  rw [← Finset.sum_subtype (p := fun j => j ≠ q) (Finset.univ.erase q) (fun j => by simp)
      fun j => A p j * x j, Matrix.mulVec_apply_eq_sum,
    ← Finset.add_sum_erase _ (fun j => A p j * x j) (Finset.mem_univ q)]
  ring

/-- Evaluating the Schur complement at the restricted vector equals subtracting
the scaled pivot equation from the original row evaluation. -/
theorem pivotComplement_mulVec (A : Matrix m n K) (x : n → K) (p : m) (q : n)
    (h : A p q ≠ 0) (i : {i : m // i ≠ p}) :
    (A.pivotComplement p q *ᵥ fun j : {j : n // j ≠ q} ↦ x j) i =
      (A *ᵥ x) i - (A i q / A p q) * (A *ᵥ x) p := by
  have hscale : (A i q / A p q) * A p q = A i q := div_mul_cancel₀ _ h
  calc
    _ = (∑ j : {j : n // j ≠ q}, A i j * x j) -
        (A i q / A p q) * ∑ j : {j : n // j ≠ q}, A p j * x j := by
      rw [mulVec_apply_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [pivotComplement, of_apply]; ring
    _ = _ := by
      rw [sum_restrict_eq_mulVec_sub, sum_restrict_eq_mulVec_sub, mul_sub, ← mul_assoc _ (A p q),
        hscale]
      ring

/-- One pivot retains the pivot equation and replaces the rest of the system by the
rectangular Schur complement. -/
theorem mulVec_eq_iff_pivotComplement (A : Matrix m n K) (b : m → K) (x : n → K)
    (p : m) (q : n) (h : A p q ≠ 0) :
    A *ᵥ x = b ↔
      (A *ᵥ x) p = b p ∧
        A.pivotComplement p q *ᵥ (fun j : {j : n // j ≠ q} ↦ x j) = A.pivotRhs b p q := by
  constructor
  · intro hAx
    refine ⟨congrFun hAx p, funext fun i ↦ ?_⟩
    rw [pivotComplement_mulVec _ _ _ _ h, hAx]
    rfl
  · rintro ⟨hp, hsmall⟩
    funext i
    by_cases hi : i = p
    · simpa [hi] using hp
    · have hrow := congrFun hsmall ⟨i, hi⟩
      rw [pivotComplement_mulVec _ _ _ _ h, hp, pivotRhs] at hrow
      exact sub_left_inj.mp hrow

/-- A solution of the reduced system extends uniquely by back-substitution at the pivot. -/
theorem existsUnique_mulVec_eq_of_pivotComplement (A : Matrix m n K) (b : m → K)
    (p : m) (q : n) (h : A p q ≠ 0) (z : {j : n // j ≠ q} → K)
    (hz : A.pivotComplement p q *ᵥ z = A.pivotRhs b p q) :
    ∃! x : n → K, A *ᵥ x = b ∧ ∀ j : {j : n // j ≠ q}, x j = z j := by
  let a : K := (b p - ∑ j : {j : n // j ≠ q}, A p j * z j) / A p q
  let x : n → K := fun i ↦ if hi : i = q then a else z ⟨i, hi⟩
  have hxq : x q = a := by simp [x]
  have hxrest (j : {j : n // j ≠ q}) : x j = z j := by simp [x, j.2]
  have hxrest' : (fun j : {j : n // j ≠ q} ↦ x j) = z := funext hxrest
  have hp : (A *ᵥ x) p = b p := by
    have hsum := sum_restrict_eq_mulVec_sub A x p q
    simp only [hxrest, hxq] at hsum
    have ha : A p q * a = b p - ∑ j : {j : n // j ≠ q}, A p j * z j :=
      mul_div_cancel₀ _ h
    rw [ha] at hsum
    linear_combination -hsum
  have hx : A *ᵥ x = b := (A.mulVec_eq_iff_pivotComplement b x p q h).mpr
    ⟨hp, by rw [hxrest', hz]⟩
  refine ⟨x, ⟨hx, hxrest⟩, fun y hy ↦ ?_⟩
  funext j
  by_cases hj : j = q
  · subst j
    have hsum := sum_restrict_eq_mulVec_sub A y p q
    have hsum' := sum_restrict_eq_mulVec_sub A x p q
    simp only [hy.2, hy.1, hxrest, hx] at hsum hsum'
    have heq : A p q * y q = A p q * x q := by linear_combination hsum - hsum'
    exact mul_left_cancel₀ h heq
  · exact (hy.2 ⟨j, hj⟩).trans (hxrest ⟨j, hj⟩).symm

end Matrix
