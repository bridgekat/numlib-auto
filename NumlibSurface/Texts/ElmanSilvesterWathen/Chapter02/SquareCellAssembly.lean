/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquareCoefficientEstimates

/-!
# Elman, Silvester and Wathen, Chapter 2: Assembly of square cells by relative corner displacement

This module accompanies Chapter 2 of [elman2014finite]. The exact action of assembling a cell block
on the square lattice depends only on the two relative vertex displacements.
-/

open Matrix
open scoped Matrix Kronecker

namespace ElmanSilvesterWathen.Chapter02

open Chapter01

noncomputable section

private theorem squareAxis_single_scatter {n : ℕ} (p q : Fin 2) (i j : Fin n) (z : ℝ) :
    (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * Matrix.single p q z *
      (poissonInteriorAxisScatter n c)ᵀ) i j =
      if (i : ℕ) + (q : ℕ) = (j : ℕ) + (p : ℕ) then z else 0 := by
  rw [poissonAxisScatter_entry]
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.ext_iff, Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, and_true,
      not_false_eq_true, single_apply_of_ne, zero_ne_one, and_false, add_zero, ite_self,
      and_self, single_apply_same, zero_add]
  all_goals split_ifs <;> first | omega | ring

/-- The exact action of assembling a cell block on the square lattice depends
only on the two relative vertex displacements. -/
theorem squareCellAssemble_entry {n : ℕ} (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (i j : Fin n × Fin n) :
    (∑ c : Fin (n + 1) × Fin (n + 1),
      let S := poissonInteriorAxisScatter n c.1 ⊗ₖ poissonInteriorAxisScatter n c.2
      S * A * Sᵀ) i j =
      ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
        if (i.1 : ℕ) + (q.1 : ℕ) = (j.1 : ℕ) + (p.1 : ℕ) ∧
          (i.2 : ℕ) + (q.2 : ℕ) = (j.2 : ℕ) + (p.2 : ℕ) then A p q else 0 := by
  classical
  conv_lhs =>
    rw [Matrix.matrix_eq_sum_single A]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hb : (single p.1 q.1 (A p q)) ⊗ₖ (single p.2 q.2 (1 : ℝ)) = single p q (A p q) := by
    rw [Matrix.single_kronecker_single, mul_one]
  have h := poissonSquareQ1Assemble_tensor n
    (single p.1 q.1 (A p q)) (single p.2 q.2 (1 : ℝ))
  have he := congrArg (fun S : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ => S i j) h
  rw [hb, Matrix.kroneckerMap_apply, squareAxis_single_scatter, squareAxis_single_scatter] at he
  rw [← Matrix.sum_apply, he]
  split_ifs <;> simp_all

/-- Encode one coordinate of the displacement between a test and trial corner. -/
def squareAxisCellOffset (p q : Fin 2) : Fin 3 := ![![1, 2], ![0, 1]] p q

/-- The displacement of the trial corner from the test corner, encoded by
zero, one, and two for the offsets minus one, zero, and one. -/
def squareCellOffset (p q : Fin 2 × Fin 2) : Fin 3 × Fin 3 :=
  (squareAxisCellOffset p.1 q.1, squareAxisCellOffset p.2 q.2)

private theorem squareAxisCellOffset_eq {n : ℕ} (p q : Fin 2) (i j : Fin n) :
    ((i : ℕ) + (squareAxisCellOffset p q : ℕ) = (j : ℕ) + 1) ↔
      (i : ℕ) + (q : ℕ) = (j : ℕ) + (p : ℕ) := by
  fin_cases p <;> fin_cases q <;> dsimp [squareAxisCellOffset] <;> omega

/-- Sum the cell coefficients that share a given relative displacement. -/
def squareCellOffsetCoefficient (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (d : Fin 3 × Fin 3) : ℝ :=
  ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
    if squareCellOffset p q = d then A p q else 0

/-- The uniform assembly of a four-corner block is a nine-point stencil,
with the same displacement coefficients and prescribed boundary values removed. -/
theorem squareCellAssemble_offsets {n : ℕ}
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    (∑ c : Fin (n + 1) × Fin (n + 1),
      let S := poissonInteriorAxisScatter n c.1 ⊗ₖ poissonInteriorAxisScatter n c.2
      S * A * Sᵀ) =
      ∑ d : Fin 3 × Fin 3,
        squareCellOffsetCoefficient A d • squareQ1OffsetShift n d.1 d.2 := by
  let I := Fin 2 × Fin 2
  let O := Fin 3 × Fin 3
  let k (pq : I × I) := squareCellOffset pq.1 pq.2
  let S (d : O) := squareQ1OffsetShift n d.1 d.2
  let a (pq : I × I) := A pq.1 pq.2
  have h (d : O) :
      squareCellOffsetCoefficient A d =
        ∑ pq ∈ Finset.univ.filter (fun pq => k pq = d), a pq := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  have hsum :
      (∑ pq : I × I, a pq • S (k pq)) =
        ∑ d : O, squareCellOffsetCoefficient A d • S d := by
    rw [← Finset.sum_fiberwise Finset.univ k (fun pq => a pq • S (k pq))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [h, Finset.sum_smul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rw [(Finset.mem_filter.1 hpq).2]
  ext i j
  rw [squareCellAssemble_entry]
  have hmat := congrArg (fun B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ => B i j) hsum
  rw [← hmat]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    I, S, k, a, squareQ1OffsetShift_apply, squareCellOffset, squareAxisCellOffset_eq,
    mul_ite, mul_one, mul_zero]


end
end ElmanSilvesterWathen.Chapter02
