import Numlib.LinearAlgebra.Matrix.Block.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exact arithmetic for dense positive definite solves

A Schur elimination at each positive pivot computes the next coefficient
matrix and all remaining right-hand sides once. A pivot comparison counts
as one operation, as do scalar additions, subtractions, multiplications,
and divisions. Indexing and reuse of computed entries do not incur an
arithmetic operation.
-/

open Matrix

namespace Matrix

private noncomputable def densePivotSchur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

private noncomputable def densePivotRhs {n r : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (B : Matrix (Fin (n + 1)) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  fun i j ↦ B i.succ j - A i.succ 0 * B 0 j / A 0 0

private noncomputable def denseBackSubstitution {n r : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (B : Matrix (Fin (n + 1)) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin (n + 1)) (Fin r) ℝ :=
  fun i j ↦ Fin.cases ((B 0 j - ∑ k : Fin n, A 0 k.succ * Y k j) / A 0 0) (fun k ↦ Y k j) i

/-- The Schur solve tests pivot positivity and processes all right-hand sides
using the same elimination. The result includes the arithmetic operation
count for the scalar pivot and entry recurrences. -/
noncomputable def densePositiveSolve (r : ℕ) :
    (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin r) ℝ →
      Option (Matrix (Fin n) (Fin r) ℝ) × ℕ
  | 0, _, _ => (some 0, 0)
  | n + 1, A, B =>
    if 0 < A 0 0 then
      let out := densePositiveSolve r n (densePivotSchur A) (densePivotRhs A B)
      match out.1 with
      | none => (none, 1 + 3 * n * n + 3 * n * r + out.2)
      | some Y => (some (denseBackSubstitution A B Y),
          1 + 3 * n * n + 3 * n * r + out.2 + (2 * n + 2) * r)
    else (none, 1)

/-- Elimination of an `n × n` system with `r` right-hand sides uses
at most `3 * n^3 + 5 * n^2 * r + n` arithmetic operations and comparisons. -/
theorem densePositiveSolve_operations_le (n r : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    (densePositiveSolve r n A B).2 ≤ 3 * n ^ 3 + 5 * n ^ 2 * r + n := by
  induction n with
  | zero => simp [densePositiveSolve]
  | succ n ih =>
    simp only [densePositiveSolve]
    split
    · generalize h : (densePositiveSolve r n (densePivotSchur A) (densePivotRhs A B)).1 = out
      have hi := ih (densePivotSchur A) (densePivotRhs A B)
      cases out
      · simp only
        nlinarith only [hi, Nat.zero_le n, Nat.zero_le r, Nat.zero_le (n * n),
          Nat.zero_le (n * r)]
      · simp only
        nlinarith only [hi, Nat.zero_le n, Nat.zero_le r, Nat.zero_le (n * n),
          Nat.zero_le (n * r)]
    · simp only
      nlinarith only [Nat.zero_le n, Nat.zero_le r, Nat.zero_le (n * n),
        Nat.zero_le (n * r), Nat.zero_le (n * n * r), Nat.zero_le (n * n * n)]

private theorem densePivotSchur_symm {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm) :
    (densePivotSchur A).IsSymm := by
  ext i j
  change A j.succ i.succ - A j.succ 0 * A 0 i.succ / A 0 0 =
    A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
  rw [hA.apply j.succ i.succ, hA.apply 0 i.succ, hA.apply 0 j.succ]
  ring

private theorem denseBackSubstitution_solves {n r : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {B : Matrix (Fin (n + 1)) (Fin r) ℝ}
    {Y : Matrix (Fin n) (Fin r) ℝ} (hA : A 0 0 ≠ 0)
    (hY : densePivotSchur A * Y = densePivotRhs A B) :
    A * denseBackSubstitution A B Y = B := by
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [Matrix.mul_apply, Fin.sum_univ_succ, denseBackSubstitution,
      Fin.cases_zero, Fin.cases_succ]
    field_simp
    ring
  · have h := congrFun (congrFun hY i) j
    change (∑ k : Fin n, (A i.succ k.succ - A i.succ 0 * A 0 k.succ / A 0 0) * Y k j) =
      B i.succ j - A i.succ 0 * B 0 j / A 0 0 at h
    have hentry (k : Fin n) :
        (A i.succ k.succ - A i.succ 0 * A 0 k.succ / A 0 0) * Y k j =
          A i.succ k.succ * Y k j - (A i.succ 0 / A 0 0) * (A 0 k.succ * Y k j) := by ring
    simp only [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, denseBackSubstitution,
      Fin.cases_zero, Fin.cases_succ]
    linear_combination h

/-- A returned right-hand side solve satisfies the original system. -/
theorem densePositiveSolve_correct {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X : Matrix (Fin n) (Fin r) ℝ}
    (hX : (densePositiveSolve r n A B).1 = some X) : A * X = B := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [densePositiveSolve] at hX
    split at hX
    · rename_i hp
      split at hX
      next => simp at hX
      next Y hY =>
        cases hX
        exact denseBackSubstitution_solves hp.ne' (ih hY)
    · simp at hX

private theorem densePivot_quad_eq {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm) (hp : A 0 0 ≠ 0)
    (u : Fin (n + 1) → ℝ) :
    u ⬝ᵥ (A *ᵥ u) = A 0 0 *
      (u 0 + ((fun i : Fin n ↦ A 0 i.succ) ⬝ᵥ (fun i ↦ u i.succ)) / A 0 0) ^ 2 +
      (fun i ↦ u i.succ) ⬝ᵥ (densePivotSchur A *ᵥ fun i ↦ u i.succ) := by
  let f : Fin n → ℝ := fun i ↦ A 0 i.succ
  let v : Fin n → ℝ := fun i ↦ u i.succ
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ A i.succ j.succ
  have h₀ : (A *ᵥ u) 0 = A 0 0 * u 0 + f ⬝ᵥ v := by
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, f, v]
  have ht (i : Fin n) : (A *ᵥ u) i.succ = f i * u 0 + (D *ᵥ v) i := by
    simp only [mulVec, dotProduct, Fin.sum_univ_succ]
    rw [← hA.apply i.succ 0]
  have hm : u ⬝ᵥ (A *ᵥ u) = A 0 0 * u 0 ^ 2 +
      2 * u 0 * (f ⬝ᵥ v) + v ⬝ᵥ (D *ᵥ v) := by
    unfold dotProduct
    rw [Fin.sum_univ_succ, h₀]
    have hsum (i : Fin n) : u i.succ * (f i * u 0) = (v i * f i) * u 0 :=
      (mul_assoc _ _ _).symm
    simp only [ht, mul_add, Finset.sum_add_distrib, hsum, ← Finset.sum_mul]
    change u 0 * (A 0 0 * u 0) + u 0 * (f ⬝ᵥ v) +
      ((v ⬝ᵥ f) * u 0 + v ⬝ᵥ (D *ᵥ v)) =
        A 0 0 * u 0 ^ 2 + 2 * u 0 * (f ⬝ᵥ v) + v ⬝ᵥ (D *ᵥ v)
    rw [dotProduct_comm v f]
    ring
  have hSch : densePivotSchur A = D - (A 0 0)⁻¹ • vecMulVec f f := by
    ext i j
    change A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 =
      A i.succ j.succ - (A 0 0)⁻¹ * (A 0 i.succ * A 0 j.succ)
    rw [← hA.apply i.succ 0]
    ring
  change u ⬝ᵥ (A *ᵥ u) =
    A 0 0 * (u 0 + (f ⬝ᵥ v) / A 0 0) ^ 2 + v ⬝ᵥ (densePivotSchur A *ᵥ v)
  rw [hm, hSch, sub_mulVec, smul_mulVec, vecMulVec_mulVec, IsCentralScalar.op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm v f]
  field_simp
  ring

private theorem densePivotSchur_posDef_iff {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm) (hp : 0 < A 0 0) :
    (densePivotSchur A).PosDef ↔ A.PosDef := by
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA) fun u hu ↦ ?_
    rw [star_trivial, densePivot_quad_eq hA hp.ne']
    let v : Fin n → ℝ := fun i ↦ u i.succ
    by_cases hv : v = 0
    · have hu0 : u 0 ≠ 0 := by
        intro h0
        apply hu
        funext i
        refine Fin.cases h0 (fun i ↦ ?_) i
        exact congrFun hv i
      change 0 < A 0 0 * (u 0 + ((fun i ↦ A 0 i.succ) ⬝ᵥ v) / A 0 0) ^ 2 +
        v ⬝ᵥ (densePivotSchur A *ᵥ v)
      simp only [hv, dotProduct_zero, zero_div, add_zero, zero_dotProduct]
      exact mul_pos hp (sq_pos_of_ne_zero hu0)
    · have hh : 0 < v ⬝ᵥ (densePivotSchur A *ᵥ v) := by
        simpa only [star_trivial] using h.dotProduct_mulVec_pos hv
      exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg _)) hh
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (densePivotSchur_symm hA)) fun v hv ↦ ?_
    let u : Fin (n + 1) → ℝ := vecCons (-((fun i : Fin n ↦ A 0 i.succ) ⬝ᵥ v) / A 0 0) v
    have hu : u ≠ 0 := by
      intro hh
      apply hv
      funext i
      exact congrFun hh i.succ
    have hh := h.dotProduct_mulVec_pos hu
    rw [star_trivial, densePivot_quad_eq hA hp.ne'] at hh
    simpa [u, neg_div] using hh

/-- The counted pivot solver returns a solution exactly for a positive
definite symmetric coefficient matrix. A nonpositive pivot rejects the probe. -/
theorem densePositiveSolve_isSome_iff {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (B : Matrix (Fin n) (Fin r) ℝ) :
    (densePositiveSolve r n A B).1.isSome ↔ A.PosDef := by
  induction n with
  | zero =>
    have he : A = 1 := Subsingleton.elim _ _
    suffices h : A.PosDef by simpa [densePositiveSolve] using h
    rw [he]
    exact PosDef.of_dotProduct_mulVec_pos isHermitian_one fun x hx ↦
      (hx (Subsingleton.elim x 0)).elim
  | succ n ih =>
    by_cases hp : 0 < A 0 0
    · have hS := ih (densePivotSchur_symm hA) (densePivotRhs A B)
      have he := hS.trans (densePivotSchur_posDef_iff hA hp)
      cases h : (densePositiveSolve r n (densePivotSchur A) (densePivotRhs A B)).1 <;>
        simpa only [densePositiveSolve, ite_eq_left hp, h, Option.isSome_none, Option.isSome_some]
          using he
    · simp only [densePositiveSolve, ite_eq_right hp, Option.isSome_none, Bool.false_eq_true,
        false_iff]
      exact fun h ↦ hp h.diag_pos

/-- For at most one more right-hand side than the ambient dimension,
the shared factorization and all solves together cost at most fourteen
times the cube of the ambient dimension. -/
theorem densePositiveSolve_operations_le_cubic {n r N : ℕ} (hn : n ≤ N)
    (hr : r ≤ N + 1) (hN : 1 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    (densePositiveSolve r n A B).2 ≤ 14 * N ^ 3 := by
  refine (densePositiveSolve_operations_le n r A B).trans ?_
  have h₁ : n ^ 3 ≤ N ^ 3 := by gcongr
  have h₂ : n ^ 2 * r ≤ N ^ 2 * (N + 1) := by gcongr
  have h₃ : N ^ 2 ≤ N ^ 3 := calc
    _ = N ^ 2 * 1 := (mul_one _).symm
    _ ≤ N ^ 2 * N := Nat.mul_le_mul_left _ hN
    _ = _ := by ring
  have h₄ : N ≤ N ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left N hN
  nlinarith only [h₁, h₂, h₃, h₄, hn]

end Matrix
