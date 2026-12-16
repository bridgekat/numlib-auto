/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedSize
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedTermination
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Ye, Section 5.4: Theorem 5.14 for integer data

The integer-data part of Theorem 5.14 of [ye1997interior]: for integer data of bit length $L$ one
may take $\rho = 2^L$, and then failure of the radius guard shows that (LP) or (LD) is infeasible.
This module bounds the basic solutions by the bit size, constructs an affine reference point within
this radius, and proves the statement for the corrected algorithm.

## Main definitions

* `Ye.IntegerLinearProgram`: a linear program with integer data.
* `Ye.IntegerLinearProgram.bitSize`: the total binary magnitude width of the data.

## Main results

* `Ye.IntegerLinearProgram.exists_bounded_optimal_pair_of_feasible`: if both programs are feasible,
  an optimal pair is bounded by $2^L$.
* Theorem 5.14, `Ye.theorem_5_14_corrected_integer`: the integer case for the corrected algorithm.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The integer data of a standard-form primal–dual linear program. -/
structure IntegerLinearProgram (m n : Type*) where
  A : Matrix m n ℤ
  b : m → ℤ
  c : n → ℤ

namespace IntegerLinearProgram

variable (I : IntegerLinearProgram m n)

/-- Cast the three integer arrays to their corresponding real linear program. -/
def toLinearProgram : LinearProgram m n :=
  ⟨I.A.map (Int.castRingHom ℝ), fun i ↦ I.b i, fun j ↦ I.c j⟩

private def width (a : ℤ) : ℕ := a.natAbs.log2 + 1

/-- The total binary magnitude width of the integer data, counting at
least one bit per entry. Encoding signs only increases this bound. -/
def bitSize : ℕ := (∑ j, ∑ i, width (I.A i j)) + (∑ i, width (I.b i)) + ∑ j, width (I.c j)

private def table (j : Option n) (i : Option m) : ℤ :=
  match j, i with
  | some j, some i => I.A i j
  | some j, none => I.c j
  | none, some i => I.b i
  | none, none => 0

private def weight (j : Option n) (i : Option m) : ℕ :=
  match j, i with
  | none, none => 0
  | j, i => width (I.table j i)

private theorem weight_sum : ∑ j, ∑ i, I.weight j i = I.bitSize := by
  simp only [Fintype.sum_option, weight, table, bitSize, zero_add, Finset.sum_add_distrib]
  omega

omit [Fintype m] [Fintype n] in
private theorem one_add_abs_table_le (j : Option n) (i : Option m) :
    1 + |(I.table j i : ℝ)| ≤ 2 ^ I.weight j i := by
  have h (z : ℤ) : 1 + |(z : ℝ)| ≤ 2 ^ width z := by
    rw [width, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.log2_eq_log_two]
    have h : 1 + z.natAbs ≤ 2 ^ (Nat.log 2 z.natAbs + 1) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_comm] using
        (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two z.natAbs))
    exact_mod_cast h
  cases j <;> cases i
  · simp [table, weight]
  all_goals exact h _

private theorem sqrt_sum_sq_le_prod (k : Type*) [Fintype k] (u : k → ℝ)
    (hu : ∀ j, 0 ≤ u j) :
    Real.sqrt (∑ j, u j ^ 2) ≤ ∏ j, (1 + u j) := by
  have hsum : ∑ j, u j ^ 2 ≤ (∑ j, u j) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ j)) (hu j)
  have hp (s : Finset k) : 1 + (∑ j ∈ s, u j) ≤ ∏ j ∈ s, (1 + u j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith only [hu j]))
      have hs : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i _ ↦ hu i
      nlinarith only [mul_nonneg (hu j) hs]
  exact ((Real.sqrt_le_iff).mpr ⟨Finset.sum_nonneg fun j _ ↦ hu j, hsum⟩).trans
    ((le_add_of_nonneg_left zero_le_one).trans (hp Finset.univ))

private theorem det_table_minor_bound {k : Type*} [Fintype k] [DecidableEq k]
    (r : k ↪ Option n) (c : k ↪ Option m) :
    |Matrix.det (fun i j ↦ (I.table (r i) (c j) : ℝ) : Matrix k k ℝ)| ≤ 2 ^ I.bitSize := by
  classical
  let : LinearOrder k := LinearOrder.lift' (Fintype.equivFin k) (Fintype.equivFin k).injective
  let M : Matrix k k ℝ := fun i j ↦ I.table (r i) (c j)
  change |M.det| ≤ _
  rw [← det_transpose M, ← Real.norm_eq_abs]
  apply (norm_det_le_prod_sqrt_sum_norm_sq Mᵀ).trans
  have hrow (i : k) :
      Real.sqrt (∑ j, ‖Mᵀ j i‖ ^ 2) ≤ (2 : ℝ) ^ (∑ j, I.weight (r i) (c j)) := by
    simp only [Real.norm_eq_abs, M]
    refine (sqrt_sum_sq_le_prod k (fun j ↦ |(I.table (r i) (c j) : ℝ)|)
      (fun _ ↦ abs_nonneg _)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun j _ ↦ I.one_add_abs_table_le (r i) (c j))
  refine (Finset.prod_le_prod₀ (fun i _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hrow i)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply pow_le_pow_right₀ (by norm_num)
  rw [← I.weight_sum]
  calc
    _ ≤ ∑ i, ∑ j, I.weight (r i) j := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_map (f := I.weight (r i))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by
      rw [← Finset.sum_map (f := fun i ↦ ∑ j, I.weight i j)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem one_le_abs_integer_det {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℤ) (h : (M.map (Int.castRingHom ℝ)).det ≠ 0) :
    1 ≤ |(M.map (Int.castRingHom ℝ)).det| := by
  have he : (M.det : ℝ) = (M.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det M
  rw [← he] at h ⊢
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (by exact_mod_cast h))

omit [Fintype n] in
private theorem basicCoeff_det_ne_zero [DecidableEq m]
    {B : Set n} (hB : I.toLinearProgram.IsColumnBasis B) (e : m ≃ B) :
    Matrix.det (fun i j ↦ (I.A i (e j).1 : ℝ) : Matrix m m ℝ) ≠ 0 := by
  let C : Matrix m m ℝ := fun i j ↦ I.A i (e j).1
  have hc : LinearIndependent ℝ Cᵀ.row := hB.1.linearIndependent.comp e e.injective
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det C).mp
    (mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr hc)))

/-- The integer bit size bounds all coordinates of a signed basic primal solution. -/
theorem basicPrimal_abs_le_bitSize {B : Set n} {x : n → ℝ}
    (hx : I.toLinearProgram.IsBasicSolution B x) (j : n) :
    |x j| ≤ 2 ^ I.bitSize := by
  classical
  obtain ⟨e⟩ := EncodedLinearProgram.exists_basis_equiv hx.1
  let A : Matrix m m ℤ := fun i k ↦ I.A i (e k).1
  let C := A.map (Int.castRingHom ℝ)
  let z : m → ℝ := fun k ↦ x (e k).1
  let b : m → ℝ := fun i ↦ I.b i
  have hd : C.det ≠ 0 := I.basicCoeff_det_ne_zero hx.1 e
  have hdet : 1 ≤ |C.det| := one_le_abs_integer_det A hd
  let f : m ↪ n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hf (i : n) : i ∈ Finset.univ.map f ↔ i ∈ B := by
    rw [Finset.mem_map]
    refine ⟨fun ⟨k, _, hk⟩ ↦ hk ▸ (e k).2,
      fun hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, ?_⟩⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hz : C *ᵥ z = b := by
    funext i
    change ∑ k, (I.A i (f k) : ℝ) * x (f k) = I.b i
    rw [← Finset.sum_map (f := fun k ↦ (I.A i k : ℝ) * x k)]
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) (fun k _ hk ↦ by
      rw [hx.2.2 k (fun h ↦ hk ((hf k).mpr h)), mul_zero])]
    exact congrFun hx.2.1 i
  by_cases hj : j ∈ B
  · let k := e.symm ⟨j, hj⟩
    have he : (e k).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    have hcr : C.cramer b = C.det • z := by
      rw [cramer_eq_adjugate_mulVec, ← hz, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have hk := congrFun hcr k
    change C.cramer b k = C.det * x (e k).1 at hk
    rw [cramer_apply, he] at hk
    let r : m ↪ Option n := ⟨fun l ↦ if l = k then none else some (f l), by
      intro l l' h
      change (if l = k then none else some (f l)) = (if l' = k then none else some (f l')) at h
      by_cases hl : l = k <;> by_cases hl' : l' = k
      · exact hl.trans hl'.symm
      · rw [ite_eq_left hl, ite_eq_right hl'] at h
        contradiction
      · rw [ite_eq_right hl, ite_eq_left hl'] at h
        contradiction
      · rw [ite_eq_right hl, ite_eq_right hl'] at h
        exact f.injective (Option.some.inj h)⟩
    let c : m ↪ Option m := ⟨some, Option.some_injective _⟩
    have hmat : ((C.updateCol k b)ᵀ : Matrix m m ℝ) =
        fun i l ↦ (I.table (r i) (c l) : ℝ) := by
      ext l i
      change (C.updateCol k b) i l = (I.table (if l = k then none else some (f l)) (some i) : ℝ)
      by_cases h : l = k
      · subst l
        simp [b, table]
      · rw [updateCol_ne h, ite_eq_right h]
        rfl
    have hb := I.det_table_minor_bound r c
    rw [← hmat, det_transpose, hk, abs_mul] at hb
    exact (le_mul_of_one_le_left (abs_nonneg _) hdet).trans hb
  · rw [hx.2.2 j hj, abs_zero]
    positivity


/-- The integer bit size bounds signed slacks at a dual basic point. The
bordered determinant uses each selected data entry at most once. -/
theorem basicDualSlack_abs_le_bitSize {B : Set n} {ys : (m → ℝ) × (n → ℝ)}
    (hy : I.toLinearProgram.IsDualBasicSolution B ys.1)
    (hys : I.toLinearProgram.Aᵀ *ᵥ ys.1 + ys.2 = I.toLinearProgram.c) (j : n) :
    |ys.2 j| ≤ 2 ^ I.bitSize := by
  classical
  by_cases hj : j ∈ B
  · have he := congrFun hys j
    change (I.toLinearProgram.Aᵀ *ᵥ ys.1) j + ys.2 j = I.toLinearProgram.c j at he
    rw [hy.2 j hj] at he
    rw [show ys.2 j = 0 by linarith only [he], abs_zero]
    positivity
  obtain ⟨e⟩ := EncodedLinearProgram.exists_basis_equiv hy.1
  let A : Matrix m m ℤ := fun i k ↦ I.A k (e i).1
  let C := A.map (Int.castRingHom ℝ)
  let U : Matrix m PUnit.{1} ℝ := fun i _ ↦ I.c (e i).1
  let V : Matrix PUnit.{1} m ℝ := fun _ i ↦ I.A i j
  let W : Matrix PUnit.{1} PUnit.{1} ℝ := fun _ _ ↦ I.c j
  let Y : Matrix m PUnit.{1} ℝ := fun i _ ↦ ys.1 i
  let r : Option m ↪ Option n := ⟨fun
    | none => some j
    | some i => some (e i).1, by
      intro i k h
      cases i with
      | none =>
        cases k with
        | none => rfl
        | some k =>
          exact False.elim (hj ((Option.some.inj h).symm ▸ (e k).2))
      | some i =>
        cases k with
        | none =>
          exact False.elim (hj (Option.some.inj h ▸ (e i).2))
        | some k => exact congrArg some (e.injective (Subtype.ext (Option.some.inj h)))⟩
  let J : Matrix (Option m) (Option m) ℝ := fun i k ↦ I.table (r i) k
  have hdet : C.det ≠ 0 := by
    rw [← det_transpose C]
    exact I.basicCoeff_det_ne_zero hy.1 e
  have : Invertible C := invertibleOfIsUnitDet C (isUnit_iff_ne_zero.mpr hdet)
  have hCY : C * Y = U := by
    ext i u
    exact hy.2 (e i).1 (e i).2
  have hY : ⅟C * U = Y := by
    rw [← hCY, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
  let q : m ⊕ PUnit.{1} ≃ Option m := (Equiv.optionEquivSumPUnit m).symm
  have hJ : J.submatrix q q = fromBlocks C U V W := by
    ext i k
    cases i <;> cases k <;> rfl
  have hs : (W - V * Y) PUnit.unit PUnit.unit = ys.2 j := by
    have he := congrFun hys j
    change (∑ i, (I.A i j : ℝ) * ys.1 i) + ys.2 j = (I.c j : ℝ) at he
    change (I.c j : ℝ) - (∑ i, (I.A i j : ℝ) * ys.1 i) = ys.2 j
    linarith only [he]
  have hdetJ : J.det = C.det * ys.2 j := by
    rw [← det_submatrix_equiv_self q J, hJ, det_fromBlocks₁₁,
      Matrix.mul_assoc V, hY, det_eq_elem_of_subsingleton _ PUnit.unit, hs]
  have hB : |J.det| ≤ 2 ^ I.bitSize := I.det_table_minor_bound r (Function.Embedding.refl _)
  rw [hdetJ, abs_mul] at hB
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_abs_integer_det A hdet)).trans hB


/-- Full row rank supplies a signed affine reference at the integer bit
radius, independently of any nonnegativity or optimality constraints. -/
theorem boundedAffineReference_of_full_row_rank
    (hA : LinearIndependent ℝ I.toLinearProgram.A) :
    ∃ x ys, IsBoundedInfeasibleAffineReference I.toLinearProgram (2 ^ I.bitSize) x ys := by
  classical
  let P := I.toLinearProgram
  let Q : LinearProgram m n := ⟨P.A, 0, P.c⟩
  have hq : (0 : n → ℝ) ∈ Q.primalFeasible := ⟨mulVec_zero _, le_rfl⟩
  obtain ⟨B, _, hB, _, _⟩ :=
    (Q.fundamental_theorem_1_15 hA.mulVec_surjective).1 ⟨0, hq⟩
  have hB' : P.IsColumnBasis B := hB
  obtain ⟨e⟩ := EncodedLinearProgram.exists_basis_equiv hB'
  let f : m ↪ n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let C : Matrix m m ℝ := fun i j ↦ I.A i (e j).1
  have hdet : IsUnit C.det := isUnit_iff_ne_zero.mpr (I.basicCoeff_det_ne_zero hB' e)
  let z := C⁻¹ *ᵥ P.b
  let x (i : n) := if hi : i ∈ B then z (e.symm ⟨i, hi⟩) else 0
  let u (i : m) := P.c (e i).1
  let y := (Cᵀ)⁻¹ *ᵥ u
  let s := P.c - P.Aᵀ *ᵥ y
  have hf (i : n) : i ∈ Finset.univ.map f ↔ i ∈ B := by
    rw [Finset.mem_map]
    refine ⟨fun ⟨k, _, hk⟩ ↦ hk ▸ (e k).2,
      fun hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, ?_⟩⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hxB : ∀ j ∉ B, x j = 0 := fun j hj ↦ dite_eq_right hj
  have hx : P.A *ᵥ x = P.b := by
    have he : P.A *ᵥ x = C *ᵥ z := by
      funext i
      change ∑ k, (I.A i k : ℝ) * x k = ∑ k, (I.A i (f k) : ℝ) * z k
      calc
        _ = ∑ k ∈ Finset.univ.map f, (I.A i k : ℝ) * x k := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk ↦ by
            rw [hxB k (fun h ↦ hk ((hf k).mpr h)), mul_zero])
        _ = ∑ k, (I.A i (f k) : ℝ) * x (f k) := Finset.sum_map _ _ _
        _ = _ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfk : f k ∈ B := (e k).2
          rw [show x (f k) = z (e.symm (e k)) from dite_eq_left hfk, e.symm_apply_apply]
    rw [he]
    unfold z
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hy : P.IsDualBasicSolution B y := by
    have hd : IsUnit Cᵀ.det := by rwa [det_transpose]
    have he : Cᵀ *ᵥ y = u := by unfold y; rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
    refine ⟨hB', fun j hj ↦ ?_⟩
    obtain ⟨k, hk⟩ := e.surjective ⟨j, hj⟩
    have hh := congrFun he k
    change (P.Aᵀ *ᵥ y) (e k).1 = P.c (e k).1 at hh
    simpa only [hk] using hh
  have hdual : P.Aᵀ *ᵥ y + s = P.c := by unfold s; abel
  exact ⟨x, (y, s),
    ⟨hx, hdual, I.basicPrimal_abs_le_bitSize ⟨hB', hx, hxB⟩,
      I.basicDualSlack_abs_le_bitSize (ys := (y, s)) hy hdual⟩⟩

/-- If both integer programs are feasible, an optimal pair has primal
and slack coordinates bounded by the binary radius. -/
theorem exists_bounded_optimal_pair_of_feasible
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (hx : I.toLinearProgram.primalFeasible.Nonempty)
    (hy : I.toLinearProgram.dualFeasible.Nonempty) :
    ∃ x ∈ I.toLinearProgram.primalOptimal, ∃ ys ∈ I.toLinearProgram.dualOptimal,
      (∀ j, x j ≤ 2 ^ I.bitSize) ∧ (∀ j, ys.2 j ≤ 2 ^ I.bitSize) := by
  let P := I.toLinearProgram
  obtain ⟨x, hx', _⟩ := P.lp_duality_theorem_1_13 hx hy
  obtain ⟨B, z, hz⟩ := (P.fundamental_theorem_1_15 hA.mulVec_surjective).2 ⟨x, hx'⟩
  have hop := hz.mem_primalOptimal
  obtain ⟨⟨hB, hzp, hz₀⟩, ys, hys, hsy⟩ := hz
  have hsl : ∀ j, z j * ys.2 j = 0 := by
    intro j
    by_cases hj : j ∈ B
    · rw [hsy j hj, mul_zero]
    · rw [hz₀ j hj, zero_mul]
  have hvalue := (LinearProgram.objective_eq_iff_complementary hzp hys).mpr hsl
  have hd := (P.mem_dualFeasible.mp hys).1
  have hs : P.IsDualBasicSolution B ys.1 := by
    refine ⟨hB, fun j hj ↦ ?_⟩
    have he := congrFun hd j
    change (P.Aᵀ *ᵥ ys.1) j + ys.2 j = P.c j at he
    simpa only [hsy j hj, add_zero] using he
  refine ⟨z, hop, ys, ⟨hys, isMaxOn_iff.mpr fun v hv ↦ ?_⟩, ?_, ?_⟩
  · rw [← hvalue]
    exact LinearProgram.weak_duality_theorem_1_11 hzp hv
  · exact fun j ↦ (le_abs_self _).trans (I.basicPrimal_abs_le_bitSize
      ⟨hB, (P.mem_primalFeasible.mp hzp).1, hz₀⟩ j)
  · exact fun j ↦ (le_abs_self _).trans (I.basicDualSlack_abs_le_bitSize hs hd j)

end IntegerLinearProgram

variable [DecidableEq m] [DecidableEq n] [Nonempty n]

/-- **Theorem 5.14, integer-data case** of [ye1997interior]. At starting
radius $2^L$, a radius exit certifies infeasibility of at least one of the
original programs. The same run and first-exit budget also cover an
approximate solution. -/
theorem theorem_5_14_corrected_integer (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A) {ε : ℝ} (hε : 0 < ε) :
    let P := I.toLinearProgram
    let ρ := (2 : ℝ) ^ I.bitSize
    ∃ k ≤ ⌈3200 * (Fintype.card n : ℝ) ^ 2 *
        Real.log (correctedInfeasibleInitialSize P ρ / ε)⌉₊,
      let q := correctedInfeasibleRun P ρ ε k
      IsCorrectedInfeasibleState P ρ q ∧
      (∀ j < k, correctedInfeasibleTarget P ρ ε < (correctedInfeasibleRun P ρ ε j).gap ∧
        correctedInfeasibleRadiusGuard ρ (correctedInfeasibleRun P ρ ε j)) ∧
      ((q.gap ≤ ε ∧
        ‖(WithLp.toLp 2 (q.primalResidual P) : EuclideanSpace ℝ m)‖ ≤ ε ∧
        ‖(WithLp.toLp 2 (q.dualResidual P) : EuclideanSpace ℝ n)‖ ≤ ε) ∨
       (¬ correctedInfeasibleRadiusGuard ρ q) ∧
        (P.primalFeasible = ∅ ∨ P.dualFeasible = ∅)) := by
  obtain ⟨x, ys, href⟩ := I.boundedAffineReference_of_full_row_rank hA
  have hp : 0 < (2 : ℝ) ^ I.bitSize := by positivity
  obtain ⟨k, hk, hq, hprev, hstop⟩ := theorem_5_14_corrected _ hA hp hε href
  refine ⟨k, hk, hq, hprev, hstop.imp id fun h ↦ ⟨h.1, ?_⟩⟩
  by_contra! hn
  exact h.2 (I.exists_bounded_optimal_pair_of_feasible hA hn.1 hn.2)

end Ye
