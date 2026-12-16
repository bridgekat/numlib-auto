/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section05.GaussianSolve
import NumlibSurface.Texts.Ye.Chapter10.Section03.ArithmeticStep

/-!
# Ye, Section 10.3.2: Dense factorization and arithmetic accounting

This module counts the arithmetic of Algorithm 10.1 of [ye1997interior]. The coefficient recursion
uses one factorization of the scaled normal matrix per iteration; each further right-hand side needs
only triangular substitutions, matrix-vector products and a convolution. With the arithmetic step,
one iteration costs $O(n^3)$ operations for $1 \le r \le n$, and the run keeps the iteration bound
of Theorem 10.2 up to a factor of two.
-/

namespace Ye

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The common normal factorization and the row scaling are prepared before
supplying any of the complementarity right-hand sides. -/
noncomputable def higherOrderFactoredSolver (P : LinearProgram m n) (x s : n → ℝ) :
    (n → ℝ) → HigherOrderLPDirection m n :=
  let e := (Fintype.equivFin m).symm
  let w (i : n) := x i / s i
  let B := P.A * diagonal w
  let G := (B * P.Aᵀ).submatrix e e
  let R := gaussianElimination G 0
  fun a ↦
    let c (i : n) := a i / x i
    let y : m → ℝ := R.solve ((-(B *ᵥ c)) ∘ e) ∘ e.symm
    let z := P.Aᵀ *ᵥ y
    ⟨diagonal w *ᵥ (c + z), y, -z⟩

/-- The factored solve satisfies the coefficient equations for every
complementarity right-hand side. -/
theorem higherOrderFactoredSolver_spec (P : LinearProgram m n) {x s : n → ℝ}
    (hA : LinearIndependent ℝ P.A) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (a : n → ℝ) :
    let d := higherOrderFactoredSolver P x s a
    P.A *ᵥ d.x = 0 ∧ P.Aᵀ *ᵥ d.y + d.s = 0 ∧
      ∀ i, s i * d.x i + x i * d.s i = a i := by
  classical
  let e := (Fintype.equivFin m).symm
  let w (i : n) := x i / s i
  let B := P.A * diagonal w
  let G := B * P.Aᵀ
  let R := gaussianElimination (G.submatrix e e) 0
  let c (i : n) := a i / x i
  let y : m → ℝ := R.solve ((-(B *ᵥ c)) ∘ e) ∘ e.symm
  have hG : IsUnit G := by
    let scale (i : n) := Real.sqrt (w i)
    have hp (i : n) : 0 < scale i := Real.sqrt_pos.mpr (div_pos (hx i) (hs i))
    have he : G = scaledNormalMatrix P.A scale := by
      have hsq : (fun i ↦ scale i ^ 2) = w :=
        funext fun i ↦ Real.sq_sqrt (div_nonneg (hx i).le (hs i).le)
      rw [scaledNormalMatrix, hsq]
    rw [he]
    exact (scaledNormalMatrix_posDef P.A scale hA hp).isUnit
  have hy : G *ᵥ y = -(B *ᵥ c) := by
    have hf := gaussianElimination_mulVec_solve ((isUnit_submatrix_equiv e e).mpr hG)
      0 ((-(B *ᵥ c)) ∘ e)
    rw [submatrix_mulVec_equiv] at hf
    exact e.surjective.injective_comp_right hf
  change P.A *ᵥ (diagonal w *ᵥ (c + P.Aᵀ *ᵥ y)) = 0 ∧
    P.Aᵀ *ᵥ y + -(P.Aᵀ *ᵥ y) = 0 ∧
      ∀ i, s i * (diagonal w *ᵥ (c + P.Aᵀ *ᵥ y)) i + x i * (-(P.Aᵀ *ᵥ y)) i = a i
  refine ⟨?_, add_neg_cancel _, fun i ↦ ?_⟩
  · rw [mulVec_mulVec, mulVec_add, mulVec_mulVec]
    change B *ᵥ c + G *ᵥ y = 0
    rw [hy, add_neg_cancel]
  · simp only [mulVec_diagonal, Pi.add_apply, Pi.neg_apply, w, c]
    field_simp [(hx i).ne', (hs i).ne']
    ring

/-- Dense charge for one higher-order trial. The terms account for the
normal factorization, scaled matrix assembly, the reused solves, coefficient
convolutions, evaluation of the polynomial, and arithmetic step selection.
The charge includes scalar comparisons and counts the dimension scan even
when it could be reused across iterations. -/
def higherOrderDenseOperationBound (m n r factorCost : ℕ) : ℕ :=
  factorCost + (2 * m ^ 2 * n + m * n + 5 * n + 4) +
    r * (4 * m ^ 2 + 4 * m * n + 3 * m + 4 * n) +
    (∑ j ∈ Finset.Ico 1 (r + 1), n * (2 * (j - 1) + 1)) +
    2 * r * (2 * n + m) + (3 * r + 3 * n + 30)

/-- The dense charge per higher-order trial is cubic for $1≤r≤n$ and at
most $n$ independent rows. The factorization charge is the actual bound
recorded by the single Gaussian reduction with zero right-hand side. -/
theorem theorem_10_2_operations {m n r : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) (hr : r ≤ n)
    (G : Matrix (Fin m) (Fin m) ℝ) :
    higherOrderDenseOperationBound m n r (gaussianElimination G 0).operationBound ≤
      80 * n ^ 3 := by
  have hf := gaussianElimination_operationBound G 0
  have hconv : (∑ j ∈ Finset.Ico 1 (r + 1), n * (2 * (j - 1) + 1)) ≤
      r * (n * (2 * r + 1)) := by
    calc
      _ ≤ ∑ _j ∈ Finset.Ico 1 (r + 1), n * (2 * r + 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.mp hj
        gcongr; omega
      _ = _ := by simp [Nat.card_Ico]
  have hbound : higherOrderDenseOperationBound m n r (gaussianElimination G 0).operationBound ≤
      4 * n * n ^ 2 + (2 * n ^ 2 * n + n * n + 5 * n + 4) +
        n * (4 * n ^ 2 + 4 * n * n + 3 * n + 4 * n) +
        n * (n * (2 * n + 1)) + 2 * n * (2 * n + n) + (3 * n + 3 * n + 30) := by
    unfold higherOrderDenseOperationBound
    gcongr
    · exact hf.trans (by gcongr)
    · exact hconv.trans (by gcongr)
  have hnsq : n ≤ n ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using Nat.mul_le_mul_right n hn
  have hncube : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := by rw [mul_one]
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := (pow_succ _ _).symm
  have hone : 1 ≤ n ^ 3 := hn.trans (hnsq.trans hncube)
  exact hbound.trans (by nlinarith only [hnsq.trans hncube, hncube, hone])

/-- The cubic charge applies to the exact normal matrix formed by the
factored update whenever the constraint rows are independent. -/
theorem higherOrderFactoredUpdate_operationBound {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (x s : n → ℝ) {r : ℕ}
    (hn : 1 ≤ Fintype.card n) (hr : r ≤ Fintype.card n) :
    let e := (Fintype.equivFin m).symm
    let G := ((P.A * diagonal (fun i ↦ x i / s i)) * P.Aᵀ).submatrix e e
    higherOrderDenseOperationBound (Fintype.card m) (Fintype.card n) r
      (gaussianElimination G 0).operationBound ≤ 80 * (Fintype.card n) ^ 3 := by
  have hm := hA.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hm
  exact theorem_10_2_operations hn hm hr _

section ArithmeticRun

variable [Nonempty n]

open Set

/-- A higher-order iteration using the reused normal factorization and the
arithmetic trial. It keeps the terminal point once the gap meets tolerance. -/
noncomputable def higherOrderFactoredUpdate (P : LinearProgram m n) {r : ℕ} (hr : 1 ≤ r)
    (η γ ε : ℝ) (q : HigherOrderLPDirection m n) : HigherOrderLPDirection m n :=
  if q.x ⬝ᵥ q.s ≤ ε then q else
    let d := higherOrderCoefficientsFromSolver q.x q.s γ (higherOrderFactoredSolver P q.x q.s)
    higherOrderCurve q.x (q.y, q.s) r d
      (higherOrderArithmeticStep (Fintype.card n) r Fintype.card_pos hr η γ)

/-- The arithmetic iteration preserves the wide neighborhood and either
stops or contracts with the dyadic gap factor. -/
theorem higherOrderFactoredUpdate_spec {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    {r : ℕ} (hr : 1 ≤ r) {η γ ε : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1)
    {q : HigherOrderLPDirection m n} (hq : higherOrderWideNeighborhood P η q) :
    let p := higherOrderFactoredUpdate P hr η γ ε q
    let D : ℝ := higherOrderDyadicScale (Fintype.card n) r Fintype.card_pos hr
    higherOrderWideNeighborhood P η p ∧
      (p.x ⬝ᵥ p.s ≤ ε ∨ p.x ⬝ᵥ p.s =
        (1 - (higherOrderIterationConstant η γ * D)⁻¹) * (q.x ⬝ᵥ q.s)) := by
  dsimp only [higherOrderFactoredUpdate]
  split_ifs with hg
  · exact ⟨hq, Or.inl hg⟩
  let d := higherOrderCoefficientsFromSolver q.x q.s γ (higherOrderFactoredSolver P q.x q.s)
  have hx := (P.mem_primalInterior.mp hq.1).2
  have hs := (P.mem_dualInterior.mp hq.2.1).2
  have hd : higherOrderCoefficients P q.x q.s r γ d :=
    higherOrderCoefficientsFromSolver_spec P _ (higherOrderFactoredSolver_spec P hA hx hs) r γ
  have ht := higherOrderArithmeticStep_mem_admissible hη hγ hq hr hd
  exact ⟨ht.2 _ ⟨ht.1, le_rfl⟩, Or.inr (higherOrderArithmeticStep_gap hr hγ.2 hd)⟩

/-- Recursive run with the arithmetic trial and a single dense factorization
per iteration. -/
noncomputable def higherOrderFactoredRun (P : LinearProgram m n) {r : ℕ} (hr : 1 ≤ r)
    (η γ ε : ℝ) (q₀ : HigherOrderLPDirection m n) : ℕ → HigherOrderLPDirection m n :=
  Nat.rec q₀ fun _ ↦ higherOrderFactoredUpdate P hr η γ ε

/-- The arithmetic implementation uses the same iteration order as the exact
line search, with at most a factor of two in the explicit bound. -/
theorem higherOrderFactoredRun_first_stop {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    {r : ℕ} (hr : 1 ≤ r) {η γ ε : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1)
    (hε : 0 < ε)
    {q₀ : HigherOrderLPDirection m n} (hq : higherOrderWideNeighborhood P η q₀) :
    let q := higherOrderFactoredRun P hr η γ ε q₀
    let g₀ := q₀.x ⬝ᵥ q₀.s
    ∃ k ≤ ⌈2 * higherOrderIterationConstant η γ *
      (Fintype.card n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) * Real.log (g₀ / ε)⌉₊,
      (q k).x ⬝ᵥ (q k).s ≤ ε := by
  let q := higherOrderFactoredRun P hr η γ ε q₀
  let C := higherOrderIterationConstant η γ
  let N := Fintype.card n
  have hN : 1 ≤ N := Fintype.card_pos
  let D : ℝ := higherOrderDyadicScale N r hN hr
  let t := higherOrderArithmeticStep N r hN hr η γ
  let δ := (C * D)⁻¹
  let g (k : ℕ) := (q k).x ⬝ᵥ (q k).s
  have hinit : q 0 = q₀ := rfl
  change ∃ k ≤ ⌈2 * C * (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) * Real.log (g 0 / ε)⌉₊,
    g k ≤ ε
  by_cases htol : g 0 ≤ ε
  · exact ⟨0, Nat.zero_le _, htol⟩
  have hC : 0 < C := by
    rw [show C = higherOrderIterationConstant η γ from rfl, higherOrderIterationConstant]
    refine div_pos (mul_pos (by norm_num) (pow_pos ?_ _)) (mul_pos (sub_pos.mpr hγ.2) ?_)
    · exact zero_lt_one.trans_le
        (one_le_higherOrderCoefficientScale le_rfl hη.1 hη.2.le hγ.1.le)
    · exact lt_min zero_lt_one (div_pos (mul_pos hγ.1 (sub_pos.mpr hη.2)) hη.1)
  have ht : (1 - γ) * t = δ := by
    change (1 - γ) * ((1 - γ) * C * D)⁻¹ = _
    rw [mul_assoc (1 - γ) C D, _root_.mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (sub_pos.mpr hγ.2).ne', mul_one]
  have hδ : δ ∈ Ioo 0 1 := by
    obtain ⟨hpos, hle⟩ := higherOrderArithmeticStep_pos_le hN hr hη hγ
    rw [← ht]
    refine ⟨mul_pos (sub_pos.mpr hγ.2) hpos, ?_⟩
    exact (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hγ.2.le)).trans_lt
      (higherOrderGapReduction_mem_Ioo hN hr hη hγ).2
  have hi (k : ℕ) : higherOrderWideNeighborhood P η (q k) := by
    induction k with
    | zero => exact hq
    | succ k ih => exact (higherOrderFactoredUpdate_spec hA hr hη hγ ih).1
  have hrun (k : ℕ) : g (k + 1) ≤ ε ∨ g (k + 1) ≤ (1 - δ) * g k :=
    (higherOrderFactoredUpdate_spec hA hr hη hγ (hi k)).2.imp_right le_of_eq
  obtain ⟨k, hk, hstop⟩ := higherOrder_first_stop_of_gap_contraction hδ hε hrun
  have hlog : 0 ≤ Real.log (g 0 / ε) := Real.log_nonneg
    ((le_div_iff₀ hε).mpr (by simpa using le_of_not_ge htol))
  refine ⟨k, hk.trans (Nat.ceil_mono ?_), hstop⟩
  rw [div_eq_inv_mul, show δ⁻¹ = C * D from inv_inv _]
  apply mul_le_mul_of_nonneg_right _ hlog
  calc
    _ ≤ C * (2 * (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) :=
      mul_le_mul_of_nonneg_left (higherOrderDyadicScale_bounds hN hr).2 hC.le
    _ = _ := by ring

end ArithmeticRun

end Ye
