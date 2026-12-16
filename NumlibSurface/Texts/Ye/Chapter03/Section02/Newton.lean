/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Numlib.LinearAlgebra.Matrix.LeastSquares
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import Numlib.Analysis.Normed.Lp.PiLp
import NumlibSurface.Texts.Ye.Chapter03.Section01

/-!
# Ye, Section 3.2: Dual analytic-center Newton method

The full dual Newton step preserves strictly positive slacks if the scaled
least-squares residual has norm below one. Its new residual norm is at most the
square of the old one. The recurrence bounds the number of Newton steps needed
to restore proximity after a cut.
This is §3.2 of [ye1997interior].

## Main definitions

* `Ye.dualAnalyticNewtonDirection` and `Ye.dualAnalyticNewtonStep` give the update in
  Equation (3.9).
* `Ye.dualAnalyticNewtonRun` iterates the full update.

## Main results

* `Ye.theorem_3_3` gives strict feasibility and quadratic proximity contraction.
* `Ye.dualAnalyticNewtonRun_proximity_le` gives the finite-iteration bound.

## Deviations from the source

* **Theorem 3.3** (reading). The rows of $A$ are assumed linearly independent, for the inverse in
  Equation (3.9). See `Ye.theorem_3_3`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Equation (3.9)** of [ye1997interior]. The multiplier direction for the dual
Newton step is $-(AS^{-2}A^T)^{-1}AS^{-1}e$. -/
noncomputable def dualAnalyticNewtonDirection (A : Matrix m n ℝ) (s : n → ℝ) : m → ℝ :=
  let D := diagonal (fun i => (s i)⁻¹)
  let B := A * D
  (-((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ fun _ => 1)))

/-- **Equation (3.9)** of [ye1997interior]. The full dual Newton update of the multiplier
uses the slack $s=c-A^Ty$ at the current point. -/
noncomputable def dualAnalyticNewtonStep (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) :
    m → ℝ :=
  y + dualAnalyticNewtonDirection A (polytopeSlack A c y)

private theorem isUnit_dualScaledGram_of_linearIndependent (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {s : n → ℝ} (hs : ∀ i, 0 < s i) :
    let B := A * diagonal (fun i => (s i)⁻¹)
    IsUnit (B * Bᵀ) := by
  let D := diagonal (fun i => (s i)⁻¹)
  let B := A * D
  have hB : Function.Injective B.vecMul := by
    intro u v h
    apply Matrix.vecMul_injective_of_linearIndependent hA
    have h' : (u ᵥ* A) ᵥ* D = (v ᵥ* A) ᵥ* D := by
      simpa only [vecMul_vecMul] using h
    ext i
    have hi := congrFun h' i
    simp only [D, vecMul_diagonal] at hi
    exact mul_right_cancel₀ (inv_ne_zero (hs i).ne') hi
  have hp := Matrix.PosDef.mul_conjTranspose_self B hB
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  exact hp.isUnit

private theorem dualCenterPrimalFit_eq (A : Matrix m n ℝ) (s : n → ℝ) :
    let D := diagonal (fun i => (s i)⁻¹)
    let B := A * D
    let e : n → ℝ := fun _ => 1
    dualCenterPrimalFit A s = D *ᵥ (e + Bᵀ *ᵥ dualAnalyticNewtonDirection A s) := by
  intro D B e
  change D *ᵥ ((1 - Bᵀ * (B * Bᵀ)⁻¹ * B) *ᵥ e) =
    D *ᵥ (e + Bᵀ *ᵥ (-((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ e))))
  rw [sub_mulVec, one_mulVec]
  simp only [← mulVec_mulVec, mulVec_neg, sub_eq_add_neg]

/-- The scaled residual of the primal fit is the scaled transpose image of
the Newton multiplier direction. -/
theorem dualCenterPrimalFit_residual (A : Matrix m n ℝ) {s : n → ℝ}
    (hs : ∀ i, 0 < s i) (i : n) :
    s i * dualCenterPrimalFit A s i - 1 =
      (s i)⁻¹ * (Aᵀ *ᵥ dualAnalyticNewtonDirection A s) i := by
  let D := diagonal (fun j => (s j)⁻¹)
  let B := A * D
  let e : n → ℝ := fun _ => 1
  let dy := dualAnalyticNewtonDirection A s
  have hB : Bᵀ = D * Aᵀ := by simp [B, D, transpose_mul]
  rw [dualCenterPrimalFit_eq]
  change s i * (D *ᵥ (e + Bᵀ *ᵥ dy)) i - 1 = _
  rw [hB, ← mulVec_mulVec]
  simp only [D, mulVec_diagonal, Pi.add_apply, e, ← mul_assoc, mul_inv_cancel₀ (hs i).ne',
    one_mul, add_sub_cancel_left, dy]

/-- The primal fit satisfies the homogeneous constraint. -/
theorem dualCenterPrimalFit_mulVec_eq_zero (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {s : n → ℝ} (hs : ∀ i, 0 < s i) :
    A *ᵥ dualCenterPrimalFit A s = 0 := by
  let D := diagonal (fun i => (s i)⁻¹)
  let B := A * D
  let e : n → ℝ := fun _ => 1
  have hG : IsUnit (B * Bᵀ) := isUnit_dualScaledGram_of_linearIndependent A hA hs
  rw [dualCenterPrimalFit_eq]
  change A *ᵥ (D *ᵥ (e + Bᵀ *ᵥ (-((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ e))))) = 0
  rw [mulVec_mulVec]
  change B *ᵥ (e + Bᵀ *ᵥ (-((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ e)))) = 0
  rw [mulVec_add, mulVec_mulVec, mulVec_neg, mulVec_nonsing_inv_mulVec hG, add_neg_cancel]

/-- The dual least-squares proximity is bounded by the paired proximity for
every vector in the homogeneous primal constraint. -/
theorem dualCenterProximity_le_primalDualCenterProximity (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {s u : n → ℝ} (hs : ∀ i, 0 < s i)
    (hu : A *ᵥ u = 0) :
    dualCenterProximity A s ≤ primalDualCenterProximity u s := by
  let D := diagonal (fun i => (s i)⁻¹)
  let B := A * D
  let x := dualCenterPrimalFit A s
  let dy := dualAnalyticNewtonDirection A s
  let r : n → ℝ := fun i => x i * s i - 1
  let w : n → ℝ := fun i => u i * s i - 1
  let d := w - r
  have hr : r = Bᵀ *ᵥ dy := by
    have hB : Bᵀ = D * Aᵀ := by simp [B, D, transpose_mul]
    rw [hB, ← mulVec_mulVec]
    ext i
    rw [mulVec_diagonal]
    simpa only [r, x, dy, mul_comm (x i) (s i)] using dualCenterPrimalFit_residual A hs i
  have hd : d = fun i => s i * (u i - x i) := by
    ext i
    simp only [d, w, r, Pi.sub_apply]
    ring
  have hD : D *ᵥ d = u - x := by
    rw [hd]
    ext i
    simp only [D, mulVec_diagonal, Pi.sub_apply, ← mul_assoc, inv_mul_cancel₀ (hs i).ne', one_mul]
  have hker : B *ᵥ d = 0 := by
    change (A * D) *ᵥ d = 0
    rw [← mulVec_mulVec, hD, mulVec_sub, hu, dualCenterPrimalFit_mulVec_eq_zero A hA hs, sub_self]
  have hperp : d ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_transpose_mulVec, hker, dotProduct_zero]
  have hperp' : r ⬝ᵥ d = 0 := by rwa [dotProduct_comm]
  have hw : w = r + d := by
    change w = r + (w - r)
    abel
  have hsq : w ⬝ᵥ w = r ⬝ᵥ r + d ⬝ᵥ d := by
    rw [hw]
    simp only [add_dotProduct, dotProduct_add, hperp, hperp', zero_add, add_zero]
  simp only [dotProduct_self_eq_norm_sq] at hsq
  change ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ ≤
    ‖(WithLp.toLp 2 w : EuclideanSpace ℝ n)‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hsq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The full Newton update changes each slack by minus its coordinate times the
scaled residual at the current point. -/
theorem dualAnalyticNewtonStep_slack_apply (A : Matrix m n ℝ) {c : n → ℝ} {y : m → ℝ}
    (hy : y ∈ strictAnalyticPolytope A c) (i : n) :
    let s := polytopeSlack A c y
    polytopeSlack A c (dualAnalyticNewtonStep A c y) i =
      s i * (1 - (dualCenterPrimalFit A s i * s i - 1)) := by
  let s := polytopeSlack A c y
  let dy := dualAnalyticNewtonDirection A s
  have hs := mem_strictAnalyticPolytope.mp hy
  have h := dualCenterPrimalFit_residual A hs i
  have hsne : s i ≠ 0 := (hs i).ne'
  have he : s i * (s i * dualCenterPrimalFit A s i - 1) = (Aᵀ *ᵥ dy) i := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
  change (c - Aᵀ *ᵥ (y + dy)) i = _
  rw [mulVec_add]
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [← he]
  dsimp only [s, polytopeSlack, Pi.sub_apply]
  ring

/-- A dual proximity below one gives a coordinatewise positive primal fit. -/
theorem dualCenterPrimalFit_pos (A : Matrix m n ℝ) {s : n → ℝ}
    (hs : ∀ i, 0 < s i) (hη : dualCenterProximity A s < 1) :
    ∀ i, 0 < dualCenterPrimalFit A s i := by
  intro i
  let x := dualCenterPrimalFit A s
  let r : n → ℝ := fun i => x i * s i - 1
  have hb : |r i| < 1 := (PiLp.norm_apply_le (WithLp.toLp 2 r) i).trans_lt hη
  have hp : 0 < x i * s i := by
    have hh := (abs_lt.mp hb).1
    dsimp only [r] at hh
    linarith only [hh]
  exact pos_of_mul_pos_left hp (hs i).le

/-- **Theorem 3.3** of [ye1997interior]. A dual Newton step at proximity below one
preserves positivity and at most squares the proximity.

**Reading.** The source uses the inverse in Equation (3.9) without stating a rank assumption.
The statement assumes that the rows of $A$ are linearly independent. -/
theorem theorem_3_3 (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {c : n → ℝ} {y : m → ℝ} (hy : y ∈ strictAnalyticPolytope A c)
    (hη : dualCenterProximity A (polytopeSlack A c y) < 1) :
    let yNext := dualAnalyticNewtonStep A c y
    yNext ∈ strictAnalyticPolytope A c ∧
      dualCenterProximity A (polytopeSlack A c yNext) ≤
        dualCenterProximity A (polytopeSlack A c y) ^ 2 := by
  let s := polytopeSlack A c y
  let yNext := dualAnalyticNewtonStep A c y
  let sNext := polytopeSlack A c yNext
  let x := dualCenterPrimalFit A s
  let r : n → ℝ := fun i => x i * s i - 1
  have hη' : ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ < 1 := hη
  have hs := mem_strictAnalyticPolytope.mp hy
  have hupdate (i : n) : sNext i = s i * (1 - r i) :=
    dualAnalyticNewtonStep_slack_apply A hy i
  have hsNext (i : n) : 0 < sNext i := by
    rw [hupdate]
    have hb : |r i| < 1 := (PiLp.norm_apply_le (WithLp.toLp 2 r) i).trans_lt hη'
    exact mul_pos (hs i) (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hb))
  refine ⟨mem_strictAnalyticPolytope.mpr hsNext, ?_⟩
  apply (dualCenterProximity_le_primalDualCenterProximity A hA hsNext
    (dualCenterPrimalFit_mulVec_eq_zero A hA hs)).trans
  have hrNext (i : n) : x i * sNext i - 1 = -(r i ^ 2) := by
    rw [hupdate]
    dsimp only [r]
    ring
  have hnorm (v : n → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 =
      ∑ i, v i ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  change ‖(WithLp.toLp 2 (fun i => x i * sNext i - 1) : EuclideanSpace ℝ n)‖ ≤
    ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ ^ 2
  apply (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [hnorm _, hnorm r]
  simp only [hrNext, neg_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => sq_nonneg (r i))

/-- The local centering run applies full dual Newton steps repeatedly. -/
noncomputable def dualAnalyticNewtonRun (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (k : ℕ) : m → ℝ :=
  (dualAnalyticNewtonStep A c)^[k] y

/-- Each full Newton iterate stays strictly feasible, and after $k$ steps its
proximity is at most the initial proximity raised to $2^k$. -/
theorem dualAnalyticNewtonRun_proximity_le (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c : n → ℝ} {y : m → ℝ}
    (hy : y ∈ strictAnalyticPolytope A c)
    (hη : dualCenterProximity A (polytopeSlack A c y) < 1) (k : ℕ) :
    let yk := dualAnalyticNewtonRun A c y k
    yk ∈ strictAnalyticPolytope A c ∧
      dualCenterProximity A (polytopeSlack A c yk) ≤
        dualCenterProximity A (polytopeSlack A c y) ^ (2 ^ k) := by
  let η := dualCenterProximity A (polytopeSlack A c y)
  have hη₀ : 0 ≤ η := norm_nonneg _
  induction k with
  | zero => exact ⟨hy, by simp [dualAnalyticNewtonRun]⟩
  | succ k ih =>
    let yk := dualAnalyticNewtonRun A c y k
    let ηk := dualCenterProximity A (polytopeSlack A c yk)
    have hηk : ηk < 1 := ih.2.trans_lt
      (pow_lt_one₀ hη₀ hη (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)))
    have hstep := theorem_3_3 A hA ih.1 hηk
    have hnext : dualAnalyticNewtonRun A c y (k + 1) = dualAnalyticNewtonStep A c yk :=
      Function.iterate_succ_apply' _ _ _
    dsimp only
    rw [hnext]
    refine ⟨hstep.1, hstep.2.trans ?_⟩
    change ηk ^ 2 ≤ η ^ (2 ^ (k + 1))
    rw [pow_succ (2 : ℕ), pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ih.2 2

end Ye
