/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm

/-! # Quantitative residual smoothing by an averaged contraction -/

open scoped InnerProductSpace

namespace Multigrid

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The average of the identity and a contraction has a uniform residual
bound of $1/sqrt{k+1}$ after $k$ iterations. The squared residuals
decrease monotonically and their sum is bounded by the initial energy. -/
theorem averagedContraction_residual_bound (B : Module.End ℝ E)
    (hB : ∀ x, ‖B x‖ ≤ ‖x‖) (k : ℕ) (x : E) :
    let S : Module.End ℝ E := (1 / 2 : ℝ) • (1 + B)
    ‖(1 - S) ((S ^ k) x)‖ ≤ ‖x‖ / Real.sqrt (k + 1) := by
  intro S
  let D : Module.End ℝ E := 1 - S
  have henergy (y : E) : ‖S y‖ ^ 2 + ‖D y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hS : S y = (1 / 2 : ℝ) • (y + B y) := by
      simp only [S, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply]
    have hD : D y = (1 / 2 : ℝ) • (y - B y) := by
      rw [show D y = y - S y from rfl, hS]
      module
    rw [hS, hD, norm_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real]
    have hh := pow_le_pow_left₀ (norm_nonneg (B y)) (hB y) 2
    nlinarith
  have hS (y : E) : ‖S y‖ ≤ ‖y‖ := by
    exact le_of_sq_le_sq (by linarith [henergy y, sq_nonneg ‖D y‖]) (norm_nonneg _)
  have hstep (j : ℕ) : (S ^ (j + 1)) x = S ((S ^ j) x) := by
    rw [pow_succ', Module.End.mul_apply]
  have hcomm (y : E) : D (S y) = S (D y) := by
    change S y - S (S y) = S (y - S y)
    rw [map_sub]
  have hmono (j : ℕ) : ‖D ((S ^ (j + 1)) x)‖ ≤ ‖D ((S ^ j) x)‖ := by
    rw [hstep, hcomm]
    exact hS _
  have hsum (j : ℕ) :
      ‖(S ^ (j + 1)) x‖ ^ 2 + ((j : ℝ) + 1) * ‖D ((S ^ j) x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    induction j with
    | zero =>
      simpa only [Nat.cast_zero, zero_add, pow_zero, pow_one, Module.End.one_apply, one_mul]
        using henergy x
    | succ j ih =>
      have he := henergy ((S ^ (j + 1)) x)
      rw [← hstep (j + 1)] at he
      have hm := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hmono j) 2) (by positivity : 0 ≤ (j : ℝ) + 1)
      simp only [Nat.cast_succ]
      linarith
  have hsq : ((k : ℝ) + 1) * ‖D ((S ^ k) x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [hsum k, sq_nonneg ‖(S ^ (k + 1)) x‖]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  change ‖D ((S ^ k) x)‖ ≤ ‖x‖ / Real.sqrt (k + 1)
  refine (le_div_iff₀ (Real.sqrt_pos.2 hk)).2 ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hk.le, mul_comm]
  exact hsq

end Hilbert

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The matrix form of the averaged-contraction residual bound, in the
Euclidean operator norm. -/
theorem averagedMatrixContraction_residual_bound {f : Type*} [Fintype f] [DecidableEq f]
    (B : Matrix f f ℝ) (hB : ‖B‖ ≤ 1) (k : ℕ) :
    let S := (1 / 2 : ℝ) • ((1 : Matrix f f ℝ) + B)
    ‖(1 - S) * S ^ k‖ ≤ 1 / Real.sqrt (k + 1) := by
  intro S
  have h (x : EuclideanSpace ℝ f) : ‖B.toEuclideanLin x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using (norm_toEuclideanLin_apply_le B x).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (by positivity) fun x => ?_
  have hS : S.toEuclideanLin = (1 / 2 : ℝ) • (1 + B.toEuclideanLin) := by
    ext1 y
    simp only [S, toEuclideanLin_smul_apply, map_add, LinearMap.add_apply,
      toEuclideanLin_one_apply, Module.End.one_apply, LinearMap.smul_apply]
  have hid : (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ f)) = 1 := rfl
  rw [toEuclideanLin_mul_apply, toEuclideanLin_pow, map_sub, toEuclideanLin_one, hid, hS]
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using
    averagedContraction_residual_bound B.toEuclideanLin h k x

end Multigrid
