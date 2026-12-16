/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section02.ComparisonHessian

/-!
# Ye, Section 8.2.3: A potential lower bound from an inscribed ball

Every normalized cut inequality has slack at least the radius at the center
of a ball it contains. Summing the logarithms and maximizing the potential
gives Lemma 8.4 of [ye1997interior].
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

omit [Fintype n] in
/-- A cut with unit normal containing a closed ball has slack at least the
radius at the ball center. -/
theorem ball_radius_le_polytopeSlack {A : Matrix m n ℝ} {c : n → ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} (hε : 0 ≤ ε)
    (hball : Metric.closedBall b ε ⊆ WithLp.ofLp ⁻¹' analyticPolytope A c)
    (j : n) (hunit : ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ m)‖ = 1) :
    ε ≤ polytopeSlack A c b.ofLp j := by
  let v : EuclideanSpace ℝ m := WithLp.toLp 2 (A.col j)
  have hv : b + ε • v ∈ Metric.closedBall b ε := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hε, show ‖v‖ = 1 from hunit, mul_one]
  have hj := (mem_analyticPolytope.mp (hball hv)) j
  have he (z : m → ℝ) : (Aᵀ *ᵥ z) j = A.col j ⬝ᵥ z := rfl
  rw [polytopeSlack] at hj ⊢
  rw [Pi.sub_apply, he] at hj ⊢
  change 0 ≤ c j - A.col j ⬝ᵥ (b.ofLp + ε • A.col j) at hj
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq,
    hunit, one_pow, mul_one] at hj
  linarith only [hj]

/-- The maximum log potential for unit-normal inequalities containing a
closed positive-radius ball is at least the number of inequalities times
the logarithm of its radius. -/
theorem analyticPotential_ge_card_mul_log_radius {A : Matrix m n ℝ} {c : n → ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.closedBall b ε ⊆ WithLp.ofLp ⁻¹' analyticPolytope A c)
    (hunit : ∀ j, ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ m)‖ = 1)
    {y : m → ℝ} (hy : IsDualAnalyticCenter A c y) :
    Fintype.card n * Real.log ε ≤ dualAnalyticPotential (polytopeSlack A c y) := by
  have hslack (j : n) : ε ≤ polytopeSlack A c b.ofLp j :=
    ball_radius_le_polytopeSlack hε.le hball j (hunit j)
  refine le_trans ?_ (hy.potential_le fun j ↦ hε.trans_le (hslack j))
  simpa only [dualAnalyticPotential, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ Real.log_le_log hε (hslack j))

variable [DecidableEq m]

omit [Fintype k] in
/-- Every initial cube inequality has a unit normal, as do the appended unit-normal cuts. -/
theorem cubeCutMatrix_norm_col (C : Matrix m k ℝ)
    (hunit : ∀ j, ‖(WithLp.toLp 2 (C.col j) : EuclideanSpace ℝ m)‖ = 1) (j : (m ⊕ m) ⊕ k) :
    ‖(WithLp.toLp 2 ((cubeCutMatrix C).col j) : EuclideanSpace ℝ m)‖ = 1 := by
  rcases j with (i | i) | j
  · change ‖(WithLp.toLp 2 ((1 : Matrix m m ℝ).col i) : EuclideanSpace ℝ m)‖ = 1
    have h : (1 : Matrix m m ℝ).col i = Pi.single i 1 := by
      ext j
      by_cases hji : j = i <;> simp [hji, Matrix.col, Pi.single]
    rw [h]
    change ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  · change ‖(WithLp.toLp 2 ((-(1 : Matrix m m ℝ)).col i) : EuclideanSpace ℝ m)‖ = 1
    have h : (-(1 : Matrix m m ℝ)).col i = Pi.single i (-1) := by
      ext j
      by_cases hji : j = i <;> simp [hji, Matrix.col, Pi.single]
    rw [h]
    change ‖EuclideanSpace.single i (-1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_neg, norm_one]
  · exact hunit j

/-- **Lemma 8.4** of [ye1997interior]. If the cube cut by `k` unit-normal
inequalities contains a closed ball of radius `ε`, the analytic-center
potential is at least $(2m+k)\log\epsilon$. -/
theorem lemma_8_4 (C : Matrix m k ℝ) (q : k → m → ℝ)
    (hunit : ∀ j, ‖(WithLp.toLp 2 (C.col j) : EuclideanSpace ℝ m)‖ = 1)
    {b : EuclideanSpace ℝ m} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.closedBall b ε ⊆
      WithLp.ofLp ⁻¹' analyticPolytope (cubeCutMatrix C) (cubeCutRightHandSide C q))
    {y : m → ℝ} (hy : IsDualAnalyticCenter (cubeCutMatrix C) (cubeCutRightHandSide C q) y) :
    (2 * (Fintype.card m : ℝ) + Fintype.card k) * Real.log ε ≤
      dualAnalyticPotential (polytopeSlack (cubeCutMatrix C) (cubeCutRightHandSide C q) y) := by
  convert analyticPotential_ge_card_mul_log_radius hε hball (cubeCutMatrix_norm_col C hunit) hy
    using 1
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

end Ye
