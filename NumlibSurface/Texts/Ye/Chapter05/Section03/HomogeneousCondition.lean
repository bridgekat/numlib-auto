/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.AffineSupportCorrection

/-!
# Ye, Section 5.3.2: A condition number for the termination of the homogeneous algorithm

Theorem 5.10 of [ye1997interior] bounds the iterations of the homogeneous algorithm with termination
by $O(\sqrt n(\log c(A, b, c) + \log n))$ for an unspecified condition number $c(A, b, c)$. This
module defines an explicit condition number from a strictly self-complementary solution, as the
inverse squared strict margin times the norm of the right inverse on the optimal face, and a
termination test that projects the iterate onto the predicted face and checks all equations. The
test succeeds within a square-root logarithmic number of iterations of this condition number.

## Main definitions

* `Ye.homogeneousAffineCorrectionCondition`: the condition number.
* `Ye.homogeneousAffineCorrectionTest`: the termination test at an iterate.

## Main results

* `Ye.homogeneousAffineCorrectionTest_sound`: an accepted point is a strictly self-complementary
  solution.
* `Ye.homogeneousAffineCorrectionTest_accepts`: the test succeeds within the iteration bound.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The condition is the product of the inverse squared strict margin and the
size of the right inverse on the optimal complementary face. -/
noncomputable def homogeneousAffineCorrectionCondition (P : LinearProgram m n)
    (z : HomogeneousSelfDualPoint m n) : ℝ :=
  2 * (1 + homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j}) /
    homogeneousTerminationSize z ^ 2

/-- The normalized strict margin is at most one, so the correction condition
is at least two. -/
theorem homogeneousAffineCorrectionCondition_ge_two {P : LinearProgram m n}
    {z : HomogeneousSelfDualPoint m n} (hz : IsHomogeneousTerminationSolution P z) :
    2 ≤ homogeneousAffineCorrectionCondition P z := by
  have hc : 0 ≤ homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j} :=
    homogeneousSupportCorrectionNorm_nonneg _ _
  have hx := hz.size_bounds
  unfold homogeneousAffineCorrectionCondition
  apply (le_div_iff₀ (sq_pos_of_pos hx.1)).2
  nlinarith only [hc, hx.1, hx.2.1, mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.1)]

private theorem homogeneousPredictorUniformStep_inv_le {N : ℕ} (hN : 1 ≤ N) :
    (predictorCorrectorUniformStep N)⁻¹ ≤ 2 * Real.sqrt N := by
  have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ : 0 ≤ (N : ℝ) := by positivity
  have hs : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hN₀]
    simpa using hNr
  have hs₂ : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hu : Real.sqrt (1 + 4 * Real.sqrt 2 * (N : ℝ)) ≤ 3 * Real.sqrt N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [Real.sq_sqrt hN₀, hNr,
      mul_le_mul_of_nonneg_right hs₂ hN₀]
  unfold predictorCorrectorUniformStep
  rw [inv_div]
  linarith only [hu, hs]

/-- A logarithmic iteration budget for the corrected homogeneous run. -/
noncomputable def homogeneousAffineCorrectionIterationBound (N : ℕ) (C : ℝ) : ℕ :=
  ⌈2 * Real.sqrt (N : ℝ) * (Real.log (4 / 3) + 2 * Real.log N + Real.log C)⌉₊

private theorem homogeneousAffineCorrection_budget [Nonempty n] {P : LinearProgram m n}
    {z : HomogeneousSelfDualPoint m n} (hz : IsHomogeneousTerminationSolution P z) :
    ⌈Real.log (1 / homogeneousSupportCorrectionTolerance P z (1 / 4)) /
      predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))⌉₊ ≤
      homogeneousAffineCorrectionIterationBound (Fintype.card (n ⊕ Unit))
        (homogeneousAffineCorrectionCondition P z) := by
  let N := Fintype.card (n ⊕ Unit)
  let C := homogeneousAffineCorrectionCondition P z
  have hN : (0 : ℝ) < N := by dsimp only [N]; exact_mod_cast (Fintype.card_pos (α := n ⊕ Unit))
  have hN₁ : 1 ≤ N := Nat.one_le_of_lt Fintype.card_pos
  have hC : 2 ≤ C := homogeneousAffineCorrectionCondition_ge_two hz
  have hC₀ : 0 < C := by linarith
  have hsize := hz.size_bounds.1
  have he : 1 / homogeneousSupportCorrectionTolerance P z (1 / 4) =
      (4 / 3 : ℝ) * (N : ℝ) ^ 2 * C := by
    have hcard : (N : ℝ) = (Fintype.card n : ℝ) + 1 := by simp [N, Fintype.card_sum]
    have hnorm : 0 ≤ homogeneousSupportCorrectionNorm P
        {j | 0 < homogeneousTerminationPrimal z j} :=
      homogeneousSupportCorrectionNorm_nonneg _ _
    have hs : 0 < 1 + homogeneousSupportCorrectionNorm P
        {j | 0 < homogeneousTerminationPrimal z j} := by linarith
    rw [hcard]
    unfold homogeneousSupportCorrectionTolerance C homogeneousAffineCorrectionCondition
    field_simp [hsize.ne', hs.ne']
    ring
  have hlog : Real.log (1 / homogeneousSupportCorrectionTolerance P z (1 / 4)) =
      Real.log (4 / 3) + 2 * Real.log N + Real.log C := by
    rw [he, Real.log_mul (by positivity) hC₀.ne',
      Real.log_mul (by norm_num) (pow_ne_zero _ hN.ne'), Real.log_pow]
    norm_num
  have hlog₀ : 0 ≤ Real.log (4 / 3) + 2 * Real.log N + Real.log C :=
    add_nonneg (add_nonneg (Real.log_nonneg (by norm_num))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN₁))))
      (Real.log_nonneg (by linarith))
  unfold homogeneousAffineCorrectionIterationBound
  apply Nat.ceil_mono
  rw [hlog, div_eq_mul_inv, mul_comm (Real.log (4 / 3) + 2 * Real.log N + Real.log C)]
  exact mul_le_mul_of_nonneg_right (homogeneousPredictorUniformStep_inv_le hN₁) hlog₀

/-- At any iterate, accept an affine correction only after testing strict
self-complementarity and all of the exact homogeneous equations. -/
noncomputable def homogeneousAffineCorrectionTest [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (k : ℕ) : Option (HomogeneousSelfDualPoint m n) := by
  classical
  let a := (homogeneousFixedPredictorCorrectorRun P hA k).val
  exact (homogeneousSupportCorrection P (homogeneousSelfDualOffsets P 1 0 1)
    (homogeneousTerminationPartition a) a).filter
      (fun q ↦ decide (IsHomogeneousTerminationSolution P q))

/-- Every accepted correction satisfies the exact termination conditions. -/
theorem homogeneousAffineCorrectionTest_sound [Nonempty n] {P : LinearProgram m n}
    {hA : LinearIndependent ℝ P.A} {k : ℕ} {q : HomogeneousSelfDualPoint m n}
    (h : homogeneousAffineCorrectionTest P hA k = some q) :
    IsHomogeneousTerminationSolution P q := by
  classical
  unfold homogeneousAffineCorrectionTest at h
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp h).2

/-- The simultaneous affine version of the homogeneous algorithm accepts
within an explicit square-root iteration bound involving only a strict
point and the conditioning of the optimal face. -/
theorem homogeneousAffineCorrectionTest_accepts [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {z : HomogeneousSelfDualPoint m n}
    (hz : IsHomogeneousTerminationSolution P z) :
    ∃ k ≤ homogeneousAffineCorrectionIterationBound (Fintype.card (n ⊕ Unit))
        (homogeneousAffineCorrectionCondition P z),
      ∃ q, homogeneousAffineCorrectionTest P hA k = some q := by
  obtain ⟨k, hk, q, hc, hq⟩ := homogeneousFixedPredictorCorrectorRun_exact P hA hz
  refine ⟨k, hk.trans (homogeneousAffineCorrection_budget hz), q, ?_⟩
  simp [homogeneousAffineCorrectionTest, hc, hq]

/-- With the usual constant start, at least one data-dependent strict point
defines a finite condition and therefore a finite acceptance budget. -/
theorem homogeneousAffineCorrectionTest_finite [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) :
    ∃ z, IsHomogeneousTerminationSolution P z ∧
      ∃ k ≤ homogeneousAffineCorrectionIterationBound (Fintype.card (n ⊕ Unit))
          (homogeneousAffineCorrectionCondition P z),
        ∃ q, homogeneousAffineCorrectionTest P hA k = some q := by
  obtain ⟨z, hz, hθ, hp, hτ⟩ := exists_homogeneousSelfDual_strictlySelfComplementary P 1 0 1
    (fun _ ↦ by simp) (fun _ ↦ by simp)
  have h : IsHomogeneousTerminationSolution P z := ⟨hz, hθ, by
    rintro (j | j)
    · exact hp j
    · exact hτ⟩
  exact ⟨z, h, homogeneousAffineCorrectionTest_accepts P hA h⟩

end Ye
