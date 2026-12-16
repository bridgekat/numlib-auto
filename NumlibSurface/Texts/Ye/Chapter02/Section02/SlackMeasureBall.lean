/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Lp.PiLp
import NumlibSurface.Texts.Ye.Chapter02.Section02.SlackMeasure

/-!
# Ye, Section 2.2.2: Analytic measure of a feasible ball

A Euclidean ball of radius $r$ inside a polytope with normalized columns
implies a slack of at least $r$ at its center in every inequality.
This is §2.2.2 of [ye1997interior].
-/

namespace Ye

open Matrix Metric Set
open scoped ENNReal

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **§2.2.2** of [ye1997interior]. For normalized constraint columns, a feasible
Euclidean ball of radius $r$ yields analytic measure at least $r^n$. -/
theorem analyticPolytopeMeasure_pow_le_of_closedBall {A : Matrix m n ℝ} {c : n → ℝ}
    {y : m → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ j, ‖(WithLp.toLp 2 (Aᵀ j) : EuclideanSpace ℝ m)‖ = 1)
    (hball : (fun v : EuclideanSpace ℝ m ↦ WithLp.ofLp v) '' closedBall (WithLp.toLp 2 y) r ⊆
      analyticPolytope A c) :
    ENNReal.ofReal (r ^ Fintype.card n) ≤ analyticPolytopeMeasure A c := by
  apply analyticPolytopeMeasure_pow_le (y := y) hr
  intro j
  let z : m → ℝ := y + r • Aᵀ j
  have hz : (WithLp.toLp 2 z : EuclideanSpace ℝ m) ∈ closedBall (WithLp.toLp 2 y) r := by
    rw [mem_closedBall, dist_eq_norm]
    have hd : (WithLp.toLp 2 z : EuclideanSpace ℝ m) - WithLp.toLp 2 y =
        r • (WithLp.toLp 2 (Aᵀ j) : EuclideanSpace ℝ m) := by
      change WithLp.toLp 2 (z - y) = WithLp.toLp 2 (r • Aᵀ j)
      congr 1
      dsimp only [z]
      abel
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hA j, mul_one]
  have hzfeas : z ∈ analyticPolytope A c := hball ⟨WithLp.toLp 2 z, hz, rfl⟩
  have h := mem_analyticPolytope.mp hzfeas j
  have hval : (Aᵀ *ᵥ z) j = (Aᵀ *ᵥ y) j + r := by
    simp only [z, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (Aᵀ *ᵥ y) j + r * (Aᵀ j ⬝ᵥ Aᵀ j) = _
    rw [dotProduct_self_eq_norm_sq, hA j, one_pow, mul_one]
  change 0 ≤ c j - (Aᵀ *ᵥ z) j at h
  rw [hval] at h
  change r ≤ c j - (Aᵀ *ᵥ y) j
  linarith only [h]

end Ye
