import Mathlib.Algebra.Order.Star.Real
import Numlib.LinearAlgebra.Matrix.Decomposition.Cholesky
import Numlib.Optimization.Subproblem.TrustRegion

/-!
# Ye, §1.5: Basic computational procedures

The normal matrix admits the diagonal form of Cholesky factorization, with a
permutation in the semidefinite case. A Newton direction solves the linearized
equation, and the quadratic subproblem on the unit ball has the usual shifted
positive semidefinite optimality system.
-/

namespace Ye

open Matrix Set

/-- **§1.5.2** of [ye1997interior]. The normal matrix $AA^T$ admits an
$LDL^T$ factorization with nonnegative diagonal entries after a simultaneous
row and column permutation. The pivoted form allows rank-deficient input. -/
theorem exists_cholesky {n : ℕ} {m : Type*} [Fintype m] (A : Matrix (Fin n) m ℝ) :
    ∃ (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      L.IsUnitLowerTriangular ∧ (A * Aᵀ).submatrix σ σ = L * diagonal d * Lᵀ ∧ 0 ≤ d := by
  have hA : (A * Aᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose A
  obtain ⟨σ, L, d, hL, heq, hd, hzero⟩ := hA.exists_perm_ldl_rank
  refine ⟨σ, L, d, hL, ?_, fun i ↦ ?_⟩
  · simpa only [RCLike.ofReal_real_eq_id, id_eq, conjTranspose_eq_transpose_of_trivial] using heq
  · by_cases hi : (i : ℕ) < Matrix.rank (A * Aᵀ)
    · exact (hzero.1 i hi).le
    · rw [hzero.2 i (Nat.le_of_not_gt hi)]
      exact le_rfl

/-- **§1.5.3** of [ye1997interior]. The Newton step for residual $v$ and
nonsingular Jacobian $J$ is $-J^{-1}v$. -/
noncomputable def newtonStep {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) (v : n → ℝ) : n → ℝ :=
  -(J⁻¹ *ᵥ v)

/-- The Newton step is the unique solution of the linearized equation. -/
theorem eq_newtonStep_iff {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) (v d : n → ℝ) (hJ : IsUnit J.det) :
    d = newtonStep J v ↔ J *ᵥ d = -v := by
  constructor
  · rintro rfl
    rw [newtonStep, mulVec_neg, mulVec_mulVec, J.mul_nonsing_inv hJ, one_mulVec]
  · intro hd
    rw [← one_mulVec d, ← J.nonsing_inv_mul hJ, ← mulVec_mulVec, hd, mulVec_neg, newtonStep]

/-- **§1.5.5** of [ye1997interior], problem (BD). A feasible point minimizes
the quadratic on the unit ball exactly when it has a nonnegative multiplier
that solves the shifted system, makes the shifted operator positive
semidefinite, and satisfies complementary slackness. -/
theorem quadratic_ball_optimality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : E) (Q : E →L[ℝ] E) (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) {y : E} (hy : ‖y‖ ≤ 1) :
    IsMinOn (Subproblem.quadModel b Q) (Metric.closedBall 0 1) y ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ (Q + μ • (1 : E →L[ℝ] E)) y = -b ∧
        ((Q + μ • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsPositive ∧
        μ * (1 - ‖y‖ ^ 2) = 0 := by
  rw [Subproblem.isMinOn_closedBall_iff hQ one_pos hy]
  refine exists_congr fun μ ↦ ⟨?_, ?_⟩
  · intro h
    refine ⟨h.nonneg, h.shifted, h.isPositive, ?_⟩
    rcases mul_eq_zero.mp h.complementarity with hμ | hnorm
    · simp [hμ]
    · simp [sub_eq_zero.mp hnorm]
  · rintro ⟨hμ, hshift, hpos, hcomp⟩
    refine ⟨hμ, hshift, hpos, ?_⟩
    rcases mul_eq_zero.mp hcomp with hz | hnorm
    · simp [hz]
    · have hnorm' : ‖y‖ = 1 := by
        nlinarith [norm_nonneg y, sub_eq_zero.mp hnorm]
      simp [hnorm']

end Ye
