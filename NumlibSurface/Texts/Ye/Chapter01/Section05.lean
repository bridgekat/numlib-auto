/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.LinearAlgebra.Matrix.Decomposition.Cholesky
import Numlib.LinearAlgebra.Matrix.LU.RectangularPivot
import Numlib.Optimization.Subproblem.TrustRegion

/-!
# Ye, Section 1.5: Basic computational procedures

The normal matrix admits the diagonal form of Cholesky factorization, with a
permutation in the semidefinite case. A Newton direction solves the linearized
equation, and the quadratic subproblem on the unit ball has the usual shifted
positive semidefinite optimality system.
This is §1.5 of [ye1997interior].

## Deviations from the source

* **§1.5.4, problem (BD)** (generalization). The case distinction is on $A^T\bar y$ instead of
  $\bar y$, which covers rank-deficient $A$. See `Ye.linear_dual_ball_minimizer`.
-/

namespace Ye

open Matrix Set
open scoped InnerProductSpace

/-- **§1.5.1** of [ye1997interior]. A Gaussian elimination step at a nonzero
entry $(p,q)$ produces the Schur complement and reduced right-hand side.
The text writes the step with the pivot in position $(1,1)$. -/
noncomputable def gaussianPivot {m n : Type*} (A : Matrix m n ℝ) (b : m → ℝ) (p : m) (q : n) :
    Matrix {i : m // i ≠ p} {j : n // j ≠ q} ℝ × ({i : m // i ≠ p} → ℝ) :=
  (A.pivotComplement p q, A.pivotRhs b p q)

/-- **§1.5.1** of [ye1997interior]. The pivot equation and the reduced system
are equivalent to the original linear system. -/
theorem gaussianPivot_equivalent {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (p : m) (q : n)
    (hp : A p q ≠ 0) :
    A *ᵥ x = b ↔
      (A *ᵥ x) p = b p ∧
        (gaussianPivot A b p q).1 *ᵥ (fun j : {j : n // j ≠ q} ↦ x j) =
          (gaussianPivot A b p q).2 :=
  A.mulVec_eq_iff_pivotComplement b x p q hp

/-- **§1.5.1** of [ye1997interior]. Back-substitution at a nonzero pivot uniquely
extends a reduced solution to a solution of the original system. -/
theorem gaussianPivot_backSubstitution {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (p : m) (q : n) (hp : A p q ≠ 0)
    (z : {j : n // j ≠ q} → ℝ) (hz : (gaussianPivot A b p q).1 *ᵥ z = (gaussianPivot A b p q).2) :
    ∃! x : n → ℝ, A *ᵥ x = b ∧ ∀ j : {j : n // j ≠ q}, x j = z j :=
  A.existsUnique_mulVec_eq_of_pivotComplement b p q hp z hz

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

section LinearBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem normalized_neg_norm (u : E) (hu : u ≠ 0) :
    ‖(-‖u‖⁻¹ : ℝ) • u‖ = 1 := by
  have hp := norm_pos_iff.mpr hu
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']

private theorem inner_normalized_neg (u : E) (hu : u ≠ 0) :
    ⟪u, (-‖u‖⁻¹ : ℝ) • u⟫_ℝ = -‖u‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul, sq,
    ← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne', one_mul]

private theorem neg_norm_le_inner (u x : E) (hx : ‖x‖ ≤ 1) :
    -‖u‖ ≤ ⟪u, x⟫_ℝ := by
  have h := (abs_le.mp (abs_real_inner_le_norm u x)).1
  linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg u)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **§1.5.4** of [ye1997interior], problem (BP). The normal equation for projecting
the cost off the row space is always solvable. A nonzero residual gives the unique
minimizer after negation and normalization. A zero residual makes the cost constant. -/
theorem linear_ball_minimizer (A : E →ₗ[ℝ] F) (c : E) :
    ∃ y, A (A.adjoint y) = A c ∧
      ∀ x ∈ {x | A x = 0 ∧ ‖x‖ ≤ 1},
        IsMinOn (fun z ↦ ⟪c, z⟫_ℝ) {z | A z = 0 ∧ ‖z‖ ≤ 1} x ↔
          c - A.adjoint y = 0 ∨ x = (-‖c - A.adjoint y‖⁻¹ : ℝ) • (c - A.adjoint y) := by
  have hmem : A c ∈ (A ∘ₗ A.adjoint).range := by
    rw [A.range_self_comp_adjoint]
    exact ⟨c, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  change A (A.adjoint y) = A c at hy
  refine ⟨y, hy, fun x hx ↦ ?_⟩
  let u := c - A.adjoint y
  change (A x = 0 ∧ ‖x‖ ≤ 1) at hx
  change IsMinOn _ _ x ↔ u = 0 ∨ x = (-‖u‖⁻¹ : ℝ) • u
  have hcost (z : E) (hz : A z = 0) : ⟪u, z⟫_ℝ = ⟪c, z⟫_ℝ := by
    simp [u, inner_sub_left, A.adjoint_inner_left, hz]
  by_cases hu : u = 0
  · simp only [hu, true_or, iff_true]
    intro z hz
    change ⟪c, x⟫_ℝ ≤ ⟪c, z⟫_ℝ
    rw [← hcost x hx.1, ← hcost z hz.1, hu]
    simp
  let w := (-‖u‖⁻¹ : ℝ) • u
  have hwA : A w = 0 := by simp [w, u, hy]
  have hwNorm : ‖w‖ = 1 := normalized_neg_norm u hu
  have hwCost : ⟪u, w⟫_ℝ = -‖u‖ := inner_normalized_neg u hu
  simp only [hu, false_or]
  constructor
  · intro h
    have hle := isMinOn_iff.mp h w ⟨hwA, hwNorm.le⟩
    change ⟪c, x⟫_ℝ ≤ ⟪c, w⟫_ℝ at hle
    rw [← hcost x hx.1, ← hcost w hwA, hwCost] at hle
    have heq := le_antisymm hle (neg_norm_le_inner u x hx.2)
    have hn : ‖x‖ = 1 := by
      have hbound := abs_real_inner_le_norm u x
      rw [heq, abs_neg, abs_of_nonneg (norm_nonneg u)] at hbound
      have hmul : ‖u‖ * 1 ≤ ‖u‖ * ‖x‖ := by simpa only [mul_one] using hbound
      exact le_antisymm hx.2 (le_of_mul_le_mul_left hmul (norm_pos_iff.mpr hu))
    have hinner : ⟪w, x⟫_ℝ = 1 := by
      rw [show w = (-‖u‖⁻¹ : ℝ) • u from rfl, real_inner_smul_left, heq,
        neg_mul_neg, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne']
    exact ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hwNorm hn).mp hinner).symm
  · intro heq z hz
    change ⟪c, x⟫_ℝ ≤ ⟪c, z⟫_ℝ
    rw [← hcost x hx.1, ← hcost z hz.1, show x = w from heq, hwCost]
    exact neg_norm_le_inner u z hz.2

/-- **§1.5.4** of [ye1997interior], problem (BD). When the normal equation
$AA^*\bar y=b$ is solvable, its solution yields a normalized minimizer.
If $A^*\bar y=0$, then $b=0$ and every feasible point minimizes the cost.

**Generalization.** The source solves $AA^T\bar y = b$ and distinguishes the cases
$\bar y \neq 0$ and $\bar y = 0$, which presumes that $A$ has full row rank. The statement
assumes only that the normal equation is solvable and distinguishes the cases by $A^*\bar y$, so it
also applies to rank-deficient $A$. -/
theorem linear_dual_ball_minimizer (A : E →ₗ[ℝ] F) (b y : F)
    (hy : A (A.adjoint y) = b) :
    let S : Set F := {z | ‖A.adjoint z‖ ≤ 1}
    let w := (-‖A.adjoint y‖⁻¹ : ℝ) • y
    (w ∈ S ∧ IsMinOn (fun z ↦ ⟪b, z⟫_ℝ) S w) ∧
      (A.adjoint y = 0 → ∀ z ∈ S, IsMinOn (fun z' ↦ ⟪b, z'⟫_ℝ) S z) := by
  dsimp only
  let u := A.adjoint y
  have hcost (z : F) : ⟪b, z⟫_ℝ = ⟪u, A.adjoint z⟫_ℝ := by
    rw [← hy, A.adjoint_inner_right]
  by_cases hu : u = 0
  · have hb : b = 0 := by rw [← hy, show A.adjoint y = 0 from hu, map_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change ‖A.adjoint ((-‖u‖⁻¹ : ℝ) • y)‖ ≤ 1
      simp [hu]
    · intro z hz
      change ⟪b, (-‖u‖⁻¹ : ℝ) • y⟫_ℝ ≤ ⟪b, z⟫_ℝ
      simp [hb]
    · intro _ z hz z' hz'
      change ⟪b, z⟫_ℝ ≤ ⟪b, z'⟫_ℝ
      simp [hb]
  · have hw : A.adjoint ((-‖u‖⁻¹ : ℝ) • y) = (-‖u‖⁻¹ : ℝ) • u := map_smul _ _ _
    refine ⟨⟨?_, ?_⟩, fun h ↦ (hu h).elim⟩
    · change ‖A.adjoint ((-‖u‖⁻¹ : ℝ) • y)‖ ≤ 1
      rw [hw, normalized_neg_norm u hu]
    · intro z hz
      change ⟪b, (-‖u‖⁻¹ : ℝ) • y⟫_ℝ ≤ ⟪b, z⟫_ℝ
      rw [hcost, hcost, hw, inner_normalized_neg u hu]
      exact neg_norm_le_inner u (A.adjoint z) hz

end LinearBall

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
