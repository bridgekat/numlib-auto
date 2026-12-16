/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import Numlib.Analysis.SpecialFunctions.Trigonometric.ArcsinSeries
import Numlib.LinearAlgebra.Matrix.Decomposition.Cholesky

/-!
# Ye, Section 9.5.2: The positive semidefinite arcsine remainder

Schur powers and the positive coefficients of the real arcsine series
give positivity in the open unit interval. Scaling to the open interval
and taking a limit includes entries equal to $1$ or $-1$.
-/

namespace Ye

open Filter Matrix Set
open scoped BigOperators Topology

/-- **§9.5.2** of [ye1997interior]. The entrywise matrix function $f[X]$ has
entries $f(X_{ij})$. -/
def entrywiseMatrix {m n α β : Type*} (f : α → β) (X : Matrix m n α) : Matrix m n β :=
  X.map f

/-- The entry $(i,j)$ of $f[X]$ is $f(X_{ij})$. -/
@[simp]
theorem entrywiseMatrix_apply {m n α β : Type*} (f : α → β) (X : Matrix m n α) (i : m) (j : n) :
    entrywiseMatrix f X i j = f (X i j) :=
  rfl

variable {n : Type*}

private theorem posSemidef_entrywise_pow {X : Matrix n n ℝ} (hX : X.PosSemidef) (k : ℕ) :
    (entrywiseMatrix (fun t ↦ t ^ (k + 1)) X).PosSemidef := by
  induction k with
  | zero =>
    convert hX using 1
    ext i j
    simp
  | succ k hk =>
    convert hk.hadamard hX using 1
    ext i j
    simp [pow_succ]

private theorem posSemidef_arcsin_sub_of_abs_lt_one {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (hentry : ∀ i j, |X i j| < 1) :
    (entrywiseMatrix Real.arcsin X - X).PosSemidef := by
  let W (k : ℕ) := Real.arcsinTaylorCoeff (k + 1) •
    entrywiseMatrix (fun t ↦ t ^ (2 * (k + 1) + 1)) X
  have hW (k : ℕ) : (W k).PosSemidef :=
    (posSemidef_entrywise_pow hX _).smul (Real.arcsinTaylorCoeff_nonneg _)
  have hsum : HasSum W (entrywiseMatrix Real.arcsin X - X) := by
    change Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, W k) atTop
      (𝓝 (entrywiseMatrix Real.arcsin X - X))
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hs := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_arcsinTaylor (hentry i j))
    simp only [Finset.sum_range_one, Real.arcsinTaylorCoeff_zero, mul_zero, zero_add,
      pow_one, one_mul] at hs
    change Tendsto (fun s : Finset ℕ ↦ (∑ k ∈ s, W k) i j) atTop
      (𝓝 ((entrywiseMatrix Real.arcsin X - X) i j))
    simp only [W, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      entrywiseMatrix_apply]
    exact hs
  exact posSemidef_is_closed.mem_of_tendsto hsum <|
    Eventually.of_forall fun s ↦ posSemidef_sum s fun k _ ↦ hW k

/-- **Lemma 9.31** of [ye1997interior]. If $X$ is positive semidefinite and
$X_{ii} \le 1$ for every $i$, then $\arcsin[X] - X$ is positive semidefinite. -/
theorem lemma_9_31 {X : Matrix n n ℝ} (hX : X.PosSemidef) (hdiag : ∀ i, X i i ≤ 1) :
    (entrywiseMatrix Real.arcsin X - X).PosSemidef := by
  have hentry (i j : n) : |X i j| ≤ 1 := by
    have hbound := hX.norm_apply_le_max_re_diag i j
    rw [Real.norm_eq_abs] at hbound
    exact hbound.trans (max_le (hdiag i) (hdiag j))
  let F (t : ℝ) := entrywiseMatrix Real.arcsin (t • X) - t • X
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun t : ℝ ↦ Real.arcsin (t * X i j) - t * X i j)
    fun_prop
  have hclosed : IsClosed {t | (F t).PosSemidef} := posSemidef_is_closed.preimage hF
  have hsub : Ioo (0 : ℝ) 1 ⊆ {t | (F t).PosSemidef} := by
    intro t ht
    refine posSemidef_arcsin_sub_of_abs_lt_one (hX.smul ht.1.le) fun i j ↦ ?_
    change |t * X i j| < 1
    rw [abs_mul, abs_of_pos ht.1]
    calc
      t * |X i j| ≤ t * 1 := mul_le_mul_of_nonneg_left (hentry i j) ht.1.le
      _ = t := mul_one t
      _ < 1 := ht.2
  have hone : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have h : (F 1).PosSemidef := closure_minimal hsub hclosed hone
  simpa only [F, one_smul] using h

end Ye
