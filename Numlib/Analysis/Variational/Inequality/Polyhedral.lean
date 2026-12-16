/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Multipliers for polyhedral variational inequalities

When the constraint set of a variational inequality is defined by finitely many linear
inequalities and equalities, a solution is equivalent to a feasible point with multipliers
satisfying stationarity and complementary slackness.

## Main results

* `isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers` characterizes a
  solution by the stationarity and complementary slackness equations.
-/

open ConvexAnalysis

/-- Let $E$ be a finite-dimensional real inner product space and $F : E \to E$. Let
$K$ be the set of $y \in E$ with $\langle y,a_i\rangle\le\alpha_i$ and
$\langle y,c_j\rangle=\gamma_j$ for every $i$ and $j$, where $a_i,c_j\in E$ and
$\alpha_i,\gamma_j\in\mathbb{R}$ are indexed by finite sets. Then $x$ solves
the variational inequality on $K$ for $F$ if and only if $x\in K$ and there exist real multipliers
$\lambda_i,\mu_j$ with
$$0=F(x)+\sum_j\mu_j c_j+\sum_i\lambda_i a_i,\qquad
  \lambda_i\ge 0,\qquad \lambda_i(\alpha_i-\langle x,a_i\rangle)=0\quad\text{for all }i.$$

The proof writes the variational inequality as membership of $-F(x)$ in the normal cone at $x$
and uses `ConvexAnalysis.mem_normalCone_linearConstraints_iff`. -/
theorem isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {F : E → E} {x : E}
    (a : ι → E) (α : ι → ℝ) (c : κ → E) (γ : κ → ℝ) :
    IsVariationalInequalitySolution F 0 0
      {y | (∀ i, inner ℝ y (a i) ≤ α i) ∧ (∀ j, inner ℝ y (c j) = γ j)} x ↔
      (∀ i, inner ℝ x (a i) ≤ α i) ∧ (∀ j, inner ℝ x (c j) = γ j) ∧
        ∃ (l : ι → ℝ) (μ : κ → ℝ), (∀ i, 0 ≤ l i) ∧
          (0 = F x + (∑ j, μ j • c j) + ∑ i, l i • a i) ∧
          ∀ i, l i * (α i - inner ℝ x (a i)) = 0 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have : IsCompatiblePairing (innerₗ E).flip := by
    rw [flip_innerₗ]
    infer_instance
  rw [isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone, Set.mem_ofPred_eq,
    ← and_assoc]
  refine and_congr_right fun ⟨hx, hx'⟩ => ?_
  have hnormal := mem_normalCone_linearConstraints_iff (B := innerₗ E) (v := -F x)
    (a := a) (α := α) (c := c) (γ := γ) hx hx'
  simp only [innerₗ_apply_apply] at hnormal
  rw [hnormal]
  refine exists_congr fun l => exists_congr fun μ => and_congr_right fun _ => and_congr_left
    fun _ => ?_
  rw [add_assoc, eq_comm (a := (0 : E)), ← neg_eq_iff_add_eq_zero, eq_comm]
