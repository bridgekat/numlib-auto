/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section01

/-!
# Elman, Silvester and Wathen, Chapter 6: The CD2 benchmark in Example 6.1.2

The cubic and quadratic wall data come from the IFISS 3.6 source archive.

[IFISS 3.6 source distribution](https://www.cs.umd.edu/~elman/ifiss3.6/download.html) This material
accompanies Chapter 6 of [elman2014finite].
-/

open Polynomial Set

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

private def cd2WallPolynomial (k : ℕ) : ℝ[X] :=
  (C (-(1 / 2 : ℝ)) * (X - C 1)) ^ k

private theorem cd2WallPolynomial_degree (k : ℕ) : (cd2WallPolynomial k).natDegree = k := by
  rw [cd2WallPolynomial, Polynomial.natDegree_pow, natDegree_C_mul (by norm_num),
    natDegree_X_sub_C, mul_one]

private theorem cd2WallPolynomial_eval (k : ℕ) (y : ℝ) :
    (cd2WallPolynomial k).eval y = (1 - (1 + y) / 2) ^ k := by
  simp only [cd2WallPolynomial, eval_pow, eval_mul, eval_C, eval_sub, eval_X]
  congr 1
  ring

private theorem cd2WallPolynomial_antitone (k : ℕ) :
    AntitoneOn (cd2WallPolynomial k).eval (Icc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  change (cd2WallPolynomial k).eval y ≤ (cd2WallPolynomial k).eval x
  rw [cd2WallPolynomial_eval, cd2WallPolynomial_eval]
  apply pow_le_pow_left₀
  · linarith only [hy.2]
  · linarith only [hxy]

/-- The side polynomials for Example 6.1.2 (IFISS problem CD2).
They are the cubic and quadratic powers of $1-(1+y)/2$ recorded in
`convection/test_problems/ref_bc.m` of the IFISS 3.6 distribution. -/
def example_6_1_2_coefficients : Example612Profiles where
  left := cd2WallPolynomial 3
  right := cd2WallPolynomial 2
  left_degree := cd2WallPolynomial_degree 3
  right_degree := cd2WallPolynomial_degree 2
  left_bottom := by norm_num [cd2WallPolynomial_eval]
  right_bottom := by norm_num [cd2WallPolynomial_eval]
  left_top := by norm_num [cd2WallPolynomial_eval]
  right_top := by norm_num [cd2WallPolynomial_eval]
  left_decreasing := cd2WallPolynomial_antitone 3
  right_decreasing := cd2WallPolynomial_antitone 2

/-- Example 6.1.2 using the IFISS side data and the textbook's homogeneous
natural condition at the outflow. -/
def example_6_1_2_ifiss : ReferenceSquareProblem :=
  example_6_1_2 example_6_1_2_coefficients

/-- The two physical wall profiles as functions of their vertical coordinate. -/
theorem example_6_1_2_ifiss_boundary (y : ℝ) :
    example_6_1_2_coefficients.left.eval y = (1 - (1 + y) / 2) ^ 3 ∧
      example_6_1_2_coefficients.right.eval y = (1 - (1 + y) / 2) ^ 2 :=
  ⟨cd2WallPolynomial_eval 3 y, cd2WallPolynomial_eval 2 y⟩


end
end ElmanSilvesterWathen.Chapter06
