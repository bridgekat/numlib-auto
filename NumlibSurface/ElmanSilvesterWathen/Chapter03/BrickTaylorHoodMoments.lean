/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.ComputeDegree
import Numlib.Approximation.CompositeQuadrature

/-! # Exact interval moments for unit-brick Taylor–Hood divergence rows -/

namespace ElmanSilvesterWathen.Chapter03

open MeasureTheory Matrix Polynomial Set
open scoped Matrix Interval

noncomputable section

/-- The affine pressure nodal polynomials on the physical unit interval. -/
def stokesUnitP1Polynomial : Fin 2 → Polynomial ℝ := ![1 - X, X]

/-- The quadratic velocity nodal polynomials at zero, one half, and one. -/
def stokesUnitP2Polynomial : Fin 3 → Polynomial ℝ :=
  ![2 * X ^ 2 - 3 * X + 1, 4 * X - 4 * X ^ 2, 2 * X ^ 2 - X]

/-- The sixfold affine-pressure and quadratic-velocity interval mass matrix. -/
def stokesUnitP2P1Mass : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 2, 2; 0, 1]

/-- The sixfold interval derivative matrix, with the derivative acting on velocity. -/
def stokesUnitP2P1Derivative : Matrix (Fin 3) (Fin 2) ℝ := !![-5, -1; 4, -4; 1, 5]

private theorem stokesUnitP1Polynomial_degree (j : Fin 2) :
    (stokesUnitP1Polynomial j).natDegree ≤ 1 := by
  fin_cases j
  · change (1 - X : Polynomial ℝ).natDegree ≤ 1
    exact natDegree_sub_le_of_le (m := 1) (n := 1) (by simp) (by simp)
  · change (X : Polynomial ℝ).natDegree ≤ 1
    simp

private theorem stokesUnitP2Polynomial_degree (i : Fin 3) :
    (stokesUnitP2Polynomial i).natDegree ≤ 2 := by
  fin_cases i
  · change (2 * X ^ 2 - 3 * X + 1 : Polynomial ℝ).natDegree ≤ 2
    refine natDegree_add_le_of_degree_le (natDegree_sub_le_of_le (m := 2) (n := 2) ?_ ?_) ?_ <;>
      compute_degree <;> decide
  · change (4 * X - 4 * X ^ 2 : Polynomial ℝ).natDegree ≤ 2
    apply natDegree_sub_le_of_le (m := 2) (n := 2) <;> compute_degree
    omega
  · change (2 * X ^ 2 - X : Polynomial ℝ).natDegree ≤ 2
    apply natDegree_sub_le_of_le (m := 2) (n := 2) <;> compute_degree
    omega

private theorem stokesUnitIntegrateSimpson {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) :
    (∫ t in Ioo (0 : ℝ) 1, p.eval t) =
      (p.eval 0 + 4 * p.eval (1 / 2) + p.eval 1) / 6 := by
  have h := Quadrature.integral_eq_simpson_of_natDegree_le (by norm_num : (0 : ℝ) ≤ 1) hp
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h
  rw [h]
  simp only [sub_zero, zero_add]
  ring

/-- Exact integration of each physical quadratic shape against each affine pressure. -/
theorem stokesUnitP2P1Mass_integral (i : Fin 3) (j : Fin 2) :
    (∫ t in Ioo (0 : ℝ) 1, (stokesUnitP2Polynomial i).eval t * (stokesUnitP1Polynomial j).eval t) =
      stokesUnitP2P1Mass i j / 6 := by
  have hd := natDegree_mul_le_of_le (stokesUnitP2Polynomial_degree i)
    (stokesUnitP1Polynomial_degree j)
  simp_rw [← eval_mul]
  rw [stokesUnitIntegrateSimpson hd]
  fin_cases i <;> fin_cases j <;>
    norm_num [stokesUnitP2Polynomial, stokesUnitP1Polynomial, stokesUnitP2P1Mass]

/-- Exact integration of the derivative of a physical quadratic velocity shape
against each affine pressure. -/
theorem stokesUnitP2P1Derivative_integral (i : Fin 3) (j : Fin 2) :
    (∫ t in Ioo (0 : ℝ) 1,
      (stokesUnitP2Polynomial i).derivative.eval t * (stokesUnitP1Polynomial j).eval t) =
      stokesUnitP2P1Derivative i j / 6 := by
  have hd : (stokesUnitP2Polynomial i).derivative.natDegree ≤ 1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (stokesUnitP2Polynomial_degree i) 1)
  have hp := natDegree_mul_le_of_le hd (stokesUnitP1Polynomial_degree j)
  simp_rw [← eval_mul]
  rw [stokesUnitIntegrateSimpson (hp.trans (by decide))]
  fin_cases i <;> fin_cases j <;>
    norm_num [stokesUnitP2Polynomial, stokesUnitP1Polynomial, stokesUnitP2P1Derivative,
      derivative_sub, derivative_add, derivative_mul, derivative_pow]

end
end ElmanSilvesterWathen.Chapter03
