/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.VerticalQ1Jacobi
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.VerticalJacobiAlgebra

/-!
# Elman, Silvester and Wathen, Chapter 7: Spectral bounds for the vertical line-Jacobi method

This module accompanies Chapter 7 of [elman2014finite]. The squared modulus of an exact line Jacobi
eigenvalue.
-/

open Matrix
open scoped Matrix ENNReal

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

/-- The squared modulus of an exact line Jacobi eigenvalue. -/
theorem verticalQ1JacobiEigenvalue_sq_norm {n : ℕ} (p : ℝ) (j m : Fin n) :
    let c := dirichletModeCosine n j
    let d := dirichletModeCosine n m
    ‖verticalQ1JacobiEigenvalue p j m‖ ^ 2 =
      |verticalJacobiRadicand p c| * d ^ 2 / (4 - c) ^ 2 := by
  intro c d
  let r := verticalJacobiRadicand p c
  let s := realComplexSquareRoot r
  have hc : c ≤ 1 := Real.cos_le_one _
  have hden : 0 < 4 - c := by linarith
  have hden2 : 0 < 8 - 2 * c := by linarith
  have hs : ‖s‖ ^ 2 = |r| := by
    have h := congrArg norm (realComplexSquareRoot_sq r)
    rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs] at h
  change ‖(2 : ℂ) * s * (d : ℂ) / (((8 - 2 * c : ℝ) : ℂ))‖ ^ 2 = _
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num, Real.norm_eq_abs d,
    Real.norm_eq_abs (8 - 2 * c), abs_of_pos hden2, div_pow, mul_pow, mul_pow, hs, sq_abs]
  field_simp [hden.ne', hden2.ne']
  ring

private theorem verticalQ1JacobiEigenvalue_sq_norm_le {n : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (j m : Fin n) :
    ‖verticalQ1JacobiEigenvalue p j m‖ ^ 2 ≤ max (1 - p ^ 2) (1 / 5) := by
  let c := dirichletModeCosine n j
  let d := dirichletModeCosine n m
  have hc₀ : -1 ≤ c := Real.neg_one_le_cos _
  have hc₁ : c ≤ 1 := Real.cos_le_one _
  have hd₀ : -1 ≤ d := Real.neg_one_le_cos _
  have hd₁ : d ≤ 1 := Real.cos_le_one _
  have hd2 : d ^ 2 ≤ 1 := by
    have h := mul_nonneg (sub_nonneg.mpr hd₁) (show 0 ≤ 1 + d by linarith only [hd₀])
    nlinarith only [h]
  rw [verticalQ1JacobiEigenvalue_sq_norm]
  have h := mul_le_mul_of_nonneg_left hd2 (abs_nonneg (verticalJacobiRadicand p c))
  rw [mul_one] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg (4 - c))).trans ?_
  exact verticalQ1JacobiRadicand_bound hp hp₁ hc₀ hc₁

private theorem verticalQ1Jacobi_spectralRadius_le_root {n : ℕ} {p C : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hC : 0 ≤ C) (hbound : max (1 - p ^ 2) (1 / 5) ≤ C) :
    spectralRadius ℂ ((verticalQ1JacobiD n)⁻¹ * verticalQ1JacobiR n p) ≤
      ENNReal.ofReal (Real.sqrt C) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  obtain ⟨j, m, rfl⟩ := (verticalQ1JacobiEigenvalues n p z).mp hz
  have h := (verticalQ1JacobiEigenvalue_sq_norm_le hp hp₁ j m).trans hbound
  have hnorm : ‖verticalQ1JacobiEigenvalue p j m‖ ≤ Real.sqrt C := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hC]
  change ‖verticalQ1JacobiEigenvalue p j m‖ₑ ≤ _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- **Theorem 7.4** of [elman2014finite]. The block Jacobi spectral
radius for the vertical Q1 convection-diffusion stencil has the two
bounds stated in the book, with the same Péclet threshold. -/
theorem theorem_7_4 (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    let ρ := spectralRadius ℂ ((verticalQ1JacobiD n)⁻¹ * verticalQ1JacobiR n p)
    (p ≤ Real.sqrt (78 / 101) → ρ ≤ ENNReal.ofReal (Real.sqrt (1 - p ^ 2))) ∧
    (Real.sqrt (78 / 101) < p → ρ ≤ ENNReal.ofReal (Real.sqrt (23 * (3 - p ^ 2)) / 15)) := by
  have hp₂ : p ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (add_nonneg hp zero_le_one)]
  dsimp only
  constructor
  · intro h
    exact verticalQ1Jacobi_spectralRadius_le_root hp hp₁ (sub_nonneg.mpr hp₂)
      (verticalQ1JacobiRadicand_bound_low hp h)
  · intro h
    have ht : 0 ≤ 23 * (3 - p ^ 2) := by nlinarith only [hp₂]
    have h := verticalQ1Jacobi_spectralRadius_le_root (n := n) hp hp₁ (div_nonneg ht (by norm_num))
      (verticalQ1JacobiRadicand_bound_high hp hp₁ h.le)
    have h225 : Real.sqrt 225 = 15 := by
      rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [Real.sqrt_div ht, h225] using h

end
end ElmanSilvesterWathen.Chapter07
