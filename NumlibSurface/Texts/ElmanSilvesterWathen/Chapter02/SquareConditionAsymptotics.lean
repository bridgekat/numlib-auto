/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section05
import Mathlib.Analysis.Calculus.Taylor

/-!
# Elman, Silvester and Wathen, Chapter 2: The condition number of the square Poisson stencil

The finite-grid extrema of the square Dirichlet $Q_1$ stencil give the exact Euclidean condition
number. Expanding their ratio with a bounded cosine Taylor remainder gives (1.125) of
[elman2014finite], including the constant term $-1/6$. The identification with the Gram matrix of a
physical conforming Sobolev nodal basis remains open.
-/

namespace ElmanSilvesterWathen.Chapter02

open Asymptotics Filter Matrix Set
open scoped Topology Kronecker Matrix

private theorem cos_quartic_remainder {x : ℝ} (hx : 0 < x) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have hd (k : ℕ) : iteratedDerivWithin k Real.cos (Icc 0 x) 0 =
      iteratedDeriv k Real.cos 0 :=
    Real.iteratedDerivWithin_cos_Icc _ hx ⟨le_rfl, hx.le⟩
  have hd₁ : iteratedDeriv 1 Real.cos = -Real.sin := by
    funext y
    simp [Pi.neg_apply]
  have hd₂ : iteratedDeriv 2 Real.cos = -Real.cos := by
    simp
  have hd₃ : iteratedDeriv 3 Real.cos = Real.sin := by
    funext y
    simp [Pi.neg_apply]
  have hd₄ : iteratedDeriv 4 Real.cos = Real.cos := by
    simp
  have hd₅ : iteratedDeriv 5 Real.cos = -Real.sin := by
    funext y
    have h := congrFun (Real.iteratedDeriv_odd_cos 2) y
    norm_num [Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Pi.neg_apply] at h ⊢
  have he : taylorWithinEval Real.cos 5 (Icc 0 x) 0 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hd, hd₁, hd₂, hd₃, hd₄, hd₅]
    ring
  obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 5) (x := x) (x₀ := (0 : ℝ)) hx.ne Real.contDiff_cos.contDiffOn
  rw [uIcc_of_le hx.le, he] at hy
  rw [hy, abs_div, abs_mul, abs_pow]
  have hb := mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_cos_le_one 6 y)
    (pow_nonneg hx.le 6)
  norm_num [abs_of_pos hx] at *
  linarith only [hb]

private noncomputable def squareStencilExtremalRatio (x : ℝ) : ℝ :=
  let a := Real.cos x
  ((8 + 4 * a ^ 2) / 3) / ((8 - 4 * a - 4 * a ^ 2) / 3)

private theorem one_sub_cos_bounds {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x ^ 2 / 3 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 := by
  have h := abs_le.mp (cos_quartic_remainder hx)
  have h₄ : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx₁ (by decide)
  have h₆ : x ^ 6 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx₁ (by decide)
  constructor
  · nlinarith only [h.2, h₄, h₆, sq_nonneg x]
  · nlinarith only [h.1, h₆, pow_nonneg hx.le 4, sq_nonneg x]

private theorem inv_one_sub_cos_remainder {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    |(1 - Real.cos x)⁻¹ - (2 / x ^ 2 + 1 / 6)| ≤ x ^ 2 := by
  let r := 1 - Real.cos x
  let p := x ^ 2 / 2 - x ^ 4 / 24
  have hTaylor : |r - p| ≤ x ^ 6 / 720 := by
    rw [show r - p = -(Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)) by
      dsimp [r, p]; ring, abs_neg]
    exact cos_quartic_remainder hx
  have hlow : x ^ 2 / 3 ≤ r := (one_sub_cos_bounds hx hx₁).1
  have hr : 0 < r := (by positivity : 0 < x ^ 2 / 3).trans_le hlow
  have hs : 0 ≤ 2 + x ^ 2 / 6 := by positivity
  have hu : 2 + x ^ 2 / 6 ≤ 3 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx₁)]
  have he : r⁻¹ - (2 / x ^ 2 + 1 / 6) =
      (x ^ 6 / 144 - (2 + x ^ 2 / 6) * (r - p)) / (r * x ^ 2) := by
    dsimp only [p]
    field_simp [hr.ne', hx.ne']
    ring
  rw [he, abs_div, abs_of_pos (mul_pos hr (sq_pos_of_pos hx)), div_le_iff₀ (by positivity)]
  calc
    _ ≤ |x ^ 6 / 144| + |(2 + x ^ 2 / 6) * (r - p)| := abs_sub _ _
    _ ≤ x ^ 6 / 144 + 3 * (x ^ 6 / 720) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 6 / 144), abs_mul, abs_of_nonneg hs]
      exact add_le_add (le_refl _) (mul_le_mul hu hTaylor (abs_nonneg _) (by norm_num))
    _ ≤ x ^ 6 / 3 := by linarith [pow_nonneg hx.le 6]
    _ ≤ x ^ 2 * (r * x ^ 2) := by
      have hh := mul_le_mul_of_nonneg_right hlow (pow_nonneg hx.le 4)
      convert hh using 1 <;> ring

private theorem squareStencilExtremalRatio_remainder {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    |squareStencilExtremalRatio x - (2 / x ^ 2 - 1 / 6)| ≤ 2 * x ^ 2 := by
  let r := 1 - Real.cos x
  obtain ⟨hlow, hu⟩ : x ^ 2 / 3 ≤ r ∧ r ≤ x ^ 2 := one_sub_cos_bounds hx hx₁
  have hr : 0 < r := (by positivity : 0 < x ^ 2 / 3).trans_le hlow
  have hd : 2 ≤ 3 - r := by
    have h := hu.trans (pow_le_one₀ hx.le hx₁)
    linarith
  have hden : 0 < 3 * (3 - r) := by linarith
  have he : squareStencilExtremalRatio x = r⁻¹ - 1 / 3 + 2 * r / (3 * (3 - r)) := by
    have ha : Real.cos x = 1 - r := by dsimp [r]; ring
    dsimp only [squareStencilExtremalRatio]
    rw [ha]
    have hh : (8 - 4 * (1 - r) - 4 * (1 - r) ^ 2) / 3 = 4 * r * (3 - r) / 3 := by ring
    rw [hh]
    field_simp [hr.ne', (show 3 - r ≠ 0 by linarith)]
    ring
  rw [he, show r⁻¹ - 1 / 3 + 2 * r / (3 * (3 - r)) - (2 / x ^ 2 - 1 / 6) =
      (r⁻¹ - (2 / x ^ 2 + 1 / 6)) + 2 * r / (3 * (3 - r)) by ring]
  calc
    _ ≤ |r⁻¹ - (2 / x ^ 2 + 1 / 6)| + |2 * r / (3 * (3 - r))| := abs_add_le _ _
    _ ≤ x ^ 2 + x ^ 2 := by
      refine add_le_add (inv_one_sub_cos_remainder hx hx₁) ?_
      rw [abs_of_nonneg (div_nonneg (by positivity) hden.le), div_le_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg x)]
    _ = _ := by ring

private theorem mulVecLin_hasEigenvalue_iff_matrixSpectrum
    {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue A.mulVecLin μ ↔ μ ∈ spectrum ℝ A := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  change μ ∈ spectrum ℝ A.toLin' ↔ μ ∈ spectrum ℝ A
  rw [Matrix.spectrum_toLin']

/-- The exact Euclidean condition number of the square Dirichlet stencil
is the ratio of the two attained extrema in §1.6 of [elman2014finite].
There are `n + 2` cells along each side. -/
theorem uniformSquareQ1_conditionNumber_eq (n : ℕ) :
    let a := Real.cos (Real.pi / ((n : ℝ) + 2))
    Chapter01.poissonMatrixConditionNumber (poissonSquareQ1Stencil (n + 1)) =
      ((8 + 4 * a ^ 2) / 3) / ((8 - 4 * a - 4 * a ^ 2) / 3) := by
  dsimp only
  let A := poissonSquareQ1Stencil (n + 1)
  let a := Real.cos (Real.pi / ((n : ℝ) + 2))
  let lower := (8 - 4 * a - 4 * a ^ 2) / 3
  let upper := (8 + 4 * a ^ 2) / 3
  have hA : A.PosDef := by
    have hT := posDef_symmTridiagonalToeplitz_neg_one_two (n + 1)
    have hM : (symmTridiagonalToeplitz (n + 1) (1 / 6 : ℝ) (2 / 3)).PosDef :=
      posDef_symmTridiagonalToeplitz _ (by norm_num)
    exact (hT.kronecker hM).add (hM.kronecker hT)
  have hExact := uniformSquareQ1Spectrum_extrema n
  dsimp only at hExact
  rw [poissonSquareQ1AssembledStiffness_eq] at hExact
  have he (μ : ℝ) : Module.End.HasEigenvalue A.mulVecLin μ ↔
      ∃ i, hA.1.eigenvalues i = μ := by
    rw [mulVecLin_hasEigenvalue_iff_matrixSpectrum, ← Matrix.hasEigenvalue_toEuclideanLin_iff]
    exact hA.1.hasEigenvalue_toEuclideanLin_iff μ
  have hb (i : Fin (n + 1) × Fin (n + 1)) : hA.1.eigenvalues i ∈ Icc lower upper :=
    hExact.2.2 _ ((he _).2 ⟨i, rfl⟩)
  obtain ⟨imin, hmin⟩ := (he lower).1 hExact.1
  obtain ⟨imax, hmax⟩ := (he upper).1 hExact.2.1
  have hSup : (⨆ i, hA.1.eigenvalues i) = upper :=
    le_antisymm (ciSup_le fun i => (hb i).2)
      (hmax ▸ le_ciSup ((Set.finite_range hA.1.eigenvalues).bddAbove) imax)
  have hInf : (⨅ i, hA.1.eigenvalues i) = lower :=
    le_antisymm (hmin ▸ ciInf_le ((Set.finite_range hA.1.eigenvalues).bddBelow) imin)
      (le_ciInf fun i => (hb i).1)
  change Chapter01.poissonMatrixConditionNumber A = upper / lower
  rw [Chapter01.poissonMatrixConditionNumber_eq_eigenvalues hA, hSup, hInf]

/-- A quantitative remainder for the stencil condition number on grids for
which the first sine angle is at most one radian. -/
theorem uniformSquareQ1_conditionNumber_error_le (n : ℕ)
    (hx : Real.pi / ((n : ℝ) + 2) ≤ 1) :
    let x := Real.pi / ((n : ℝ) + 2)
    |Chapter01.poissonMatrixConditionNumber (poissonSquareQ1Stencil (n + 1)) -
      (2 / x ^ 2 - 1 / 6)| ≤ 2 * x ^ 2 := by
  intro x
  rw [uniformSquareQ1_conditionNumber_eq]
  exact squareStencilExtremalRatio_remainder (by positivity) hx

/-- **Equation (1.125)** of [elman2014finite]. Along the square grids with
`n + 2` cells per axis and width `h = L / (n + 2)`, the condition number is
$2 L^2/(\pi^2 h^2) - 1/6 + O(h^2)$. -/
theorem uniformSquareQ1_conditionNumber_asymptotic {L : ℝ} (hL : 0 < L) :
    let h := fun n : ℕ => L / ((n : ℝ) + 2)
    (fun n => Chapter01.poissonMatrixConditionNumber (poissonSquareQ1Stencil (n + 1)) -
      (2 * L ^ 2 / (Real.pi ^ 2 * (h n) ^ 2) - 1 / 6)) =O[atTop] (fun n => (h n) ^ 2) := by
  intro h
  refine IsBigO.of_bound (2 * (Real.pi / L) ^ 2) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge Real.pi
  filter_upwards [eventually_ge_atTop N] with n hn
  let x := Real.pi / ((n : ℝ) + 2)
  have hx₁ : x ≤ 1 := (div_le_one (by positivity)).2 (by
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  have hscale : x = Real.pi / L * h n := by
    dsimp [x, h]
    rw [div_mul_div_comm, mul_comm L, mul_div_mul_right _ _ hL.ne']
  have hhn : 0 < h n := by dsimp [h]; positivity
  have hlead : 2 * L ^ 2 / (Real.pi ^ 2 * (h n) ^ 2) = 2 / x ^ 2 := by
    rw [hscale]
    field_simp [hL.ne', Real.pi_pos.ne', hhn.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h n)), hlead]
  exact (uniformSquareQ1_conditionNumber_error_le n hx₁).trans_eq (by
    change 2 * x ^ 2 = _
    rw [hscale]
    ring)

/-- The unit-side form of (1.125), with leading term $2/(\pi^2 h^2)$. -/
theorem uniformSquareQ1_conditionNumber_asymptotic_unit :
    let h := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)
    (fun n => Chapter01.poissonMatrixConditionNumber (poissonSquareQ1Stencil (n + 1)) -
      (2 / (Real.pi ^ 2 * (h n) ^ 2) - 1 / 6)) =O[atTop] (fun n => (h n) ^ 2) := by
  simpa only [one_pow, mul_one] using
    (uniformSquareQ1_conditionNumber_asymptotic (L := 1) zero_lt_one)

end ElmanSilvesterWathen.Chapter02
