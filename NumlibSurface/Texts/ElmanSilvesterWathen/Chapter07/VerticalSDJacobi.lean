/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.VerticalQ1Jacobi

/-!
# Elman, Silvester and Wathen, Chapter 7: The streamline-diffusion line-Jacobi radius

This module accompanies Chapter 7 of [elman2014finite]. The vertical streamline-diffusion stencil
scaled by $3/ε$. The parameters are $p=h/(2ε)$ and $d=δ/ε$.
-/

open Matrix
open scoped ENNReal Matrix

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

/-- The vertical streamline-diffusion stencil scaled by $3/ε$.
The parameters are $p=h/(2ε)$ and $d=δ/ε$. -/
def verticalSDLineStencil (p d : ℝ) : VerticalLineStencil :=
  ⟨-1 + d, 8 + 4 * d, 1 + p / 2 + d / 2, 1 + 2 * p + 2 * d,
    1 - p / 2 + d / 2, 1 - 2 * p + 2 * d⟩

/-- The streamline-diffusion line splitting realizes the assembled
nine-point tensor molecule (6.84) in increasing coordinate order. -/
theorem verticalSDJacobi_matrix_apply {n : ℕ} {h ε : ℝ} (hh : h ≠ 0) (hε : ε ≠ 0)
    (δ : ℝ) (i j : Fin n × Fin n) (x y : Fin 3)
    (hx : (j.2.val : ℤ) = i.2.val + x.val - 1)
    (hy : (j.1.val : ℤ) = i.1.val + y.val - 1) :
    let a := verticalSDLineStencil (h / (2 * ε)) (δ / ε)
    (a.diagonal n - a.remainder n) i j =
      ((3 / ε * Chapter06.convectionDiffusionMolecule h ε 0 1 δ x y : ℝ) : ℂ) := by
  intro a
  have hy0 : j.1.val + 1 = i.1.val ↔ y.val = 0 := by omega
  have hy1 : i.1 = j.1 ↔ y.val = 1 := by rw [Fin.ext_iff]; omega
  have hy2 : i.1.val + 1 = j.1.val ↔ y.val = 2 := by omega
  have hx1 : i.2.val = j.2.val ↔ x.val = 1 := by omega
  have hx02 : i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val ↔ x.val ≠ 1 := by omega
  rw [Chapter06.diffusionConvectionTensorStencil hh, a.matrix_apply]
  simp only [symmTridiagonalToeplitz_apply', hy0, hy1, hy2, hx1, hx02, a, verticalSDLineStencil]
  fin_cases x <;> fin_cases y <;> norm_num <;>
    field_simp [Complex.ofReal_ne_zero.mpr hε] <;> ring

/-- The sine symbols are exactly the diagonal and negative off-diagonal
coefficients of (6.85), scaled by $3/ε$. -/
theorem verticalSDJacobi_symbols {h ε : ℝ} (hε : ε ≠ 0) (δ c : ℝ) :
    let a := verticalSDLineStencil (h / (2 * ε)) (δ / ε)
    let m := Chapter06.q1VerticalMode h ε δ c
    a.diagonalMode c = 3 / ε * m.diagonal ∧
      a.lowerMode c = -(3 / ε) * m.lower ∧ a.upperMode c = -(3 / ε) * m.upper := by
  simp only [verticalSDLineStencil, VerticalLineStencil.diagonalMode,
    VerticalLineStencil.lowerMode, VerticalLineStencil.upperMode, Chapter06.q1VerticalMode]
  constructor
  · field_simp [hε]; ring
  · constructor <;> field_simp [hε] <;> ring

private theorem verticalSD_diagonalMode_pos (p : ℝ) {d c : ℝ} (hd : 0 ≤ d)
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (verticalSDLineStencil p d).diagonalMode c := by
  have h := mul_nonneg hd (show 0 ≤ 4 + 2 * c by linarith [hc.1])
  dsimp only [verticalSDLineStencil, VerticalLineStencil.diagonalMode]
  nlinarith only [hc.2, h]

private theorem norm_realComplexSquareRoot (q : ℝ) :
    ‖realComplexSquareRoot q‖ = Real.sqrt |q| := by
  have h := congrArg norm (realComplexSquareRoot_sq q)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

private theorem norm_stencilEigenvalue {n : ℕ} (a : VerticalLineStencil) (j m : Fin n)
    (hd : 0 < a.diagonalMode (dirichletModeCosine n j)) :
    ‖a.eigenvalue j m‖ = 2 * Real.sqrt
        |a.lowerMode (dirichletModeCosine n j) * a.upperMode (dirichletModeCosine n j)| *
          |dirichletModeCosine n m| / a.diagonalMode (dirichletModeCosine n j) := by
  dsimp only [VerticalLineStencil.eigenvalue]
  rw [norm_div, norm_mul, norm_mul, norm_realComplexSquareRoot,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hd, show ‖(2 : ℂ)‖ = 2 by norm_num]

/-- **Problem 7.7** of [elman2014finite]. The exact line-Jacobi radius for
the streamline-diffusion stencil is a finite maximum over both sine modes,
and is bounded by the supremum over the continuous cosine interval. -/
theorem verticalSDJacobi_spectralRadius_bound (n : ℕ) (p : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    let a := verticalSDLineStencil p d
    let f (c : ℝ) := 2 * Real.sqrt |a.lowerMode c * a.upperMode c|
    let ρ := spectralRadius ℂ ((a.diagonal n)⁻¹ * a.remainder n)
    (ρ = ⨆ (j : Fin n) (m : Fin n),
      ENNReal.ofReal (f (dirichletModeCosine n j) * |dirichletModeCosine n m| /
        a.diagonalMode (dirichletModeCosine n j))) ∧
    ρ ≤ ⨆ c : Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (f c / a.diagonalMode c) := by
  intro a f ρ
  have hcos (j : Fin n) : dirichletModeCosine n j ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hpos (j : Fin n) : 0 < a.diagonalMode (dirichletModeCosine n j) :=
    verticalSD_diagonalMode_pos p hd (hcos j)
  have hs z := a.mem_spectrum n (fun j => (hpos j).ne') z
  have hnorm (j m : Fin n) : (‖a.eigenvalue j m‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (f (dirichletModeCosine n j) * |dirichletModeCosine n m| /
        a.diagonalMode (dirichletModeCosine n j)) := by
    change ‖a.eigenvalue j m‖ₑ = _
    rw [← ofReal_norm, norm_stencilEigenvalue a j m (hpos j)]
  have heq : ρ = ⨆ (j : Fin n) (m : Fin n), (‖a.eigenvalue j m‖₊ : ℝ≥0∞) := by
    dsimp only [ρ]
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun z hz => ?_
      obtain ⟨j, m, rfl⟩ := (hs z).mp hz
      exact le_iSup₂_of_le j m le_rfl
    · refine iSup₂_le fun j m => ?_
      exact le_iSup₂_of_le (a.eigenvalue j m) ((hs _).mpr ⟨j, m, rfl⟩) le_rfl
  simp only [hnorm] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  refine iSup₂_le fun j m => le_iSup_of_le ⟨_, hcos j⟩ (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_right _ (hpos j).le
  exact mul_le_of_le_one_right (by dsimp only [f]; positivity) (Real.abs_cos_le_one _)

end
end ElmanSilvesterWathen.Chapter07
