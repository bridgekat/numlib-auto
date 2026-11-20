/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.VerticalJacobiBounds

/-! # A finite-grid refinement of the vertical Jacobi bound -/

open Matrix
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter07

private theorem modeCosine_abs_le_first {n : ℕ} (j : Fin n) :
    |dirichletModeCosine n j| ≤ Real.cos (Real.pi / (n + 1 : ℝ)) := by
  let t := Real.pi / (n + 1 : ℝ)
  let s := ((j.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ)
  have hden : 0 < (n + 1 : ℝ) := by positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hts : t ≤ s := by
    dsimp only [t, s]
    apply div_le_div_of_nonneg_right _ hden.le
    have hj : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    nlinarith only [mul_nonneg hj Real.pi_pos.le]
  have hsp : s ≤ Real.pi - t := by
    dsimp only [s, t]
    apply (div_le_iff₀ hden).mpr
    rw [sub_mul, div_mul_cancel₀ _ hden.ne']
    have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    nlinarith only [mul_le_mul_of_nonneg_right hj Real.pi_pos.le]
  have htπ : t ≤ Real.pi := by linarith only [ht, hts, hsp]
  have h₁ := Real.antitoneOn_cos (show t ∈ Set.Icc 0 Real.pi from ⟨ht, htπ⟩)
    (show s ∈ Set.Icc 0 Real.pi from ⟨ht.trans hts, hsp.trans (sub_le_self _ ht)⟩) hts
  have h₂ := Real.antitoneOn_cos
    (show s ∈ Set.Icc 0 Real.pi from ⟨ht.trans hts, hsp.trans (sub_le_self _ ht)⟩)
    (show Real.pi - t ∈ Set.Icc 0 Real.pi from ⟨sub_nonneg.mpr htπ, sub_le_self _ ht⟩) hsp
  rw [Real.cos_pi_sub] at h₂
  exact abs_le.mpr ⟨h₂, h₁⟩

private theorem abs_normalizedRadicand_le_endpoint {p c C : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hc : -1 ≤ c) (hcc : c ≤ C) (hC : C ≤ 1)
    (hend : 1 / 5 ≤ verticalJacobiRadicand p C / (4 - C) ^ 2) :
    |verticalJacobiRadicand p c| / (4 - c) ^ 2 ≤ verticalJacobiRadicand p C / (4 - C) ^ 2 := by
  let x (r : ℝ) := (2 + r) / (4 - r)
  let a := 9 / 4 - p ^ 2
  let f (z : ℝ) := a * z ^ 2 - (3 / 2) * z + 1 / 4
  have hp₂ : p ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (add_nonneg hp zero_le_one)]
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hdc : 0 < 4 - c := by linarith
  have hdC : 0 < 4 - C := by linarith
  have heq (r : ℝ) (hr : 0 < 4 - r) : verticalJacobiRadicand p r / (4 - r) ^ 2 = f (x r) := by
    dsimp only [verticalJacobiRadicand, f, x, a]
    field_simp [hr.ne']
    ring
  have hx₀ : 1 / 5 ≤ x c := (le_div_iff₀ hdc).mpr (by linarith only [hc])
  have hx₁ : x c ≤ x C := by
    exact (div_le_div_iff₀ hdc hdC).mpr (by nlinarith only [hcc])
  have hf₀ : f (1 / 5) ≤ 1 / 5 := by dsimp only [f, a]; nlinarith only [sq_nonneg p]
  have hneg : -(1 / 5) ≤ f (x c) := by
    have h := mul_nonneg (sub_nonneg.mpr hp₂) (sq_nonneg (x c))
    dsimp only [f, a]
    nlinarith only [h, sq_nonneg (x c - 3 / 5)]
  rw [heq C hdC] at hend ⊢
  rw [show |verticalJacobiRadicand p c| / (4 - c) ^ 2 =
    |verticalJacobiRadicand p c / (4 - c) ^ 2| by rw [abs_div, abs_of_pos (sq_pos_of_pos hdc)],
    heq c hdc]
  refine abs_le.mpr ⟨(neg_le_neg hend).trans hneg, ?_⟩
  by_cases hs : 0 ≤ a * (x c + x C) - 3 / 2
  · have h := mul_nonneg (sub_nonneg.mpr hx₁) hs
    dsimp only [f]
    nlinarith only [h]
  · have ht : a * (x c + 1 / 5) - 3 / 2 ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_left (hx₀.trans hx₁) (x c)) ha
      linarith only [h, hs]
    have hf : f (x c) ≤ f (1 / 5) := by
      have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx₀) ht
      dsimp only [f]
      nlinarith only [h]
    exact hf.trans (hf₀.trans hend)

/-- For small enough Péclet number the finite-mesh bound uses the first
cosine mode in both directions. -/
theorem verticalQ1Jacobi_spectralRadius_le_first {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hend : let C := Real.cos (Real.pi / (n + 1 : ℝ))
      1 / 5 ≤ verticalJacobiRadicand p C / (4 - C) ^ 2) :
    let C := Real.cos (Real.pi / (n + 1 : ℝ))
    spectralRadius ℂ ((verticalQ1JacobiD n)⁻¹ * verticalQ1JacobiR n p) ≤
      ENNReal.ofReal (Real.sqrt (verticalJacobiRadicand p C * C ^ 2 / (4 - C) ^ 2)) := by
  let C := Real.cos (Real.pi / (n + 1 : ℝ))
  let F := verticalJacobiRadicand p C * C ^ 2 / (4 - C) ^ 2
  have hC : C ≤ 1 := Real.cos_le_one _
  have hF : 0 ≤ F := by
    dsimp only [F]
    rw [mul_div_right_comm]
    exact mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 5).trans hend) (sq_nonneg _)
  dsimp only
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  obtain ⟨j, m, rfl⟩ := (verticalQ1JacobiEigenvalues n p z).mp hz
  let c := dirichletModeCosine n j
  let d := dirichletModeCosine n m
  have hc : c ≤ C := (abs_le.mp (modeCosine_abs_le_first j)).2
  have hd : d ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs d, ← sq_abs C]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr
      ((modeCosine_abs_le_first m).trans (le_abs_self _))
  have hnorm : ‖verticalQ1JacobiEigenvalue p j m‖ ^ 2 ≤ F := by
    rw [verticalQ1JacobiEigenvalue_sq_norm]
    change |verticalJacobiRadicand p c| * d ^ 2 / (4 - c) ^ 2 ≤ F
    unfold F
    rw [mul_div_right_comm, mul_div_right_comm (verticalJacobiRadicand p C)]
    apply mul_le_mul (abs_normalizedRadicand_le_endpoint hp hp₁ (Real.neg_one_le_cos _) hc hC hend)
      hd (sq_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1 / 5).trans hend)
  have hroot : ‖verticalQ1JacobiEigenvalue p j m‖ ≤ Real.sqrt F := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hF]
  change ‖verticalQ1JacobiEigenvalue p j m‖ₑ ≤ ENNReal.ofReal (Real.sqrt F)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hroot

end ElmanSilvesterWathen.Chapter07
