/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Multigrid.TwoColorApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter07.ConvectionSemicoarsening

/-! # Uniform inverse approximation for grid-aligned semicoarsening

The one-dimensional estimate in Reusken, Numerische Mathematik 91 (2002),
Theorem 3.4 follows from the exact two-color residual factorization.
-/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

private theorem sum_indicator_le_one {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i j, p i → p j → i = j) :
    ∑ i, (if p i then (1 : ℝ) else 0) ≤ 1 := by
  by_cases hex : ∃ i, p i
  · obtain ⟨j, hj⟩ := hex
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro i _ hi
      exact ite_eq_right fun h => hi (hp i j h hj)
    · intro hj'
      exact (hj' (Finset.mem_univ _)).elim
  · have hn (i : ι) : ¬ p i := fun hi => hex ⟨i, hi⟩
    simp only [ite_eq_right (hn _), Finset.sum_const_zero, zero_le_one]

private def reuskenUpper (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val + 1 = j.val then 1 else 0

open scoped Matrix.Norms.Operator in
private theorem reuskenUpper_rowNorm (n : ℕ) : lpOpNorm ⊤ (reuskenUpper n) ≤ 1 := by
  rw [lpOpNorm_top]
  refine linfty_opNorm_le_of_forall_sum_le zero_le_one fun i => ?_
  simpa only [reuskenUpper, apply_ite (_root_.abs : ℝ → ℝ), abs_one, abs_zero] using
    (sum_indicator_le_one (fun j : Fin n => i.val + 1 = j.val)
      (fun j k hj hk => Fin.ext (hj.symm.trans hk)))

private theorem reuskenUpper_norm (n : ℕ) : ‖reuskenUpper n‖ ≤ 1 := by
  have hc : lpOpNorm 1 (reuskenUpper n) ≤ 1 := by
    refine lpOpNorm_one_le_of_forall_sum_le zero_le_one fun j => ?_
    simpa only [reuskenUpper, apply_ite norm, norm_one, norm_zero] using
      (sum_indicator_le_one (fun i : Fin n => i.val + 1 = j.val)
        (fun i k hi hk => Fin.ext (by omega)))
  have h := l2_opNorm_sq_le_lpOpNorm_one_mul_linfty_opNorm (reuskenUpper n)
  rw [lpOpNorm_two] at h
  have hm : lpOpNorm 1 (reuskenUpper n) * lpOpNorm ⊤ (reuskenUpper n) ≤ 1 := by
    simpa only [one_mul] using
      mul_le_mul hc (reuskenUpper_rowNorm n) (lpOpNorm_nonneg _ _) zero_le_one
  nlinarith [h.trans hm, norm_nonneg (reuskenUpper n)]

private theorem reusken_offdiag_eq (γ : ℝ) (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) - reuskenTridiagonal γ n =
      γ • reuskenUpper n + (1 - γ) • (reuskenUpper n)ᵀ := by
  ext i j
  simp only [reuskenTridiagonal, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, reuskenUpper, transpose_apply]
  by_cases h : i = j
  · subst j
    simp
  · by_cases h₁ : i.val + 1 = j.val
    · have h₂ : j.val + 1 ≠ i.val := by omega
      simp [h, h₁, h₂]
    · by_cases h₂ : j.val + 1 = i.val <;> simp [h, h₁, h₂]

/-- For the normalized grid-aligned stencil, the off-diagonal part is a
convex combination of the two truncated shifts, both contractions. -/
theorem reusken_offdiag_norm (γ : ℝ) (n : ℕ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) - reuskenTridiagonal γ n‖ ≤ 1 := by
  rw [reusken_offdiag_eq]
  have ht : ‖(reuskenUpper n)ᵀ‖ ≤ 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact reuskenUpper_norm n
  calc
    _ ≤ ‖γ • reuskenUpper n‖ + ‖(1 - γ) • (reuskenUpper n)ᵀ‖ := norm_add_le _ _
    _ ≤ γ * 1 + (1 - γ) * 1 := by
      simp only [norm_smul, Real.norm_of_nonneg h₀, Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
      exact add_le_add (mul_le_mul_of_nonneg_left (reuskenUpper_norm n) h₀)
        (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h₁))
    _ = 1 := by ring

private def reuskenEvenNode {n : ℕ} (i : Fin n) : Fin (2 * n + 1) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

private theorem reuskenEvenNode_injective (n : ℕ) : Function.Injective (@reuskenEvenNode n) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change 2 * i.val + 1 = 2 * j.val + 1 at hh
  omega

private theorem reuskenInjection_apply_eq (n : ℕ) (i : Fin n) (j : Fin (2 * n + 1)) :
    semicoarseningHorizontalInjection n i j = if j = reuskenEvenNode i then 1 else 0 := by
  have h : j.val = 2 * i.val + 1 ↔ j = reuskenEvenNode i := by
    change j.val = (reuskenEvenNode i).val ↔ _
    exact Fin.val_inj
  simp only [semicoarseningHorizontalInjection, h]

/-- The horizontal coarse node injection is an isometry when transposed. -/
theorem semicoarseningHorizontalInjection_mul_transpose (n : ℕ) :
    let J := semicoarseningHorizontalInjection n
    J * Jᵀ = 1 := by
  intro J
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (reuskenEvenNode i)]
  · simp [J, transpose_apply, reuskenInjection_apply_eq, Matrix.one_apply,
      (reuskenEvenNode_injective n).eq_iff]
  · intro k _ hk
    simp only [J, reuskenInjection_apply_eq, ite_eq_right hk, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private def reuskenColor (n : ℕ) (i : Fin (2 * n + 1)) : ℝ :=
  if i.val % 2 = 1 then 1 else 0

private theorem reuskenInjection_transpose_mul (n : ℕ) :
    let J := semicoarseningHorizontalInjection n
    Jᵀ * J = diagonal (reuskenColor n) := by
  intro J
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hi : i.val % 2 = 1
    · let k : Fin n := ⟨i.val / 2, by have := i.isLt; omega⟩
      have hk : i.val = 2 * k.val + 1 := by dsimp only [k]; omega
      rw [Finset.sum_eq_single k]
      · rw [reuskenColor, ite_eq_left hi]
        simp [J, semicoarseningHorizontalInjection, hk]
      · intro l _ hl
        have hne : i.val ≠ 2 * l.val + 1 := by
          intro he
          apply hl
          exact Fin.ext (by omega)
        simp only [J, semicoarseningHorizontalInjection, ite_eq_right hne, zero_mul]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · rw [reuskenColor, ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro l _
      have hne : i.val ≠ 2 * l.val + 1 := by omega
      simp only [J, semicoarseningHorizontalInjection, ite_eq_right hne, zero_mul]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : i.val = 2 * k.val + 1
    · have hj : j.val ≠ 2 * k.val + 1 := fun h => he (Fin.ext (hi.trans h.symm))
      simp only [J, semicoarseningHorizontalInjection, ite_eq_left hi, ite_eq_right hj, mul_zero]
    · simp only [J, semicoarseningHorizontalInjection, ite_eq_right hi, zero_mul]

/-- Every noncentral horizontal stencil entry links opposite node colors.
The endpoints use the same identity, with no wraparound. -/
theorem reusken_offdiag_switches_color (n : ℕ) (γ : ℝ) :
    let J := semicoarseningHorizontalInjection n
    let K := 1 - reuskenTridiagonal γ (2 * n + 1)
    (Jᵀ * J) * K = K * (1 - Jᵀ * J) := by
  intro J K
  rw [reuskenInjection_transpose_mul n]
  have hd : (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) - diagonal (reuskenColor n) =
      diagonal (1 - reuskenColor n) := by
    exact Matrix.diagonal_sub (1 : Fin (2 * n + 1) → ℝ) (reuskenColor n)
  rw [hd]
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · have hh : reuskenColor n i = (1 - reuskenColor n) j := by
      change (if i.val % 2 = 1 then (1 : ℝ) else 0) =
        1 - (if j.val % 2 = 1 then (1 : ℝ) else 0)
      have hx : i.val % 2 = 1 ↔ j.val % 2 ≠ 1 := by omega
      by_cases hj : j.val % 2 = 1
      · simp [hj, hx]
      · simp [hj, hx]
    rw [hh, mul_comm]
  · have hz : K i j = 0 := by
      simp only [K, reusken_offdiag_eq, Matrix.add_apply, Matrix.smul_apply,
        transpose_apply, reuskenUpper, ite_eq_right (not_or.mp h).1,
        ite_eq_right (not_or.mp h).2, smul_zero, add_zero]
    rw [hz, mul_zero, zero_mul]

/-- Reusken's Theorem 3.4 for a positive reaction shift, with the
stronger numerical constant $2$. The coarse reaction term is unchanged
and only the horizontal unshifted stencil is transferred. -/
theorem semicoarseningConvectionDiffusion_approximation_1d (n : ℕ) {γ δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ) :
    let J := semicoarseningHorizontalInjection n
    let T := reuskenTridiagonal γ (2 * n + 1)
    let H := 2 • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) - T
    let R := (1 / 2 : ℝ) • (J * H)
    let P := H * Jᵀ
    let A := T + δ • 1
    let Ac := R * T * P + δ • 1
    IsUnit A ∧ IsUnit Ac ∧ ‖A⁻¹ - P * Ac⁻¹ * R‖ ≤ 2 * min 1 (2 / δ) := by
  intro J T H R P A Ac
  let K := 1 - T
  have hT : 1 - K = T := sub_sub_cancel _ _
  have hH : 1 + K = H := by
    change 1 + (1 - T) = (2 : ℕ) • (1 : Matrix _ _ ℝ) - T
    rw [two_nsmul]
    abel
  have h := twoColor_inverseDefect_bound J K hδ
    (semicoarseningHorizontalInjection_mul_transpose n)
    (reusken_offdiag_norm γ (2 * n + 1) hγ₀ hγ₁) (reusken_offdiag_switches_color n γ)
  dsimp only at h
  rw [hT, hH] at h
  exact h

/-- The inverse of a nonzero scalar multiple of an invertible modal
matrix has the reciprocal scalar factor. -/
theorem reusken_scaledInverse {i : Type*} [Fintype i] [DecidableEq i]
    (M : Matrix i i ℝ) {α : ℝ} (hα : α ≠ 0) (hM : IsUnit M) :
    IsUnit (α • M) ∧ (α • M)⁻¹ = α⁻¹ • M⁻¹ := by
  have h : (α • M) * (α⁻¹ • M⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hM)]
  exact ⟨IsUnit.of_mul_eq_one _ h, inv_eq_right_inv h⟩

/-- Restoring the positive horizontal scale gives a one-dimensional inverse
defect bound of $(2/\alpha)\min(1,2\alpha/b)$ for reaction coefficient $b$. -/
theorem reusken_scaledMode_bound (n : ℕ) {γ α b : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 < α) (hb : 0 < b) :
    let J := semicoarseningHorizontalInjection n
    let T := reuskenTridiagonal γ (2 * n + 1)
    let H := 2 • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) - T
    let R := (1 / 2 : ℝ) • (J * H)
    let P := H * Jᵀ
    let A := α • T + b • 1
    let Ac := α • (R * T * P) + b • 1
    IsUnit A ∧ IsUnit Ac ∧ ‖A⁻¹ - P * Ac⁻¹ * R‖ ≤ (2 / α) * min 1 (2 * α / b) := by
  intro J T H R P A Ac
  have hs : α * (b / α) = b := by field_simp
  have hf : A = α • (T + (b / α) • 1) := by
    simp only [A, smul_add, smul_smul, hs]
  have hc : Ac = α • (R * T * P + (b / α) • 1) := by
    simp only [Ac, smul_add, smul_smul, hs]
  obtain ⟨hu, hv, he⟩ := semicoarseningConvectionDiffusion_approximation_1d n
    hγ₀ hγ₁ (div_pos hb hα)
  rw [hf, hc]
  obtain ⟨hu', hi⟩ := reusken_scaledInverse (T + (b / α) • 1) hα.ne' hu
  obtain ⟨hv', hj⟩ := reusken_scaledInverse (R * T * P + (b / α) • 1) hα.ne' hv
  refine ⟨hu', hv', ?_⟩
  let D := (R * T * P + (b / α) • 1)⁻¹
  have hp : P * (α⁻¹ • D) * R = α⁻¹ • (P * D * R) := by
    rw [Matrix.mul_smul P, Matrix.smul_mul α⁻¹]
  rw [hi, hj, hp, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
  have hm : 2 / (b / α) = 2 * α / b := by field_simp
  rw [← hm]
  calc
    _ ≤ α⁻¹ * (2 * min 1 (2 / (b / α))) :=
      mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hα.le)
    _ = _ := by ring


end

end ElmanSilvesterWathen.Chapter07
