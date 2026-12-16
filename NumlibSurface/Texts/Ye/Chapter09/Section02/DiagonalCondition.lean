/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Chebyshev
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionClasses
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionGeometry

/-!
# Ye, Section 9.2.2: The condition number for a diagonal LCP

With a nonnegative diagonal the condition-matrix weights are at least
one. The sum of the scaled gradient coordinates controls its norm.
-/

open Matrix WithLp

namespace Ye

variable {n : Type*} [Fintype n]

/-- **Proposition 9.12** of [ye1997interior]. The common gradient
block sums to the potential parameter whenever the gap is nonzero. -/
theorem lcpPotentialGradientBlock_sum (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ)
    (hΔ : p.1 ⬝ᵥ p.2 ≠ 0) : (∑ i, lcpPotentialGradientBlock p ρ i) = ρ := by
  simp only [lcpPotentialGradientBlock, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (((Fintype.card n : ℝ) + ρ) / (p.1 ⬝ᵥ p.2)) * (p.1 ⬝ᵥ p.2) -
    (Fintype.card n : ℝ) = ρ
  rw [div_mul_cancel₀ _ hΔ, add_sub_cancel_left]

private theorem lcpDiagonalCondition_eq [DecidableEq n] (a : n → ℝ)
    (p : (n → ℝ) × (n → ℝ)) (hs : ∀ i, 0 < p.2 i) :
    let u := fun i ↦ a i * p.1 i
    lcpPotentialConditionMatrix (diagonal a) p =
      diagonal (fun i ↦ 2 - (u i - p.2 i) * (p.2 i * p.2 i + u i * u i)⁻¹ * (u i - p.2 i)) := by
  let u := fun i ↦ a i * p.1 i
  let b := fun i ↦ u i - p.2 i
  let c := fun i ↦ p.2 i * p.2 i + u i * u i
  have hD : diagonal a * diagonal p.1 - diagonal p.2 = diagonal b := by
    rw [diagonal_mul_diagonal, ← diagonal_sub]
  have hG : lcpProjectionGram (diagonal a) p = diagonal c := by
    simp only [lcpProjectionGram, diagonal_mul_diagonal, diagonal_transpose]
    rw [← diagonal_add]
  have hi : (diagonal c)⁻¹ = diagonal (fun i ↦ (c i)⁻¹) := by
    have hu : IsUnit (diagonal c) := hG ▸ lcpProjectionGram_isUnit (diagonal a) p hs
    have hv : diagonal c * diagonal (fun i ↦ (c i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      have hci : 0 < c i := by
        change 0 < p.2 i * p.2 i + u i * u i
        exact add_pos_of_pos_of_nonneg (mul_pos (hs i) (hs i)) (mul_self_nonneg _)
      exact mul_inv_cancel₀ hci.ne'
    nth_rw 1 [← mul_one (diagonal c)⁻¹, ← hv]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ ((diagonal c).isUnit_iff_isUnit_det.mp hu), one_mul]
  have htwo : (2 : ℝ) • (1 : Matrix n n ℝ) = diagonal (2 : n → ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  change (2 : ℝ) • (1 : Matrix n n ℝ) -
    (diagonal a * diagonal p.1 - diagonal p.2)ᵀ * (lcpProjectionGram (diagonal a) p)⁻¹ *
      (diagonal a * diagonal p.1 - diagonal p.2) = _
  rw [hD, hG, hi, htwo, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
    ← diagonal_sub]
  rfl

/-- **Proposition 9.12** of [ye1997interior]. For a nonnegative diagonal
matrix and $ρ\ge n$, the condition number is bounded below by $n$. -/
theorem proposition_9_12 [Nonempty n] [DecidableEq n] (a : n → ℝ) (ha : ∀ i, 0 ≤ a i)
    {q : n → ℝ} {ρ Ψ ε : ℝ} (hρ : (Fintype.card n : ℝ) ≤ ρ) :
    ((Fintype.card n : ℝ) : EReal) ≤ lcpConditionNumber (diagonal a) q ρ Ψ ε := by
  apply lcpConditionNumber_ge_of_pointwise
  intro p hp
  let N : ℝ := Fintype.card n
  let g := lcpPotentialGradientBlock p ρ
  let u := fun i ↦ a i * p.1 i
  let w := fun i ↦ 2 - (u i - p.2 i) * (p.2 i * p.2 i + u i * u i)⁻¹ * (u i - p.2 i)
  have hN : 0 < N := by
    change 0 < (Fintype.card n : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card n)
  have hΔ : 0 < p.1 ⬝ᵥ p.2 := glcpObjective_pos (p := lcpPotentialPoint p) hp.2.1 hp.2.2
  have hw (i : n) : 1 ≤ w i := by
    let s := p.2 i
    let v := u i
    have hs : 0 < s := hp.2.2 i
    have hv : 0 ≤ v := mul_nonneg (ha i) (hp.2.1 i).le
    have hden : 0 < s * s + v * v := by positivity
    have hfrac : (v - s) ^ 2 / (s * s + v * v) ≤ 1 :=
      (div_le_one hden).2 (by nlinarith only [mul_nonneg hv hs.le])
    change 1 ≤ 2 - (v - s) * (s * s + v * v)⁻¹ * (v - s)
    have he : (v - s) * (s * s + v * v)⁻¹ * (v - s) = (v - s) ^ 2 / (s * s + v * v) := by
      ring
    rw [he]
    linarith only [hfrac]
  rw [lcpScaledGradient_norm_sq_eq _ p ρ hp.2.2, lcpDiagonalCondition_eq _ p hp.2.2]
  have hm : diagonal w *ᵥ g = (fun i ↦ w i * g i) := funext (mulVec_diagonal w g)
  change N ≤ g ⬝ᵥ (diagonal w *ᵥ g)
  rw [hm]
  have h₁ : (∑ i, g i ^ 2) ≤ g ⬝ᵥ (fun i ↦ w i * g i) := by
    unfold dotProduct
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (g i))
    nlinarith only [hi]
  have h₂ : (∑ i, g i) ^ 2 ≤ N * ∑ i, g i ^ 2 := by
    simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset n)) (f := g))
  have hsum : ∑ i, g i = ρ := lcpPotentialGradientBlock_sum p ρ hΔ.ne'
  rw [hsum] at h₂
  have h₃ : N ^ 2 ≤ ρ ^ 2 := by
    have hρ' : N ≤ ρ := hρ
    nlinarith only [mul_nonneg (sub_nonneg.mpr hρ') (add_nonneg (hN.le.trans hρ') hN.le)]
  have h₄ : N ≤ ∑ i, g i ^ 2 := by
    by_contra! hlt
    have hmul := mul_lt_mul_of_pos_left hlt hN
    nlinarith only [h₂, h₃, hmul]
  exact h₄.trans h₁

end Ye
