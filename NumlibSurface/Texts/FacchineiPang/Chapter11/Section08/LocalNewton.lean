/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LineSearch

/-!
# Local full Newton steps in smoothing cycles
-/

open Set LineSearch InnerProductSpace

namespace FacchineiPang.Chapter11

variable {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- A full safeguarded Newton trial satisfying the halving test is
the sole step of the inner cycle when its system is nonsingular. -/
theorem smoothingCycle_eq_fullNewton_of_halves {s : SmoothingSearchParameters}
    {G F : E → E} {ε : P} {x z d : E} (h : smoothingCycle s G F ε x z)
    (hJ : Function.Injective (fderiv ℝ F x)) (hd : F x + fderiv ℝ F x d = 0)
    (hg : smoothingNewtonGuard s F x d) (hh : smoothingHalves G x (x + d)) :
    z = x + d := by
  obtain ⟨m, y, v, j, hm, hx, hz, hs, hin, _⟩ := h
  have hstep := (hs 0 hm).2
  rw [hx] at hstep
  have hv : v 0 = d := by
    rcases hstep.1 with ⟨d', hd', hgood | hbad⟩ | ⟨hu, _⟩
    · have he : d' = d := hJ (add_left_cancel (hd'.trans hd.symm))
      exact hgood.2.trans he
    · have he : d' = d := hJ (add_left_cancel (hd'.trans hd.symm))
      exact (hbad.1 (he.symm ▸ hg)).elim
    · exact (hu ⟨d, hd⟩).elim
  have hindex : j 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply hstep.2.1.2
    right
    simpa only [dyadicStep, pow_zero, hv, one_smul] using hh
  have he : y 1 = x + d := by
    simpa only [Nat.zero_add, hindex, dyadicStep, pow_zero, one_smul, hv] using hstep.2.2
  have h₁ : m = 1 := by
    by_contra hn
    have lt : 1 < m := Nat.lt_of_le_of_ne hm (Ne.symm hn)
    exact hin 1 (by decide) lt (Or.inr (he.symm ▸ hh))
  rw [← hz, h₁, he]

/-- Positive lower and finite upper operator bounds make both
safeguards automatic for sufficiently small Newton directions. -/
theorem smoothingNewtonGuard_of_small {s : SmoothingSearchParameters} {F : E → E}
    {x d : E} (hF : DifferentiableAt ℝ F x) (hd : F x + fderiv ℝ F x d = 0)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hJL : c * ‖d‖ ≤ ‖fderiv ℝ F x d‖) (hJU : ‖fderiv ℝ F x‖ ≤ M)
    (hp : s.ρ * ‖d‖ ^ (s.p - 2) ≤ c ^ 2) (hρ₁ : s.ρ₁ * M ^ 4 * ‖d‖ ≤ 1) :
    smoothingNewtonGuard s F x d := by
  let A := fderiv ℝ F x
  let f := squaredResidualMerit F
  have he : A d = -F x := eq_neg_of_add_eq_zero_right hd
  have hD : fderiv ℝ f x = squaredResidualMeritDifferential A (F x) :=
    hF.hasFDerivAt.squaredResidualMerit.fderiv
  have hgr : ‖gradient f x‖ ≤ M ^ 2 * ‖d‖ := by
    rw [← (toDual ℝ E).norm_map, toDual_gradient, hD, squaredResidualMeritDifferential]
    have hFu : ‖F x‖ ≤ M * ‖d‖ := by
      have hA := A.le_opNorm d
      rw [he, norm_neg] at hA
      exact hA.trans (mul_le_mul_of_nonneg_right hJU (norm_nonneg _))
    have hinner : ‖innerSL ℝ (F x)‖ = ‖F x‖ := (toDual ℝ E).norm_map _
    calc
      _ ≤ ‖innerSL ℝ (F x)‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M * ‖d‖) * M := by rw [hinner]; exact mul_le_mul hFu hJU (norm_nonneg _) (by positivity)
      _ = _ := by ring
  change s.ρ * ‖d‖ ^ s.p ≤ -fderiv ℝ f x d ∧
    s.ρ₁ * min ‖gradient f x‖ (‖gradient f x‖ ^ 2) ≤ ‖d‖
  constructor
  · rw [hD]
    have hs : -squaredResidualMeritDifferential A (F x) d = ‖F x‖ ^ 2 := by
      change -inner ℝ (F x) (A d) = _
      rw [he, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    rw [hs]
    by_cases hd₀ : d = 0
    · simp only [hd₀, norm_zero, Real.zero_rpow (zero_lt_two.trans s.p_gt).ne', mul_zero]
      positivity
    have hu : (c * ‖d‖) ^ 2 ≤ ‖F x‖ ^ 2 := by
      rw [he, norm_neg] at hJL
      exact pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) hJL 2
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_right hp (sq_nonneg ‖d‖)).trans ?_)
    · rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hd₀)]
      congr 2
      norm_num
    · rw [mul_pow] at hu
      exact hu
  · have hb := pow_le_pow_left₀ (norm_nonneg _) hgr 2
    have hl := (min_le_right ‖gradient f x‖ (‖gradient f x‖ ^ 2)).trans hb
    refine (mul_le_mul_of_nonneg_left hl s.ρ₁_nonneg).trans ?_
    have hmul := mul_le_mul_of_nonneg_right hρ₁ (norm_nonneg d)
    nlinarith only [hmul]

omit [CompleteSpace E] in
/-- The full Newton point error is bounded by the sum of the original
model error and the error between smoothed and original values. -/
theorem norm_smoothing_fullNewton_error_le {G F : E → E} {x q d : E}
    {c U V : ℝ} (hc : 0 < c) (hJ : ∀ v, c * ‖v‖ ≤ ‖fderiv ℝ F x v‖)
    (hd : F x + fderiv ℝ F x d = 0)
    (hq : G q = 0)
    (hM : ‖G x + fderiv ℝ F x (q - x) - G q‖ ≤ U)
    (hV : ‖F x - G x‖ ≤ V) :
    ‖x + d - q‖ ≤ (U + V) / c := by
  let A := fderiv ℝ F x
  have hv : A (x + d - q) = -(G x + A (q - x) - G q + (F x - G x)) := by
    have hh : A d = -F x := eq_neg_of_add_eq_zero_right hd
    rw [map_sub, map_add, map_sub, hh, hq]
    abel
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  refine (hJ _).trans ?_
  change ‖A (x + d - q)‖ ≤ _
  rw [hv, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add hM hV)

end FacchineiPang.Chapter11
