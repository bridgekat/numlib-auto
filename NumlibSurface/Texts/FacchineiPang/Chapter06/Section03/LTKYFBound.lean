/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.PFunctions
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section05.Complementarity

/-!
# The LTKYF square-root error bound
-/

open Set ProductVI Complementarity FacchineiPang.Chapter01
open scoped InnerProductSpace

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The LTKYF residual in §6.3.1 of [facchinei2003finite] sums the
scalar residuals of Equation (1.5.5). -/
def ltkyfResidual (F : E → E) (x : E) : ℝ :=
  ∑ i, ltkyf (max 0) (fun p => max 0 p.1 + max 0 p.2) (x i, F x i)

/-- Proposition 6.3.5 of [facchinei2003finite]. The LTKYF residual
gives a global square-root bound for a uniformly P NCP. -/
theorem proposition_6_3_5 {F : E → E} (hP : IsUniformlyPOn F univ)
    {a : E} (ha : definition_1_1_5 F a) :
    ∃ c > 0, ∀ x, ‖x - a‖ ≤ c * Real.sqrt (ltkyfResidual F x) := by
  obtain ⟨μ, hμ, hP⟩ := hP
  let B := 1 + ‖a‖ + ‖F a‖
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB₁ : 1 ≤ B := by dsimp only [B]; linarith [norm_nonneg a, norm_nonneg (F a)]
  refine ⟨Real.sqrt (B / μ), Real.sqrt_pos.mpr (div_pos hB hμ), fun x => ?_⟩
  obtain ⟨i, hi⟩ := hP (mem_univ x) (mem_univ a)
  obtain ⟨hxa, hFa, ho⟩ := equation_1_1_5.mp ha i
  have hs : ∀ j : Fin n, 0 ≤ ltkyf (max 0) (fun p => max 0 p.1 + max 0 p.2) (x j, F x j) := by
    intro j
    unfold ltkyf
    positivity
  have hsum := Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
  have hB₂ : a i ≤ B := (le_abs_self _).trans ((PiLp.norm_apply_le a i).trans
    (by dsimp only [B]; linarith [norm_nonneg (F a)]))
  have hB₃ : F a i ≤ B := (le_abs_self _).trans ((PiLp.norm_apply_le (F a) i).trans
    (by dsimp only [B]; linarith [norm_nonneg a]))
  have haF : -(a i * F x i) ≤ B * max 0 (-F x i) := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hxa).trans
      (mul_le_mul_of_nonneg_right hB₂ (le_max_left _ _))
  have hFx : -(x i * F a i) ≤ B * max 0 (-x i) := by
    rw [mul_comm, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hFa).trans
      (mul_le_mul_of_nonneg_right hB₃ (le_max_left _ _))
  have hxx : x i * F x i ≤ B * max 0 (x i * F x i) :=
    (le_max_right _ _).trans (by
      have he := mul_le_mul_of_nonneg_right hB₁ (le_max_left 0 (x i * F x i))
      rwa [one_mul] at he)
  have hin : μ * ‖x - a‖ ^ 2 ≤ B * ltkyfResidual F x := by
    unfold blockPairing at hi
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial] at hi
    have hw := mul_le_mul_of_nonneg_left hsum hB.le
    change B * ltkyf (max 0) (fun p => max 0 p.1 + max 0 p.2) (x i, F x i) ≤
      B * ltkyfResidual F x at hw
    unfold ltkyf at hw
    nlinarith only [hi, haF, hFx, hxx, ho, hw]
  have hres : 0 ≤ ltkyfResidual F x := Finset.sum_nonneg fun j _ => hs j
  rw [← Real.sqrt_mul (div_nonneg hB.le hμ.le)]
  apply Real.le_sqrt_of_sq_le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hμ).mpr
  linarith only [hin]

end FacchineiPang.Chapter06
