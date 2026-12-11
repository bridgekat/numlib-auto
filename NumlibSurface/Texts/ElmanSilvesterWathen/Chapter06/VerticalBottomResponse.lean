/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section05

/-!
# Elman, Silvester and Wathen, Chapter 6: The alternating high-mode bottom response

This module accompanies Chapter 6 of [elman2014finite]. For a positive upper coefficient of the Q1
Galerkin mode, the smaller-modulus characteristic root lies strictly between −1 and 1.
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter06

/-- For a positive upper coefficient of the Q1 Galerkin mode,
the smaller-modulus characteristic root lies strictly between −1 and 1. -/
theorem q1VerticalMode_smallRoot_mem_Ioo {h ε c : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hc₀ : -1 < c) (hc₁ : c < 1) (hu : 0 < (q1VerticalMode h ε 0 c).upper) :
    (verticalModeRoots (q1VerticalMode h ε 0 c)).1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  let a := q1VerticalMode h ε 0 c
  let b := a.diagonal
  let t := a.upper
  let D := a.discriminant
  have ht : 0 < t := hu
  have hb : 0 < b := q1VerticalMode_diagonal_pos hε le_rfl hc₀ hc₁
  have hD : 0 < D := q1VerticalMode_discriminant_pos hh hε le_rfl hc₀ hc₁
  have hpos : 0 < a.characteristic 1 := by
    change 0 < (q1VerticalMode h ε 0 c).characteristic 1
    rw [q1VerticalMode_rowSum]
    exact mul_pos (mul_pos (by norm_num) hε) (sub_pos.mpr hc₁)
  have hneg : a.characteristic (-1) < 0 := by
    have hEq : a.characteristic (-1) = -ε * (10 + 2 * c) / 3 := by
      dsimp only [a, q1VerticalMode, VerticalMode.characteristic]
      ring
    rw [hEq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hε) (by linarith))
      (by norm_num)
  have hDsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD.le
  have hup : Real.sqrt D < b + 2 * t := by
    have hprod := mul_pos ht hpos
    have heq : (b + 2 * t) ^ 2 - D = 4 * t * a.characteristic 1 := by
      dsimp only [b, t, D, VerticalMode.discriminant, VerticalMode.characteristic]
      ring
    have hbpos : 0 < b + 2 * t := by positivity
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hbpos.le).mp
    rw [hDsq]
    nlinarith only [heq, hprod]
  have hlo : b - 2 * t < Real.sqrt D := by
    by_cases h : 0 ≤ b - 2 * t
    · have heq : D - (b - 2 * t) ^ 2 = -(4 * t * a.characteristic (-1)) := by
        dsimp only [b, t, D, VerticalMode.discriminant, VerticalMode.characteristic]
        ring
      have hprod := mul_neg_of_pos_of_neg ht hneg
      apply (sq_lt_sq₀ h (Real.sqrt_nonneg _)).mp
      rw [hDsq]
      nlinarith only [heq, hprod]
    · exact (lt_of_not_ge h).trans (Real.sqrt_pos.mpr hD)
  change -1 < (-b + Real.sqrt D) / (2 * t) ∧ (-b + Real.sqrt D) / (2 * t) < 1
  have hden : 0 < 2 * t := by positivity
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith only [hlo]),
    (div_lt_iff₀ hden).mpr (by linarith only [hup])⟩

/-- In a high horizontal mode, the deviation of the bottom response
from $1-s^m$ has the alternating sign opposite to the top response.
The coefficient $1-s^k$ is strictly positive since $|s|<1$. This
applies to the two-negative-root case in `q1Galerkin_two_negative_roots`. -/
theorem highMode_alternating_bottom_response {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {n : ℕ} (i : Fin n) (hi : 2 * (n + 1) < 3 * ((i : ℕ) + 1)) :
    let a := q1VerticalMode h ε 0 (interiorSineCosine i)
    let s := (verticalModeRoots a).1
    let r := (verticalModeRoots a).2
    0 < 1 - s ^ (n + 1) ∧ ∀ m, 0 < m →
      (-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + 1) *
        ((verticalModeBoundaryFunctions s r (n + 1)).2 m - (1 - s ^ m)) < 0 := by
  let c := interiorSineCosine i
  let a := q1VerticalMode h ε 0 c
  let s := (verticalModeRoots a).1
  let r := (verticalModeRoots a).2
  let t := (((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have ht := Matrix.angle_pos n i
  have hπ := Matrix.angle_lt_pi n i
  have hc₀ : -1 < c := by
    change -1 < Real.cos t
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ht.le le_rfl hπ
  have hc₁ : c < 1 := by
    change Real.cos t < 1
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le ht
  have hex : ∃ z, z < 0 ∧ a.characteristic z = 0 := lemma_6_15 hh hε i hi
  have hcrit := (lemma_6_17 hh hε le_rfl hc₀ hc₁).mp hex
  have hU : 0 < a.upper := by
    change 0 < (q1VerticalMode h ε 0 c).upper
    rw [q1VerticalMode_upper_eq _ _ _ _ (by linarith)]
    exact mul_pos (by linarith) (sub_pos.mpr hcrit)
  have hs := q1VerticalMode_smallRoot_mem_Ioo hh hε hc₀ hc₁ hU
  have habs : |s| < 1 := abs_lt.mpr hs
  have hpow : |s ^ (n + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) habs (by omega)
  have hpos : 0 < 1 - s ^ (n + 1) := sub_pos.mpr ((le_abs_self _).trans_lt hpow)
  refine ⟨hpos, fun m hm => ?_⟩
  let G := verticalModeBoundaryFunctions s r (n + 1)
  have ha : 0 < (-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + 1) * G.1 m :=
    highMode_alternating_top_response hh hε i hi m hm
  change (-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + 1) * (G.2 m - (1 - s ^ m)) < 0
  have hdif : G.2 m - (1 - s ^ m) = -(1 - s ^ (n + 1)) * G.1 m := by
    dsimp only [G, verticalModeBoundaryFunctions]
    ring
  rw [hdif]
  have hsign := mul_pos hpos ha
  nlinarith only [hsign]

end ElmanSilvesterWathen.Chapter06
