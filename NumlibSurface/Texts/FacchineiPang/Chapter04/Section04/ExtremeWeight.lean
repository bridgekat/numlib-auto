/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extreme maximizing weights need not minimize their weighted quadratic
-/

open Set

namespace FacchineiPang.Chapter04

/-- For the two tangent-coordinate quadratics of the epigraph of
$max(x_1^2,x_2^2)$, both extreme weights maximize the curvature at the unique
minimax point. Both weighted quadratics have smaller values at other points. -/
theorem counterexample_4_4_4_extreme_weight_argument :
    let Q₀ (z : ℝ × ℝ) := ((z.1 - 2) ^ 2 + (z.2 - 2) ^ 2) / 2 + z.1 ^ 2
    let Q₁ (z : ℝ × ℝ) := ((z.1 - 2) ^ 2 + (z.2 - 2) ^ 2) / 2 + z.2 ^ 2
    let v : ℝ × ℝ := (1, 1)
    Q₀ v = Q₁ v ∧ (∀ w ≠ v, max (Q₀ v) (Q₁ v) < max (Q₀ w) (Q₁ w)) ∧
      (∃ w, Q₀ w < Q₀ v) ∧ ∃ w, Q₁ w < Q₁ v := by
  dsimp only
  refine ⟨rfl, ?_, ⟨(2 / 3, 2), by norm_num⟩, ⟨(2, 2 / 3), by norm_num⟩⟩
  rintro ⟨x, y⟩ hne
  have hpos : 0 < (x - 1) ^ 2 + (y - 1) ^ 2 := by
    have hxy : x ≠ 1 ∨ y ≠ 1 := by
      by_contra! he
      exact hne (Prod.ext he.1 he.2)
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
  let a : ℝ := ((x - 2) ^ 2 + (y - 2) ^ 2) / 2 + x ^ 2
  let b : ℝ := ((x - 2) ^ 2 + (y - 2) ^ 2) / 2 + y ^ 2
  change max _ _ < max a b
  have hmean : (a + b) / 2 = 2 + (x - 1) ^ 2 + (y - 1) ^ 2 := by
    dsimp only [a, b]
    ring
  have hge : (a + b) / 2 ≤ max a b := by
    linarith only [le_max_left a b, le_max_right a b]
  have hp : (2 : ℝ) < max a b := by linarith only [hpos, hmean, hge]
  convert hp using 1
  norm_num

end FacchineiPang.Chapter04
