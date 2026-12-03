/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar estimates for the linearly constrained equation method -/

namespace FacchineiPang.Chapter12

/-- Both parts of Lemma 12.7.17 of [facchinei2003finite]. -/
theorem lemma_12_7_17 (s t u : ℝ) (_hs : 0 < s) (ht : 0 < t) (hu : 0 ≤ u) :
    (s - t) * (3 * u - 2 * t - s) ≤ (t - u) * (2 * t - s - s ^ 2 / t) ∧
      3 / 2 * ((u - t) ^ 2 - (u - s) ^ 2) + 1 / 2 * (t - s) ^ 2 ≤
        (t - u) * (2 * t - s - s ^ 2 / t) := by
  have hid : (t - u) * (2 * t - s - s ^ 2 / t) -
      (s - t) * (3 * u - 2 * t - s) = u * (s - t) ^ 2 / t := by
    field_simp [ht.ne']
    ring
  have hn : 0 ≤ u * (s - t) ^ 2 / t :=
    div_nonneg (mul_nonneg hu (sq_nonneg _)) ht.le
  have h : (s - t) * (3 * u - 2 * t - s) ≤ (t - u) * (2 * t - s - s ^ 2 / t) :=
    sub_nonneg.mp (hid ▸ hn)
  refine ⟨h, ?_⟩
  convert h using 1
  ring

end FacchineiPang.Chapter12
