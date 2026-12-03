/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lower norm bounds for homogeneous maps
-/

open Metric Set

/-- A continuous positively homogeneous map on a finite-dimensional normed space that
vanishes only at the origin is bounded below in norm by a positive multiple of the
input norm. The codomain can be any real normed space. -/
theorem exists_pos_mul_norm_le_norm_of_homogeneous
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {N : E → V}
    (hN : Continuous N) (hhom : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t • N x)
    (hnz : ∀ x, x ≠ 0 → N x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖N x‖ := by
  have hsphere {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hm := hsphere hx
      rw [hempty] at hm
      exact hm.elim
  · obtain ⟨d, hd, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hN.norm.continuousOn
    have hd0 : d ≠ 0 := by
      rw [mem_sphere_zero_iff_norm] at hd
      rintro rfl
      norm_num at hd
    refine ⟨‖N d‖, norm_pos_iff.mpr (hnz d hd0), fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hxpos := norm_pos_iff.mpr hx
    have hb := hmin (hsphere hx)
    change ‖N d‖ ≤ ‖N (‖x‖⁻¹ • x)‖ at hb
    rw [hhom _ (inv_nonneg.mpr hxpos.le), norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hxpos, ← div_eq_inv_mul, le_div_iff₀ hxpos] at hb
    exact hb
