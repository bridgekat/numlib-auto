/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.ThirdParty.FixedPoint.Brouwer

/-!
# Surjectivity of a norm-coercive map with a radial sign condition
-/

open Bornology Metric Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous map with bounded norm sublevels is surjective if the displacement
from its value at the origin is never a strictly negative multiple of the input. -/
theorem surjective_of_bounded_normSublevels_of_no_negative_radial {F : V → V}
    (hF : Continuous F) (hb : ∀ r : ℝ, IsBounded {x | ‖F x‖ ≤ r})
    (hRadial : ∀ (x : V) (c : ℝ), x ≠ 0 → 0 < c → F x - F 0 ≠ -(c • x)) :
    Function.Surjective F := by
  intro y
  by_contra! hy
  let b := F 0 - y
  obtain ⟨R, hR, hbound⟩ := (hb (‖y‖ + ‖b‖)).exists_pos_norm_le
  let r := R + 1
  have hr : 0 < r := by dsimp [r]; linarith
  let B := closedBall (0 : V) r
  let t (x : V) := max 0 (‖x‖ - R)
  let H (x : V) := F x - y - t x • b
  have hHc : Continuous H := by fun_prop
  have ht_le (x : B) : t x ≤ 1 := by
    have hx : ‖(x : V)‖ ≤ r := by
      have hx := x.property
      change (x : V) ∈ closedBall 0 r at hx
      rwa [mem_closedBall, dist_zero_right] at hx
    exact max_le zero_le_one (by dsimp [r] at hx; linarith)
  have hH (x : B) : H x ≠ 0 := by
    intro h
    have hEq : F x = y + t x • b := by
      have hh := sub_eq_zero.mp h
      calc
        F x = (F x - y) + y := (sub_add_cancel _ _).symm
        _ = y + t x • b := by rw [hh, add_comm]
    have hnorm : ‖F x‖ ≤ ‖y‖ + ‖b‖ := by
      rw [hEq]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht_le x)
    have hxR : ‖(x : V)‖ ≤ R := hbound x hnorm
    have ht : t x = 0 := max_eq_left (sub_nonpos.mpr hxR)
    exact hy x (by simpa [ht] using hEq)
  let W (x : B) : V := (-(r / ‖H x‖)) • H x
  have hW (x : B) : ‖W x‖ = r := by
    rw [show W x = -(r / ‖H x‖) • H x from rfl, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (norm_pos_iff.mpr (hH x))), div_mul_cancel₀]
    exact norm_ne_zero_iff.mpr (hH x)
  have hWc : Continuous W :=
    ((continuous_const.div (hHc.comp continuous_subtype_val).norm
      (fun x ↦ norm_ne_zero_iff.mpr (hH x))).neg.smul
      (hHc.comp continuous_subtype_val))
  have hWB (x : B) : W x ∈ B := by
    simp [B, mem_closedBall, dist_zero_right, hW x]
  let f : C(B, B) := ⟨fun x ↦ ⟨W x, hWB x⟩, hWc.subtype_mk hWB⟩
  obtain ⟨x, hfix⟩ := Numlib.FixedPoint.brouwer_fixed_point B (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨0, mem_closedBall_self hr.le⟩ f
  have hWx : W x = ↑x := congrArg Subtype.val hfix
  have hxnorm : ‖(x : V)‖ = r := by rw [← hWx, hW]
  have hxt : t x = 1 := by
    change max 0 (‖(x : V)‖ - R) = 1
    rw [hxnorm, show r - R = 1 by dsimp [r]; ring, max_eq_right zero_le_one]
  refine hRadial x (‖H x‖ / r) (norm_pos_iff.mp (hxnorm ▸ hr))
    (div_pos (norm_pos_iff.mpr (hH x)) hr) ?_
  have he : H x = F x - F 0 := by
    change F x - y - t x • b = _
    rw [hxt, one_smul]
    dsimp [b]
    abel
  rw [← he]
  calc
    H x = -((‖H x‖ / r) • W x) := by
      change H x = -((‖H x‖ / r) • (-(r / ‖H x‖)) • H x)
      rw [smul_smul, show ‖H x‖ / r * -(r / ‖H x‖) = -1 by
        field_simp [hr.ne', norm_ne_zero_iff.mpr (hH x)], neg_one_smul, neg_neg]
    _ = _ := by rw [hWx]
