/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Analysis.InnerProductSpace.Spectrum.CompactSpectral.Basis

/-!
# Cocoercivity criteria for forward steps
-/

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- The difference between the identity and a strict contraction is
cocoercive with modulus greater than one half. -/
theorem exists_cocoerciveOnWith_of_contracting_id_sub {H : E → E} {q : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1)
    (h : ∀ x ∈ K, ∀ y ∈ K,
      ‖(x - y) - (H x - H y)‖ ≤ q * ‖x - y‖) :
    ∃ c > (1 / 2 : ℝ), IsCocoerciveOnWith H K c := by
  have hqp : 0 < 1 + q := by linarith only [hq.1]
  have hq2 : 0 < 1 - q ^ 2 := by
    have hp := mul_pos (sub_pos.mpr hq.2) hqp
    nlinarith only [hp]
  let b := (1 - q ^ 2) / (1 + q) ^ 2
  have hb : 0 < b := div_pos hq2 (sq_pos_of_pos hqp)
  have hb' : b * (1 + q) ^ 2 = 1 - q ^ 2 :=
    div_mul_cancel₀ _ (sq_pos_of_pos hqp).ne'
  refine ⟨(1 + b) / 2, by linarith only [hb], ?_⟩
  intro x hx y hy
  let d := x - y
  let u := H x - H y
  change (1 + b) / 2 * ‖u‖ ^ 2 ≤ inner ℝ u d
  have hcon : ‖d - u‖ ≤ q * ‖d‖ := h x hx y hy
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq.1 (norm_nonneg _))).mpr hcon
  rw [norm_sub_sq_real, mul_pow, real_inner_comm u d] at hsq
  have htri : ‖u‖ ≤ (1 + q) * ‖d‖ := by
    rw [show u = d + -(d - u) by abel]
    have ht := norm_add_le d (-(d - u))
    rw [norm_neg] at ht
    linarith only [ht, hcon]
  have hu := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hqp.le (norm_nonneg _))).mpr htri
  rw [mul_pow] at hu
  have hbu : b * ‖u‖ ^ 2 ≤ (1 - q ^ 2) * ‖d‖ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hu hb.le
    rwa [← mul_assoc, hb'] at hh
  nlinarith only [hsq, hbu]

/-- A positive affine operator whose linear part has norm below two is
cocoercive with modulus greater than one half. -/
theorem exists_cocoerciveOnWith_affine_of_isPositive {A : E →L[ℝ] E} (z : E)
    (hA : A.IsPositive) (hbound : ‖A‖ < 2) :
    ∃ c > (1 / 2 : ℝ), IsCocoerciveOnWith (fun x ↦ z + A x) K c := by
  let L := max 1 ‖A‖
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hL₂ : L < 2 := max_lt (by norm_num) hbound
  refine ⟨L⁻¹, ?_, ?_⟩
  · rw [← one_div L]
    exact one_div_lt_one_div_of_lt hL hL₂
  · intro x _ y _
    rw [show z + A x - (z + A y) = A (x - y) by rw [map_sub]; abel]
    have hn : ‖A (x - y)‖ ^ 2 ≤ ‖A‖ * inner ℝ (A (x - y)) (x - y) :=
      hA.norm_apply_sq_le_norm_mul_re_inner _
    have hq := hA.inner_nonneg_left (x - y)
    have hh : ‖A (x - y)‖ ^ 2 ≤ L * inner ℝ (A (x - y)) (x - y) :=
      hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
    rw [inv_mul_eq_div, div_le_iff₀ hL, mul_comm]
    exact hh
