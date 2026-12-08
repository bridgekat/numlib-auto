/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith
import Numlib.Analysis.Normed.Lp.PiLp

/-!
# Relative error from a complementary pair

The norm of the product residual bounds the relative displacement to a unit
complementarity pair when the primal and dual differences are orthogonal.
-/

open Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace InteriorPoint

/-- If the differences of two pairs are orthogonal and the second pair has unit
coordinate products, a complementarity residual below one bounds the relative
change of the second component. -/
theorem norm_relativeDifference_le_of_complementary {ι : Type*} [Fintype ι]
    (x s xbar sbar : ι → ℝ) (hs : ∀ i, 0 < s i) (hsbar : ∀ i, 0 < sbar i)
    (hcomp : ∀ i, xbar i * sbar i = 1)
    (horth : (x - xbar) ⬝ᵥ (sbar - s) = 0) :
    let η := ‖(WithLp.toLp 2 (fun i => x i * s i - 1) : EuclideanSpace ℝ ι)‖
    η < 1 → ‖(WithLp.toLp 2 (fun i => sbar i / s i - 1) : EuclideanSpace ℝ ι)‖ ≤
      η / (1 - η) := by
  let r : ι → ℝ := fun i => x i * s i - 1
  let q : ι → ℝ := fun i => sbar i / s i - 1
  let η := ‖(WithLp.toLp 2 r : EuclideanSpace ℝ ι)‖
  let R := ‖(WithLp.toLp 2 q : EuclideanSpace ℝ ι)‖
  change η < 1 → R ≤ η / (1 - η)
  intro hη
  have hR₀ : 0 ≤ R := norm_nonneg _
  have hη₀ : 0 ≤ η := norm_nonneg _
  have ha (i : ι) : xbar i = (sbar i)⁻¹ := by
    calc
      xbar i = (xbar i * sbar i) / sbar i := (mul_div_cancel_right₀ _ (hsbar i).ne').symm
      _ = _ := by rw [hcomp, one_div]
  have hbase (i : ι) : 1 + q i = sbar i / s i := by dsimp [q]; ring
  have hpos (i : ι) : 0 < 1 + q i := by rw [hbase]; exact div_pos (hsbar i) (hs i)
  have hterm (i : ι) : r i * q i + (q i) ^ 2 / (1 + q i) =
      (x i - xbar i) * (sbar i - s i) := by
    rw [hbase, ha]
    dsimp [r, q]
    field_simp [(hs i).ne', (hsbar i).ne']
    ring
  have hsum : (∑ i, (q i) ^ 2 / (1 + q i)) = -(r ⬝ᵥ q) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hterm i)
    rw [Finset.sum_add_distrib] at h
    change (r ⬝ᵥ q) + (∑ i, (q i) ^ 2 / (1 + q i)) =
      (x - xbar) ⬝ᵥ (sbar - s) at h
    rw [horth] at h
    linarith only [h]
  have hinner : |r ⬝ᵥ q| ≤ η * R := by
    have h := abs_real_inner_le_norm (WithLp.toLp 2 r : EuclideanSpace ℝ ι)
      (WithLp.toLp 2 q : EuclideanSpace ℝ ι)
    simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] using h
  have hbound : R ^ 2 / (1 + R) ≤ ∑ i, (q i) ^ 2 / (1 + q i) := by
    have he : R ^ 2 = ∑ i, q i ^ 2 := by
      change ‖(WithLp.toLp 2 q : EuclideanSpace ℝ ι)‖ ^ 2 = _
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [he, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    apply div_le_div_of_nonneg_left (sq_nonneg _) (hpos i)
    apply add_le_add le_rfl
    exact (le_abs_self (q i)).trans (PiLp.norm_apply_le (WithLp.toLp 2 q) i)
  have hlinear : R ^ 2 / (1 + R) ≤ η * R :=
    hbound.trans (hsum ▸ (neg_le_abs (r ⬝ᵥ q)).trans hinner)
  by_cases hR : R = 0
  · rw [hR]
    exact div_nonneg hη₀ (sub_nonneg.mpr hη.le)
  · have hRpos : 0 < R := lt_of_le_of_ne hR₀ (Ne.symm hR)
    have hdiv : R / (1 + R) ≤ η := by
      apply le_of_mul_le_mul_left _ hRpos
      calc
        R * (R / (1 + R)) = R ^ 2 / (1 + R) := by ring
        _ ≤ η * R := hlinear
        _ = R * η := mul_comm _ _
    have hmul := (div_le_iff₀ (by linarith only [hR₀] : 0 < 1 + R)).mp hdiv
    apply (le_div_iff₀ (sub_pos.mpr hη)).mpr
    linarith only [hmul]

end InteriorPoint
