/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.General
import Numlib.Optimization.FischerBurmeister.Estimates

/-!
# Coercivity from superlinear coordinate products
-/

open Bornology Filter Numlib.Optimization

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- If the largest coordinatewise product relative to each reference
point grows faster than the distance, the minimum residual is coercive. -/
theorem tendsto_norm_minResidual_of_superlinear_maxProducts {F : E → E}
    (h : ∀ y : E, ∀ C : ℝ, ∀ᶠ x in cobounded E, ∃ i,
      C < ((x i - y i) * (F x i - F y i)) / ‖x - y‖) :
    Tendsto (fun x ↦ ‖minResidual id F x‖) (cobounded E) atTop := by
  apply tendsto_atTop.mpr
  intro R
  let T := max 0 R
  let y : E := WithLp.toLp 2 (fun _ ↦ T)
  let C := T + ‖F y‖
  have hT : 0 ≤ T := le_max_left _ _
  have hC : 0 ≤ C := add_nonneg hT (norm_nonneg _)
  filter_upwards [h y C] with x hx
  by_contra! hR
  have hm (i : ι) : |min (x i) (F x i)| ≤ T :=
    (((PiLp.norm_apply_le (minResidual id F x) i).trans hR.le).trans (le_max_right _ _))
  obtain ⟨i, hi⟩ := hx
  have hdist : 0 < ‖x - y‖ := by
    by_contra! hs
    rw [le_antisymm hs (norm_nonneg _), div_zero] at hi
    exact hC.not_gt hi
  have hxf := (abs_le.mp (hm i)).1.trans (min_le_right _ _)
  have hbound : (x i - y i) * (F x i - F y i) ≤ C * ‖x - y‖ := by
    have hFy : |F y i| ≤ ‖F y‖ := PiLp.norm_apply_le (F y) i
    have hx' : |x i - y i| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
    rcases le_total (x i) (F x i) with ha | hb
    · have hai : x i ≤ T := (le_abs_self _).trans ((min_eq_left ha ▸ hm i))
      have hy : x i - y i ≤ 0 := sub_nonpos.mpr hai
      have hbnd : -(F x i - F y i) ≤ C := by
        dsimp [C]
        linarith [le_abs_self (F y i)]
      calc
        _ = (-(x i - y i)) * (-(F x i - F y i)) := by ring
        _ ≤ ‖x - y‖ * C :=
          (mul_le_mul_of_nonneg_left hbnd (neg_nonneg.mpr hy)).trans
            (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hx') hC)
        _ = _ := mul_comm _ _
    · have hab : |F x i| ≤ T := min_eq_right hb ▸ hm i
      have hbnd : |F x i - F y i| ≤ C := (abs_sub _ _).trans (add_le_add hab hFy)
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm C]
      exact mul_le_mul hx' hbnd (abs_nonneg _) (norm_nonneg _)
  exact ((lt_div_iff₀ hdist).mp hi).not_ge hbound

private theorem abs_fischerBurmeister_le_abs_chenChenKanzow {q a b : ℝ} (hq : 0 ≤ q) :
    |fischerBurmeister a b| ≤ |chenChenKanzow q a b| := by
  by_cases h : 0 < a ∧ 0 < b
  · have hF := fischerBurmeister_neg_iff.mpr h
    have hpen : 0 ≤ q * max 0 a * max 0 b := by positivity
    have hC : chenChenKanzow q a b < 0 := (sub_le_self _ hpen).trans_lt hF
    rw [abs_of_neg hF, abs_of_neg hC, chenChenKanzow]
    linarith
  · push Not at h
    by_cases ha : 0 < a
    · simp [chenChenKanzow, max_eq_left (h ha)]
    · simp [chenChenKanzow, max_eq_left (le_of_not_gt ha)]

/-- Coercivity of the minimum residual implies coercivity of the
Chen–Chen–Kanzow squared-residual merit. -/
theorem tendsto_euclideanResidualMerit_chenChenKanzow_of_tendsto_norm_minResidual
    {F : E → E} {q : ℝ} (hq : 0 ≤ q)
    (h : Tendsto (fun x ↦ ‖minResidual id F x‖) (cobounded E) atTop) :
    Tendsto (euclideanResidualMerit (fun p ↦ chenChenKanzow q p.1 p.2) F)
      (cobounded E) atTop := by
  let c : ℝ := 2 / (2 + √(2 : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcmp (x : E) :
      c ^ 2 / 2 * ‖minResidual id F x‖ ^ 2 ≤
        euclideanResidualMerit (fun p ↦ chenChenKanzow q p.1 p.2) F x := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, euclideanResidualMerit_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := ((abs_fischerBurmeister_bounds_min (x i) (F x i)).1).trans
      (abs_fischerBurmeister_le_abs_chenChenKanzow hq)
    have hs := pow_le_pow_left₀ (mul_nonneg hc.le (abs_nonneg _)) hi 2
    rw [mul_pow, sq_abs, sq_abs] at hs
    simpa [minResidual_apply, div_mul_eq_mul_div] using (div_le_div_of_nonneg_right hs zero_le_two)
  apply tendsto_atTop_mono hcmp
  exact Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop two_ne_zero).comp h)

end Complementarity
