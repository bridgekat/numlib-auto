/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section03

/-!
# Elman, Silvester and Wathen, Chapter 6: Interval residual-free bubbles in either wind direction

This module accompanies Chapter 6 of [elman2014finite]. The interval unit-load bubble for either
wind direction, with its quadratic diffusion profile at zero wind.
-/

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

/-- The interval unit-load bubble for either wind direction, with its
quadratic diffusion profile at zero wind. -/
def intervalBubbleAllWinds (h ε w : ℝ) : ℝ → ℝ :=
  if w < 0 then fun x => intervalBubble h ε (-w) (h - x)
  else if w = 0 then fun x => x * (h - x) / (2 * ε)
  else intervalBubble h ε w

private theorem reflected_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h x : ℝ) :
    deriv (fun y => f (h - y)) x = -deriv f (h - x) := by
  have hd := ((hf (h - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub h)).deriv
  change deriv (f ∘ fun y => h - y) x = _
  simpa only [id_eq, mul_neg, mul_one] using hd

private theorem reflected_deriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h x : ℝ) :
    deriv (deriv (fun y => f (h - y))) x = deriv (deriv f) (h - x) := by
  rw [show deriv (fun y => f (h - y)) = fun y => -deriv f (h - y) from
    funext (reflected_deriv (hf.differentiable (by norm_num)) h)]
  have hd := ((hf.differentiable_deriv_two (h - x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_sub h)).neg.deriv
  change deriv (-(deriv f ∘ fun y => h - y)) x = _
  simpa only [id_eq, mul_neg, mul_one, neg_neg] using hd

private theorem zeroWindBubble_deriv (h ε x : ℝ) :
    deriv (fun y => y * (h - y) / (2 * ε)) x = (h - 2 * x) / (2 * ε) := by
  have hd := (((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub h)).div_const (2 * ε)).deriv
  change deriv (fun y => y * (h - y) / (2 * ε)) x =
    (1 * (h - x) + x * (-1)) / (2 * ε) at hd
  rw [hd]
  congr 1
  ring

private theorem zeroWindBubble_deriv_two (h ε x : ℝ) :
    deriv (deriv (fun y => y * (h - y) / (2 * ε))) x = (-2) / (2 * ε) := by
  rw [show deriv (fun y => y * (h - y) / (2 * ε)) = fun y => (h - 2 * y) / (2 * ε) from
    funext (zeroWindBubble_deriv h ε)]
  simpa only [id_eq, mul_one] using
    ((((hasDerivAt_id x).const_mul 2).const_sub h).div_const (2 * ε)).deriv

/-- The exact interval solution of the unit-residual problem (6.30)
and homogeneous endpoint values, for every constant wind. -/
theorem intervalBubbleAllWinds_solves {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (w : ℝ) :
    intervalBubbleAllWinds h ε w 0 = 0 ∧ intervalBubbleAllWinds h ε w h = 0 ∧
      ∀ x : ℝ, -ε * deriv (deriv (intervalBubbleAllWinds h ε w)) x +
        w * deriv (intervalBubbleAllWinds h ε w) x = 1 := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · obtain ⟨h₀, h₁, he⟩ := intervalBubble_solves hh hε (neg_pos.mpr hw)
    have hd := intervalBubble_contDiff h ε (-w) 2
    simp only [intervalBubbleAllWinds, ite_eq_left hw, sub_zero, sub_self, h₀, h₁, true_and]
    intro x
    rw [reflected_deriv_two hd, reflected_deriv (hd.differentiable (by norm_num))]
    linarith only [he (h - x)]
  · simp only [intervalBubbleAllWinds, lt_self_iff_false, ite_false, ite_true,
      sub_self, zero_mul, mul_zero, zero_div, add_zero, true_and]
    intro x
    rw [zeroWindBubble_deriv_two]
    field_simp [hε.ne']
  · simpa only [intervalBubbleAllWinds, ite_eq_right (not_lt_of_gt hw), ite_eq_right hw.ne'] using
      intervalBubble_solves hh hε hw

/-- The interval bubble is strictly positive at each interior point,
including for a reversed wind or pure diffusion. -/
theorem intervalBubbleAllWinds_pos {h ε w x : ℝ} (hε : 0 < ε) (hx₀ : 0 < x) (hx₁ : x < h) :
    0 < intervalBubbleAllWinds h ε w x := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · rw [intervalBubbleAllWinds, ite_eq_left hw]
    exact intervalBubble_pos hε (neg_pos.mpr hw) (sub_pos.mpr hx₁) (sub_lt_self h hx₀)
  · simp only [intervalBubbleAllWinds, lt_self_iff_false, ite_false, ite_true]
    exact div_pos (mul_pos hx₀ (sub_pos.mpr hx₁)) (by positivity)
  · rw [intervalBubbleAllWinds, ite_eq_right (not_lt_of_gt hw), ite_eq_right hw.ne']
    exact intervalBubble_pos hε hw hx₀ hx₁

end
end ElmanSilvesterWathen.Chapter06
