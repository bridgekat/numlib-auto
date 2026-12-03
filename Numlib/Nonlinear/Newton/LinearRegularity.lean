/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.LinearInverseBounds
import Numlib.Nonlinear.Newton.LinearModels
import Numlib.Nonlinear.Newton.UniformModelRemainder

/-!
# Local error bounds and trial steps for nonsingular linear Newton models
-/

open Filter Metric Set Topology

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {G : E → E} {T : E → Set (E →L[ℝ] E)} {a : E}

/-- Uniformly invertible models and first-order approximation at a zero give
an inverse bound for the models and a linear error bound for the residual. -/
theorem IsLinearApproximationAt.exists_inverse_and_residual_bounds
    (hT : IsLinearApproximationAt G T a) (hG : G a = 0)
    (hinj : ∀ A ∈ T a, Function.Injective A) :
    ∃ C > 0,
      (∀ᶠ y in 𝓝 a, ∀ A ∈ T y, ∃ e : E ≃L[ℝ] E,
        (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C) ∧
      (∀ᶠ y in 𝓝 a, ‖y - a‖ ≤ (2 * C) * ‖G y‖) := by
  obtain ⟨C, hC, hi⟩ := exists_eventually_uniformly_invertible_linearModels
    (hT.compact a) hT.upperHemicontinuousAt hinj
  have hInv := hi.mono fun _ hy A ha ↦
    let ⟨e, he, _, hi'⟩ := hy A ha
    show ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C
      from ⟨e, he, hi'⟩
  refine ⟨C, hC, hInv, ?_⟩
  have hRem := hT.approximation.eventually_norm_remainder_le (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [hInv, hRem] with y hy hrem
  obtain ⟨B, hB⟩ := hT.nonempty y
  obtain ⟨e, he, heI⟩ := hy B hB
  have hu : ‖y - a‖ ≤ C * ‖B (y - a)‖ := by
    have hv := (e.symm : E →L[ℝ] E).le_opNorm (e (y - a))
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hv
    rw [← he]
    exact hv.trans (mul_le_mul_of_nonneg_right heI (norm_nonneg _))
  have hBnd : ‖B (y - a)‖ ≤ ‖G y‖ + (1 / (2 * C)) * ‖y - a‖ := by
    have heq : B (y - a) = G y - (G y + B (a - y)) := by
      rw [show a - y = -(y - a) by abel, map_neg]
      abel
    have hbnd : ‖G y + B (a - y)‖ ≤ 1 / (2 * C) * ‖y - a‖ := by
      simpa only [hG, sub_zero] using hrem B (mem_image_of_mem _ hB)
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add_right hbnd _)
  have hh := hu.trans (mul_le_mul_of_nonneg_left hBnd hC.le)
  have hc' : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  rw [mul_add, ← mul_assoc C, hc'] at hh
  linarith only [hh]

omit [FiniteDimensional ℝ E] in
/-- Exact trials of a nonsingular Newton scheme have length bounded by the
residual and a vanishing relative error at approaching centers. -/
theorem IsLinearApproximationAt.exists_superlinear_trials
    (hT : IsLinearApproximationAt G T a) (hG : G a = 0)
    {x : ℕ → E} {H : ℕ → E →L[ℝ] E} (hx : Tendsto x atTop (𝓝 a))
    (hH : ∀ k, H k ∈ T (x k)) {C : ℝ} (hC : 0 < C)
    (hInv : ∀ᶠ y in 𝓝 a, ∀ A ∈ T y, ∃ e : E ≃L[ℝ] E,
      (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C) :
    ∃ v : ℕ → E,
      (∀ᶠ k in atTop, G (x k) + H k (v k) = 0 ∧ ‖v k‖ ≤ C * ‖G (x k)‖) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ‖x k + v k - a‖ ≤ ε * ‖x k - a‖ := by
  classical
  let P (k : ℕ) (e : E ≃L[ℝ] E) :=
    (e : E →L[ℝ] E) = H k ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C
  let e k := if he : ∃ j, P k j then he.choose else ContinuousLinearEquiv.refl ℝ E
  have he : ∀ᶠ k in atTop, P k (e k) := by
    filter_upwards [hx.eventually hInv] with k hk
    have hp' : ∃ j, P k j := hk _ (hH k)
    simpa only [e, dite_eq_left hp'] using hp'.choose_spec
  let v k := (e k).symm (-G (x k))
  have hv : ∀ᶠ k in atTop, G (x k) + H k (v k) = 0 ∧ ‖v k‖ ≤ C * ‖G (x k)‖ := by
    filter_upwards [he] with k hk
    constructor
    · rw [← hk.1]
      change G (x k) + e k ((e k).symm (-G (x k))) = 0
      simp
    · exact ((e k).symm : E →L[ℝ] E).le_opNorm (-G (x k)) |>.trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right hk.2 (norm_nonneg _))
  refine ⟨v, hv, fun ε hε ↦ ?_⟩
  have hRem := hT.approximation.eventually_norm_remainder_le (div_pos hε hC)
  filter_upwards [he, hv, hx.eventually hRem] with k hk hvk hrem
  have hstep : G (x k) + H k (x k + v k - x k) = 0 := by
    rw [add_sub_cancel_left]
    exact hvk.1
  have hbnd : ‖G (x k) + H k (a - x k)‖ ≤ (ε / C) * ‖x k - a‖ := by
    simpa only [hG, sub_zero] using hrem (H k) (mem_image_of_mem _ (hH k))
  calc
    _ ≤ ‖((e k).symm : E →L[ℝ] E)‖ * ‖G (x k) + H k (a - x k)‖ :=
      norm_next_sub_le_of_linearModelStep (e k) hk.1 hstep
    _ ≤ C * ((ε / C) * ‖x k - a‖) := mul_le_mul hk.2 hbnd (norm_nonneg _) hC.le
    _ = _ := by field_simp

end Newton
