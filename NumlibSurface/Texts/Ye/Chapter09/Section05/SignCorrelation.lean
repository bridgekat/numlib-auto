/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import NumlibSurface.Texts.Ye.Chapter09.Section05.SignRounding

/-!
# Ye, Section 9.5.2: Planar sign correlation

The two projections have opposite signs over two arcs of length equal to
the angle between their directions. Polar coordinates separate this angular
calculation from any radial weight.
-/

open MeasureTheory Set
open scoped Real

namespace Ye

private theorem sign_measurable : Measurable quadraticBoxSign :=
  measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

private theorem sign_norm (x : ℝ) : ‖quadraticBoxSign x‖ = 1 := by
  unfold quadraticBoxSign
  split_ifs <;> norm_num

private theorem sign_mul_of_pos {r : ℝ} (hr : 0 < r) (x : ℝ) :
    quadraticBoxSign (r * x) = quadraticBoxSign x := by
  simp [quadraticBoxSign, mul_nonneg_iff_of_pos_left hr]

private noncomputable def angularSignProduct (α : ℝ) (t : ℝ) : ℝ :=
  quadraticBoxSign (Real.cos t) * quadraticBoxSign (Real.cos (t - α))

private theorem angularSignProduct_integrable (α a b : ℝ) :
    IntervalIntegrable (angularSignProduct α) volume a b := by
  rw [intervalIntegrable_iff]
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [uIoc]; exact measure_Ioc_lt_top.ne)
  refine Integrable.of_bound ?_ 1 ?_
  · exact ((sign_measurable.comp Real.continuous_cos.measurable).mul
      (sign_measurable.comp (Real.continuous_cos.measurable.comp
        (measurable_id.sub_const α)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t ↦ by
      simp only [angularSignProduct, norm_mul, sign_norm, one_mul, le_refl]

private theorem integral_eq_const_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Ioo a b, f t = c) : (∫ t in a..b, f t) = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ _ in Ioo a b, c := setIntegral_congr_fun measurableSet_Ioo hf
    _ = _ := by rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
                simp [smul_eq_mul]

private theorem angularSignProduct_integral {α : ℝ} (hα₀ : 0 ≤ α) (hαπ : α ≤ π) :
    (∫ t in Ioo (-π) π, angularSignProduct α t) = 2 * π - 4 * α := by
  let a := -(π / 2)
  let b := α - π / 2
  let c := π / 2
  let d := α + π / 2
  let e := π + π / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hbc : b ≤ c := by dsimp [b, c]; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hde : d ≤ e := by dsimp [d, e]; linarith
  have hp : Function.Periodic (angularSignProduct α) (2 * π) := by
    intro t
    unfold angularSignProduct
    rw [Real.cos_add_two_pi, show t + 2 * π - α = t - α + 2 * π by ring,
      Real.cos_add_two_pi]
  have hshift : (∫ t in Ioo (-π) π, angularSignProduct α t) =
      ∫ t in a..e, angularSignProduct α t := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -π ≤ π)]
    have h := hp.intervalIntegral_add_eq (-π) a
    rw [show -π + 2 * π = π by ring, show a + 2 * π = e by dsimp [a, e]; ring] at h
    exact h
  have h₁ : (∫ t in a..b, angularSignProduct α t) = (b - a) * (-1) := by
    apply integral_eq_const_on_Ioo hab
    intro t ht
    have hc₁ : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
      ⟨ht.1, ht.2.trans_le hbc⟩
    have hc₂ : Real.cos (t - α) < 0 := by
      rw [← Real.cos_neg (t - α)]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt
        (by have := ht.2; dsimp [b] at this; linarith)
        (by have := ht.1; dsimp [a] at this; linarith)
    simp [angularSignProduct, quadraticBoxSign, hc₁.le, hc₂.not_ge]
  have h₂ : (∫ t in b..c, angularSignProduct α t) = (c - b) * 1 := by
    apply integral_eq_const_on_Ioo hbc
    intro t ht
    have hc₁ : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨hab.trans_lt ht.1, ht.2⟩
    have hc₂ : 0 < Real.cos (t - α) := Real.cos_pos_of_mem_Ioo
      ⟨by have := ht.1; dsimp [b] at this; linarith,
        by have := ht.2; dsimp [c] at this; linarith⟩
    simp [angularSignProduct, quadraticBoxSign, hc₁.le, hc₂.le]
  have h₃ : (∫ t in c..d, angularSignProduct α t) = (d - c) * (-1) := by
    apply integral_eq_const_on_Ioo hcd
    intro t ht
    have hc₁ : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (ht.2.trans_le hde)
    have hc₂ : 0 < Real.cos (t - α) := Real.cos_pos_of_mem_Ioo
      ⟨by have := ht.1; dsimp [c] at this; linarith,
        by have := ht.2; dsimp [d] at this; linarith⟩
    simp [angularSignProduct, quadraticBoxSign, hc₁.not_ge, hc₂.le]
  have h₄ : (∫ t in d..e, angularSignProduct α t) = (e - d) * 1 := by
    apply integral_eq_const_on_Ioo hde
    intro t ht
    have hc₁ : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (hcd.trans_lt ht.1) ht.2
    have hc₂ : Real.cos (t - α) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by have := ht.1; dsimp [d] at this; linarith)
      (by have := ht.2; dsimp [e] at this; linarith)
    simp [angularSignProduct, quadraticBoxSign, hc₁.not_ge, hc₂.not_ge]
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (angularSignProduct_integrable α a d) (angularSignProduct_integrable α d e),
    ← intervalIntegral.integral_add_adjacent_intervals
      (angularSignProduct_integrable α a c) (angularSignProduct_integrable α c d),
    ← intervalIntegral.integral_add_adjacent_intervals
      (angularSignProduct_integrable α a b) (angularSignProduct_integrable α b c),
    h₁, h₂, h₃, h₄]
  dsimp [a, b, c, d, e]
  ring

/-- **Theorem 9.32** of [ye1997interior], planar angle calculation. The
product of signs of projections onto unit directions at angle $α$ averages
to $1-2α/π$ against any radial planar weight. -/
theorem quadraticBox_signCorrelation_radialPlanar (h : ℝ → ℝ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hαπ : α ≤ π) :
    (∫ p : ℝ × ℝ, h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) *
      (quadraticBoxSign p.1 * quadraticBoxSign (Real.cos α * p.1 + Real.sin α * p.2))) =
      (1 - 2 * α / π) * ∫ p : ℝ × ℝ, h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
  have hrad (r t : ℝ) (hr : 0 < r) :
      √((r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2) = r := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
  have hcoef (r t : ℝ) :
      Real.cos α * (r * Real.cos t) + Real.sin α * (r * Real.sin t) =
        r * Real.cos (t - α) := by rw [Real.cos_sub]; ring
  have hpolar := integral_comp_polarCoord_symm
    (fun p : ℝ × ℝ ↦ h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) *
      (quadraticBoxSign p.1 * quadraticBoxSign (Real.cos α * p.1 + Real.sin α * p.2)))
  have hpolar' := integral_comp_polarCoord_symm
    (fun p : ℝ × ℝ ↦ h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
  rw [← hpolar, ← hpolar', polarCoord_target]
  have hs :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        p.1 • (h (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) *
          (quadraticBoxSign (polarCoord.symm p).1 *
            quadraticBoxSign (Real.cos α * (polarCoord.symm p).1 +
              Real.sin α * (polarCoord.symm p).2)))) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (p.1 * h p.1) * angularSignProduct α p.2 := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [hrad _ _ hr, hcoef, sign_mul_of_pos hr, sign_mul_of_pos hr, mul_assoc]
    rfl
  have hs' :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        p.1 • h (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (p.1 * h p.1) * (1 : ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    rw [hrad _ _ hr]
  rw [hs, hs', Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ ↦ r * h r) (angularSignProduct α),
    setIntegral_prod_mul (fun r : ℝ ↦ r * h r) (fun _ : ℝ ↦ (1 : ℝ)),
    angularSignProduct_integral hα₀ hαπ, setIntegral_const, Real.volume_real_Ioo]
  have hpi : 0 ≤ π - -π := by linarith only [Real.pi_pos]
  simp only [smul_eq_mul, mul_one, max_eq_left hpi]
  field_simp [Real.pi_ne_zero]
  ring

end Ye
