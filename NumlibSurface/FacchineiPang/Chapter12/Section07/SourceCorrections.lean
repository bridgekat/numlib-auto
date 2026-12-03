/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Numlib.Analysis.Convex.Function.Indicator
import Numlib.Analysis.Convex.Recession.Function
import Numlib.Analysis.InnerProductSpace.Monotonicity

/-!
# Missing hypotheses in two equation-reduction results

The recession composition requires a closed outer function. Surjectivity
of the Bregman gradient does not compensate for a discontinuous VI field.
-/

open Set Metric ConvexAnalysis
open scoped Topology

namespace FacchineiPang.Chapter12

/-- The printed assumptions of Proposition 12.7.1 of [facchinei2003finite]
do not imply that the composite function is closed. The outer function
is the indicator of the open negative half-line and the inner function
is the identity. -/
theorem counterexample_12_7_1_printed :
    ∃ r φ g : ℝ → EReal,
      ConvexFn r ∧ Monotone r ∧ convexDom r = Iio (0 : ℝ) ∧ recessionFn r 1 = ⊤ ∧
      ClosedProperConvexFn φ ∧ ((range φ) ∩ {y | ∃ t ∈ convexDom r, y = (t : EReal)}).Nonempty ∧
      (∀ x ∈ convexDom φ, g x = r (φ x).toReal) ∧
      (∀ x ∉ convexDom φ, g x = ⊤) ∧ ¬ IsClosed (epi g) := by
  let r := indicatorFn (Iio (0 : ℝ))
  let φ : ℝ → EReal := fun x => (x : EReal)
  have hr : convexDom r = Iio (0 : ℝ) := convexDom_indicatorFn _
  have hmon : Monotone r := by
    intro x y hxy
    by_cases hy : y < 0
    · simp [r, indicatorFn, hy, hxy.trans_lt hy]
    · simp [r, indicatorFn, convexRestrict, hy]
  have hrec : recessionFn r 1 = ⊤ := by
    by_contra hne
    have hmem : (1 : ℝ) ∈ convexDom (recessionFn r) := lt_top_iff_ne_top.mpr hne
    rw [convexDom_eq_fst_image_epi, epi_recessionFn, show r = indicatorFn (Iio (0 : ℝ)) from rfl,
      epi_indicatorFn] at hmem
    obtain ⟨⟨x, t⟩, hxt, hx⟩ := hmem
    change x = 1 at hx
    subst x
    have he := mem_recessionCone.mp hxt (-1, 0)
      (show ((-1, 0) : ℝ × ℝ) ∈ Iio (0 : ℝ) ×ˢ Ici (0 : ℝ) from ⟨by norm_num, by norm_num⟩)
      1 zero_le_one
    have hzero : (-1 : ℝ) + 1 * 1 < 0 := he.1
    norm_num at hzero
  have hp : ClosedProperConvexFn φ := by
    exact closedProperConvexFn_coe_affineMap
      (g := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap) continuous_id
  have hdom : convexDom φ = univ := convexDom_coe _
  refine ⟨r, φ, r, convexFn_indicatorFn.mpr (convex_Iio _), hmon, hr, hrec, hp, ?_, ?_, ?_, ?_⟩
  · exact ⟨φ (-1), mem_range_self _, -1, hr.symm ▸ (by norm_num : (-1 : ℝ) ∈ Iio 0), rfl⟩
  · intro x _
    simp [φ]
  · intro x hx
    rw [hdom] at hx
    exact (hx (mem_univ x)).elim
  · rw [show r = indicatorFn (Iio (0 : ℝ)) from rfl, epi_indicatorFn]
    intro hcl
    have hpre : IsClosed ((fun x : ℝ => (x, (0 : ℝ))) ⁻¹' (Iio (0 : ℝ) ×ˢ Ici (0 : ℝ))) :=
      hcl.preimage (by fun_prop)
    have he : (fun x : ℝ => (x, (0 : ℝ))) ⁻¹' (Iio (0 : ℝ) ×ˢ Ici (0 : ℝ)) = Iio 0 := by
      ext x
      simp
    rw [he] at hpre
    have h₀ : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
      rw [closure_Iio]
      exact (le_rfl : (0 : ℝ) ≤ 0)
    rw [hpre.closure_eq] at h₀
    exact (lt_irrefl (0 : ℝ)) h₀

/-- In the absence of continuity of the VI field, Theorem 12.7.10 of
[facchinei2003finite] can fail even on the real line with a quadratic
Bregman function. An increasing step creates a gap in the image. -/
theorem counterexample_12_7_10_printed :
    ∃ F : ℝ → ℝ, ∃ f : ℝ → ℝ,
      IsMonotoneOperatorOn F (univ : Set ℝ) ∧ StrictConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧ Function.Surjective (gradient f) ∧
      ¬ Function.Surjective (fun x => F x + gradient f x) := by
  let F (x : ℝ) : ℝ := if x < 0 then 0 else 1
  let f (x : ℝ) := x ^ 2 / 2
  have hmono : Monotone F := by
    intro x y hxy
    by_cases hy : y < 0
    · simp [F, hy, hxy.trans_lt hy]
    · by_cases hx : x < 0 <;> simp [F, hx, hy]
  have hstrict : StrictConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    change (a * x + b * y) ^ 2 / 2 < a * (x ^ 2 / 2) + b * (y ^ 2 / 2)
    have hsq : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [show b = 1 - a by linarith only [hab]]
      ring
    linarith only [hid, hsq]
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hg (x : ℝ) : gradient f x = x := by
    have hd : HasDerivAt f x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1
      norm_num [f]
    have he := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := (1 : ℝ))
    rw [hd.hasFDerivAt.fderiv, Real.inner_apply] at he
    simpa using he
  refine ⟨F, f, isMonotoneOperatorOn_iff.mpr ?_, hstrict, hf, fun y => ⟨y, hg y⟩, ?_⟩
  · intro x _ y _
    rw [Real.inner_apply]
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hxy)) (sub_nonpos.mpr hxy)
    · exact mul_nonneg (sub_nonneg.mpr (hmono hyx)) (sub_nonneg.mpr hyx)
  · intro hs
    obtain ⟨x, hx⟩ := hs (1 / 2)
    change F x + gradient f x = 1 / 2 at hx
    rw [hg] at hx
    by_cases h₀ : x < 0
    · simp only [F, ite_eq_left h₀, zero_add] at hx
      linarith only [h₀, hx]
    · simp only [F, ite_eq_right h₀] at hx
      linarith only [not_lt.mp h₀, hx]

end FacchineiPang.Chapter12
