/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Numlib.Analysis.Calculus.ContDiff.CompactParametricIntegral
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability

/-!
# Smooth convex inequalities from compact families

Integrating a cube of the positive part gives a single smooth defining
inequality with the same feasible set as a compact continuous family.
-/

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Constrained

private theorem hasDerivAt_max_zero_pow (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ n) ((n : ℝ) * max x 0 ^ (n - 1)) x := by
  have hn' : n - 1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with h | rfl | h
  · have he : (fun t : ℝ ↦ max t 0 ^ n) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h] with t ht
      rw [max_eq_right ht.le, zero_pow (by omega)]
    simpa only [max_eq_right h.le, zero_pow hn', mul_zero] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
  · simp only [max_self, zero_pow hn', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : Continuous (fun t : ℝ ↦ max t 0 ^ (n - 1)) := by fun_prop
    have hl := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hl₀ : Tendsto (fun t : ℝ ↦ max t 0 ^ (n - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [max_self, zero_pow hn'] using hl
    refine hl₀.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : t ≠ 0 := ht
    rw [slope_def_field, max_self, zero_pow (by omega : n ≠ 0), sub_zero, sub_zero]
    rcases lt_or_gt_of_ne ht₀ with ht₁ | ht₁
    · rw [max_eq_right ht₁.le, zero_pow hn', zero_pow (by omega : n ≠ 0), zero_div]
    · rw [max_eq_left ht₁.le]
      exact ((div_eq_iff ht₀).mpr (by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)])).symm
  · have he : (fun t : ℝ ↦ max t 0 ^ n) =ᶠ[𝓝 x] fun t ↦ t ^ n := by
      filter_upwards [lt_mem_nhds h] with t ht
      rw [max_eq_left ht.le]
    simpa only [max_eq_left h.le, id_eq, mul_one] using
      ((hasDerivAt_id x).pow n).congr_of_eventuallyEq he

private theorem contDiff_max_zero_cube :
    ContDiff ℝ 2 (fun t : ℝ ↦ max t 0 ^ 3) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_max_zero_pow 3 (by decide) x).differentiableAt, by simp, ?_⟩
  have h3 : deriv (fun t : ℝ ↦ max t 0 ^ 3) = fun x ↦ 3 * max x 0 ^ 2 :=
    funext fun x ↦ (hasDerivAt_max_zero_pow 3 (by decide) x).deriv
  have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ max t 0 ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_max_zero_pow 2 (by decide) x).differentiableAt, ?_⟩
    have he : deriv (fun t : ℝ ↦ max t 0 ^ 2) = fun x ↦ 2 * max x 0 :=
      funext fun x ↦ by simpa using (hasDerivAt_max_zero_pow 2 (by decide) x).deriv
    rw [he]
    fun_prop
  rw [h3]
  exact contDiff_const.mul h2


/-- The integrated violation of a compact scalar family. -/
noncomputable def integratedConstraint {E : Type*} (F : E × ℝ → ℝ) (a b : ℝ) (x : E) : ℝ :=
  ∫ t in Icc a b, max (F (x, t)) 0 ^ 3

/-- The integrated scalar constraint is nonnegative. -/
theorem integratedConstraint_nonneg {E : Type*} (F : E × ℝ → ℝ) (a b : ℝ) (x : E) :
    0 ≤ integratedConstraint F a b x :=
  integral_nonneg fun t ↦ pow_nonneg (le_max_right (F (x, t)) 0) _

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {a b : ℝ}

/-- A jointly C² family produces a C² integrated constraint. -/
theorem integratedConstraint_contDiff [LocallyCompactSpace E] (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (integratedConstraint F a b) :=
  contDiff_setIntegral_of_contDiff (μ := volume) isCompact_Icc 2 (contDiff_max_zero_cube.comp hF)

omit [NormedSpace ℝ E] in
private theorem continuous_contactCube (hF : Continuous F) (x : E) :
    Continuous (fun t ↦ max (F (x, t)) 0 ^ 3) :=
  ((hF.comp (continuous_const.prodMk continuous_id)).max continuous_const).pow 3

/-- A continuous family of convex inequalities has a convex integrated constraint. -/
theorem integratedConstraint_convexOn (hF : Continuous F)
    (hc : ∀ t : ℝ, ConvexOn ℝ univ (fun x ↦ F (x, t))) :
    ConvexOn ℝ univ (integratedConstraint F a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  let μ := volume.restrict (Icc a b)
  let good (x : E) (t : ℝ) := max (F (x, t)) 0 ^ 3
  have hInt (w : E) : Integrable (good w) μ :=
    (continuous_contactCube hF w).continuousOn.integrableOn_compact isCompact_Icc
  change (∫ t, good (u • x + v • y) t ∂μ) ≤ u * (∫ t, good x t ∂μ) + v * (∫ t, good y t ∂μ)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hInt x).const_mul u) ((hInt y).const_mul v)]
  apply integral_mono (hInt _) (((hInt x).const_mul u).add ((hInt y).const_mul v))
  intro t
  have ht : ConvexOn ℝ univ (fun x ↦ good x t) :=
    ((hc t).sup (convexOn_const 0 convex_univ)).pow (fun _ _ ↦ le_max_right _ _) 3
  exact ht.2 (mem_univ x) (mem_univ y) hu hv huv

omit [NormedSpace ℝ E] in
/-- An integrated constraint is satisfied precisely when all inequalities in
the continuous family on the compact interval are satisfied. -/
theorem inequalityFeasible_integratedConstraint (hab : a < b) (hF : Continuous F) :
    inequalityFeasible (fun _ : Unit ↦ integratedConstraint F a b) =
      {x | ∀ t ∈ Icc a b, F (x, t) ≤ 0} := by
  ext x
  let good (t : ℝ) := max (F (x, t)) 0 ^ 3
  have he : integratedConstraint F a b x = ∫ t in a..b, good t := by
    rw [integratedConstraint, intervalIntegral.integral_of_le hab.le,
      setIntegral_congr_set Ioc_ae_eq_Icc]
  change (∀ _ : Unit, integratedConstraint F a b x ≤ 0) ↔ _
  constructor
  · intro h t ht
    by_contra! hp
    have hpos : 0 < good t := pow_pos (lt_of_lt_of_le hp (le_max_left _ _)) _
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ (0 : ℝ)) (g := good) hab continuous_const.continuousOn
      (continuous_contactCube hF x).continuousOn
      (fun s _ ↦ pow_nonneg (le_max_right (F (x, s)) 0) _) ⟨t, ht, hpos⟩
    rw [← he, le_antisymm (h ()) (integratedConstraint_nonneg F a b x)] at hlt
    simp at hlt
  · intro h _
    unfold integratedConstraint
    have hzero : good =ᵐ[volume.restrict (Icc a b)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp [good, max_eq_right (h t ht)]
    rw [integral_congr_ae hzero, integral_zero]

end Normed

/-- Nonnegative constraint functions have zero gradients throughout their
common feasible set. Their feasible-relative CRCQ therefore holds there. -/
theorem isInequalityCRCQPoint_of_nonnegative {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : ι → E → ℝ} {x : E} (hx : x ∈ inequalityFeasible g) (hg : ∀ i y, 0 ≤ g i y) :
    IsInequalityCRCQPoint g x := by
  have hz (v : E) (hv : v ∈ inequalityFeasible g) (i : ι) : gradient (g i) v = 0 := by
    have hm : IsLocalMin (g i) v :=
      IsMinOn.isLocalMin (s := univ) (fun w _ ↦ (hv i).trans (hg i w)) univ_mem
    rw [gradient, hm.fderiv_eq_zero, map_zero]
  refine ⟨hx, ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := inequalityFeasible g)] with v hv
  intro J _
  have he : (fun i : J ↦ gradient (g i) v) = fun i : J ↦ gradient (g i) x := by
    funext i
    rw [hz v hv, hz x hx]
  rw [he]

end Constrained
