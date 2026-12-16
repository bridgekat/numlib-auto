/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Numlib.Analysis.Convex.Subdifferential.Rademacher

/-!
# Gradients of minimizers of differentiable convex functions

The gradient at a minimizer gives a supporting affine function, with which
every other minimizer has the same value and gradient.
-/

open ConvexAnalysis Filter InnerProductSpace Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D K : Set E} {f : E → ℝ} {G : E → E} {a : E}

/-- On a convex feasible set, minimizers of a differentiable convex objective have a
common gradient and lie in its supporting hyperplane at any chosen minimizer. -/
theorem minimizers_eq_of_hasGradientAt_convexOn
    (ho : IsOpen D) (hf : ConvexOn ℝ D f) (hK : Convex ℝ K) (hKD : K ⊆ D)
    (hG : ∀ x ∈ D, HasGradientAt f (G x) x) (ha : a ∈ K) (hmin : IsMinOn f K a) :
    {x ∈ K | IsMinOn f K x} = {x ∈ K | G x = G a ∧ inner ℝ (G a) (x - a) = 0} := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let fD : E → EReal := convexRestrict D fun y => (f y : EReal)
  have hcf : ConvexFn fD := hf.convexFn_convexRestrict_coe
  have hsub (y : E) (hy : y ∈ D) : subdifferential (innerₗ E) fD y = {G y} := by
    have hg : HasGradientAtFn fD (toDual ℝ E (G y)) y := by
      refine ⟨f, ?_, (hG y hy).hasFDerivAt⟩
      filter_upwards [ho.mem_nhds hy] with z hz
      exact convexRestrict_of_mem hz
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      subdifferential_innerL_eq_singleton hcf hg
  have hsupp (y : E) (hy : y ∈ D) (z : E) (hz : z ∈ D) :
      f y + inner ℝ (G y) (z - y) ≤ f z := by
    have hh : G y ∈ subdifferential (innerₗ E) fD y := by rw [hsub y hy]; exact mem_singleton _
    have hh' := mem_subdifferential.mp hh z
    change convexRestrict D (fun w => (f w : EReal)) y +
      ((innerₗ E (z - y) (G y) : ℝ) : EReal) ≤ convexRestrict D (fun w => (f w : EReal)) z at hh'
    rwa [convexRestrict_of_mem hy, convexRestrict_of_mem hz, innerₗ_apply_apply,
      real_inner_comm (G y) (z - y), ← EReal.coe_add, EReal.coe_le_coe_iff] at hh'
  ext x
  constructor
  · rintro ⟨hx, hxmin⟩
    have hfx : f x = f a := (hxmin ha).antisymm (hmin hx)
    have horth : inner ℝ (G a) (x - a) = 0 := by
      have hge := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
        (hG a (hKD ha)).hasFDerivAt.hasFDerivWithinAt
        (sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset ha hx))
      have hle := hsupp a (hKD ha) x (hKD hx)
      rw [toDual_apply_apply] at hge
      linarith only [hfx, hge, hle]
    have hmem : G a ∈ subdifferential (innerₗ E) fD x := by
      rw [mem_subdifferential]
      intro z
      by_cases hz : z ∈ D
      · change convexRestrict D (fun w => (f w : EReal)) x +
          ((innerₗ E (z - x) (G a) : ℝ) : EReal) ≤
            convexRestrict D (fun w => (f w : EReal)) z
        rw [convexRestrict_of_mem (hKD hx), convexRestrict_of_mem hz, innerₗ_apply_apply,
          real_inner_comm (G a) (z - x), ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hh := hsupp a (hKD ha) z hz
        rw [show z - a = (z - x) + (x - a) by abel, inner_add_right, horth, add_zero] at hh
        simpa only [hfx] using hh
      · change _ ≤ convexRestrict D (fun w => (f w : EReal)) z
        rw [convexRestrict_of_notMem hz]
        exact le_top
    rw [hsub x (hKD hx), mem_singleton_iff] at hmem
    exact ⟨hx, hmem.symm, horth⟩
  · rintro ⟨hx, he, horth⟩
    have hh := hsupp x (hKD hx) a (hKD ha)
    rw [he, ← neg_sub x a, inner_neg_right, horth, neg_zero, add_zero] at hh
    exact ⟨hx, fun y hy => hh.trans (hmin hy)⟩
