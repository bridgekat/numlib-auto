/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Numlib.Analysis.Convex.Duality.Polar

/-!
# Lineality and interior of inner dual cones

The lineality space of the inner dual of a set is the orthogonal complement of the
set's span. For a closed convex cone, bipolarity identifies the span of its dual with
the orthogonal complement of its lineality space. In finite dimension, the nonempty
interior criterion for convex cones then relates salience and solidity under duality.
-/

open Set ConvexAnalysis

namespace PointedCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A cone is salient precisely when its lineality submodule is trivial. -/
theorem salient_iff_lineal_eq_bot (C : PointedCone ℝ E) :
    (C : ConvexCone ℝ E).Salient ↔ C.lineal = ⊥ := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h x hx
    by_contra hne
    exact h x hx.1 hne hx.2
  · intro h x hx hne hneg
    exact hne (h x ⟨hx, hneg⟩)

/-- The lineality space of the inner dual of a set is the orthogonal complement of its
linear span. Indeed, belonging to both the dual cone and its negative means that the
inner product with every element of the set vanishes. -/
theorem lineal_innerDual_eq_orthogonal_span (s : Set E) :
    (dual (innerₗ E) s).lineal = (Submodule.span ℝ s)ᗮ := by
  ext v
  rw [mem_lineal, Submodule.mem_orthogonal]
  constructor
  · intro hv
    let B := (innerₗ E).flip v
    have hspan : Submodule.span ℝ s ≤ LinearMap.ker B := by
      refine Submodule.span_le.mpr fun y hy => ?_
      have hpos := mem_dual.mp hv.1 hy
      have hneg := mem_dual.mp hv.2 hy
      simp only [innerₗ_apply_apply, inner_neg_right, neg_nonneg] at hpos hneg
      exact le_antisymm hneg hpos
    exact fun y hy => hspan hy
  · intro h
    refine ⟨mem_dual.mpr fun {y} hy => ?_, mem_dual.mpr fun {y} hy => ?_⟩
    · rw [innerₗ_apply_apply, h y (Submodule.subset_span hy)]
    · rw [innerₗ_apply_apply, inner_neg_right, h y (Submodule.subset_span hy), neg_zero]

open Pointwise in
/-- The inner dual of the inner dual of a closed convex cone is the original cone. -/
theorem innerDual_innerDual_eq_of_isClosed [CompleteSpace E] (C : PointedCone ℝ E)
    (hC : IsClosed (C : Set E)) : dual (innerₗ E) (dual (innerₗ E) (C : Set E) : Set E) = C := by
  apply SetLike.coe_injective
  have h := neg_polarCone_neg_polarCone_pointedCone (B := innerₗ E) C hC
  simpa only [flip_innerₗ, polarCone_eq_neg_dual, neg_neg] using h

variable [FiniteDimensional ℝ E]

/-- The span of the dual of a closed finite-dimensional convex cone is the orthogonal
complement of the cone's lineality space. -/
theorem span_innerDual_eq_orthogonal_lineal (C : PointedCone ℝ E) (hC : IsClosed (C : Set E)) :
    Submodule.span ℝ (dual (innerₗ E) (C : Set E) : Set E) = C.linealᗮ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have h := lineal_innerDual_eq_orthogonal_span (dual (innerₗ E) (C : Set E) : Set E)
  rw [innerDual_innerDual_eq_of_isClosed C hC] at h
  rw [h, Submodule.orthogonal_orthogonal]

/-- In finite dimension, a convex cone has nonempty interior if and only if its
linear span is the whole space. -/
theorem interior_nonempty_iff_span_eq_top (C : PointedCone ℝ E) :
    (interior (C : Set E)).Nonempty ↔ Submodule.span ℝ (C : Set E) = ⊤ := by
  have hconv : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  rw [hconv.interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ C.zero_mem),
    ← Submodule.toAffineSubspace_top, Submodule.toAffineSubspace_injective.eq_iff]

/-- A finite-dimensional convex cone has nonempty interior if and only if its
inner dual is salient. -/
theorem interior_nonempty_iff_salient_innerDual (C : PointedCone ℝ E) :
    (interior (C : Set E)).Nonempty ↔
      (dual (innerₗ E) (C : Set E) : ConvexCone ℝ E).Salient := by
  rw [interior_nonempty_iff_span_eq_top, salient_iff_lineal_eq_bot,
    lineal_innerDual_eq_orthogonal_span, Submodule.orthogonal_eq_bot_iff]

/-- A closed finite-dimensional convex cone is salient if and only if its
inner dual has nonempty interior. -/
theorem salient_iff_interior_nonempty_innerDual (C : PointedCone ℝ E) (hC : IsClosed (C : Set E)) :
    (C : ConvexCone ℝ E).Salient ↔ (interior (dual (innerₗ E) (C : Set E) : Set E)).Nonempty := by
  let _ := FiniteDimensional.completeSpace ℝ E
  rw [interior_nonempty_iff_salient_innerDual, innerDual_innerDual_eq_of_isClosed C hC]

end PointedCone
