/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Numlib.Analysis.Convex.Duality.Polar
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# The tangent cone and the variational inequality

A linear functional nonnegative on all displacements from $x$ to a set $K$ is nonnegative
on its positive tangent cone. On convex sets, the converse holds, so the dual of the
positive tangent cone is the negative normal cone.
-/

open Set
open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {x v : V}

/-- A functional nonnegative on the displacements from $x$ to $K$ is nonnegative on the positive
tangent cone. The set $K$ may be nonconvex. -/
theorem inner_nonneg_on_posTangentConeAt
    (hv : ∀ y ∈ K, 0 ≤ inner ℝ v (y - x)) {d : V} (hd : d ∈ posTangentConeAt K x) :
    0 ≤ inner ℝ v d := by
  have hmin : IsMinOn (innerSL ℝ v) K x := by
    rw [isMinOn_iff]
    intro y hy
    simpa only [innerSL_apply_apply, inner_sub_right, sub_nonneg] using hv y hy
  exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg (innerSL ℝ v).hasFDerivWithinAt hd

/-- At a feasible point of a convex set, the dual cone of the positive tangent cone is the
negative of the normal cone. The normal cone uses the nonpositive polar convention. -/
theorem dual_posTangentConeAt_eq_neg_normalCone (hK : Convex ℝ K) (hx : x ∈ K) :
    (PointedCone.dual (innerₗ V) (posTangentConeAt K x) : Set V) =
      -ConvexAnalysis.normalCone (innerₗ V) K x := by
  ext v
  change v ∈ PointedCone.dual (innerₗ V) (posTangentConeAt K x) ↔ _
  rw [PointedCone.mem_dual, Set.mem_neg, ConvexAnalysis.mem_normalCone]
  simp only [innerₗ_apply_apply, inner_neg_right, neg_nonpos]
  constructor
  · intro hv y hy
    exact hv (sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset hx hy))
  · intro hv d hd
    rw [real_inner_comm]
    exact inner_nonneg_on_posTangentConeAt (fun y hy => by rw [real_inner_comm]; exact hv y hy) hd
