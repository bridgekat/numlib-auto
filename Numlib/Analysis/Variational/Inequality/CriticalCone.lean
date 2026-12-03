/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.TangentCone.Real
import Numlib.Analysis.Convex.Duality.PolarRelativeInterior
import Numlib.Analysis.Variational.Inequality.NormalCone
import Numlib.Analysis.Variational.Inequality.Tangent

/-!
# Critical cones of variational inequalities

At a point with an associated normal vector, the critical cone consists of the tangent directions
orthogonal to that normal. Nondegeneracy of a variational inequality solution is expressed by the
normal belonging to the relative interior of the normal cone.
-/

open Set

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **critical cone** at $x$ of a set $K$ with normal vector $v$ consists of the positive
tangent directions $d$ with $\langle d,v\rangle = 0$. -/
def criticalConeAt (K : Set E) (x v : E) : Set E :=
  posTangentConeAt K x ∩ {d | inner ℝ d v = 0}

/-- Membership in the critical cone means both tangency and orthogonality to the given normal. -/
@[simp]
theorem mem_criticalConeAt {K : Set E} {x v d : E} :
    d ∈ criticalConeAt K x v ↔ d ∈ posTangentConeAt K x ∧ inner ℝ d v = 0 :=
  Iff.rfl

/-- For the zero normal, the critical cone is the positive tangent cone. -/
@[simp]
theorem criticalConeAt_zero (K : Set E) (x : E) :
    criticalConeAt K x 0 = posTangentConeAt K x := by
  ext d
  simp

/-- A **nondegenerate solution** of the variational inequality for $F$ on $K$ is a solution $x$
such that $-F(x)$ belongs to the relative interior of the normal cone to $K$ at $x$. -/
def IsNondegenerateVISolution (K : Set E) (F : E → E) (x : E) : Prop :=
  IsVariationalInequalitySolution F 0 0 K x ∧ -F x ∈ intrinsicInterior ℝ (normalCone (innerₗ E) K x)


/-- On a convex set, the normal cone at a feasible point is the nonpositive polar of the
positive tangent cone there. -/
theorem normalCone_eq_polarCone_posTangentConeAt {K : Set E} {x : E}
    (hK : Convex ℝ K) (hx : x ∈ K) :
    normalCone (innerₗ E) K x = polarCone (innerₗ E) (posTangentConeAt K x) := by
  ext w
  simp only [mem_normalCone, mem_polarCone, innerₗ_apply_apply]
  constructor
  · intro hw d hd
    have hn := inner_nonneg_on_posTangentConeAt (v := -w) (fun y hy ↦ ?_) hd
    · rwa [inner_neg_left, neg_nonneg, real_inner_comm] at hn
    · rw [inner_neg_left, neg_nonneg, real_inner_comm]
      exact hw y hy
  · intro hw y hy
    exact hw _ (sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset hx hy))

end ConvexAnalysis
