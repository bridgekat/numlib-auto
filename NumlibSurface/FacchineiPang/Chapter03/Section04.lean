/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter03.Section03

/-!
# Nondegenerate solutions

Section 3.4 of [facchinei2003finite] characterizes nondegenerate solutions in terms
of the relative interior of the normal cone and the geometry of the critical cone.
-/

open Set ConvexAnalysis FacchineiPang.Chapter01

namespace FacchineiPang.Chapter03

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 3.4.1** of [facchinei2003finite]. A nondegenerate solution has its
negative field value in the relative interior of the normal cone. -/
abbrev definition_3_4_1 (K : Set E) (F : E → E) (x : E) : Prop :=
  IsNondegenerateVISolution K F x

/-- **Definition 3.4.1** of [facchinei2003finite]. A degenerate solution is a
solution that fails the relative-interior condition. -/
def definition_3_4_1_degenerate (K : Set E) (F : E → E) (x : E) : Prop :=
  definition_1_1_1 K F x ∧ ¬ definition_3_4_1 K F x

/-- **Proposition 3.4.2** of [facchinei2003finite]. Nondegeneracy is equivalent to
the critical cone being a subspace. In that case the critical cone equals the
lineality space of the positive tangent cone. -/
theorem proposition_3_4_2 {K : Set E} {F : E → E} {x : E} (hK : Convex ℝ K)
    (hx : definition_1_1_1 K F x) :
    (definition_3_4_1 K F x ↔ ∃ S : Submodule ℝ E, viCriticalCone K F x = (S : Set E)) ∧
    (definition_3_4_1 K F x → viCriticalCone K F x = linealitySpace (tangentCone K x)) :=
  isNondegenerateVISolution_iff_criticalConeAt_submodule hK hx

end FacchineiPang.Chapter03
