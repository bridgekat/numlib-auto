/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.WeightedDifferentiability
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.FeasibleProjection

/-!
# Fréchet differentiability from the weighted projector formula
-/

open ConvexAnalysis Set

namespace FacchineiPang.Chapter04

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Corollary 4.5.5** of [facchinei2003finite], with the weighted projection
formula of Theorem 4.5.3 explicit. -/
theorem corollary_4_5_5_of_weightedVI {K : Set E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (hne : K.Nonempty) (x : E) {D : E → E} {M : E →ₗ[ℝ] E}
    (hB : HasBouligandDerivativeAt (bestApprox K) D x)
    (hVI : ∀ d u, IsVariationalInequalitySolution
      (fun y ↦ M y - d) 0 0 (projectionCriticalCone K x) u ↔ u = D d) :
    let Diff := DifferentiableAt ℝ (bestApprox K) x
    (Diff ↔ ∃ S : Submodule ℝ E, projectionCriticalCone K x = (S : Set E)) ∧
      (Diff ↔ IsNondegenerateVISolution K (fun y ↦ y - x) (bestApprox K x)) ∧
      (x ∈ K →
        (Diff ↔ ∃ S : Submodule ℝ E, posTangentConeAt K x = (S : Set E)) ∧
        (Diff ↔ (0 : E) ∈ intrinsicInterior ℝ (normalCone (innerₗ E) K x))) := by
  have hiff := hB.differentiableAt_iff_submodule_of_weightedVI hVI
  refine ⟨hiff,
    hiff.trans (corollary_4_5_5_criticalCone_submodule_iff_nondegenerate hcl hK hne x),
    fun hx ↦ (corollary_4_5_5_of_mem hcl hK hx).2.2⟩

end FacchineiPang.Chapter04
