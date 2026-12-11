/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.FeasibleMetric
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.FeasibleProjection

/-!
# The metric directional derivative formula at a feasible input
-/

open Constrained Set

namespace FacchineiPang.Chapter04

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 4.5.3** of [facchinei2003finite] for every projection multiplier
at a feasible input. The right directional derivative is the unique solution
of the metric projection VI on the projection critical cone. -/
theorem theorem_4_5_3_of_mem {g : Fin m → E → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    {x : E} (hx : x ∈ inequalityFeasible g) {l : Fin m → ℝ}
    (hl : l ∈ projectionMultiplierSet g x) (d : E) :
    let K := inequalityFeasible g
    let C := projectionCriticalCone K x
    let M := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun j ↦ l j)
    ∀ u, HasRightLineDerivAt (bestApprox K) u x d ↔
      IsVariationalInequalitySolution (fun v ↦ M v - d) 0 0 C u := by
  classical
  let K := inequalityFeasible g
  have hK : K = ⋂ j, {q | g j q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j ↦ isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j ↦ by simpa using (hcv j).convex_le 0
  have hC : projectionCriticalCone K x = posTangentConeAt K x := by
    rw [projectionCriticalCone, _root_.projectionCriticalCone, bestApprox_eq_self_of_mem hKcv hx,
      sub_self, ConvexAnalysis.criticalConeAt_zero]
  dsimp only
  intro u
  rw [hC, existsUnique_weightedProjection_eq_bestApprox_of_mem hg hcv hx hl d u]
  have hP := (hasBouligandDerivativeAt_bestApprox_of_mem hKcl hKcv hx).2 d
  exact ⟨fun hu ↦ hu.bouligandDerivative_eq.symm.trans hP.bouligandDerivative_eq,
    fun hu ↦ hu.symm ▸ hP⟩

end FacchineiPang.Chapter04
