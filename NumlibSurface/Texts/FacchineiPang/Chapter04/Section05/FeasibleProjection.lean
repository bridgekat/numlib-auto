/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.FeasibleDerivative
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section01.Projection

/-!
# Directional and Fréchet differentiability at feasible inputs
-/

open ConvexAnalysis Set

namespace FacchineiPang.Chapter04

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem projectionCriticalCone_eq_tangent_of_mem {K : Set E} {x : E}
    (hK : Convex ℝ K) (hx : x ∈ K) :
    projectionCriticalCone K x = posTangentConeAt K x := by
  rw [projectionCriticalCone, _root_.projectionCriticalCone, bestApprox_eq_self_of_mem hK hx,
    sub_self, criticalConeAt_zero]

/-- **Theorem 4.5.3** of [facchinei2003finite], at feasible inputs and for the zero
projection multiplier. Its metric is the identity. This case holds for any closed
convex set. -/
theorem theorem_4_5_3_feasible_zero_multiplier {K : Set E} (hcl : IsClosed K)
    (hK : Convex ℝ K) {x : E} (hx : x ∈ K) :
    HasBouligandDerivativeAt (bestApprox K) (bestApprox (projectionCriticalCone K x)) x := by
  rw [projectionCriticalCone_eq_tangent_of_mem hK hx]
  exact hasBouligandDerivativeAt_bestApprox_of_mem hcl hK hx

/-- **Corollary 4.5.5(b)–(c)** of [facchinei2003finite]. The equivalence of a linear
critical cone and a nondegenerate projection VI solution holds at any input for a nonempty
closed convex set. -/
theorem corollary_4_5_5_criticalCone_submodule_iff_nondegenerate {K : Set E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hne : K.Nonempty) (x : E) :
    (∃ S : Submodule ℝ E, projectionCriticalCone K x = (S : Set E)) ↔
      IsNondegenerateVISolution K (fun y ↦ y - x) (bestApprox K x) := by
  let p := bestApprox K x
  have hp : p ∈ K := bestApprox_mem hne hcl hK x
  have hv : x - p ∈ normalCone (innerₗ E) K p :=
    (bestApprox_eq_iff_sub_mem_normalCone hne hcl hK hp).1 rfl
  have hvi : IsVariationalInequalitySolution (fun y ↦ y - x) 0 0 K p := by
    rw [isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone]
    exact ⟨hp, by simpa only [neg_sub] using hv⟩
  simpa only [projectionCriticalCone, _root_.projectionCriticalCone, neg_sub] using
    (isNondegenerateVISolution_iff_criticalConeAt_submodule hK hvi).1.symm

/-- **Corollary 4.5.5** of [facchinei2003finite] for feasible inputs. The five
equivalent conditions hold for arbitrary closed convex feasible sets. -/
theorem corollary_4_5_5_of_mem {K : Set E} (hcl : IsClosed K) (hK : Convex ℝ K)
    {x : E} (hx : x ∈ K) :
    let Diff := DifferentiableAt ℝ (bestApprox K) x
    (Diff ↔ ∃ S : Submodule ℝ E, projectionCriticalCone K x = (S : Set E)) ∧
      (Diff ↔ IsNondegenerateVISolution K (fun y ↦ y - x) (bestApprox K x)) ∧
      (Diff ↔ ∃ S : Submodule ℝ E, posTangentConeAt K x = (S : Set E)) ∧
      (Diff ↔ (0 : E) ∈ intrinsicInterior ℝ (normalCone (innerₗ E) K x)) := by
  have hT := differentiableAt_bestApprox_iff_posTangentConeAt_submodule_of_mem hcl hK hx
  have hC : DifferentiableAt ℝ (bestApprox K) x ↔
      ∃ S : Submodule ℝ E, projectionCriticalCone K x = (S : Set E) := by
    rw [projectionCriticalCone_eq_tangent_of_mem hK hx]
    exact hT
  have hNd := hC.trans (corollary_4_5_5_criticalCone_submodule_iff_nondegenerate hcl hK ⟨x, hx⟩ x)
  refine ⟨hC, hNd, hT, ?_⟩
  rw [hNd, bestApprox_eq_self_of_mem hK hx, IsNondegenerateVISolution]
  have hsol : IsVariationalInequalitySolution (fun y ↦ y - x) 0 0 K x := by
    rw [isVariationalInequalitySolution_zero_zero_iff]
    exact ⟨hx, by simp⟩
  simp only [hsol, true_and, sub_self, neg_zero]

end FacchineiPang.Chapter04
