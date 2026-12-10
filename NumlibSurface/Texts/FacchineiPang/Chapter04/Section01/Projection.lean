/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral

/-!
# The polyhedral projector

Section 4.1 of [facchinei2003finite] gives the exact local expansion of the Euclidean
projection onto a polyhedron and characterizes the points where it is Fréchet differentiable.

## Main results

* `FacchineiPang.Chapter04.theorem_4_1_1` gives the local formula and strong derivative.
* `FacchineiPang.Chapter04.corollary_4_1_2` gives the equivalent differentiability criteria.

## Deviations from the source

* Theorem 4.1.1 and Corollary 4.1.2 use nonempty polyhedra, as required for the projector
  and the critical cone at the projected point to exist.
-/

namespace FacchineiPang.Chapter04

open ConvexAnalysis Filter Set
open scoped Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Section 4.1** of [facchinei2003finite]. The **projection critical cone**
$\mathcal C_\pi(x;K)$ is the intersection of $\mathcal T(P_K(x);K)$ with the orthogonal
complement of $x-P_K(x)$. -/
noncomputable abbrev projectionCriticalCone (K : Set E) (x : E) : Set E :=
  _root_.projectionCriticalCone K x

/-- **Theorem 4.1.1** of [facchinei2003finite]. For a nonempty polyhedron $K$ and input $x$,
the projector agrees near $x$ with $y\mapsto P_K(x)+P_{\mathcal C_\pi(x;K)}(y-x)$.
Its strong Bouligand derivative at $x$ is $P_{\mathcal C_\pi(x;K)}$.

**Reading.** The source's projector assumes the polyhedron is nonempty. This hypothesis
is explicit here.
-/
theorem theorem_4_1_1 {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty) (x : E) :
    (bestApprox K =ᶠ[𝓝 x] fun y ↦
      bestApprox K x + bestApprox (projectionCriticalCone K x) (y - x)) ∧
    HasStrongBouligandDerivativeAt (bestApprox K) (bestApprox (projectionCriticalCone K x)) x :=
  ⟨hK.eventuallyEq_bestApprox_add_criticalCone hne x, hK.hasStrongBouligandDerivativeAt_bestApprox
    hne x⟩

/-- **Corollary 4.1.2** of [facchinei2003finite]. At $x$, the projector onto a nonempty
polyhedron $K$ is Fréchet differentiable if and only if its critical cone is a subspace,
or equivalently if its projection point is a nondegenerate solution of $\mathrm{VI}(K,I-x)$.
For $x\in K$, these are further equivalent to its positive tangent cone being a subspace,
or to zero belonging to the relative interior of its normal cone.

**Reading.** The nonemptiness required for the projector is explicit.
-/
theorem corollary_4_1_2 {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty) (x : E) :
    let Diff := DifferentiableAt ℝ (bestApprox K) x
    (Diff ↔ ∃ S : Submodule ℝ E, projectionCriticalCone K x = (S : Set E)) ∧
      (Diff ↔ IsNondegenerateVISolution K (fun y ↦ y - x) (bestApprox K x)) ∧
      (x ∈ K →
        (Diff ↔ ∃ S : Submodule ℝ E, posTangentConeAt K x = (S : Set E)) ∧
        (Diff ↔ (0 : E) ∈ intrinsicInterior ℝ (normalCone (innerₗ E) K x))) := by
  have hDiff := hK.differentiableAt_bestApprox_iff hne x
  have hNd := hDiff.trans (hK.projectionCriticalCone_submodule_iff_nondegenerate hne x)
  refine ⟨hDiff, hNd, fun hx ↦ ⟨?_, ?_⟩⟩
  · rw [← hK.projectionCriticalCone_eq_posTangentConeAt hx]
    exact hDiff
  · rw [hNd, bestApprox_eq_self_of_mem hK.convex hx, IsNondegenerateVISolution]
    have hsol : IsVariationalInequalitySolution (fun y ↦ y - x) 0 0 K x := by
      rw [isVariationalInequalitySolution_zero_zero_iff]
      exact ⟨hx, by simp⟩
    simp only [hsol, true_and, sub_self, neg_zero]

end FacchineiPang.Chapter04
