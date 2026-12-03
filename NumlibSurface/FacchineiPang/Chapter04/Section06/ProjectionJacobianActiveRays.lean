/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ActiveRays
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# A chart condition for the reverse projector Jacobian inclusion
-/

open Filter Set Topology

namespace FacchineiPang.Chapter04

variable {n k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The reverse projector Jacobian inclusion in **Lemma 4.6.6** of [facchinei2003finite]
holds if each locally effective smooth projector chart is active arbitrarily near the
base along every ray in an open nonempty set of directions. -/
theorem lemma_4_6_6_of_effective_chart_rays {K U : Set E} {P : Fin k → E → E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hP : IsPiecewiseC1WithOn (bestApprox K) P U)
    (hrays : ∀ i ∈ locallyEffectivePieces (bestApprox K) P U x,
      ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ d ∈ V, ∃ᶠ t in 𝓝[>] (0 : ℝ),
        bestApprox K (x + t • d) = P i (x + t • d)) :
    limitingJacobianWithin (bestApprox K) univ x ⊆
      limitingJacobianWithin (bouligandDerivative (bestApprox K) x) univ 0 := by
  rw [← limitingJacobianWithin_eq_univ_of_mem_nhds (f := bestApprox K) (hU.mem_nhds hx)]
  exact hP.limitingJacobianWithin_subset_bouligandDerivative_of_effective_rays hU hx hrays

end FacchineiPang.Chapter04
