/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticResidualBound
import Numlib.Analysis.Variational.Inequality.Complementarity.ImplicitResidualSubanalytic
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.ImplicitErrorBound

/-!
# Subanalytic error bounds for implicit orthant complementarity
-/

open Complementarity Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

variable {n m p : ℕ}

local notation "E" => EuclideanSpace ℝ ((Fin n ⊕ Fin n) ⊕ Fin m)
local notation "W" => EuclideanSpace ℝ (Fin p)

/-- The Hölder bound in **Proposition 6.6.6** of [facchinei2003finite], from
bounded subanalytic complementation and planar analytic curve selection.
The compact test set is arbitrary. -/
theorem proposition_6_6_6_of_subanalytic_geometry {H : E → W} {T : Set E}
    (hH : Continuous H) (hHs : IsSubanalytic (univ.graphOn H))
    (hne : (implicitOrthantSolutions H).Nonempty) (hT : IsCompact T)
    (hcomp : HasBoundedSubanalyticComplement (E × ℝ))
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ))
    (hselect : HasPlanarSubanalyticCurveSelection) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x (implicitOrthantSolutions H) ≤ c * (implicitOrthantResidual H x) ^ γ := by
  obtain ⟨R, hTR⟩ := hT.isBounded.subset_closedBall (0 : E)
  have hR := isCompact_closedBall (0 : E) R
  have hRs := (isSemianalytic_closedBall (0 : E) R).isSubanalytic
  have hres := isResidual_implicitOrthantResidual H
  have hc := continuous_implicitOrthantResidual hH
  have hS : IsClosed (implicitOrthantSolutions H) := by
    convert (isClosed_singleton (x := (0 : ℝ))).preimage hc using 1
    ext x
    exact (hres.2 x).symm
  have hs := isSubanalytic_graphOn_restrict hRs (subset_univ _)
    (isSubanalytic_graph_implicitOrthantResidual hH hHs)
  obtain ⟨ρ, hρ, N, hN, hb⟩ := exists_compact_distance_power_comparison_of_subanalytic_graphOn
    hS hne (isSubanalytic_implicitOrthantSolutions hH hHs) hR hc.continuousOn hs
    (fun x _ ↦ hres.1 x) (fun x _ ↦ (hres.2 x).mp) hcomp hplanar hselect
  exact corollary_6_6_4_of_power_comparison hρ hN fun x hx ↦ hb x (hTR hx)

end FacchineiPang.Chapter06
