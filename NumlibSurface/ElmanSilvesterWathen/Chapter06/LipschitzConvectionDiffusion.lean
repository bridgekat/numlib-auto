/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.SegmentDomainCompactness
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section02

/-! # Weak convection–diffusion on bounded Lipschitz domains with physical trace data -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H[" n "]" => SobolevEuclidean n 1 2

/-- On a bounded Lipschitz domain with a boundary trace family, the physical mixed problem
(6.11) is well-posed. The Lipschitz hypothesis supplies both smooth density and compact
Sobolev inclusion. Surface measure, the outward normal and trace are those of the supplied
boundary data. -/
theorem existsUnique_weakConvectionDiffusionSolution_of_lipschitzTraceFamily
    {d : ℕ} {U : Opens V[d + 1]} {B : BoundaryData U} (T : B.TraceFamily)
    (hU : IsLipschitzDomain (d := d) (U : Set V[d + 1]))
    (hc : IsPreconnected (U : Set V[d + 1]))
    {W : V[d + 1] → V[d + 1]} (hW₀ : ContinuousOn W (closure (U : Set V[d + 1])))
    (hW : ContDiffOnClosure ℝ 1 W (U : Set V[d + 1]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (U : Set V[d + 1])] 0)
    {ΓD : Set V[d + 1]} (hΓD : MeasurableSet ΓD) (hσ : B.σ ΓD ≠ 0)
    (hin : ∀ᵐ x ∂B.σ, ⟪W x, B.ν x⟫_ℝ < 0 → x ∈ ΓD)
    {ε : ℝ} (hε : 0 < ε)
    (gD : Lp ℝ 2 (B.σ.restrict ΓD))
    (gN : Lp ℝ 2 (B.σ.restrict (frontier (U : Set V[d + 1]) \ ΓD)))
    (f : Lp ℝ 2 (volume.restrict (U : Set V[d + 1])))
    (lift : H[d + 1] U) (hlift : poissonBoundaryTrace T ΓD lift = gD) :
    ∃! u : H[d + 1] U, IsWeakConvectionDiffusionSolution U T ΓD ε
      (closureWindLp B hW₀) gD gN f u :=
  existsUnique_weakConvectionDiffusionSolution T
    (hU.hasSmoothDensity B.isBounded ENNReal.ofNat_ne_top) hc
    (SobolevEuclidean.isCompactEmbedding_fnL_of_hasSegmentProperty B.isBounded
      hU.hasSegmentProperty) hW₀ hW hdiv hΓD hσ hin hε gD gN f lift hlift

end ElmanSilvesterWathen.Chapter06
