/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzAtlas
import NumlibSurface.ElmanSilvesterWathen.Chapter06.LipschitzConvectionDiffusion

/-! # Physical weak convection–diffusion on bounded Lipschitz domains -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H[" n "]" => SobolevEuclidean n 1 2

/-- The physical mixed problem (6.11) has a unique weak solution on a bounded connected
Lipschitz domain, with Dirichlet conditions on inflow and positive diffusivity. The boundary
measure, outward unit normal and trace are constructed from the domain's Lipschitz charts.
The lift gives admissible nonhomogeneous Dirichlet values. -/
theorem existsUnique_weakConvectionDiffusionSolution_lipschitzDomain
    {d : ℕ} {U : Opens V[d + 1]} (hU : IsLipschitzDomain (d := d) (U : Set V[d + 1]))
    (hb : Bornology.IsBounded (U : Set V[d + 1])) (hc : IsPreconnected (U : Set V[d + 1]))
    {W : V[d + 1] → V[d + 1]} (hW₀ : ContinuousOn W (closure (U : Set V[d + 1])))
    (hW : ContDiffOnClosure ℝ 1 W (U : Set V[d + 1]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (U : Set V[d + 1])] 0)
    {ΓD : Set V[d + 1]} (hΓD : MeasurableSet ΓD) (hσ : (hU.boundaryData hb).σ ΓD ≠ 0)
    (hin : ∀ᵐ x ∂(hU.boundaryData hb).σ, ⟪W x, (hU.boundaryData hb).ν x⟫_ℝ < 0 → x ∈ ΓD)
    {ε : ℝ} (hε : 0 < ε)
    (gD : Lp ℝ 2 ((hU.boundaryData hb).σ.restrict ΓD))
    (gN : Lp ℝ 2 ((hU.boundaryData hb).σ.restrict (frontier (U : Set V[d + 1]) \ ΓD)))
    (f : Lp ℝ 2 (volume.restrict (U : Set V[d + 1])))
    (lift : H[d + 1] U) (hlift : poissonBoundaryTrace (hU.traceFamily hb) ΓD lift = gD) :
    ∃! u : H[d + 1] U, IsWeakConvectionDiffusionSolution U (hU.traceFamily hb) ΓD ε
      (closureWindLp (hU.boundaryData hb) hW₀) gD gN f u :=
  existsUnique_weakConvectionDiffusionSolution_of_lipschitzTraceFamily (hU.traceFamily hb)
    hU hc hW₀ hW hdiv hΓD hσ hin hε gD gN f lift hlift

end ElmanSilvesterWathen.Chapter06
