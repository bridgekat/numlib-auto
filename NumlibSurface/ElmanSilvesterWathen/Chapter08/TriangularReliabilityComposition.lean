/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementCentered
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesTriangulatedClosedStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.TriangularNavierStokesReliability

/-! # Physical triangular residual reliability with geometric constants -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex
open TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

variable {D : Opens V} [IsFiniteMeasure (volume.restrict (D : Set V))]

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D

set_option maxHeartbeats 5500000 in
-- Assemble the physical patch bounds and the domain stability constants before choosing a mesh.
/-- The weighted residual bound following (8.67) holds with geometric
constants on a fixed bounded connected Lipschitz polygon. The Clément
constant depends only on the angle floor. This estimate retains the
strict small-data condition and local radius for nonlinear absorption. -/
theorem exists_triangularNavierStokes_residual_reliability_of_minAngle
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∃ α > 0, ∃ β > 0, ∀ (M : Triangulation D),
      let tr := M.traceFamily (M.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq)
      let T := stokesBoundaryTrace D tr univ
      let X := homogeneousVelocitySpace D T
      (∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      ∀ (E : NavierStokesL4Embedding D) {ν : ℝ}, 0 < ν →
      ∀ (f : Fin 2 → P),
      optimalConvectionConstant D T E * solenoidalForceNorm D T (navierStokesLoad D f) < ν ^ 2 →
      ∀ {u : U} {p : stokesMeanZeroPressure D}, IsWeakNavierStokes D E T 0 ν f u p →
      ∀ (uh : X) (ph : stokesMeanZeroPressure D),
      ‖u - (uh : U)‖ ≤ enclosedNavierStokesSmallDataResidualRadius tr E ν α β
        (navierStokesLoad D f) →
      ∀ (w : ∀ K : M.elems, Fin 2 → H[2,M.Kopens K])
        (r : ∀ K : M.elems, H[1,M.Kopens K]),
      (∀ K i, stokesVelocityOfH2 (M.Kopens K) (w K) i = navierStokesCellTest M K ((uh : U) i)) →
      (∀ K, weakDeriv (r K) 0 = navierStokesCellL2 M K (ph : P)) →
      (∀ v : X, (∀ i, (v : U) i ∈ poissonTriangleP1ClosedTestSpace M) →
        (navierStokesGaugeResidual E T (stokesMeanZeroPressure D) ν
          (navierStokesLoad D f) uh ph).1 v = 0) →
      let J := navierStokesSmallDataInverseBound D T E ν α β (navierStokesLoad D f)
      stokesVelocityGradientNorm (u - (uh : U)) + ‖(p : P) - (ph : P)‖ ≤
        4 * J * max (2 * C) 1 *
          Real.sqrt (navierStokesTriangularExplicitEstimatorSq M ν f w r) := by
  obtain ⟨C, hC, happrox⟩ := exists_poissonTriangleP1WeightedApproximation_of_minAngle hθ hθ'
  obtain ⟨α, hα, β, hβ, hstable⟩ :=
    exists_stokesTriangulatedFullTrace_coercive_BStable hD hb hc
  refine ⟨C, hC, α, hα, β, hβ, ?_⟩
  intro M tr T X hangle E ν hν f hsmall u p hu uh ph hclose w r hw hr horth
  have hI := M.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq
  obtain ⟨hzero, ha, hB⟩ := hstable M hI
  have happroxM := happrox M hD.interior_closure_eq (M.connectedVertexStars_of_isLipschitzDomain hD)
    hangle
  exact proposition_8_9_triangular_weighted_of_strictSmallData M hI hC.le happroxM E hzero.le
    hν hα ha hβ hB f hsmall hu uh ph hclose w r hw hr horth

end
end ElmanSilvesterWathen.Chapter08
