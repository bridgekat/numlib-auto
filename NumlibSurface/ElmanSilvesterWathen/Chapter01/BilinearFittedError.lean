/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearDistortion
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearVertexStars

/-!
# Elman, Silvester and Wathen, Chapter 1: The physical small-distortion estimate for fitted bilinear meshes

This module accompanies Chapter 1 of [elman2014finite]. , isoparametric branch. A common relative
base area and small twist bound give the first-order energy estimate on fitted bilinear
quadrilateral meshes. The local connectivity hypothesis ensures that the closed-cell Sobolev
representatives agree at each common physical vertex. Each selected essential side's arclength is
absolutely continuous with respect to the boundary measure.
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory Metric Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω

/-- **Remark 1.20** of [elman2014finite], isoparametric branch. A common relative
base area and small twist bound give the first-order energy estimate on fitted
bilinear quadrilateral meshes. The local connectivity hypothesis ensures that
the closed-cell Sobolev representatives agree at each common physical vertex.
Each selected essential side's arclength is absolutely continuous with respect
to the boundary measure. -/
theorem remark_1_20 {κ ε : ℝ} (hgap : 2 * ε < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, 0 ≤ h →
      (∀ i j, dist (M.vertex i j) (M.vertex i (j + 1)) ≤ h) →
      (∀ i, κ * quadrilateralLongestSide (M.vertex i) ^ 2 ≤
        |(triangleJacobian (M.vertex i 0) (M.vertex i 1) (M.vertex i 3)).det|) →
      (∀ i, ‖quadrilateralBilinearTwist (M.vertex i)‖ ≤
        ε * quadrilateralLongestSide (M.vertex i)) →
      interior (closure (Ω : Set V)) = (Ω : Set V) →
      (∀ x : V, (∃ (i : I) (a : Fin 4), x = M.vertex i a) →
        ∀ δ > 0, ∃ r, 0 < r ∧ r ≤ δ ∧ IsPreconnected (((Ω : Set V) ∩ ball x r) ∩ {x}ᶜ)) →
      ∀ (D : M.EssentialBoundarySides) {Bd : BoundaryData Ω} (tr : Bd.TraceFamily),
        (∀ e ∈ D.sides, EuclideanSpace.edgeMeasure
          (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1)) ≪ Bd.σ) →
        ∀ (u : H₂[Ω]) (g : V → ℝ), ContinuousOn g D.carrier →
        ∀ {gD : Lp ℝ 2 (Bd.σ.restrict D.carrier)} {gN : Lp ℝ 2 (Bd.σ.restrict D.carrierᶜ)}
          {f : poissonL2 Ω} {uh : H₁[Ω]},
          (gD : V → ℝ) =ᵐ[Bd.σ.restrict D.carrier] g →
          isWeakPoissonSolution Ω (poissonBoundaryTrace tr D.carrier)
            (poissonBoundaryTrace tr D.carrierᶜ) gD gN f (poissonH2ToH1 u) →
          isPoissonGalerkinSolution (M.q1EssentialTestSpace D) (M.q1EssentialLift D g)
            (poissonLoad (poissonBoundaryTrace tr D.carrierᶜ) f gN) uh →
          gradNorm (poissonH2ToH1 u - uh) ≤ C * h * Real.sqrt (poissonHessianSq u) := by
  let α := (κ - 2 * ε) / 4
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨C, hC, hrate⟩ := remark_1_20_bilinear_mixed_of_connectedVertexStars hα
    (β := 1 / 4) (γ := 1 / α) (A := 1) (B := 1 / 2)
    (by norm_num) (by positivity) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M h hh he hbase htwist hΩ hconn D Bd tr hμ u g hg gD gN f uh hgD hu huh
  have hscale := PoissonConvexQuadrilateralMesh.BilinearBounds.of_small_twist
    M hh hgap he hbase htwist
  exact hrate M hscale D tr (D.vertices_subset_carrier.trans
    (D.carrier_subset_support_of_edgeMeasure_ac Bd.σ hμ))
    (M.sharedOpenSidesInDomain_of_interior_closure hΩ)
    (M.connectedVertexStars_of_local_preconnected hconn) u g hg hgD hu huh

end ElmanSilvesterWathen.Chapter01
