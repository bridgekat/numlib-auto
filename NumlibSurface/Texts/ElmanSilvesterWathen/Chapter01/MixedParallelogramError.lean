/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ParallelogramError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.QuadrilateralEssentialBoundary

/-!
# Elman, Silvester and Wathen, Chapter 1: Mixed Poisson boundary data on parallelogram meshes

The exact weak solution has its prescribed essential trace. The discrete solution and the
interpolant of the exact solution share the essential nodal lift, so their difference lies in the
discrete test space. The continuous and discrete equations use the same natural load. This material
accompanies Chapter 1 of [elman2014finite].
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

namespace ElmanSilvesterWathen.Chapter01

local notation "V" => FlowSpace 2

/-- **Remark 1.20** of [elman2014finite] for parallelograms with mixed boundary
data. The continuous solution uses the exact essential trace. The discrete
solution uses the affine lift of the prescribed nodal values and the same
natural load as the continuous solution. -/
theorem remark_1_20_parallelogram_mixed_of_representative :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {β h : ℝ}, M.ParallelogramBounds β h →
      ∀ (D : M.EssentialBoundarySides) {B : BoundaryData Ω} (tr : B.TraceFamily)
        {σN : Measure V} (traceN : SobolevEuclidean 2 1 2 Ω →L[ℝ] Lp ℝ 2 σN)
        (u : SobolevEuclidean 2 2 2 Ω) (v g : V → ℝ),
        fn u =ᵐ[volume.restrict (Ω : Set V)] v → ContinuousOn v (closure (Ω : Set V)) →
        EqOn v g D.vertices →
        ∀ {gD : Lp ℝ 2 (B.σ.restrict D.carrier)} {gN : Lp ℝ 2 σN}
          {f : poissonL2 Ω} {uh : SobolevEuclidean 2 1 2 Ω},
          isWeakPoissonSolution Ω (poissonBoundaryTrace tr D.carrier)
            traceN gD gN f (poissonH2ToH1 u) →
          isPoissonGalerkinSolution (M.q1EssentialTestSpace D) (M.q1EssentialLift D g)
            (poissonLoad traceN f gN) uh →
          gradNorm (poissonH2ToH1 u - uh) ≤ C * β * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := poissonParallelogramQ1Interpolation_gradNorm_le
  refine ⟨C, hC, fun {Ω I} _ M β h hM D {B} tr {σN} traceN u v g hv hc hg
    {gD gN f uh} hweak hdisc => ?_⟩
  let _ := Fintype.ofFinite I
  have htrial := M.q1SobolevInterpolate_mem_trial D hg
  have hbest := (theorem_1_3 (M.q1EssentialTestSpace_le_traceKer tr D) hweak hdisc).2
    ⟨M.q1SobolevInterpolate v, htrial, rfl⟩
  exact hbest.trans (hrate M hM u v hv hc _ (M.q1Assembly.fn_sobolevInterpolate (by decide) 2 v))

/-- **Remark 1.20** of [elman2014finite], in the mixed variational setting of
Theorem 1.19. The Neumann trace uses the complement of the essential sides in
the boundary measure. On a Sobolev extension domain the exact $H^2$ solution
has a continuous representative. Agreement of the prescribed continuous data
with its essential trace gives the nodal compatibility when the essential
vertices belong to the support of the restricted boundary measure. -/
theorem remark_1_20_parallelogram_mixed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {β h : ℝ}, M.ParallelogramBounds β h →
      ∀ (D : M.EssentialBoundarySides) {B : BoundaryData Ω} (tr : B.TraceFamily),
        D.vertices ⊆ (B.σ.restrict D.carrier).support →
        IsSobolevExtensionDomainAll 2 Ω →
        ∀ (u : SobolevEuclidean 2 2 2 Ω) (g : V → ℝ), ContinuousOn g D.carrier →
        ∀ {gD : Lp ℝ 2 (B.σ.restrict D.carrier)} {gN : Lp ℝ 2 (B.σ.restrict D.carrierᶜ)}
          {f : poissonL2 Ω} {uh : SobolevEuclidean 2 1 2 Ω},
          (gD : V → ℝ) =ᵐ[B.σ.restrict D.carrier] g →
          isWeakPoissonSolution Ω (poissonBoundaryTrace tr D.carrier)
            (poissonBoundaryTrace tr D.carrierᶜ) gD gN f (poissonH2ToH1 u) →
          isPoissonGalerkinSolution (M.q1EssentialTestSpace D) (M.q1EssentialLift D g)
            (poissonLoad (poissonBoundaryTrace tr D.carrierᶜ) f gN) uh →
          gradNorm (poissonH2ToH1 u - uh) ≤ C * β * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := remark_1_20_parallelogram_mixed_of_representative
  refine ⟨C, hC, fun {Ω I} _ M β h hM D {B} tr hσ hExt u g hg {gD gN f uh} hgD hu huh => ?_⟩
  obtain ⟨v, hv, hc⟩ := exists_poissonH2_continuous_representative hExt M.partition.bounded u
  have htrace : poissonBoundaryTrace tr D.carrier (poissonH2ToH1 u) = gD :=
    (mem_poissonEssentialTraceSpaces Ω).mp hu.1
  have hnodes := M.agreeOn_essentialVertices_of_trace tr D hσ (poissonH2ToH1 u)
    hv hc hg (htrace.symm ▸ hgD)
  exact hrate M hM D tr (poissonBoundaryTrace tr D.carrierᶜ) u v g hv hc hnodes hu huh

end ElmanSilvesterWathen.Chapter01
