/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleClementReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths

/-!
# Elman, Silvester and Wathen, Chapter 1: Clément interpolation for fitted rectangles with mixed boundary data

Whole-side chains on a non-pinched fitted mesh supply the two estimates of Lemma 1.26 and the
explicit residual bound (1.108). This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "L²[" Ω "]" => Lp ℝ 2 (volume.restrict (Ω : Set V))

/-- **Lemma 1.26** of [elman2014finite] for a mixed boundary on a fitted mesh
with no pinched vertices. The same conforming Clément interpolant gives
the volume and side estimates with the aspect cap of each vertex patch. -/
theorem lemma_1_26 :
    ∃ C₁ C₂ : ℝ → ℝ, (∀ ρ, 0 ≤ ρ → 0 < C₁ ρ) ∧ (∀ ρ, 0 ≤ C₂ ρ) ∧
      ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      PoissonRectangleNoPinchedVertices M →
      ∀ ρ : I → ℝ, (∀ i, 0 ≤ ρ i) →
      (∀ i j, j ∈ poissonRectangleVertexPatch M i → (M.cells j).aspect ≤ ρ i) →
      ∀ u : H[Ω],
        poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D) u = 0 →
        let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
          gradNorm (poissonRectangleRestrictH1 M j u) ^ 2)
        let v := poissonRectangleAveragingInterpolant M D (fn u)
        v ∈ M.q1TestSpace (M.triangulation.traceFamily hI) D ∧
        (∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i (u - v)) 0‖ ≤
          C₁ (ρ i) * (M.cells i).size * K i) ∧
        (∀ i a, ‖poissonRectangleSideTraceL M R (i, a) (u - v)‖ ≤
          C₂ (ρ i) * Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) := by
  obtain ⟨C₁, C₂, h₁, h₂, h⟩ := lemma_1_26_rectangular_local_of_sideChains
  refine ⟨C₁, C₂, h₁, h₂, ?_⟩
  intro Ω I _ M R hI D hD hgeometry
  exact h M R hI D hD (poissonRectangleAveragingSideChain_mixedDirichlet M R hgeometry D)

/-- **Equation (1.108)** of [elman2014finite] on a fitted rectangular mesh
with no pinched vertices. The estimate uses
only the physical residuals and the common aspect cap. -/
theorem remark_1_28 (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      PoissonRectangleNoPinchedVertices M →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (f : L²[Ω])
        (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)))
        (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
          (frontier (Ω : Set V) \ M.essentialSides D)))
        {u : H[Ω]} (uh : M.q1Space) (lift : H[Ω]),
      let T_D : H[Ω] →L[ℝ] Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)) :=
        poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D)
      let T_N := poissonBoundaryTrace (M.triangulation.traceFamily hI)
        (frontier (Ω : Set V) \ M.essentialSides D)
      T_D lift = gD →
      isWeakPoissonSolution Ω T_D T_N gD gN f u →
      isPoissonGalerkinSolution (M.q1TestSpace (M.triangulation.traceFamily hI) D)
        lift (poissonLoad T_N f gN) uh →
      gradNorm (u - (uh : H[Ω])) ≤
        C * Real.sqrt (∑ i, poissonRectangleExplicitEstimatorSq M R D f gN uh i) := by
  obtain ⟨C, hC, h⟩ := poissonRectangle_explicitResidual_reliable_of_sideChains ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R hI D hD hgeometry
  exact h M R hI D hD (poissonRectangleAveragingSideChain_mixedDirichlet M R hgeometry D)

end
end ElmanSilvesterWathen.Chapter01
