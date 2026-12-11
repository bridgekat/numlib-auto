/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingWeakMeans
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularPatchError

/-!
# Elman, Silvester and Wathen, Chapter 1: Weak Clément patch estimates for fitted rectangles

One incident-cell averaging operator gives both the local volume and arclength error bounds. The
constants may depend on the aspect cap of the vertex patch at each cell. This material accompanies
Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

/-- **Lemma 1.26** of [elman2014finite] on a fitted rectangular mesh whose
vertex chains connect each cell to the averaging cell or essential side.
The same interpolant gives both bounds with cell-dependent patch aspect caps. -/
theorem lemma_1_26_rectangular_local_of_sideChains :
    ∃ C₁ C₂ : ℝ → ℝ, (∀ ρ, 0 ≤ ρ → 0 < C₁ ρ) ∧ (∀ ρ, 0 ≤ C₂ ρ) ∧
      ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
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
  obtain ⟨C, hC, hpatch⟩ := exists_poissonRectangle_patchInterpolation_error_of_local_nodal_bound
  let η (ρ : ℝ) := 7 * Real.sqrt ρ
  have hη (ρ : ℝ) : 0 ≤ η ρ := by dsimp [η]; positivity
  refine ⟨fun ρ => C + η ρ,
    fun ρ => Real.sqrt (ρ * (2 * (C + η ρ) ^ 2 + (1 + 4 * Real.sqrt ρ * η ρ) ^ 2)),
    fun ρ _ => add_pos_of_pos_of_nonneg hC (hη ρ), fun _ => Real.sqrt_nonneg _, ?_⟩
  intro Ω I _ M R hI D hexterior hchain ρ hρ ha u hu K v
  refine ⟨poissonRectangleAveragingInterpolant_mem_testSpace M _ _ _, ?_⟩
  have hself (i : I) : i ∈ poissonRectangleVertexPatch M i := by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (0 : Fin 4), 0, rfl⟩
  exact hpatch M R u (poissonRectangleAveragingData M D (fn u)) ρ (η ∘ ρ)
    hρ (fun i => hη (ρ i)) (fun i => ha i i (hself i))
    (fun i a => poissonRectangleAveragingData_nodal_patch_bound_weak_of_sideChain M R hI D
      hexterior u hu i a (hchain i a) (ha i))

/-- **Lemma 1.26** of [elman2014finite] on a fitted rectangular mesh whose
vertex chains connect every cell to the corresponding averaging cell or
essential side. A single homogeneous conforming Q₁ averaging interpolant
satisfies both patch estimates (1.102)–(1.103). -/
theorem lemma_1_26_rectangular_of_sideChains (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ u : H[Ω],
        poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D) u = 0 →
        let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
          gradNorm (poissonRectangleRestrictH1 M j u) ^ 2)
        let v := poissonRectangleAveragingInterpolant M D (fn u)
        v ∈ M.q1TestSpace (M.triangulation.traceFamily hI) D ∧
        (∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i (u - v)) 0‖ ≤
          C₁ * (M.cells i).size * K i) ∧
        (∀ i a, ‖poissonRectangleSideTraceL M R (i, a) (u - v)‖ ≤
          C₂ * Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) := by
  obtain ⟨C₁, C₂, h₁, h₂, hall⟩ := lemma_1_26_rectangular_local_of_sideChains
  refine ⟨C₁ ρ, C₂ ρ, h₁ ρ hρ, h₂ ρ, ?_⟩
  intro Ω I _ M R hI D hexterior hchain ha u hu
  exact hall M R hI D hexterior hchain (fun _ => ρ) (fun _ => hρ) (fun _ j _ => ha j) u hu

/-- **Lemma 1.26** of [elman2014finite] with homogeneous full Dirichlet
trace, where the fitted vertex geometry supplies every side chain. -/
theorem lemma_1_26_rectangular_fullDirichlet (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ u : H[Ω],
        let D := poissonRectangleDirichletSides M R
        poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D) u = 0 →
        let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
          gradNorm (poissonRectangleRestrictH1 M j u) ^ 2)
        let v := poissonRectangleAveragingInterpolant M D (fn u)
        v ∈ M.q1TestSpace (M.triangulation.traceFamily hI) D ∧
        (∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i (u - v)) 0‖ ≤
          C₁ * (M.cells i).size * K i) ∧
        (∀ i a, ‖poissonRectangleSideTraceL M R (i, a) (u - v)‖ ≤
          C₂ * Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) := by
  obtain ⟨C₁, C₂, h₁, h₂, hall⟩ := lemma_1_26_rectangular_of_sideChains ρ hρ
  refine ⟨C₁, C₂, h₁, h₂, ?_⟩
  intro Ω I _ M R hI ha u D hu
  classical
  exact hall M R hI D (fun _ he => (Finset.mem_filter.mp he).2)
    (poissonRectangleAveragingSideChain_fullDirichlet M R) ha u hu

end
end ElmanSilvesterWathen.Chapter01
