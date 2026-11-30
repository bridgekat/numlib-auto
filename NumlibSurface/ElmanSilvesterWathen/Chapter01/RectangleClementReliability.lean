/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleResidualReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularClement

/-!
# Elman, Silvester and Wathen, Chapter 1: Explicit residual reliability with a conforming Clément interpolant

The fitted rectangular averaging operator bounds the physical energy error by the explicit indicator
of (1.108). A homogeneous error trace follows from the common essential data of the two solutions.
This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "L²[" Ω "]" => Lp ℝ 2 (volume.restrict (Ω : Set V))

/-- **Equation (1.108)** of [elman2014finite] on fitted rectangular meshes
whose averaging side chains reach every relevant vertex. The estimate uses
only the physical residuals and the common aspect cap. -/
theorem poissonRectangle_explicitResidual_reliable_of_sideChains (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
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
  obtain ⟨C₁, C₂, h₁, _, hClément⟩ := lemma_1_26_rectangular_of_sideChains ρ hρ
  let A := max C₁ C₂
  have hA : 0 ≤ A := h₁.le.trans (le_max_left _ _)
  refine ⟨4 * A * Real.sqrt 5, by positivity, ?_⟩
  intro Ω I _ M R hI D hD hchains ha f gD gN u uh lift T_D T_N hlift hu huh
  let e := u - (uh : H[Ω])
  have hfree : M.q1TestSpace (M.triangulation.traceFamily hI) D ≤ T_D.ker :=
    inf_le_right
  have huhD : T_D (uh : H[Ω]) = gD := by
    have h := hfree huh.1
    change T_D ((uh : H[Ω]) - lift) = 0 at h
    rw [map_sub, hlift] at h
    exact sub_eq_zero.mp h
  have heD : T_D e = 0 := by
    change T_D (u - (uh : H[Ω])) = 0
    have huD : T_D u = gD := hu.1
    rw [map_sub, huD, huhD]
    exact sub_self gD
  obtain ⟨hw, hV, hE⟩ := hClément M R hI D hD hchains ha e heD
  refine poissonRectangle_explicitResidual_reliable_of_interpolant
    M R D hI f gD gN uh lift hlift hu huh _ hw hA ?_ ?_
  · intro i
    exact (hV i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ((M.cells i).width_pos.le.trans
        (le_max_left _ _))) (Real.sqrt_nonneg _))
  · intro i a
    exact (hE i a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))

/-- **Equation (1.108)** on a fitted full-Dirichlet rectangular mesh.
The whole-side geometry supplies the averaging chains. -/
theorem poissonRectangle_explicitResidual_reliable_fullDirichlet (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      let D := poissonRectangleDirichletSides M R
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
  intro Ω I _ M R hI ha D
  classical
  exact h M R hI D (fun _ he => (Finset.mem_filter.mp he).2)
    (poissonRectangleAveragingSideChain_fullDirichlet M R) ha

end
end ElmanSilvesterWathen.Chapter01
