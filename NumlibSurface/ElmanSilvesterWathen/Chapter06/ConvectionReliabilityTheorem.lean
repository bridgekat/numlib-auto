/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionRectangleReliability

/-! # Corrected rectangular convection–diffusion reliability -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

set_option maxHeartbeats 2100000 in
-- The two assembled methods share the physical estimator on the same fitted mesh.
/-- **Theorem 6.9** of [elman2014finite] with corrected oscillation terms.
The physical volume oscillation has weight $h_T/\epsilon$. The arclength
oscillation accounts for side residuals outside the midpoint test direction.
One constant covers both the conforming Galerkin method and the fitted
streamline method with the parameter in (6.44). The trial data admit an
exact essential lift. The outflow sign supplies the energy inequality
for the divergence-free wind. -/
theorem theorem_6_9_corrected (ρ κ : ℝ) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
      (hI : M.triangulation.InteriorEdgesSubset),
      PoissonRectangleEssentialBoundary M R D →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      SobolevEuclidean.HasSmoothDensity 2 2 Ω →
      let P := streamlineRectangularDirichletPartition M.toPoissonRectanglePartition
      ∃ B : StreamlineBrokenH2 P M.q1Space,
        ∀ {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V))),
        ContDiffOnClosure ℝ 1 W (Ω : Set V) → EuclideanSpace.div W =ᵐ[μ[Ω]] 0 →
        ∀ {ε : ℝ}, 0 < ε → ∀ (f : Lp ℝ 2 μ[Ω]) (frozen : I → V)
          (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)))
          (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
            (frontier (Ω : Set V) \ M.essentialSides D))) (u : H[Ω]) (lift uh : M.q1Space),
        let ΓD := M.essentialSides D
        let T := M.triangulation.traceFamily hI
        let γD := poissonBoundaryTrace T ΓD
        let γN := poissonBoundaryTrace T (frontier (Ω : Set V) \ ΓD)
        let w := closureWindLp M.triangulation.boundaryData hW₀
        let δ i := streamlineDiffusionParameter ‖frozen i‖
          (rectangleStreamlineLength (M.cells i).width (M.cells i).height (frozen i)) ε
        (∀ᵐ x ∂M.triangulation.boundaryData.σ.restrict (frontier (Ω : Set V) \ ΓD),
          0 ≤ ⟪W x, M.triangulation.boundaryData.ν x⟫_ℝ) →
        γD (lift : H[Ω]) = gD →
        IsWeakConvectionDiffusionSolution Ω T ΓD ε w gD gN f u →
        (IsConvectionDiffusionGalerkin (convectionDiffusionForm Ω ε w)
            (convectionDiffusionLoad Ω ε γN f gN) (M.q1TestSpace T D) (lift : H[Ω]) (uh : H[Ω]) ∨
          ((∀ i, ‖convectionDiffusionRectangleCellWind M w i‖ ≤ κ * ‖frozen i‖) ∧
            IsConvectionDiffusionGalerkin (streamlineDiffusionForm P B ε w δ)
              (convectionRectangleStreamlineLoad M ε w δ f γN gN)
              ((M.q1TestSpace T D).comap M.q1Space.subtype) lift uh)) →
        gradNorm (u - (uh : H[Ω])) ≤
          C * Real.sqrt (convectionRectangleReliabilitySq M R D (ε := ε) f w gN uh) := by
  obtain ⟨A, hA, hgal⟩ := theorem_6_9_rectangular_galerkin ρ hρ
  obtain ⟨S, hS, hsupg⟩ := theorem_6_9_rectangularQ1 ρ κ hρ hκ
  let C := max A S
  refine ⟨C, hA.trans_le (le_max_left _ _), ?_⟩
  intro Ω I _ M R D hI hD hchains ha hd P
  obtain ⟨B, hstab⟩ := hsupg M R D hI hD hchains ha
  refine ⟨B, ?_⟩
  intro W hW₀ hW hdiv ε hε f frozen gD gN u lift uh ΓD T γD γN w δ hN hlift hu hdisc
  have hcoer (v : H[Ω]) (hv : γD v = 0) :
      ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε w v v :=
    convectionDiffusion_coercive T hd hW₀ hW hdiv (M.measurableSet_essentialSides D) hN ε v hv
  rcases hdisc with hG | ⟨hw, hSD⟩
  · exact (hgal M R D hI hD hchains ha hε f w gD gN u uh lift hlift hu hG hcoer).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · exact (hstab hε f w frozen hw gD gN u lift uh hlift hu hSD hcoer).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end

end ElmanSilvesterWathen.Chapter06
