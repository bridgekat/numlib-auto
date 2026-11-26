/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionTriangleReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter06.TriangleStreamlineLength

/-! # Corrected reliability for the smart fitted triangular streamline method -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "Γ[" Ω "]" => frontier (Ω : Set V)
local notation "N[" M "," Ω "]" => Measure.restrict (Triangulation.boundaryMeasure M) (Γ[Ω] \ Γ[Ω])

variable {Ω : Opens V} (M : Triangulation Ω)

/-- The compatible physical $H^2$ restrictions of the conforming triangular
$P_1$ space for the assembled streamline method. -/
def convectionTriangleP1BrokenH2 :
    StreamlineBrokenH2 (convectionTriangleDirichletPartition M) (M.polySpace 2 1) :=
  (streamlineDiffusion_lowOrderSpace M (convectionTriangleDirichletPartition M)
    (fun _ => rfl)).choose

/-- The physical broken Laplacian of a triangular affine trial is zero. -/
theorem convectionTriangleP1BrokenH2_laplacian_zero (K : M.elems) (v : M.polySpace 2 1) :
    streamlineCellLaplacian (convectionTriangleP1BrokenH2 M) K v = 0 :=
  (streamlineDiffusion_lowOrderSpace M (convectionTriangleDirichletPartition M)
    (fun _ => rfl)).choose_spec K v

set_option maxHeartbeats 1900000 in
-- Assemble the coercive physical Galerkin equations and the directional parameter.
/-- The corrected upper bound for the actual conforming $P_1$ streamline
scheme with (6.44) on a fully Dirichlet fitted triangulation. A common
minimum angle and a comparison between the actual and representative
cell winds determine the constant. -/
theorem theorem_6_9_triangularP1 {θ κ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hκ : 0 ≤ κ) :
    ∃ C > 0, ∀ {Ω : Opens V} (M : Triangulation Ω) (hI : M.InteriorEdgesSubset),
      interior (closure (Ω : Set V)) = Ω → M.ConnectedVertexStars →
      (∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      SobolevEuclidean.HasSmoothDensity 2 2 Ω →
      ∀ {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V))),
        ContDiffOnClosure ℝ 1 W (Ω : Set V) → EuclideanSpace.div W =ᵐ[μ[Ω]] 0 →
        ∀ {ε : ℝ} (hε : 0 < ε) (f : Lp ℝ 2 μ[Ω]) (frozen : M.elems → V)
          (gD : Lp ℝ 2 (M.boundaryMeasure.restrict Γ[Ω])) (gN : Lp ℝ 2 N[M,Ω])
          (u : H[Ω]) (lift uh : M.polySpace 2 1),
        let P := convectionTriangleDirichletPartition M
        let A := M.traceFamily hI
        let γD := poissonBoundaryTrace A Γ[Ω]
        let γN := poissonBoundaryTrace A (Γ[Ω] \ Γ[Ω])
        let B := convectionTriangleP1BrokenH2 M
        let w := closureWindLp M.boundaryData hW₀
        let δ (K : M.elems) := streamlineDiffusionParameter ‖frozen K‖
          (triangleStreamlineLength M K (frozen K)) ε
        (∀ K, ‖streamlineCellWind P w K‖ ≤ κ * ‖frozen K‖) →
        γD (lift : H[Ω]) = gD →
        IsWeakConvectionDiffusionSolution Ω A Γ[Ω] ε w gD gN f u →
        IsConvectionDiffusionGalerkin (streamlineDiffusionForm P B ε w δ)
          (streamlineDiffusionLoad P ε w δ γN gN f)
          (γD.comp (M.polySpace 2 1).subtypeL).ker lift uh →
        let U := fun K => B.cellH2 K uh
        let r := fun K => triangulationCellResidual M ε f w K (U K)
        gradNorm (u - (uh : H[Ω])) ≤
          C * Real.sqrt (convectionTriangleReliabilitySq M isClosed_frontier.measurableSet
            gN U hε r (fun _ => Finset.univ)) := by
  obtain ⟨C, hC, hrel⟩ := theorem_6_9_triangularP1_streamline hθ hθ'
    (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨C, hC, ?_⟩
  intro Ω M hI hreg hstars hangle hd W hW₀ hW hdiv ε hε f frozen gD gN u lift uh
    P A γD γN B w δ hcap htrace hu hg
  have hδ (K : M.elems) : 0 ≤ δ K ∧ δ K * ‖streamlineCellWind P w K‖ ≤
      (κ / 2) * poissonTriangleSize (poissonTriangleSimplex M K) :=
    triangleStreamlineParameter_cap M K hε hκ (frozen K) (hcap K)
  have htr : γD (uh : H[Ω]) = gD := by
    have h := hg.1
    change γD ((↑(uh - lift) : H[Ω])) = 0 at h
    rw [Submodule.coe_sub, map_sub] at h
    exact (sub_eq_zero.mp h).trans htrace
  exact hrel M hI hreg hstars hangle hε f w δ (fun K => (hδ K).1) (fun K => (hδ K).2)
    gD gN u uh B htr hu (fun v hv => hg.2 v hv)
    (fun v hv => (convectionDiffusion_self_eq_of_fullDirichlet A hd hW₀ hW hdiv ε v hv).ge)

set_option maxHeartbeats 1800000 in
-- Relate the physical trace-constrained assembled forms at zero stabilization.
/-- The same corrected estimator gives a uniform upper bound for the
standard conforming Galerkin method on fitted triangular $P_1$ cells. -/
theorem theorem_6_9_triangularP1_galerkin {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ {Ω : Opens V} (M : Triangulation Ω) (hI : M.InteriorEdgesSubset),
      interior (closure (Ω : Set V)) = Ω → M.ConnectedVertexStars →
      (∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      SobolevEuclidean.HasSmoothDensity 2 2 Ω →
      ∀ {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V))),
        ContDiffOnClosure ℝ 1 W (Ω : Set V) → EuclideanSpace.div W =ᵐ[μ[Ω]] 0 →
        ∀ {ε : ℝ} (hε : 0 < ε) (f : Lp ℝ 2 μ[Ω])
          (gD : Lp ℝ 2 (M.boundaryMeasure.restrict Γ[Ω])) (gN : Lp ℝ 2 N[M,Ω])
          (u : H[Ω]) (lift uh : M.polySpace 2 1),
        let A := M.traceFamily hI
        let γD := poissonBoundaryTrace A Γ[Ω]
        let γN := poissonBoundaryTrace A (Γ[Ω] \ Γ[Ω])
        let X := M.polySpace 2 1
        let w := closureWindLp M.boundaryData hW₀
        γD (lift : H[Ω]) = gD →
        IsWeakConvectionDiffusionSolution Ω A Γ[Ω] ε w gD gN f u →
        IsConvectionDiffusionGalerkin ((convectionDiffusionForm Ω ε w).restrict X)
          ((convectionDiffusionLoad Ω ε γN f gN).comp X.subtypeL)
          (γD.comp X.subtypeL).ker lift uh →
        let U := fun K => (convectionTriangleP1BrokenH2 M).cellH2 K uh
        let r := fun K => triangulationCellResidual M ε f w K (U K)
        gradNorm (u - (uh : H[Ω])) ≤
          C * Real.sqrt (convectionTriangleReliabilitySq M isClosed_frontier.measurableSet
            gN U hε r (fun _ => Finset.univ)) := by
  obtain ⟨C, hC, hrel⟩ := theorem_6_9_triangularP1_streamline hθ hθ' (b := 0) le_rfl
  refine ⟨C, hC, ?_⟩
  intro Ω M hI hreg hstars hangle hd W hW₀ hW hdiv ε hε f gD gN u lift uh
    A γD γN X w htrace hu hg
  let B := convectionTriangleP1BrokenH2 M
  have htr : γD (uh : H[Ω]) = gD := by
    have h := hg.1
    change γD ((↑(uh - lift) : H[Ω])) = 0 at h
    rw [Submodule.coe_sub, map_sub] at h
    exact (sub_eq_zero.mp h).trans htrace
  refine hrel M hI hreg hstars hangle hε f w (fun _ => 0) (fun _ => le_rfl)
    (by intro K; simp) gD gN u uh B htr hu ?_
    (fun v hv => (convectionDiffusion_self_eq_of_fullDirichlet A hd hW₀ hW hdiv ε v hv).ge)
  intro v hv
  let P := convectionTriangleDirichletPartition M
  have hf : streamlineDiffusionForm P B ε w (fun _ => 0) uh v =
      convectionDiffusionForm Ω ε w uh v := by
    rw [streamlineDiffusionForm_apply]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have hl : streamlineDiffusionLoad P ε w (fun _ => 0) γN gN f v =
      convectionDiffusionLoad Ω ε γN f gN v :=
    (streamlineDiffusionLoad_apply P ε w (fun _ => 0) γN gN f v).trans
      (by
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        rfl)
  have hgal : convectionDiffusionForm Ω ε w uh v = convectionDiffusionLoad Ω ε γN f gN v :=
    hg.2 v hv
  exact hf.trans (hgal.trans hl.symm)


end

end ElmanSilvesterWathen.Chapter06
