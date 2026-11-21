/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04

/-! # Broken Petrov–Galerkin tests and their face terms -/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} (mesh : Triangulation Ω)

local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "μ" => volume.restrict (Ω : Set V)
local notation "ΓN[" Γ "]" => (frontier (Ω : Set V) \ Γ)

set_option maxHeartbeats 2400000 in
-- The broken Sobolev restrictions and edge traces use different local measures.
/-- Equations (6.37)–(6.41) on a conforming physical triangulation.
The strong volume residual pairs with the broken Petrov test.
The flux residual pairs only with the conforming part of the test,
including its interior jumps and the prescribed natural datum. -/
theorem streamlineDiffusion_eq_petrovGalerkin (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (s : mesh.elems → Set V) (hs : ∀ e, s e ⊆ frontier (mesh.K e))
    (hm : ∀ e, MeasurableSet (s e))
    (hc : (⋃ e, s e) =ᵐ[mesh.boundaryMeasure.restrict ΓN[ΓD]] univ)
    (hd : Pairwise (fun i j => AEDisjoint (mesh.boundaryMeasure.restrict ΓN[ΓD]) (s i) (s j))) :
    let M := PoissonElementPartition.ofTriangulation mesh s hs hm hc hd
    ∀ {X : Submodule ℝ H} (B : StreamlineBrokenH2 M X) (ε : ℝ)
      (w : Lp V ⊤ μ) (δ : mesh.elems → ℝ) (f : Lp ℝ 2 μ)
      (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD])) (u v : X),
      poissonBoundaryTrace (mesh.traceFamily hI) ΓD (v : H) = 0 →
      let U : ∀ K : mesh.elems, SobolevEuclidean 2 2 2 (mesh.Kopens K) :=
        fun K => B.cellH2 K u
      let traceN : H →L[ℝ] Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]) :=
        poissonBoundaryTrace (mesh.traceFamily hI) ΓN[ΓD]
      streamlineDiffusionLoad M ε w δ traceN gN f v - streamlineDiffusionForm M B ε w δ u v =
        ∑ K, let faces := triangulationCorrectionFaces mesh hΓD gN U K
          let vK := triangulationRestrictH1 mesh K v
          let dvK : Lp ℝ 2 (volume.restrict (mesh.Kopens K : Set V)) :=
            streamlineCellDerivative M w K v
          (⟪triangulationCellResidual mesh ε f w K (U K),
            weakDeriv vK 0 + δ K • dvK⟫_ℝ -
            ε * ∑ a, ⟪edgeResidual (faces.data a), faces.trace a vK⟫_ℝ) := by
  intro M X B ε w δ f gN u v hv U traceN
  have hU (K : mesh.elems) : transportLowerOrder (U K) = triangulationRestrictH1 mesh K u :=
    B.compatible K u
  have hR (K : mesh.elems) :
      elementResidual ε (streamlineCellSource M f K) (streamlineCellWind M w K)
        (poissonCellRestriction M K (u : H)) (streamlineCellLaplacian B K u) =
      triangulationCellResidual mesh ε f w K (U K) := by
    let r (z : SobolevEuclidean 2 1 2 (mesh.Kopens K)) :
        Lp ℝ 2 (volume.restrict (mesh.Kopens K : Set V)) :=
      elementResidual ε (streamlineCellSource M f K) (streamlineCellWind M w K) z
        (streamlineCellLaplacian B K u)
    change r (triangulationRestrictH1 mesh K u) = r (transportLowerOrder (U K))
    exact congrArg r (hU K).symm
  rw [streamlineDiffusion_residual_eq]
  have hweak := triangulationResidualAction_eq_load_sub_form mesh hI hΓD ε f w gN u v U hU hv
  change convectionDiffusionLoad Ω ε traceN f gN v - convectionDiffusionForm Ω ε w u v =
    triangulationResidualAction mesh ε f w ΓD gN U v at hweak
  rw [hweak, triangulationResidualAction_eq_cellPairings mesh hΓD]
  simp only [hR, ← Finset.sum_add_distrib, inner_add_right]
  apply Finset.sum_congr rfl
  intro K _
  let r : Lp ℝ 2 (volume.restrict (mesh.Kopens K : Set V)) :=
    triangulationCellResidual mesh ε f w K (U K)
  let d : Lp ℝ 2 (volume.restrict (mesh.Kopens K : Set V)) :=
    streamlineCellDerivative M w K v
  change _ - _ + δ K * ⟪r, d⟫_ℝ = _ + ⟪r, δ K • d⟫_ℝ - _
  rw [real_inner_smul_right]
  ring

end
end ElmanSilvesterWathen.Chapter06
