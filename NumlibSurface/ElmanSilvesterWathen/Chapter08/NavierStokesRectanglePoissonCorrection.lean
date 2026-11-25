/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.RectangularNavierStokesResidual
import Numlib.Analysis.Sobolev.Boundary.HausdorffBoundaryMeasure
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PoissonEstimator

/-! # Local Navier–Stokes Poisson corrections on actual rectangular cells -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

private theorem hausdorffArclength_restrict_segment (P Q : V) :
    (μH[1] : Measure V).restrict (segment ℝ P Q) = edgeMeasure P Q := by
  have h : (μHE[1] : Measure V).restrict (segment ℝ P Q) = edgeMeasure P Q := by
    rw [Measure.euclideanHausdorffMeasure_one]
    ext A hA
    rw [Measure.restrict_apply hA, segment_eq_image_lineMap, inter_comm A, ← image_inter_preimage,
      hausdorffMeasure_lineMap_image, hausdorffMeasure_real, edgeMeasure_apply P Q hA]
    rw [inter_comm (Icc (0 : ℝ) 1), nndist_comm, nndist_eq_nnnorm_sub]
    simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal, norm_toNNReal]
  rwa [Measure.euclideanHausdorffMeasure_one] at h

variable {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M)

local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "P" => StokesPressure D
local notation "ΓN[" ΓD "]" => frontier (D : Set V) \ ΓD

private theorem rectangleBounded (i : I) : Bornology.IsBounded (C°[i] : Set V) :=
  M.triangulation.isBounded.subset (M.cell_le i)

/-- The physical Sobolev trace on a local rectangular cell. -/
def navierStokesRectangleTraceFamily (i : I) :
    ((M.cells i).isLipschitzDomain_cell.boundaryData (rectangleBounded M i)).TraceFamily :=
  (M.cells i).isLipschitzDomain_cell.traceFamily (rectangleBounded M i)

include R in
private theorem edge_subset_cell_frontier (i : I) (a : Fin 4) :
    (M.cells i).edge a ⊆ frontier (C°[i] : Set V) := by
  let s := (R.side (i, a)).val
  have ht := M.physicalIncidence_segment_subset_frontier (R.side (i, a)).property
  have ho := R.owner_side (i, a)
  change M.owner s.1 = i at ho
  change segment ℝ (s.1.val s.2) (s.1.val (s.2 + 1)) ⊆
    frontier (C°[M.owner s.1] : Set V) at ht
  rw [ho] at ht
  unfold PoissonRectangle.edge
  rcases R.endpoints (i, a) with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact (congrArg₂ (segment ℝ) hp hq) ▸ ht
  · have he := congrArg₂ (segment ℝ) hq hp
    rw [segment_symm] at he
    exact he ▸ ht

include R in
/-- Restricting the trace measure of the local cell to a physical side
gives the arclength measure used in the assembled flux residual. -/
theorem navierStokesRectangleTraceMeasure_restrict_side (i : I) (a : Fin 4) :
    ((M.cells i).isLipschitzDomain_cell.boundaryData (rectangleBounded M i)).σ.restrict
      ((M.cells i).edge a) = poissonRectangleSideMeasure M (i, a) := by
  rw [(M.cells i).isLipschitzDomain_cell.boundaryData_σ_eq_restrict_hausdorffArclength
    (rectangleBounded M i)]
  have hm : MeasurableSet ((M.cells i).edge a) := (isCompact_segment _ _).isClosed.measurableSet
  rw [Measure.restrict_restrict hm, inter_eq_left.mpr (edge_subset_cell_frontier M R i a)]
  exact hausdorffArclength_restrict_segment _ _

variable (B : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides B
local notation "Q[" i "]" =>
  poissonRectangleBubbleSpace (M.cells i) (poissonRectangleActiveBubbleSides B i)

/-- The assembled arclength traction residual regarded as data for the
local trace on the rectangle. -/
def navierStokesRectangleLocalPoissonSideData (ν : ℝ)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) (a : Fin 4) (j : Fin 2) :
    Lp ℝ 2 (((M.cells i).isLipschitzDomain_cell.boundaryData (rectangleBounded M i)).σ.restrict
      ((M.cells i).edge a)) :=
  cast (congrArg (fun μ => (Lp ℝ 2 μ : Type))
    (navierStokesRectangleTraceMeasure_restrict_side M R i a)).symm
    (navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B) gN w r j (i, a))

/-- **Equation (8.65)** on every actual fitted rectangle, with the computed
momentum residual and the assembled side traction residual as the input. -/
theorem existsUnique_navierStokesRectangleLocalPoissonCorrection {ν : ℝ} (hν : 0 < ν)
    (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) :
    ∃! e : Fin 2 → Q[i], IsLocalNavierStokesPoissonCorrection
      (navierStokesRectangleTraceFamily M i) ((M.cells i).edge)
      (navierStokesRectangleCellResiduals M ν f w r i).1
      (navierStokesRectangleLocalPoissonSideData M R B ν gN w r i) ν _ e :=
  existsUnique_localNavierStokesPoissonCorrection (M.cells i)
    (poissonRectangleActiveBubbleSides B i)
    (navierStokesRectangleTraceFamily M i) ((M.cells i).edge)
    (navierStokesRectangleCellResiduals M ν f w r i).1
    (navierStokesRectangleLocalPoissonSideData M R B ν gN w r i) hν

private theorem continuous_localBubbleRep (T : PoissonRectangle)
    (A : Finset (Fin 4)) (z : poissonRectangleBubbleSpace T A) :
    Continuous (poissonRectangleBubbleRep T A z) := by
  unfold poissonRectangleBubbleRep poissonRectangleBubbleCombination
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact ((referenceTensorShape_contDiff q2Axis _ 1).comp
    (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).continuous

private theorem cast_sideData_ae_eq {μ₁ μ₂ : Measure V}
    (h : μ₁ = μ₂) (g : Lp ℝ 2 μ₂) :
    (cast (congrArg (fun μ => (Lp ℝ 2 μ : Type)) h).symm g : Lp ℝ 2 μ₁) =ᵐ[μ₁] g := by
  subst μ₂
  exact Filter.EventuallyEq.rfl

/-- On each cell bubble test, the actual local correction load pairs the
computed momentum residual and side data with its polynomial representative. -/
theorem navierStokesRectangleLocalPoissonLoad_apply (ν : ℝ) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) (j : Fin 2) (v : Q[i]) :
    navierStokesLocalPoissonLoad (navierStokesRectangleTraceFamily M i) ((M.cells i).edge)
      (navierStokesRectangleCellResiduals M ν f w r i).1
      (navierStokesRectangleLocalPoissonSideData M R B ν gN w r i) j (v : H[1,C°[i]]) =
      (∫ x in (C°[i] : Set V), (navierStokesRectangleCellResiduals M ν f w r i).1 j x *
        poissonRectangleBubbleRep (M.cells i) (poissonRectangleActiveBubbleSides B i) v x) -
      ∑ a : Fin 4, ∫ x,
        navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B)
          gN w r j (i, a) x *
        poissonRectangleBubbleRep (M.cells i) (poissonRectangleActiveBubbleSides B i) v x
          ∂poissonRectangleSideMeasure M (i, a) := by
  rw [navierStokesLocalPoissonLoad_apply]
  let ψ := poissonRectangleBubbleRep (M.cells i) (poissonRectangleActiveBubbleSides B i) v
  have hψ := fn_poissonRectangleBubbleRep (M.cells i) (poissonRectangleActiveBubbleSides B i) v
  have hV :
      (∫ x in (C°[i] : Set V), (navierStokesRectangleCellResiduals M ν f w r i).1 j x *
        fn (v : H[1,C°[i]]) x) =
      ∫ x in (C°[i] : Set V), (navierStokesRectangleCellResiduals M ν f w r i).1 j x * ψ x :=
    integral_congr_ae (hψ.mono fun x hx =>
      congrArg ((navierStokesRectangleCellResiduals M ν f w r i).1 j x * ·) hx)
  rw [hV]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  let tr := navierStokesRectangleTraceFamily M i
  let side := (M.cells i).edge a
  let σ := ((M.cells i).isLipschitzDomain_cell.boundaryData
    (rectangleBounded M i)).σ.restrict side
  let hσ : σ = poissonRectangleSideMeasure M (i, a) :=
    navierStokesRectangleTraceMeasure_restrict_side M R i a
  let s := navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B)
    gN w r j (i, a)
  have hs : (navierStokesRectangleLocalPoissonSideData M R B ν gN w r i a j :
      V → ℝ) =ᵐ[σ] s := cast_sideData_ae_eq hσ s
  have ht : (poissonBoundaryTrace tr side (v : H[1,C°[i]]) : V → ℝ) =ᵐ[σ] ψ :=
    (poissonBoundaryTrace_ae_eq tr side _).trans <|
      ae_mono Measure.restrict_le_self (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ hψ
        (continuous_localBubbleRep _ _ _).continuousOn)
  exact (integral_congr_ae (hs.mul ht)).trans
    (congrArg (fun μ : Measure V => ∫ x, s x * ψ x ∂μ) hσ)

/-- The two uniquely defined Poisson corrections on a physical rectangle. -/
def navierStokesRectangleLocalPoissonCorrection {ν : ℝ} (hν : 0 < ν)
    (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) :
    Fin 2 → Q[i] :=
  (existsUnique_navierStokesRectangleLocalPoissonCorrection M R B hν f gN w r i).exists.choose

/-- The chosen corrections satisfy the local Poisson equation (8.65). -/
theorem navierStokesRectangleLocalPoissonCorrection_spec {ν : ℝ} (hν : 0 < ν)
    (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) :
    IsLocalNavierStokesPoissonCorrection (navierStokesRectangleTraceFamily M i) ((M.cells i).edge)
      (navierStokesRectangleCellResiduals M ν f w r i).1
      (navierStokesRectangleLocalPoissonSideData M R B ν gN w r i) ν _
      (navierStokesRectangleLocalPoissonCorrection M R B hν f gN w r i) :=
  (existsUnique_navierStokesRectangleLocalPoissonCorrection M R B hν f gN w r i).exists.choose_spec

/-- **Equation (8.66)** and the global estimator, with the actual local
Poisson solutions and the physical cell divergence residual. -/
def navierStokesRectangleImplicitEstimator [Fintype I] {ν : ℝ} (hν : 0 < ν)
    (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) : ℝ :=
  navierStokesPoissonEstimator (fun i => C°[i])
    (fun i j => (navierStokesRectangleLocalPoissonCorrection M R B hν f gN w r i j : H[1,C°[i]]))
    (fun i => (navierStokesRectangleCellResiduals M ν f w r i).2)

end
end ElmanSilvesterWathen.Chapter08
