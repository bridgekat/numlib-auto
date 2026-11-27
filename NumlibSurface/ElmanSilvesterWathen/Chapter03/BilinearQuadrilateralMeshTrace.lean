/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Numlib.Analysis.Sobolev.Boundary.Density
import Numlib.Analysis.Sobolev.Boundary.HausdorffBoundaryMeasure
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import Numlib.Analysis.Sobolev.Boundary.TraceComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMeshBoundary

/-! # The global Sobolev trace on a fitted Lipschitz bilinear quadrilateral mesh

Gauss–Green identifies the incident-cell outward normal with the Lipschitz
atlas normal on the common physical Hausdorff boundary measure. The atlas
transversal field and Lipschitz smooth density give the global trace, with
the same exterior side restrictions as the traces of the incident cells.
-/

namespace ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMesh

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff InnerProductSpace

noncomputable section

private theorem integrable_normal_coordinate {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (B : BoundaryData U) (k : Fin N) :
    Integrable (fun x => B.ν x k) B.σ :=
  Integrable.of_bound (B.aestronglyMeasurable_ν_apply k) 1 <| by
    simpa only [Real.norm_eq_abs] using B.ae_abs_ν_apply_le k

private theorem normal_ae_eq_of_measure_eq {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (B D : BoundaryData U) (hσ : B.σ = D.σ) :
    B.ν =ᵐ[B.σ] D.ν := by
  have hν (k : Fin N) : (fun x => B.ν x k) =ᵐ[B.σ] (fun x => D.ν x k) := by
    have hi : Integrable (fun x => D.ν x k) B.σ := hσ.symm ▸ integrable_normal_coordinate D k
    refine ae_eq_of_integral_contDiff_smul_eq (integrable_normal_coordinate B k).locallyIntegrable
      hi.locallyIntegrable ?_
    intro φ hφ _
    have hf : ContDiff ℝ 1 (fun x => φ x • (single k 1 : EuclideanSpace ℝ (Fin N))) :=
      (hφ.of_le (by simp)).smul_const _
    have hflux := (B.integral_div_eq_of_contDiff hf).symm.trans (D.integral_div_eq_of_contDiff hf)
    rw [← hσ] at hflux
    simpa only [real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
      one_mul, smul_eq_mul] using hflux
  filter_upwards [ae_all_iff.2 hν] with x hx
  ext k
  exact hx k

local notation "V" => FlowSpace 2
variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "E" => ExteriorIncidence M
local notation "H[" k "," G "]" => SobolevEuclidean 2 k 2 G
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable (hΩ : IsLipschitzDomain (d := 1) (Ω : Set V))

/-- The physical bilinear quadrilateral boundary data on a finite fitted Lipschitz domain. -/
def boundaryData_of_isLipschitzDomain : BoundaryData Ω :=
  boundaryData M hΩ.interior_closure_eq

local notation "B" => boundaryData_of_isLipschitzDomain M hΩ
local notation "D" => hΩ.boundaryData M.partition.bounded

/-- The physical exterior side data and the Lipschitz atlas data have the same
boundary measure and almost-everywhere outward normal. -/
theorem boundaryData_agrees_lipschitz : (B).σ = (D).σ ∧ (B).ν =ᵐ[(B).σ] (D).ν := by
  have hσ : (B).σ = (D).σ := by
    change exteriorMeasure M = (D).σ
    rw [exteriorMeasure_eq_frontier M hΩ.interior_closure_eq,
      hΩ.boundaryData_σ_eq_restrict_hausdorffArclength M.partition.bounded]
  exact ⟨hσ, normal_ae_eq_of_measure_eq B D hσ⟩

/-- The actual mesh boundary data admit the Lipschitz atlas transversal field. -/
theorem boundaryData_hasTransversalField : (B).HasTransversalField := by
  obtain ⟨hσ, hν⟩ := boundaryData_agrees_lipschitz M hΩ
  obtain ⟨w, hw, hc, ha⟩ :=
    (hΩ.lipschitzGraphAtlas M.partition.bounded).hasTransversalField hΩ M.partition.bounded
  refine ⟨w, hw, hc, ?_⟩
  change ∀ᵐ x ∂(D).σ, 1 ≤ ⟪w x, (D).ν x⟫_ℝ at ha
  have hm : ∀ᵐ x ∂(B).σ, 1 ≤ ⟪w x, (D).ν x⟫_ℝ := hσ.symm ▸ ha
  exact (hν.and hm).mono fun x hx => by simpa only [hx.1] using hx.2

/-- The global Sobolev trace family on the actual exterior of the bilinear quadrilateral mesh. -/
def traceFamily : (B).TraceFamily :=
  (B).traceFamily (boundaryData_hasTransversalField M hΩ)
    (fun _ _ hp => hΩ.hasSmoothDensity M.partition.bounded hp)
    (fun _ _ hp => hΩ.hasUniformSmoothDensity M.partition.bounded hp)

/-- The global L² trace agrees on an exterior physical side with the weak
side trace of the incident cell restriction. -/
theorem traceL_ae_eq_exteriorSide (e : E) (u : H[1,Ω]) :
    let b := (basisFun (Fin 2) ℝ).toBasis
    ((traceFamily M hΩ).traceL 2 p₂ u : V → ℝ) =ᵐ[sideMeasure M e.val]
      BilinearQuadrilateral.sideTraceL (M.strictConvex e.val.1) e.val.2
        (restrictL ℝ b 1 2 volume (M.cell_le e.val.1) u) := by
  let b := (basisFun (Fin 2) ℝ).toBasis
  let T := BilinearQuadrilateral.traceFamily (M.strictConvex e.val.1)
  have hf := BoundaryData.TraceFamily.traces_match_of_smoothDensity
    (hΩ.hasSmoothDensity M.partition.bounded p₂) (le_refl Ω) (M.cell_le e.val.1)
    (traceFamily M hΩ) T (sideMeasure_le_exteriorMeasure M e)
    (BilinearQuadrilateral.sideMeasure_le_boundaryData (M.strictConvex e.val.1) e.val.2) u
  dsimp only at hf
  have hid : restrictL ℝ b 1 2 volume (le_refl Ω) u = u :=
    ext_of_fn_ae_eq (fn_restrictL (le_refl Ω) u)
  rw [hid] at hf
  exact hf.trans (BilinearQuadrilateral.traceL_ae_eq_sideTraceL (M.strictConvex e.val.1) e.val.2 _)

end

end ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMesh
