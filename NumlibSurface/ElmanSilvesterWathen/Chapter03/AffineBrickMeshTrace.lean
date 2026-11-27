/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Numlib.Analysis.Sobolev.Boundary.Density
import Numlib.Analysis.Sobolev.Boundary.HausdorffBoundaryMeasure
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import Numlib.Analysis.Sobolev.Boundary.TraceComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter03.AffineBrickMeshBoundary

/-! # The global Sobolev trace on a fitted Lipschitz affine brick mesh

Gauss–Green identifies the incident-cell outward normal with the Lipschitz
atlas normal on the common physical Hausdorff boundary measure. The atlas
transversal field and Lipschitz smooth density give the global trace, with
the same exterior facet restrictions as the traces of the incident cells.
-/

namespace ElmanSilvesterWathen.Chapter03.StokesAffineBrickMesh

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  StokesAffineBrickFacetIncidence TopologicalSpace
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

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonBrickMesh Ω I)

local notation "E" => ExteriorIncidence M
local notation "H[" k "," G "]" => SobolevEuclidean 3 k 2 G
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))

/-- The physical affine-brick boundary data on a finite fitted Lipschitz domain. -/
def boundaryData_of_isLipschitzDomain : BoundaryData Ω :=
  boundaryData M hΩ.interior_closure_eq

local notation "B" => boundaryData_of_isLipschitzDomain M hΩ
local notation "D" => hΩ.boundaryData M.bounded

/-- The physical exterior facet data and the Lipschitz atlas data have the same
boundary measure and almost-everywhere outward normal. -/
theorem boundaryData_agrees_lipschitz : (B).σ = (D).σ ∧ (B).ν =ᵐ[(B).σ] (D).ν := by
  have hσ : (B).σ = (D).σ := by
    change exteriorMeasure M = (D).σ
    rw [exteriorMeasure_eq_frontier M hΩ.interior_closure_eq,
      hΩ.boundaryData_σ_eq_restrict_euclideanHausdorffMeasure M.bounded]
  exact ⟨hσ, normal_ae_eq_of_measure_eq B D hσ⟩

/-- The actual mesh boundary data admit the Lipschitz atlas transversal field. -/
theorem boundaryData_hasTransversalField : (B).HasTransversalField := by
  obtain ⟨hσ, hν⟩ := boundaryData_agrees_lipschitz M hΩ
  obtain ⟨w, hw, hc, ha⟩ := (hΩ.lipschitzGraphAtlas M.bounded).hasTransversalField hΩ M.bounded
  refine ⟨w, hw, hc, ?_⟩
  change ∀ᵐ x ∂(D).σ, 1 ≤ ⟪w x, (D).ν x⟫_ℝ at ha
  have hm : ∀ᵐ x ∂(B).σ, 1 ≤ ⟪w x, (D).ν x⟫_ℝ := hσ.symm ▸ ha
  exact (hν.and hm).mono fun x hx => by simpa only [hx.1] using hx.2

/-- The global Sobolev trace family on the actual exterior of the affine brick mesh. -/
def traceFamily : (B).TraceFamily :=
  (B).traceFamily (boundaryData_hasTransversalField M hΩ)
    (fun _ _ hp => hΩ.hasSmoothDensity M.bounded hp)
    (fun _ _ hp => hΩ.hasUniformSmoothDensity M.bounded hp)

/-- The global L² trace and the incident cell trace of the restricted H¹ field
agree almost everywhere on the physical exterior facet. -/
theorem traceL_ae_eq_cell (e : E) (v : H[1,Ω]) :
    let b := (basisFun (Fin 3) ℝ).toBasis
    ((StokesAffineBrick.traceFamily (M.linear e.val.1) (M.origin e.val.1)).traceL 2 p₂
      (restrictL ℝ b 1 2 volume (M.cell_le e.val.1) v) : V → ℝ) =ᵐ[areaMeasure M e.val]
      (traceFamily M hΩ).traceL 2 p₂ v := by
  have hf := BoundaryData.TraceFamily.traces_match_of_smoothDensity
    (hΩ.hasSmoothDensity M.bounded p₂) (M.cell_le e.val.1) (le_refl Ω)
    (StokesAffineBrick.traceFamily (M.linear e.val.1) (M.origin e.val.1)) (traceFamily M hΩ)
    (areaMeasure_le_cellBoundary M e.val) (areaMeasure_le_exteriorMeasure M e) v
  dsimp only at hf
  have hid : restrictL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 volume (le_refl Ω) v = v :=
    ext_of_fn_ae_eq (fn_restrictL (le_refl Ω) v)
  rwa [hid] at hf

end

end ElmanSilvesterWathen.Chapter03.StokesAffineBrickMesh
