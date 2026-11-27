/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralMeshExterior

/-! # Global Gauss–Green and physical boundary data for tetrahedral mesh domains -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set StokesTetrahedronFacetIncidence
  TopologicalSpace
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonTetrahedralMesh Ω I)

local notation "A" => StokesTetrahedronFacetIncidence I
local notation "E" => StokesTetrahedronExteriorIncidence M
local notation "K[" i "]" => M.partition.cell i
local notation "area[" a "]" => stokesTetrahedronFaceMeasure M a.1 a.2
local notation "n[" a "]" => stokesTetrahedronFaceOutwardNormal M a.1 a.2
local notation "surfaceμ" => stokesTetrahedronMeshExteriorMeasure M
local notation "surfaceν" => stokesTetrahedronMeshExteriorNormal M

omit [Finite I] in
private theorem ae_mem_exteriorFacet (e : E) : ∀ᵐ x ∂area[e.val], x ∈ openFace M e.val :=
  ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M e.val.1 e.val.2)

private theorem ae_mem_frontier : ∀ᵐ x ∂surfaceμ, x ∈ frontier (Ω : Set V) := by
  rw [stokesTetrahedronMeshExteriorMeasure, ae_finsetSum_measure_iff]
  intro e _
  exact (ae_mem_exteriorFacet M e).mono fun x hx =>
    (not_isInterior_iff_subset_frontier M e.val).1 e.property hx

private theorem normal_aestronglyMeasurable
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    AEStronglyMeasurable surfaceν surfaceμ := by
  rw [stokesTetrahedronMeshExteriorMeasure]
  exact aestronglyMeasurable_finsetSum_measure fun e _ => aestronglyMeasurable_const.congr
    (stokesTetrahedronMeshExteriorNormal_ae_eq M hreg e).symm

private theorem ae_norm_normal
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) : ∀ᵐ x ∂surfaceμ, ‖surfaceν x‖ = 1 := by
  rw [stokesTetrahedronMeshExteriorMeasure, ae_finsetSum_measure_iff]
  exact fun e _ => (stokesTetrahedronMeshExteriorNormal_ae_eq M hreg e).mono fun _ hx =>
    (congrArg norm hx).trans (stokesTetrahedronFaceOutwardNormal_geometry M e.val.1 e.val.2).1

/-- The signed flux of an ambient field on one physical facet incidence. -/
def stokesTetrahedronFacetFlux (F : V → V) (a : A) : ℝ :=
  ∫ x, ⟪F x, n[a]⟫_ℝ ∂area[a]

local notation "flux[" F "]" => stokesTetrahedronFacetFlux M F

private theorem flux_partner_eq_neg (F : V → V) (a : A) (ha : IsInterior M a) :
    flux[F] (partner M a) = -flux[F] a := by
  rw [stokesTetrahedronFacetFlux, faceMeasure_partner M a, faceNormal_partner M ha]
  simp only [inner_neg_right, integral_neg, stokesTetrahedronFacetFlux]

private abbrev Interior := {a : A // IsInterior M a}

private def interiorPartner (a : Interior M) : Interior M :=
  ⟨partner M a.val, partner_isInterior M a.property⟩

private theorem interiorPartner_involutive : Function.Involutive (interiorPartner M) :=
  fun a => Subtype.ext (partner_involutive M a.val)

local instance : Fintype (Interior M) := Fintype.ofFinite _

private theorem sum_interiorFlux_eq_zero (F : V → V) :
    (∑ a : Interior M, flux[F] a.val) = 0 := by
  let e : Equiv.Perm (Interior M) := (interiorPartner_involutive M).toPerm _
  have h := Equiv.sum_comp e (fun a : Interior M => flux[F] a.val)
  change (∑ a : Interior M, flux[F] (partner M a.val)) = _ at h
  simp_rw [fun a : Interior M => flux_partner_eq_neg M F a.val a.property] at h
  rw [Finset.sum_neg_distrib] at h
  linarith only [h]

private theorem facetFlux_sum_eq_exterior [Fintype I] (F : V → V) :
    (∑ i : I, ∑ r : Fin 4, flux[F] (i, r)) = ∑ e : E, flux[F] e.val := by
  classical
  let e : Interior M ⊕ E ≃ A := Equiv.sumCompl (IsInterior M)
  calc
    _ = ∑ a : A, flux[F] a := (Fintype.sum_prod_type (flux[F])).symm
    _ = ∑ a : Interior M ⊕ E, flux[F] (e a) := (Equiv.sum_comp e (flux[F])).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      change (∑ a : Interior M, flux[F] a.val) + (∑ e : E, flux[F] e.val) = _
      rw [sum_interiorFlux_eq_zero M F, zero_add]

/-- On a finite tetrahedral mesh the cell divergence integrals sum to the exterior facet fluxes.
Interior terms cancel in the actual physical facet measure. -/
theorem stokesTetrahedronMesh_integral_div_eq_exterior (F : V → V)
    (hF : ContinuousOn F (closure (Ω : Set V))) (hd : ContDiffOnClosure ℝ 1 F (Ω : Set V)) :
    (∫ x in (Ω : Set V), EuclideanSpace.div F x) = ∑ e : E, flux[F] e.val := by
  let _ : Fintype I := Fintype.ofFinite I
  have hi := hd.integrableOn_div Ω.isOpen M.bounded
  calc
    _ = ∫ x in ⋃ i, (K[i] : Set V), EuclideanSpace.div F x :=
      setIntegral_congr_set M.partition.iUnion_cell_ae_eq.symm
    _ = ∑ i : I, ∫ x in (K[i] : Set V), EuclideanSpace.div F x :=
      integral_iUnion_fintype (fun i => (M.partition.cell i).isOpen.measurableSet)
        M.partition.cell_disjoint (fun i => hi.mono_set (M.cell_le i))
    _ = ∑ i : I, ∑ r : Fin 4, flux[F] (i, r) := by
      exact Finset.sum_congr rfl fun i _ =>
        stokesTetrahedron_integral_div_eq_sum_facets M i
          (hF.mono (closure_mono (M.cell_le i))) (hd.mono (M.cell_le i))
    _ = _ := facetFlux_sum_eq_exterior M F

private theorem exteriorFlux_eq_integral (F : V → V)
    (hF : ContinuousOn F (closure (Ω : Set V)))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    (∑ e : E, flux[F] e.val) = ∫ x, ⟪F x, surfaceν x⟫_ℝ ∂surfaceμ := by
  have he (e : E) : (fun x => ⟪F x, n[e.val]⟫_ℝ) =ᵐ[area[e.val]] fun x => ⟪F x, surfaceν x⟫_ℝ :=
    (stokesTetrahedronMeshExteriorNormal_ae_eq M hreg e).symm.mono fun x hx =>
      congrArg (fun w => ⟪F x, w⟫_ℝ) hx
  rw [stokesTetrahedronMeshExteriorMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun e _ => integral_congr_ae (he e)
  · intro e _
    have := stokesTetrahedronFaceMeasure_isFinite M e.val.1 e.val.2
    have hc : ContinuousOn (fun x => ⟪F x, n[e.val]⟫_ℝ) (closure (Ω : Set V)) :=
      hF.inner continuousOn_const
    have hint := hc.integrableOn_compact (μ := area[e.val]) M.bounded.isCompact_closure
    have hcl : ∀ᵐ x ∂area[e.val], x ∈ closure (Ω : Set V) :=
      (ae_mem_exteriorFacet M e).mono fun x hx =>
        frontier_subset_closure ((not_isInterior_iff_subset_frontier M e.val).1 e.property hx)
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hcl] at hint
    exact hint.congr (he e)

/-- Global physical boundary data for a finite regular-open tetrahedral mesh domain. -/
def stokesTetrahedronMeshBoundaryData
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) : BoundaryData Ω where
  σ := surfaceμ
  ν := surfaceν
  isBounded := M.bounded
  isFiniteMeasure := inferInstance
  measure_compl_frontier := ae_iff.1 (ae_mem_frontier M)
  aestronglyMeasurable_ν := normal_aestronglyMeasurable M hreg
  ae_norm_ν := ae_norm_normal M hreg
  integral_div_eq F hF hd := (stokesTetrahedronMesh_integral_div_eq_exterior M F hF hd).trans
    (exteriorFlux_eq_integral M F hF hreg)

/-- On an exterior facet the global and incident cell boundary normals agree almost everywhere. -/
theorem stokesTetrahedronMeshBoundaryData_normal_ae_eq_cell
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) :
    (stokesTetrahedronMeshBoundaryData M hreg).ν =ᵐ[area[e.val]]
      (stokesTetrahedronCellBoundaryData M e.val.1).ν :=
  (stokesTetrahedronMeshExteriorNormal_ae_eq M hreg e).trans
    (stokesTetrahedronCellBoundaryData_normal_ae_eq M e.val.1 e.val.2).symm

/-- The exterior facet construction applies in particular to finite fitted Lipschitz domains. -/
def stokesTetrahedronMeshBoundaryData_of_isLipschitzDomain
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) : BoundaryData Ω :=
  stokesTetrahedronMeshBoundaryData M hΩ.interior_closure_eq

end

end ElmanSilvesterWathen.Chapter03
