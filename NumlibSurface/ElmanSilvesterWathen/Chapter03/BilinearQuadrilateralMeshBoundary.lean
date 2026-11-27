/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Hausdorff
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMeshIncidence

/-! # The physical exterior of a finite fitted bilinear quadrilateral mesh -/

namespace ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMesh

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace ENNReal

noncomputable section

local notation "V" => FlowSpace 2
variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
local notation "A" => Incidence I
local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "Harc" => (μH[1] : Measure V)

/-- Exterior incidences are the unmatched physical side slots. -/
abbrev ExteriorIncidence := {a : A // ¬IsInterior M a}

local notation "E" => ExteriorIncidence M

instance [Finite I] : Fintype E := Fintype.ofFinite _

instance (a : A) : IsFiniteMeasure (sideMeasure M a) :=
  inferInstanceAs (IsFiniteMeasure (edgeMeasure (M.vertex a.1 a.2) (M.vertex a.1 (a.2 + 1))))

/-- Arclength on each side is carried by its relative interior. -/
theorem ae_mem_openSide (a : A) : ∀ᵐ x ∂sideMeasure M a, x ∈ openSide M a :=
  ae_mem_openSegment (ne_of_inner_perp_ne_zero
    ((linearIndependent_pair_iff_inner_perp_ne_zero _ _).1
      (quadrilateralSideTriangle_linearIndependent (M.strictConvex a.1) a.2)))

private theorem edgeMeasure_eq_restrict_segment (P Q : V) :
    edgeMeasure P Q = (Harc).restrict (segment ℝ P Q) := by
  ext S hS
  rw [edgeMeasure_apply _ _ hS, Measure.restrict_apply hS, segment_eq_image_lineMap,
    ← image_preimage_inter, hausdorffMeasure_lineMap_image, hausdorffMeasure_real,
    ENNReal.smul_def, smul_eq_mul, nndist_comm, nndist_eq_nnnorm, ← coe_nnnorm,
    ENNReal.ofReal_coe_nnreal]

/-- Physical side arclength is Hausdorff arclength restricted to the relative-open segment. -/
theorem sideMeasure_eq_hausdorff (a : A) :
    sideMeasure M a = (Harc).restrict (openSide M a) := by
  calc
    _ = (sideMeasure M a).restrict (openSide M a) :=
      (Measure.restrict_eq_self_of_ae_mem (ae_mem_openSide M a)).symm
    _ = _ := by
      unfold sideMeasure BilinearQuadrilateral.sideMeasure
      rw [edgeMeasure_eq_restrict_segment]
      exact Measure.restrict_restrict_of_subset (openSide_subset_closedSide M a)

/-- Distinct exterior slots have disjoint relative-open physical sides. -/
theorem exteriorOpenSide_disjoint :
    Pairwise (fun a b : E => Disjoint (openSide M a.val) (openSide M b.val)) := by
  rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ h
  by_cases hij : i = j
  · subst j
    have hne : a ≠ b := by
      intro he
      exact h (Subtype.ext (Prod.ext rfl he))
    exact (BilinearQuadrilateral.openSegment_disjoint_otherSegment (M.strictConvex i) hne)
      |>.mono_right (openSide_subset_closedSide M (i, b))
  · exact Set.disjoint_left.2 fun x hx hy =>
      ha ⟨(j, b), matches_of_openSide_inter M hij ⟨x, hx, hy⟩⟩

/-- The exterior normal is the outward incident cell normal on each relative-open side. -/
def exteriorNormal (x : V) : V := by
  classical
  exact if h : ∃ e : E, x ∈ openSide M e.val then normal M h.choose.val else 0

/-- The exterior normal agrees with the incident cell normal on each relative-open side. -/
theorem exteriorNormal_eq (e : E) {x : V} (hx : x ∈ openSide M e.val) :
    exteriorNormal M x = normal M e.val := by
  have h : ∃ e : E, x ∈ openSide M e.val := ⟨e, hx⟩
  rw [exteriorNormal, dite_eq_left h]
  have he : h.choose = e := by
    by_contra hn
    exact Set.disjoint_left.1 (exteriorOpenSide_disjoint M hn) h.choose_spec hx
  rw [he]

/-- The exterior normal agrees almost everywhere for the physical side measure. -/
theorem exteriorNormal_ae_eq (e : E) :
    exteriorNormal M =ᵐ[sideMeasure M e.val] fun _ => normal M e.val :=
  (ae_mem_openSide M e.val).mono fun _ hx => exteriorNormal_eq M e hx

variable [Finite I]

/-- The frontier of a finite regular-open fitted mesh is exactly the union
of the closed physical exterior sides. -/
theorem frontier_eq_iUnion_exteriorClosedSides
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    frontier (Ω : Set V) = ⋃ e : E, closedSide M e.val := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, a, hs, hsub⟩ := M.boundary_faces x hx
    have h := (not_isInterior_iff_closedSide_subset_frontier M hreg (i, a)).2 hsub
    exact mem_iUnion.2 ⟨⟨(i, a), h⟩, hs⟩
  · exact iUnion_subset fun e =>
      (not_isInterior_iff_closedSide_subset_frontier M hreg e.val).1 e.property

/-- The sum of physical arclength on the exterior incidences of the fitted mesh. -/
def exteriorMeasure : Measure V := ∑ e : E, sideMeasure M e.val

instance : IsFiniteMeasure (exteriorMeasure M) := by
  unfold exteriorMeasure
  infer_instance

/-- Each exterior side measure is dominated by the physical exterior measure. -/
theorem sideMeasure_le_exteriorMeasure (e : E) : sideMeasure M e.val ≤ exteriorMeasure M := by
  rw [exteriorMeasure, ← Measure.sum_fintype]
  exact Measure.le_sum (fun e : E => sideMeasure M e.val) e

/-- On the actual regular-open fitted mesh, exterior arclength is exactly
Hausdorff arclength on the domain frontier. -/
theorem exteriorMeasure_eq_frontier
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    exteriorMeasure M = (Harc).restrict (frontier (Ω : Set V)) := by
  rw [frontier_eq_iUnion_exteriorClosedSides M hreg]
  have : NullSingletonClass (Harc) :=
    Measure.nullSingletonClass_hausdorff V (by norm_num)
  have hne (y : V) : ∀ᵐ x ∂Harc, x ≠ y :=
    ae_iff.2 (by simp)
  have hev (e : E) : closedSide M e.val =ᵐ[Harc] openSide M e.val := by
    change segment ℝ (M.vertex e.val.1 e.val.2) (M.vertex e.val.1 (e.val.2 + 1)) =ᵐ[Harc]
      openSegment ℝ (M.vertex e.val.1 e.val.2) (M.vertex e.val.1 (e.val.2 + 1))
    rw [← insert_endpoints_openSegment]
    filter_upwards [hne (M.vertex e.val.1 e.val.2), hne (M.vertex e.val.1 (e.val.2 + 1))]
      with x h₀ h₁
    simp [h₀, h₁]
  rw [Measure.restrict_congr_set (EventuallyEqSet.iUnion hev),
    Measure.restrict_iUnion (exteriorOpenSide_disjoint M)
      (fun e => measurableSet_openSegment _ _), Measure.sum_fintype, exteriorMeasure]
  exact Finset.sum_congr rfl fun e _ => sideMeasure_eq_hausdorff M e.val

local notation "surfaceμ" => exteriorMeasure M
local notation "surfaceν" => exteriorNormal M

private theorem ae_mem_frontier
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    ∀ᵐ x ∂surfaceμ, x ∈ frontier (Ω : Set V) := by
  rw [exteriorMeasure_eq_frontier M hreg]
  exact ae_restrict_mem isClosed_frontier.measurableSet

private theorem normal_aestronglyMeasurable : AEStronglyMeasurable surfaceν surfaceμ := by
  rw [exteriorMeasure]
  exact aestronglyMeasurable_finsetSum_measure fun e _ =>
    (aestronglyMeasurable_const (b := normal M e.val)).congr
      (exteriorNormal_ae_eq M e).symm

private theorem ae_norm_normal : ∀ᵐ x ∂surfaceμ, ‖surfaceν x‖ = 1 := by
  rw [exteriorMeasure, ae_finsetSum_measure_iff]
  exact fun e _ => (exteriorNormal_ae_eq M e).mono fun _ hx =>
    (congrArg norm hx).trans (norm_normal M e.val)

/-- The signed flux of an ambient field on one physical side incidence. -/
def incidenceFlux (F : V → V) (a : A) : ℝ :=
  ∫ x, ⟪F x, normal M a⟫_ℝ ∂sideMeasure M a

local notation "flux[" F "]" => incidenceFlux M F

omit [Finite I] in
private theorem flux_partner_eq_neg (F : V → V) (a : A) (ha : IsInterior M a) :
    flux[F] (partner M a) = -flux[F] a := by
  rw [incidenceFlux, sideMeasure_partner M a, normal_partner M ha]
  simp only [inner_neg_right, integral_neg, incidenceFlux]

private abbrev Interior := {a : A // IsInterior M a}

private def interiorPartner (a : Interior M) : Interior M :=
  ⟨partner M a.val, ⟨a.val, matches_symm M (partner_matches M a.property)⟩⟩

omit [Finite I] in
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

private theorem incidenceFlux_sum_eq_exterior [Fintype I] (F : V → V) :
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

/-- Cell divergence integrals sum to the exterior side fluxes of the finite
fitted mesh. Interior fluxes cancel for the actual arclength measure. -/
theorem integral_div_eq_exterior (F : V → V)
    (hF : ContinuousOn F (closure (Ω : Set V))) (hd : ContDiffOnClosure ℝ 1 F (Ω : Set V)) :
    (∫ x in (Ω : Set V), EuclideanSpace.div F x) = ∑ e : E, flux[F] e.val := by
  let _ : Fintype I := Fintype.ofFinite I
  have hi := hd.integrableOn_div Ω.isOpen M.partition.bounded
  calc
    _ = ∫ x in ⋃ i, (K[i] : Set V), EuclideanSpace.div F x :=
      setIntegral_congr_set M.partition.iUnion_cell_ae_eq.symm
    _ = ∑ i : I, ∫ x in (K[i] : Set V), EuclideanSpace.div F x :=
      integral_iUnion_fintype (fun i => (M.partition.cell i).isOpen.measurableSet)
        M.partition.cell_disjoint (fun i => hi.mono_set (M.cell_le i))
    _ = ∑ i : I, ∑ r : Fin 4, flux[F] (i, r) := by
      exact Finset.sum_congr rfl fun i _ =>
        BilinearQuadrilateral.integral_div_eq_sum_sideFlux (M.strictConvex i) F
          (hF.mono (closure_mono (M.cell_le i))) (hd.mono (M.cell_le i))
    _ = _ := incidenceFlux_sum_eq_exterior M F

private theorem exteriorFlux_eq_integral (F : V → V)
    (hF : ContinuousOn F (closure (Ω : Set V)))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    (∑ e : E, flux[F] e.val) = ∫ x, ⟪F x, surfaceν x⟫_ℝ ∂surfaceμ := by
  have he (e : E) :
      (fun x => ⟪F x, normal M e.val⟫_ℝ) =ᵐ[sideMeasure M e.val] fun x => ⟪F x, surfaceν x⟫_ℝ :=
    (exteriorNormal_ae_eq M e).symm.mono fun x hx =>
      congrArg (fun w => ⟪F x, w⟫_ℝ) hx
  rw [exteriorMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun e _ => integral_congr_ae (he e)
  · intro e _
    have hc : ContinuousOn (fun x => ⟪F x, normal M e.val⟫_ℝ) (closure (Ω : Set V)) :=
      hF.inner continuousOn_const
    have hint := hc.integrableOn_compact (μ := sideMeasure M e.val)
      M.partition.bounded.isCompact_closure
    have hcl : ∀ᵐ x ∂sideMeasure M e.val, x ∈ closure (Ω : Set V) :=
      (ae_mem_openSide M e.val).mono fun x hx =>
        frontier_subset_closure ((not_isInterior_iff_closedSide_subset_frontier M hreg e.val).1
          e.property (openSide_subset_closedSide M e.val hx))
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hcl] at hint
    exact hint.congr (he e)

/-- Global physical boundary data for a finite regular-open bilinear quadrilateral mesh domain. -/
def boundaryData
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) : BoundaryData Ω where
  σ := surfaceμ
  ν := surfaceν
  isBounded := M.partition.bounded
  isFiniteMeasure := inferInstance
  measure_compl_frontier := ae_iff.1 (ae_mem_frontier M hreg)
  aestronglyMeasurable_ν := normal_aestronglyMeasurable M
  ae_norm_ν := ae_norm_normal M
  integral_div_eq F hF hd := (integral_div_eq_exterior M F hF hd).trans
    (exteriorFlux_eq_integral M F hF hreg)

/-- The actual boundary data carry the sum of the physical exterior side measures. -/
theorem boundaryData_measure (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    (boundaryData M hreg).σ = exteriorMeasure M := rfl

/-- On an exterior side the global and incident cell boundary normals agree almost everywhere. -/
theorem boundaryData_normal_ae_eq_cell
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) :
    (boundaryData M hreg).ν =ᵐ[sideMeasure M e.val]
      (BilinearQuadrilateral.boundaryData (M.strictConvex e.val.1)).ν :=
  (exteriorNormal_ae_eq M e).trans
    (BilinearQuadrilateral.boundaryData_normal_ae_eq (M.strictConvex e.val.1) e.val.2).symm

end

end ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMesh
