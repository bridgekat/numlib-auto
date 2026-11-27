/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.AffineBrickFacetIncidence

/-! # The physical boundary of a finite regular-open affine brick mesh

The area sum on the actual exterior faces equals the full normalized Hausdorff
area of the frontier. Cell edges have zero area, and the incidence involution
cancels the physical interior fluxes in the cell Gauss–Green sum. These are
the exterior geometric data for ESW §3.4.2 and §8.4.2, (8.62)–(8.63).
-/

namespace ElmanSilvesterWathen.Chapter03.StokesAffineBrickMesh

open Chapter01 EuclideanSpace Filter MeasureTheory Set StokesAffineBrickFacetIncidence
  TopologicalSpace
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)

local notation "A" => StokesAffineBrickFacetIncidence I
local notation "K[" i "]" => M.partition.cell i
local notation "C[" i "]" => poissonBrickCoords (M.linear i) (M.origin i)
local notation "Harea" => (μHE[2] : Measure V)
local notation "endpt" => poissonBrickEndpoint

/-- An exterior incidence is a facet slot whose relative interior misses the open domain. -/
abbrev ExteriorIncidence := {a : A // ¬IsInterior M a}

local notation "E" => ExteriorIncidence M

instance [Finite I] : Fintype E := Fintype.ofFinite _

/-- Exterior relative-open faces are disjoint in a regular-open mesh domain. -/
theorem exteriorOpenFace_disjoint (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    Pairwise (fun a b : E => Disjoint (openFace M a.val) (openFace M b.val)) := by
  intro a b hab
  apply Set.disjoint_left.2
  intro x ha hb
  by_cases hc : a.val.1 = b.val.1
  · have hs : a.val.2 ≠ b.val.2 := fun h => hab (Subtype.ext (Prod.ext hc h))
    change x ∈ StokesAffineBrick.relativeOpenFace (M.linear b.val.1)
      (M.origin b.val.1) b.val.2 at hb
    rw [← hc] at hb
    exact Set.disjoint_left.1 (StokesAffineBrick.relativeOpenFace_disjoint _ _ hs) ha hb
  · have hm : Matches M a.val b.val := ⟨hc, ⟨x, ha, hb⟩⟩
    exact a.property ⟨x, ha, openFace_subset_domain_of_matches M hreg.le hm ha⟩

private theorem continuous_coordinate (i : I) (k : Fin 3) : Continuous (fun x => C[i] x k) :=
  (EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous.comp
    ((M.linear i).symm.continuous.comp (continuous_id.sub continuous_const))

private theorem measurableSet_openFace (a : A) : MeasurableSet (openFace M a) := by
  have he : openFace M a = {x : V | C[a.1] x a.2.1 = endpt a.2.2} ∩
      ⋂ k : {k : Fin 3 // k ≠ a.2.1}, {x : V | C[a.1] x k.val ∈ Ioo (-1 : ℝ) 1} := by
    ext x
    simp [openFace, StokesAffineBrick.relativeOpenFace, Subtype.forall]
  rw [he]
  exact (isClosed_eq (continuous_coordinate M a.1 a.2.1) continuous_const).measurableSet.inter
    (MeasurableSet.iInter fun k => (continuous_coordinate M a.1 k.val).measurable measurableSet_Ioo)

/-- A physical facet's area measure is normalized Hausdorff area on its relative interior. -/
theorem areaMeasure_eq_restrict (a : A) : areaMeasure M a = (Harea).restrict (openFace M a) :=
  StokesAffineBrick.faceMeasure_eq_hausdorff _ _ _

private theorem ae_mem_openFace (a : A) : ∀ᵐ x ∂areaMeasure M a, x ∈ openFace M a := by
  rw [areaMeasure_eq_restrict]
  exact ae_restrict_mem (measurableSet_openFace M a)

/-- The union of the relative-open exterior facets lies in the physical frontier. -/
theorem iUnion_openFace_subset_frontier : (⋃ e : E, openFace M e.val) ⊆ frontier (Ω : Set V) := by
  intro x hx
  obtain ⟨e, he⟩ := mem_iUnion.1 hx
  exact (not_isInterior_iff_subset_frontier M e.val).1 e.property he

private theorem remaining_axis (a b : Fin 3) (hab : a ≠ b) :
    ∃ k : Fin 3, k ≠ a ∧ k ≠ b ∧ ∀ l, l ≠ a → l ≠ b → l = k := by
  revert a b
  decide

private theorem area_range_lineMap_null (p q : V) :
    Harea (range (AffineMap.lineMap p q : ℝ → V)) = 0 := by
  have h : (μH[2] : Measure ℝ) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  have hr := (lipschitzWith_lineMap (𝕜 := ℝ) p q).hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ) ≤ 2) (univ : Set ℝ)
  have hz : (μH[2] : Measure V) (range (AffineMap.lineMap p q : ℝ → V)) = 0 := by
    simpa [image_univ, h] using hr
  simp [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hz]

private theorem area_two_coordinates_null (i : I) {a b : Fin 3} (hab : a ≠ b) (p q : Bool) :
    Harea {x : V | C[i] x a = endpt p ∧ C[i] x b = endpt q} = 0 := by
  obtain ⟨k, hka, hkb, hk⟩ := remaining_axis a b hab
  let w : V := single a (endpt p) + single b (endpt q)
  let d : V := single k (1 : ℝ)
  let c := M.linear i w + M.origin i
  let u := M.linear i d
  apply measure_mono_null (t := range (AffineMap.lineMap c (c + u) : ℝ → V)) ?_
    (area_range_lineMap_null c (c + u))
  rintro x ⟨ha, hb⟩
  let t := C[i] x k
  have hw : (M.linear i).symm (x - M.origin i) = w + t • d := by
    ext l
    have ha' : (M.linear i).symm (x - M.origin i) a = endpt p := ha
    have hb' : (M.linear i).symm (x - M.origin i) b = endpt q := hb
    by_cases hla : l = a
    · subst l
      rw [ha']
      simp [w, d, hab, hka.symm]
    by_cases hlb : l = b
    · subst l
      rw [hb']
      simp [w, d, hab.symm, hkb.symm]
    · obtain rfl := hk l hla hlb
      simp [w, d, t, poissonBrickCoords, hka, hkb]
  refine ⟨t, ?_⟩
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_left]
  have he := congrArg (M.linear i) hw
  rw [ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul] at he
  dsimp only [c, u]
  calc
    _ = ((M.linear i) w + t • (M.linear i) d) + M.origin i := by abel
    _ = x := (sub_eq_iff_eq_add.1 he).symm

private def edgeSkeleton : Set V :=
  ⋃ i : I, ⋃ a : Fin 3, ⋃ b : {b : Fin 3 // b ≠ a}, ⋃ p : Bool, ⋃ q : Bool,
    {x : V | C[i] x a = endpt p ∧ C[i] x b.val = endpt q}

private theorem area_edgeSkeleton_null [Finite I] : Harea (edgeSkeleton M) = 0 := by
  classical
  unfold edgeSkeleton
  simp only [measure_iUnion_null_iff]
  exact fun i a b p q => area_two_coordinates_null M i b.property.symm p q

private theorem frontier_subset_openFaces_union_edges :
    frontier (Ω : Set V) ⊆ (⋃ e : E, openFace M e.val) ∪ edgeSkeleton M := by
  intro x hx
  rw [Ω.isOpen.frontier_eq] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (M.closure_eq ▸ hx.1)
  have hc := (mem_poissonAffineBrick_closure _ _ _).1 hi
  have hcell : ¬∀ j, C[i] x j ∈ Ioo (-1 : ℝ) 1 := fun h =>
    hx.2 (M.cell_le i ((StokesAffineBrick.mem_cell_iff_coordinates _ _ _).2 h))
  push Not at hcell
  obtain ⟨a, ha⟩ := hcell
  have endpoint (k : Fin 3) (hn : C[i] x k ∉ Ioo (-1 : ℝ) 1) :
      ∃ p, C[i] x k = endpt p := by
    by_cases hl : C[i] x k = -1
    · exact ⟨false, hl⟩
    · have hgt := lt_of_le_of_ne (hc k).1 (Ne.symm hl)
      exact ⟨true, le_antisymm (hc k).2 (le_of_not_gt fun hu => hn ⟨hgt, hu⟩)⟩
  obtain ⟨p, hp⟩ := endpoint a ha
  by_cases hrest : ∀ b ≠ a, C[i] x b ∈ Ioo (-1 : ℝ) 1
  · have ho : x ∈ openFace M (i, a, p) := ⟨hp, hrest⟩
    have he : ¬IsInterior M (i, a, p) := fun h => hx.2 (openFace_subset_domain M h ho)
    exact Or.inl (mem_iUnion.2 ⟨⟨(i, a, p), he⟩, ho⟩)
  · push Not at hrest
    obtain ⟨b, hba, hb⟩ := hrest
    obtain ⟨q, hq⟩ := endpoint b hb
    exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨⟨b, hba⟩,
      mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, hp, hq⟩⟩⟩⟩⟩)

/-- The global normal is the incident cell's outward normal on each exterior relative-open facet. -/
def exteriorNormal (x : V) : V := by
  classical
  exact if h : ∃ e : E, x ∈ openFace M e.val then normal M h.choose.val else 0

/-- The global normal agrees pointwise with the exterior slot's outward normal. -/
theorem exteriorNormal_eq (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (e : E) {x : V} (hx : x ∈ openFace M e.val) :
    exteriorNormal M x = normal M e.val := by
  have h : ∃ e : E, x ∈ openFace M e.val := ⟨e, hx⟩
  rw [exteriorNormal, dite_eq_left h]
  have he : h.choose = e := by
    by_contra hn
    exact Set.disjoint_left.1 (exteriorOpenFace_disjoint M hreg hn) h.choose_spec hx
  rw [he]

/-- Almost every point of an exterior facet has the incident cell's normal. -/
theorem exteriorNormal_ae_eq (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (e : E) : exteriorNormal M =ᵐ[areaMeasure M e.val] fun _ => normal M e.val :=
  (ae_mem_openFace M e.val).mono fun _ hx => exteriorNormal_eq M hreg e hx

/-- Each slot's physical area measure is dominated by its cell boundary measure. -/
theorem areaMeasure_le_cellBoundary (a : A) :
    areaMeasure M a ≤ (StokesAffineBrick.boundaryData (M.linear a.1) (M.origin a.1)).σ := by
  change areaMeasure M a ≤ ∑ s : Fin 3 × Bool, areaMeasure M (a.1, s)
  rw [← Measure.sum_fintype]
  exact Measure.le_sum (fun s : Fin 3 × Bool => areaMeasure M (a.1, s)) a.2

variable [Finite I]

/-- The sum of the physical area measures of the exterior facet incidences. -/
def exteriorMeasure : Measure V := ∑ e : E, areaMeasure M e.val

instance : IsFiniteMeasure (exteriorMeasure M) := by
  unfold exteriorMeasure
  infer_instance

/-- Every exterior facet area measure is dominated by the mesh exterior area measure. -/
theorem areaMeasure_le_exteriorMeasure (e : E) : areaMeasure M e.val ≤ exteriorMeasure M := by
  rw [exteriorMeasure, ← Measure.sum_fintype]
  exact Measure.le_sum (fun e : E => areaMeasure M e.val) e

/-- The exterior facet sum of a regular-open brick mesh is the full normalized
two-dimensional Hausdorff area of the physical frontier. -/
theorem exteriorMeasure_eq_frontier (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    exteriorMeasure M = (Harea).restrict (frontier (Ω : Set V)) := by
  have hS : (⋃ e : E, openFace M e.val) =ᵐ[Harea] frontier (Ω : Set V) := by
    have he : ∀ᵐ x ∂Harea, x ∉ edgeSkeleton M :=
      ae_iff.2 (by simpa using area_edgeSkeleton_null M)
    filter_upwards [he] with x hx
    exact propext ⟨fun h => iUnion_openFace_subset_frontier M h,
      fun h => (frontier_subset_openFaces_union_edges M h).resolve_right hx⟩
  rw [← Measure.restrict_congr_set hS, Measure.restrict_iUnion (exteriorOpenFace_disjoint M hreg)
    (fun e => measurableSet_openFace M e.val), Measure.sum_fintype, exteriorMeasure]
  exact Finset.sum_congr rfl fun e _ => areaMeasure_eq_restrict M e.val

local notation "surfaceμ" => exteriorMeasure M
local notation "surfaceν" => exteriorNormal M

private theorem ae_mem_frontier : ∀ᵐ x ∂surfaceμ, x ∈ frontier (Ω : Set V) := by
  rw [exteriorMeasure, ae_finsetSum_measure_iff]
  intro e _
  exact (ae_mem_openFace M e.val).mono fun x hx =>
    (not_isInterior_iff_subset_frontier M e.val).1 e.property hx

private theorem normal_aestronglyMeasurable
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    AEStronglyMeasurable surfaceν surfaceμ := by
  rw [exteriorMeasure]
  exact aestronglyMeasurable_finsetSum_measure fun e _ =>
    (aestronglyMeasurable_const (b := normal M e.val)).congr
      (exteriorNormal_ae_eq M hreg e).symm

private theorem ae_norm_normal
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) : ∀ᵐ x ∂surfaceμ, ‖surfaceν x‖ = 1 := by
  rw [exteriorMeasure, ae_finsetSum_measure_iff]
  exact fun e _ => (exteriorNormal_ae_eq M hreg e).mono fun _ hx =>
    (congrArg norm hx).trans (norm_normal M e.val)

/-- The signed flux of an ambient field on one physical facet incidence. -/
def facetFlux (F : V → V) (a : A) : ℝ :=
  ∫ x, ⟪F x, normal M a⟫_ℝ ∂areaMeasure M a

local notation "flux[" F "]" => facetFlux M F

private theorem flux_partner_eq_neg (F : V → V) (a : A) (ha : IsInterior M a) :
    flux[F] (partner M a) = -flux[F] a := by
  rw [facetFlux, areaMeasure_partner M a, normal_partner M ha]
  simp only [inner_neg_right, integral_neg, facetFlux]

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
    (∑ i : I, ∑ r : Fin 3 × Bool, flux[F] (i, r)) = ∑ e : E, flux[F] e.val := by
  classical
  let e : Interior M ⊕ E ≃ A := Equiv.sumCompl (IsInterior M)
  calc
    _ = ∑ a : A, flux[F] a := (Fintype.sum_prod_type (flux[F])).symm
    _ = ∑ a : Interior M ⊕ E, flux[F] (e a) := (Equiv.sum_comp e (flux[F])).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      change (∑ a : Interior M, flux[F] a.val) + (∑ e : E, flux[F] e.val) = _
      rw [sum_interiorFlux_eq_zero M F, zero_add]

/-- On a finite affine brick mesh the cell divergence integrals sum to the exterior facet fluxes.
Interior terms cancel in the actual physical facet measure. -/
theorem integral_div_eq_exterior (F : V → V)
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
    _ = ∑ i : I, ∑ r : Fin 3 × Bool, flux[F] (i, r) := by
      exact Finset.sum_congr rfl fun i _ =>
        StokesAffineBrick.integral_div_eq_sum_facets (M.linear i) (M.origin i)
          (hF.mono (closure_mono (M.cell_le i))) (hd.mono (M.cell_le i))
    _ = _ := facetFlux_sum_eq_exterior M F

private theorem exteriorFlux_eq_integral (F : V → V)
    (hF : ContinuousOn F (closure (Ω : Set V)))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    (∑ e : E, flux[F] e.val) = ∫ x, ⟪F x, surfaceν x⟫_ℝ ∂surfaceμ := by
  have he (e : E) :
      (fun x => ⟪F x, normal M e.val⟫_ℝ) =ᵐ[areaMeasure M e.val] fun x => ⟪F x, surfaceν x⟫_ℝ :=
    (exteriorNormal_ae_eq M hreg e).symm.mono fun x hx =>
      congrArg (fun w => ⟪F x, w⟫_ℝ) hx
  rw [exteriorMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun e _ => integral_congr_ae (he e)
  · intro e _
    have hc : ContinuousOn (fun x => ⟪F x, normal M e.val⟫_ℝ) (closure (Ω : Set V)) :=
      hF.inner continuousOn_const
    have hint := hc.integrableOn_compact (μ := areaMeasure M e.val) M.bounded.isCompact_closure
    have hcl : ∀ᵐ x ∂areaMeasure M e.val, x ∈ closure (Ω : Set V) :=
      (ae_mem_openFace M e.val).mono fun x hx =>
        frontier_subset_closure ((not_isInterior_iff_subset_frontier M e.val).1 e.property hx)
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hcl] at hint
    exact hint.congr (he e)

/-- Global physical boundary data for a finite regular-open affine brick mesh domain. -/
def boundaryData
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) : BoundaryData Ω where
  σ := surfaceμ
  ν := surfaceν
  isBounded := M.bounded
  isFiniteMeasure := inferInstance
  measure_compl_frontier := ae_iff.1 (ae_mem_frontier M)
  aestronglyMeasurable_ν := normal_aestronglyMeasurable M hreg
  ae_norm_ν := ae_norm_normal M hreg
  integral_div_eq F hF hd := (integral_div_eq_exterior M F hF hd).trans
    (exteriorFlux_eq_integral M F hF hreg)

/-- The actual boundary data carry the sum of the physical exterior facet areas. -/
theorem boundaryData_measure (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    (boundaryData M hreg).σ = exteriorMeasure M := rfl

/-- On an exterior facet the global and incident cell boundary normals agree almost everywhere. -/
theorem boundaryData_normal_ae_eq_cell
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) :
    (boundaryData M hreg).ν =ᵐ[areaMeasure M e.val]
      (StokesAffineBrick.boundaryData (M.linear e.val.1) (M.origin e.val.1)).ν :=
  (exteriorNormal_ae_eq M hreg e).trans
    (StokesAffineBrick.boundaryData_normal_ae_eq _ _ _).symm

end

end ElmanSilvesterWathen.Chapter03.StokesAffineBrickMesh
