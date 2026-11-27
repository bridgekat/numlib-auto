/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.ClosureGaussGreen
import Numlib.Analysis.Sobolev.Boundary.Density
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarFacetTrace

/-! # Physical boundary data and Sobolev traces on an affine tetrahedron -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory
  MvPolynomial Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

local notation "K[" i "]" => M.partition.cell i
local notation "facet[" i "," r "]" => stokesTetrahedronOpenFace M i r
local notation "area[" i "," r "]" => stokesTetrahedronFaceMeasure M i r
local notation "n[" i "," r "]" => stokesTetrahedronFaceOutwardNormal M i r

/-- A relative-open physical facet lies in the frontier of its tetrahedron. -/
theorem stokesTetrahedronOpenFace_subset_frontier (i : I) (r : Fin 4) :
    facet[i,r] ⊆ frontier (K[i] : Set V) := by
  intro x hx
  rw [(M.partition.cell i).isOpen.frontier_eq]
  refine ⟨stokesTetrahedronOpenFace_subset_closure M i r hx, fun hi => ?_⟩
  let y := (M.linear i).symm (x - M.origin i)
  have hy : y ∈ referenceTetrahedron := by
    change (M.linear i).symm x + -(M.linear i).symm (M.origin i) ∈ referenceTetrahedron at hi
    simpa only [y, map_sub, sub_eq_add_neg] using hi
  have hp := mem_referenceTetrahedron.1 hy
  have hz : eval (fun k => y k) (bary r) = 0 :=
    hx.1.2 r (Finset.notMem_erase _ _)
  revert hz
  refine Fin.cases ?_ (fun k => ?_) r
  · change eval (fun k => y k) (1 - ∑ k : Fin 3, X k) = 0 → False
    intro he
    have he' : 1 - (y 0 + y 1 + y 2) = 0 := by
      simpa [Fin.sum_univ_three] using he
    linarith only [he', hp.2]
  · intro he
    change eval (fun l => y l) (X k) = 0 at he
    exact (hp.1 k).ne' (by simpa using he)

/-- The physical surface measure is the sum of the four affine facet area measures. -/
def stokesTetrahedronCellSurfaceMeasure (i : I) : Measure V := ∑ r : Fin 4, area[i,r]

local instance facetIsFiniteMeasure (i : I) (r : Fin 4) : IsFiniteMeasure (area[i,r]) :=
  stokesTetrahedronFaceMeasure_isFinite M i r

instance (i : I) : IsFiniteMeasure (stokesTetrahedronCellSurfaceMeasure M i) := by
  unfold stokesTetrahedronCellSurfaceMeasure
  infer_instance

/-- The piecewise constant outward unit normal, defined on the relative interiors of the facets. -/
def stokesTetrahedronCellOutwardNormal (i : I) (x : V) : V := by
  classical
  exact if h : ∃ r : Fin 4, x ∈ facet[i,r] then n[i,h.choose] else 0

local notation "σ[" i "]" => stokesTetrahedronCellSurfaceMeasure M i
local notation "ν[" i "]" => stokesTetrahedronCellOutwardNormal M i

private theorem ae_mem_openFace (i : I) (r : Fin 4) :
    ∀ᵐ x ∂area[i,r], x ∈ facet[i,r] :=
  ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M i r)

private theorem ae_mem_frontier (i : I) :
    ∀ᵐ x ∂σ[i], x ∈ frontier (K[i] : Set V) := by
  rw [stokesTetrahedronCellSurfaceMeasure, ae_finsetSum_measure_iff]
  exact fun r _ => (ae_mem_openFace M i r).mono fun _ hx =>
    stokesTetrahedronOpenFace_subset_frontier M i r hx

/-- On each relative-open facet the cell normal is the given physical outward vector. -/
theorem stokesTetrahedronCellOutwardNormal_eq (i : I) {r : Fin 4} {x : V}
    (hx : x ∈ facet[i,r]) : ν[i] x = n[i,r] := by
  have h : ∃ s : Fin 4, x ∈ facet[i,s] := ⟨r, hx⟩
  rw [stokesTetrahedronCellOutwardNormal, dite_eq_left h]
  have he : h.choose = r := by
    by_contra hn
    exact Set.disjoint_left.1 (stokesTetrahedronOpenFace_disjoint M i hn) h.choose_spec hx
  rw [he]

private theorem normal_ae_eq (i : I) (r : Fin 4) : ν[i] =ᵐ[area[i,r]] fun _ => n[i,r] :=
  (ae_mem_openFace M i r).mono fun _ hx => stokesTetrahedronCellOutwardNormal_eq M i hx

private theorem normal_aestronglyMeasurable (i : I) : AEStronglyMeasurable ν[i] σ[i] := by
  rw [stokesTetrahedronCellSurfaceMeasure]
  exact aestronglyMeasurable_finsetSum_measure fun r _ =>
    aestronglyMeasurable_const.congr (normal_ae_eq M i r).symm

private theorem ae_norm_normal (i : I) : ∀ᵐ x ∂σ[i], ‖ν[i] x‖ = 1 := by
  rw [stokesTetrahedronCellSurfaceMeasure, ae_finsetSum_measure_iff]
  exact fun r _ => (normal_ae_eq M i r).mono fun _ hx =>
    (congrArg norm hx).trans (stokesTetrahedronFaceOutwardNormal_geometry M i r).1

private theorem cell_bounded (i : I) : Bornology.IsBounded (K[i] : Set V) :=
  M.bounded.subset (M.cell_le i)

private theorem cell_convex (i : I) : Convex ℝ (K[i] : Set V) := by
  change Convex ℝ (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V)
  rw [← poissonAffineTetrahedron_image]
  let A : V →ᵃ[ℝ] V := (M.linear i).toLinearEquiv.toLinearMap.toAffineMap +
    AffineMap.const ℝ V (M.origin i)
  change Convex ℝ (A '' (referenceTetrahedron : Set V))
  exact convex_referenceTetrahedron.affine_image A

private theorem cell_nonempty (i : I) : (K[i] : Set V).Nonempty := by
  change (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V).Nonempty
  rw [← poissonAffineTetrahedron_image]
  let y : V := WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)
  exact ⟨_, mem_image_of_mem _ (show y ∈ referenceTetrahedron from
    mem_referenceTetrahedron.2 (by constructor <;> norm_num [y]))⟩

private theorem integral_boundaryFlux_eq_sum (i : I) {F : V → V}
    (hF : ContinuousOn F (closure (K[i] : Set V))) :
    (∫ x, ⟪F x, ν[i] x⟫_ℝ ∂σ[i]) =
      ∑ r : Fin 4, ∫ x, ⟪F x, n[i,r]⟫_ℝ ∂area[i,r] := by
  have h (r : Fin 4) :
      (fun x => ⟪F x, ν[i] x⟫_ℝ) =ᵐ[area[i,r]] (fun x => ⟪F x, n[i,r]⟫_ℝ) :=
    (normal_ae_eq M i r).mono fun x hx => congrArg (fun n => ⟪F x, n⟫_ℝ) hx
  rw [stokesTetrahedronCellSurfaceMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun r _ => integral_congr_ae (h r)
  · intro r _
    have hcl : ∀ᵐ x ∂area[i,r], x ∈ closure (K[i] : Set V) :=
      (ae_mem_openFace M i r).mono fun _ hx => stokesTetrahedronOpenFace_subset_closure M i r hx
    have hc : ContinuousOn (fun x => ⟪F x, n[i,r]⟫_ℝ) (closure (K[i] : Set V)) :=
      hF.inner continuousOn_const
    have hi := hc.integrableOn_compact (μ := area[i,r])
      (cell_bounded M i).isCompact_closure
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hcl] at hi
    exact hi.congr (h r).symm

private theorem integral_div_eq_sum_of_contDiff (i : I) {F : V → V} (hF : ContDiff ℝ 1 F) :
    (∫ x in (K[i] : Set V), EuclideanSpace.div F x) =
      ∑ r : Fin 4, ∫ x, ⟪F x, n[i,r]⟫_ℝ ∂area[i,r] := by
  let f (k : Fin 3) (x : V) := F x k
  have hf (k : Fin 3) : ContDiff ℝ 1 (f k) :=
    (EuclideanSpace.proj k : V →L[ℝ] ℝ).contDiff.comp hF
  have hd : EuclideanSpace.div F = fun x => ∑ k : Fin 3, fderiv ℝ (f k) x (single k 1) := by
    funext x
    unfold EuclideanSpace.div
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = fderiv ℝ ((EuclideanSpace.proj k) ∘ F) x (single k 1)
    rw [fderiv_comp x (EuclideanSpace.proj k).differentiableAt
      (hF.differentiable one_ne_zero x), ContinuousLinearMap.fderiv]
    rfl
  rw [hd, integral_finsetSum]
  · simp_rw [stokesTetrahedron_integral_fderiv_eq_facetFlux M i (hf _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      exact .of_forall fun x => by
        change (∑ k : Fin 3, f k x * ⟪n[i,r], single k 1⟫_ℝ) = ⟪F x, n[i,r]⟫_ℝ
        rw [EuclideanSpace.real_inner_eq_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [f, EuclideanSpace.inner_single_right]
    · intro k _
      exact stokesTetrahedronFaceMeasure_integrable_of_continuous M i r
        ((hf k).continuous.mul continuous_const)
  · intro k _
    have hc := ((hf k).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := (single k (1 : ℝ) : V)))
    exact (hc.continuousOn.integrableOn_compact (cell_bounded M i).isCompact_closure).mono_set
      subset_closure

/-- Physical boundary data on the actual affine tetrahedron, with the four facet measures. -/
def stokesTetrahedronCellBoundaryData (i : I) : BoundaryData (K[i]) where
  σ := σ[i]
  ν := ν[i]
  isBounded := cell_bounded M i
  isFiniteMeasure := inferInstance
  measure_compl_frontier := ae_iff.1 (ae_mem_frontier M i)
  aestronglyMeasurable_ν := normal_aestronglyMeasurable M i
  ae_norm_ν := ae_norm_normal M i
  integral_div_eq F hF hd := by
    refine EuclideanSpace.integral_div_eq_of_hasUniformSmoothDensity (cell_bounded M i)
      (Convex.hasUniformSmoothDensity (cell_bounded M i) (cell_convex M i) (cell_nonempty M i)
        ENNReal.one_ne_top)
      ((ae_mem_frontier M i).mono fun _ hx => frontier_subset_closure hx)
      (normal_aestronglyMeasurable M i) (ae_norm_normal M i) ?_ hF hd
    intro g hg
    exact (integral_div_eq_sum_of_contDiff M i hg).trans
      (integral_boundaryFlux_eq_sum M i hg.continuous.continuousOn).symm

/-- The cell boundary measure is two-dimensional Hausdorff area on the four relative-open facets. -/
theorem stokesTetrahedronCellBoundaryData_measure (i : I) :
    (stokesTetrahedronCellBoundaryData M i).σ =
      ∑ r : Fin 4, (μHE[2] : Measure V).restrict facet[i,r] := by
  change (∑ r : Fin 4, area[i,r]) = _
  simp_rw [stokesTetrahedronFaceMeasure_eq_hausdorff]

/-- The cell boundary normal agrees almost everywhere with the constant facet normal. -/
theorem stokesTetrahedronCellBoundaryData_normal_ae_eq (i : I) (r : Fin 4) :
    (stokesTetrahedronCellBoundaryData M i).ν =ᵐ[area[i,r]] fun _ => n[i,r] :=
  normal_ae_eq M i r

/-- Gauss–Green on an affine tetrahedron for a field of class C¹ up to the closed cell. -/
theorem stokesTetrahedron_integral_div_eq_sum_facets (i : I) {F : V → V}
    (hF : ContinuousOn F (closure (K[i] : Set V))) (hd : ContDiffOnClosure ℝ 1 F (K[i] : Set V)) :
    (∫ x in (K[i] : Set V), EuclideanSpace.div F x) =
      ∑ r : Fin 4, ∫ x, ⟪F x, n[i,r]⟫_ℝ ∂area[i,r] :=
  ((stokesTetrahedronCellBoundaryData M i).integral_div_eq F hF hd).trans
    (integral_boundaryFlux_eq_sum M i hF)

private theorem cell_hasTransversalField (i : I) :
    (stokesTetrahedronCellBoundaryData M i).HasTransversalField := by
  let H := stokesTetrahedronFaceHeight M i
  let w (x : V) : V := ∑ r : Fin 4,
    (H r)⁻¹ • (x - poissonTetrahedronVertex (M.linear i) (M.origin i) r)
  have hw : ContDiff ℝ 1 w :=
    ContDiff.sum fun _ _ => (contDiff_id.sub contDiff_const).const_smul _
  obtain ⟨R, hR⟩ := (cell_bounded M i).closure.subset_closedBall (0 : V)
  let χ : ContDiffBump (0 : V) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨fun x => χ x • w x, χ.contDiff.smul hw, χ.hasCompactSupport.smul_right, ?_⟩
  change ∀ᵐ x ∂σ[i], 1 ≤ ⟪χ x • w x, ν[i] x⟫_ℝ
  rw [stokesTetrahedronCellSurfaceMeasure, ae_finsetSum_measure_iff]
  intro r _
  refine (ae_mem_openFace M i r).mono fun x hx => ?_
  have hχ : χ x = 1 := χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
    (by linarith [le_max_left R 0]) (hR (stokesTetrahedronOpenFace_subset_closure M i r hx)))
  rw [hχ, one_smul, stokesTetrahedronCellOutwardNormal_eq M i hx, real_inner_comm]
  dsimp only [w]
  rw [inner_sum]
  simp_rw [real_inner_smul_right, stokesTetrahedron_inner_outward_sub_vertex M i _ r hx]
  rw [Finset.sum_eq_single r]
  · simp [H, (stokesTetrahedronFaceHeight_pos M i r).ne']
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

/-- The physical tetrahedron has its Sobolev trace family on the actual four facet measures. -/
def stokesTetrahedronCellTraceFamily (i : I) :
    (stokesTetrahedronCellBoundaryData M i).TraceFamily :=
  (stokesTetrahedronCellBoundaryData M i).traceFamily (cell_hasTransversalField M i)
    (fun _ _ hp =>
      Convex.hasSmoothDensity (cell_bounded M i) (cell_convex M i) (cell_nonempty M i) hp)
    (fun _ _ hp =>
      Convex.hasUniformSmoothDensity (cell_bounded M i) (cell_convex M i) (cell_nonempty M i) hp)

/-- The area measure of each physical facet is dominated by the cell surface measure. -/
theorem stokesTetrahedronFaceMeasure_le_cellBoundary (i : I) (r : Fin 4) :
    area[i,r] ≤ (stokesTetrahedronCellBoundaryData M i).σ := by
  change area[i,r] ≤ σ[i]
  rw [stokesTetrahedronCellSurfaceMeasure, ← Measure.sum_fintype]
  exact Measure.le_sum _ r

/-- The new boundary trace restricted to a facet agrees with the existing physical $H^1$ trace. -/
theorem stokesTetrahedronCellTraceFamily_restrict_eq (i : I) (r : Fin 4) :
    (Lp.monoMeasureL (stokesTetrahedronFaceMeasure_le_cellBoundary M i r)).comp
      ((stokesTetrahedronCellTraceFamily M i).traceL 2 (by norm_num)) =
        stokesTetrahedronCellTraceL M i r := by
  let T := stokesTetrahedronCellTraceFamily M i
  let hle := stokesTetrahedronFaceMeasure_le_cellBoundary M i r
  let L := (Lp.monoMeasureL hle).comp (T.traceL 2 (by norm_num))
  have hD : SobolevEuclidean.HasSmoothDensity 3 2 (K[i]) :=
    Convex.hasSmoothDensity (cell_bounded M i) (cell_convex M i) (cell_nonempty M i) (by norm_num)
  apply ContinuousLinearMap.ext
  intro u
  change L u = stokesTetrahedronCellTraceL M i r u
  refine hD.dense_smoothRestrictions.induction ?_
    (isClosed_eq L.continuous (stokesTetrahedronCellTraceL M i r).continuous) u
  intro v hv
  obtain ⟨f, hf, hfc, hfv⟩ := SobolevEuclidean.exists_contDiff_of_mem_smoothRestrictions hv
  apply Lp.ext
  have hT := T.traceL_ae_eq 2 (by norm_num) v f hfv hf.continuous.continuousOn
  exact (Lp.coeFn_monoMeasureL hle (T.traceL 2 (by norm_num) v)).trans
    ((hT.filter_mono (ae_mono hle)).trans
      (stokesTetrahedronCellTraceL_ae_eq_of_contDiff M i r v hf hfc hfv).symm)

end

end ElmanSilvesterWathen.Chapter03
