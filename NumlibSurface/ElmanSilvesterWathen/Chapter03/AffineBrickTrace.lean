/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Numlib.Analysis.Sobolev.Boundary.ClosureGaussGreen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.AffineBrickFacetGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotMesh
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickPhysicalTraceFamily

/-! # Physical boundary data and Sobolev trace of an affine brick -/

namespace ElmanSilvesterWathen.Chapter03.StokesAffineBrick

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "P" => Fin 2 → ℝ
local notation "Side" => Fin 3 × Bool
local notation "endpt" => poissonBrickEndpoint

private def refKnot (_ : Fin 3) (n : ℕ) : ℝ := if n = 0 then -1 else 1

private theorem oneCellCount (k : Fin 3) : stokesBrickFineTensorCount 1 1 1 k = 1 := by
  fin_cases k <;> rfl

private theorem refKnot_strict (k : Fin 3) :
    StrictMonoOn (refKnot k) (Iic (stokesBrickFineTensorCount 1 1 1 k)) := by
  intro a _ b hb hab
  have hle : b ≤ 1 := by simpa only [oneCellCount] using Set.mem_Iic.1 hb
  have ha : a = 0 := by omega
  have hb' : b = 1 := by omega
  subst a
  subst b
  norm_num [refKnot]

private theorem refCount_pos (k : Fin 3) : 0 < stokesBrickFineTensorCount 1 1 1 k := by
  rw [oneCellCount]
  exact Nat.one_pos

private def refMesh := stokesBrickMeshOfKnots refKnot refKnot_strict refCount_pos

private def refIndex : StokesBrickFineTensorIndex 1 1 1 := (0, 0, 0)

private def refChart : StokesBrickCartesianCell refMesh refIndex :=
  (stokesBrickTensorGridOfKnots refKnot refKnot_strict refCount_pos).cartesianCell refIndex rfl

private theorem refChart_lower (a : Fin 3) : refChart.lower a = -1 := by
  fin_cases a <;> rfl

private theorem refChart_width (a : Fin 3) : refChart.width a = 2 := by
  fin_cases a <;> norm_num [refChart, StokesBrickTaylorHoodTensorGrid.cartesianCell,
    StokesBrickTaylorHoodTensorGrid.width, StokesBrickTaylorHoodTensorGrid.lower,
    stokesBrickTensorGridOfKnots, refKnot, refIndex, stokesBrickFineTensorCoord]

private theorem refChart_upper : refChart.lower + refChart.width = fun _ => 1 := by
  funext a
  norm_num [Pi.add_apply, refChart_lower, refChart_width]

private theorem refCell_eq : refMesh.partition.cell refIndex = poissonReferenceBrick := by
  have hlo : refChart.lower = fun _ => -1 := funext refChart_lower
  rw [refChart.cell_eq, refChart_upper, hlo]
  rfl

private theorem refParameter_eq (a : Fin 3) :
    refChart.traceParameterBox a = faceParameterBox := by
  have hlo : refChart.lower = fun _ => -1 := funext refChart_lower
  rw [StokesBrickCartesianCell.traceParameterBox, refChart_upper, hlo]
  rfl

private theorem refPoint_eq (s : Side) :
    refChart.tracePoint s.1 s.2 = referenceFacePoint s := by
  rcases s with ⟨a, b⟩
  funext y
  have he : refChart.lower a + (if b then refChart.width a else 0) = endpt b := by
    cases b <;> norm_num [refChart_lower, refChart_width, poissonBrickEndpoint]
  change WithLp.toLp 2 (a.insertNth (α := fun _ : Fin 3 => ℝ)
    (refChart.lower a + (if b then refChart.width a else 0)) y) =
      WithLp.toLp 2 (a.insertNth (α := fun _ : Fin 3 => ℝ) (endpt b) y)
  rw [he]

private theorem reference_integral_div_eq_faceFlux {F : V → V} (hF : ContDiff ℝ 1 F) :
    (∫ x in (poissonReferenceBrick : Set V), EuclideanSpace.div F x) =
      ∑ s : Side, ∫ x, ⟪F x, StokesBrickCartesianCell.faceNormal s⟫_ℝ ∂refChart.faceMeasure s := by
  calc
    _ = ∫ x, ⟪F x, refChart.outwardNormal x⟫_ℝ ∂refChart.surfaceMeasure := by
      rw [← refCell_eq]
      exact refChart.boundaryData.integral_div_eq_of_contDiff hF
    _ = _ := by
      have h (s : Side) : (fun x => ⟪F x, refChart.outwardNormal x⟫_ℝ) =ᵐ[refChart.faceMeasure s]
          fun x => ⟪F x, StokesBrickCartesianCell.faceNormal s⟫_ℝ :=
        (refChart.ae_mem_relativeOpenFace s).mono fun x hx =>
          congrArg (fun n => ⟪F x, n⟫_ℝ) (refChart.outwardNormal_eq_faceNormal hx)
      rw [StokesBrickCartesianCell.surfaceMeasure, integral_finsetSum_measure]
      · exact Finset.sum_congr rfl fun s _ => integral_congr_ae (h s)
      · intro s _
        exact (refChart.integrable_faceMeasure_of_continuousOn s
          (hF.continuous.inner continuous_const).continuousOn).congr (h s).symm

variable (A : V ≃L[ℝ] V) (c : V)

local notation "K" => poissonAffineBrick A c
local notation "Φ" => fun x : V => A x + c
local notation "J" => |LinearMap.det A.toLinearEquiv.toLinearMap|

private theorem continuous_affine : Continuous (Φ) := A.continuous.add continuous_const

private theorem faceMeasure_transport (s : Side) :
    faceMeasure A c s = ENNReal.ofReal (gram (faceTangent A s.1)) •
      Measure.map (Φ) (refChart.faceMeasure s) := by
  rw [faceMeasure, StokesBrickCartesianCell.faceMeasure,
    Measure.map_map (continuous_affine A c).measurable
      (refChart.continuous_tracePoint s).measurable,
    refParameter_eq, refPoint_eq]
  rfl

private theorem integral_cell_pullback (f : V → ℝ) :
    (∫ x in (K : Set V), f x) = J * ∫ y in (poissonReferenceBrick : Set V), f (A y + c) := by
  have he : Function.Injective (Φ) := fun _ _ h => A.injective (add_right_cancel h)
  have hd (y : V) : HasFDerivWithinAt (Φ)
      A.toContinuousLinearMap (poissonReferenceBrick : Set V) y :=
    (A.toContinuousLinearMap.hasFDerivAt.add_const c).hasFDerivWithinAt
  rw [← poissonAffineBrick_image A c, integral_image_eq_integral_abs_det_fderiv_smul volume
    poissonReferenceBrick.isOpen.measurableSet (fun y _ => hd y) he.injOn, integral_smul]
  rfl

private theorem integral_div_eq_sum_of_contDiff {F : V → V} (hF : ContDiff ℝ 1 F) :
    (∫ x in (K : Set V), EuclideanSpace.div F x) =
      ∑ s : Side, ∫ x, ⟪F x, faceNormal A s⟫_ℝ ∂faceMeasure A c s := by
  let G (x : V) := A.symm (F (A x + c))
  have hG : ContDiff ℝ 1 G :=
    A.symm.contDiff.comp (hF.comp (A.contDiff.add contDiff_const))
  have hdiv (x : V) : EuclideanSpace.div F (A x + c) = EuclideanSpace.div G x :=
    (EuclideanSpace.div_comp_continuousLinearEquiv A c
      (hF.differentiable one_ne_zero (A x + c))).symm
  rw [integral_cell_pullback A c, integral_congr_ae (.of_forall hdiv),
    reference_integral_div_eq_faceFlux hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hinner (x : V) : ⟪G x, StokesBrickCartesianCell.faceNormal s⟫_ℝ =
      ‖faceGradient A s.1‖ * ⟪F (A x + c), faceNormal A s⟫_ℝ := by
    rw [StokesBrickCartesianCell.faceNormal, EuclideanSpace.inner_single_right, conj_trivial,
      inner_faceNormal]
    change endpt s.2 * A.symm (F (A x + c)) s.1 =
      ‖faceGradient A s.1‖ *
        ((endpt s.2 / ‖faceGradient A s.1‖) * A.symm (F (A x + c)) s.1)
    field_simp [(norm_faceGradient_pos A s.1).ne']
  rw [faceMeasure_transport, integral_smul_measure,
    ENNReal.toReal_ofReal (gram_nonneg _),
    integral_map (continuous_affine A c).measurable.aemeasurable
      (hF.continuous.inner continuous_const).aestronglyMeasurable, gram_faceTangent]
  simp_rw [hinner, integral_const_mul, smul_eq_mul]
  ring

private theorem measurableSet_relativeOpenFace (s : Side) :
    MeasurableSet (relativeOpenFace A c s) := by
  have hc (k : Fin 3) : Continuous (fun x : V => poissonBrickCoords A c x k) :=
    (EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous.comp
      (A.symm.continuous.comp (continuous_id.sub continuous_const))
  have he : relativeOpenFace A c s = {x : V | poissonBrickCoords A c x s.1 = endpt s.2} ∩
      ⋂ k : {k : Fin 3 // k ≠ s.1}, {x : V | poissonBrickCoords A c x k.val ∈ Ioo (-1 : ℝ) 1} := by
    ext x
    simp [relativeOpenFace, Subtype.forall]
  rw [he]
  exact (isClosed_eq (hc s.1) continuous_const).measurableSet.inter <|
    MeasurableSet.iInter fun k => (hc k.val).measurable measurableSet_Ioo

private theorem ae_mem_relativeOpenFace (s : Side) :
    ∀ᵐ x ∂faceMeasure A c s, x ∈ relativeOpenFace A c s := by
  rw [faceMeasure_eq_hausdorff]
  exact ae_restrict_mem (measurableSet_relativeOpenFace A c s)

private theorem cell_bounded : Bornology.IsBounded (K : Set V) := by
  rw [← poissonAffineBrick_image A c]
  have hb : Bornology.IsBounded (poissonReferenceBrick : Set V) := axisBox_isBounded _ _
  exact ((hb.isCompact_closure).image (continuous_affine A c)).isBounded.subset
    (image_mono subset_closure)

private theorem cell_convex : Convex ℝ (K : Set V) := by
  rw [← poissonAffineBrick_image A c]
  let L : V →ᵃ[ℝ] V := A.toLinearEquiv.toLinearMap.toAffineMap + AffineMap.const ℝ V c
  change Convex ℝ (L '' (poissonReferenceBrick : Set V))
  exact (convex_axisBox _ _).affine_image L

private theorem cell_nonempty : (K : Set V).Nonempty := by
  rw [← poissonAffineBrick_image A c]
  have h0 : (0 : V) ∈ (poissonReferenceBrick : Set V) := mem_axisBox.2 (by simp)
  exact ⟨_, mem_image_of_mem _ h0⟩

/-- The physical ambient surface measure sums the six oblique facets. -/
def surfaceMeasure : Measure V := ∑ s : Side, faceMeasure A c s

instance : IsFiniteMeasure (surfaceMeasure A c) := by
  unfold surfaceMeasure
  infer_instance

/-- The normal on relative-open facets is the outward normalized inverse coordinate vector. -/
def outwardNormal (x : V) : V := by
  classical
  exact if h : ∃ s : Side, x ∈ relativeOpenFace A c s then faceNormal A h.choose else 0

/-- The ambient normal agrees with the coordinate-side normal on its relative-open facet. -/
theorem outwardNormal_eq {s : Side} {x : V} (hx : x ∈ relativeOpenFace A c s) :
    outwardNormal A c x = faceNormal A s := by
  have h : ∃ r : Side, x ∈ relativeOpenFace A c r := ⟨s, hx⟩
  rw [outwardNormal, dite_eq_left h]
  have he : h.choose = s := by
    by_contra hn
    exact disjoint_left.1 (relativeOpenFace_disjoint A c hn) h.choose_spec hx
  rw [he]

private theorem normal_ae_eq (s : Side) :
    outwardNormal A c =ᵐ[faceMeasure A c s] fun _ => faceNormal A s :=
  (ae_mem_relativeOpenFace A c s).mono fun _ hx => outwardNormal_eq A c hx

private theorem ae_mem_frontier : ∀ᵐ x ∂surfaceMeasure A c, x ∈ frontier (K : Set V) := by
  rw [surfaceMeasure, ae_finsetSum_measure_iff]
  exact fun s _ => (ae_mem_relativeOpenFace A c s).mono fun _ hx =>
    relativeOpenFace_subset_frontier A c s hx

private theorem normal_aestronglyMeasurable :
    AEStronglyMeasurable (outwardNormal A c) (surfaceMeasure A c) := by
  rw [surfaceMeasure]
  exact aestronglyMeasurable_finsetSum_measure fun s _ =>
    aestronglyMeasurable_const.congr (normal_ae_eq A c s).symm

private theorem ae_unit_normal : ∀ᵐ x ∂surfaceMeasure A c, ‖outwardNormal A c x‖ = 1 := by
  rw [surfaceMeasure, ae_finsetSum_measure_iff]
  exact fun s _ => (normal_ae_eq A c s).mono fun _ hx =>
    (congrArg norm hx).trans (norm_faceNormal A s)

private theorem integral_normalFlux_eq_faceFlux {F : V → V}
    (hF : ContinuousOn F (closure (K : Set V))) :
    (∫ x, ⟪F x, outwardNormal A c x⟫_ℝ ∂surfaceMeasure A c) =
      ∑ s : Side, ∫ x, ⟪F x, faceNormal A s⟫_ℝ ∂faceMeasure A c s := by
  have he (s : Side) :
      (fun x => ⟪F x, outwardNormal A c x⟫_ℝ) =ᵐ[faceMeasure A c s]
        fun x => ⟪F x, faceNormal A s⟫_ℝ :=
    (normal_ae_eq A c s).mono fun x hx => congrArg (fun n => ⟪F x, n⟫_ℝ) hx
  rw [surfaceMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun s _ => integral_congr_ae (he s)
  · intro s _
    have hc : ContinuousOn (fun x => ⟪F x, faceNormal A s⟫_ℝ) (closure (K : Set V)) :=
      hF.inner continuousOn_const
    have hi := hc.integrableOn_compact (μ := faceMeasure A c s) (cell_bounded A c).isCompact_closure
    have hcl : ∀ᵐ x ∂faceMeasure A c s, x ∈ closure (K : Set V) :=
      (ae_mem_relativeOpenFace A c s).mono fun _ hx => (relativeOpenFace_subset_frontier A c s hx).1
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hcl] at hi
    exact hi.congr (he s).symm

/-- Physical boundary data of an invertible affine image of the reference brick. -/
def boundaryData : BoundaryData K where
  σ := surfaceMeasure A c
  ν := outwardNormal A c
  isBounded := cell_bounded A c
  isFiniteMeasure := inferInstance
  measure_compl_frontier := ae_iff.1 (ae_mem_frontier A c)
  aestronglyMeasurable_ν := normal_aestronglyMeasurable A c
  ae_norm_ν := ae_unit_normal A c
  integral_div_eq F hF hd := by
    refine EuclideanSpace.integral_div_eq_of_hasUniformSmoothDensity (cell_bounded A c)
      (Convex.hasUniformSmoothDensity (cell_bounded A c) (cell_convex A c)
        (cell_nonempty A c) ENNReal.one_ne_top)
      ((ae_mem_frontier A c).mono fun _ hx => frontier_subset_closure hx)
      (normal_aestronglyMeasurable A c) (ae_unit_normal A c) ?_ hF hd
    intro g hg
    exact (integral_div_eq_sum_of_contDiff A c hg).trans
      (integral_normalFlux_eq_faceFlux A c hg.continuous.continuousOn).symm

/-- The cell boundary measure sums intrinsic area on the six relative-open facets. -/
theorem boundaryData_measure :
    (boundaryData A c).σ = ∑ s : Side, (μHE[2] : Measure V).restrict (relativeOpenFace A c s) := by
  change (∑ s : Side, faceMeasure A c s) = _
  simp_rw [faceMeasure_eq_hausdorff]

/-- The cell boundary normal equals the outward facet normal almost everywhere on each facet. -/
theorem boundaryData_normal_ae_eq (s : Side) :
    (boundaryData A c).ν =ᵐ[faceMeasure A c s] fun _ => faceNormal A s :=
  normal_ae_eq A c s

/-- Gauss–Green on the physical brick with the six oblique facet fluxes. -/
theorem integral_div_eq_sum_facets {F : V → V}
    (hF : ContinuousOn F (closure (K : Set V))) (hd : ContDiffOnClosure ℝ 1 F (K : Set V)) :
    (∫ x in (K : Set V), EuclideanSpace.div F x) =
      ∑ s : Side, ∫ x, ⟪F x, faceNormal A s⟫_ℝ ∂faceMeasure A c s :=
  ((boundaryData A c).integral_div_eq F hF hd).trans
    (integral_normalFlux_eq_faceFlux A c hF)

private theorem hasTransversalField : (boundaryData A c).HasTransversalField := by
  let m := ∑ a : Fin 3, ‖faceGradient A a‖
  obtain ⟨R, hR⟩ := (cell_bounded A c).closure.subset_closedBall c
  let χ : ContDiffBump c := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨fun x => χ x • (m • (x - c)),
    χ.contDiff.smul ((contDiff_id.sub contDiff_const).const_smul m),
    χ.hasCompactSupport.smul_right, ?_⟩
  change ∀ᵐ x ∂surfaceMeasure A c, 1 ≤ ⟪χ x • (m • (x - c)), outwardNormal A c x⟫_ℝ
  rw [surfaceMeasure, ae_finsetSum_measure_iff]
  intro s _
  refine (ae_mem_relativeOpenFace A c s).mono fun x hx => ?_
  have hχ : χ x = 1 := χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
    (by linarith [le_max_left R 0]) (hR (relativeOpenFace_subset_frontier A c s hx).1))
  have he : A.symm (x - c) s.1 = endpt s.2 := hx.1
  rw [hχ, one_smul, outwardNormal_eq A c hx, real_inner_smul_left, inner_faceNormal, he]
  have hside : (endpt s.2 / ‖faceGradient A s.1‖) * endpt s.2 = ‖faceGradient A s.1‖⁻¹ := by
    rcases s with ⟨a, b⟩
    cases b <;> simp [poissonBrickEndpoint, div_eq_mul_inv]
  rw [hside, ← div_eq_mul_inv, one_le_div (norm_faceGradient_pos A s.1)]
  exact Finset.single_le_sum (fun a _ => norm_nonneg (faceGradient A a)) (Finset.mem_univ s.1)

/-- Sobolev trace and weak Green formulas on the actual affine brick at all finite exponents. -/
def traceFamily : (boundaryData A c).TraceFamily :=
  (boundaryData A c).traceFamily (hasTransversalField A c)
    (fun _ _ hp =>
      Convex.hasSmoothDensity (cell_bounded A c) (cell_convex A c) (cell_nonempty A c) hp)
    (fun _ _ hp => Convex.hasUniformSmoothDensity (cell_bounded A c) (cell_convex A c)
      (cell_nonempty A c) hp)

end

end ElmanSilvesterWathen.Chapter03.StokesAffineBrick
