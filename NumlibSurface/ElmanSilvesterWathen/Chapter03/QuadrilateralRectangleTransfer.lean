/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralNestedPatchSpaces
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularQ2PZeroTransfer

/-! # Conservative rectangular transfers in the fitted quadrilateral spaces -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "m[" D "]" => (volume.restrict (D : Set V))
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I : Type*} [Finite I]
  (R : PoissonRectangleQ1Mesh Ω I) (M : PoissonConvexQuadrilateralMesh Ω I)

private theorem rectangle_cell_eq (hvertex : ∀ i, M.vertex i = (R.cells i).vertex) (i : I) :
    M.partition.cell i = (R.cells i).cell := by
  apply Opens.ext
  change interior (quadrilateralCell (M.vertex i)) = _
  rw [hvertex, quadrilateralCell_rectangle_eq_closure, PoissonRectangle.regularOpen_cell]

private theorem tensor_rect_eq {T : PoissonRectangle} {i : I}
    (hvertex : M.vertex i = T.vertex) (f : V → ℝ)
    {x : V} (hx : x ∈ closure (T.cell : Set V)) :
    M.q2Assembly.interpolate f x = T.tensorInterpolate (G₂).axis f x := by
  have hc : x ∈ quadrilateralCell (M.vertex i) := by
    rwa [hvertex, quadrilateralCell_rectangle_eq_closure]
  unfold PoissonConvexQuadrilateralMesh.q2Assembly
  rw [M.referenceInterpolate_on_cell G₂
    (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide)) i f hc]
  obtain ⟨y, hy, rfl⟩ := hc
  simp only [Function.comp_apply, PoissonConvexQuadrilateralMesh.referenceInterpolate]
  have hi : quadrilateralReferenceCoords (M.strictConvex i)
      (quadrilateralElementMap (M.vertex i) y) = y :=
    quadrilateralReferenceCoords_leftInvOn (M.strictConvex i) hy
  rw [hi]
  have hp : f ∘ quadrilateralElementMap T.vertex = T.pullback f := by
    funext z
    exact congrArg f (quadrilateralElementMap_rectangle_eq_linearPart T z)
  simp only [hvertex, hp, PoissonRectangle.tensorInterpolate, Function.comp_apply,
    quadrilateralElementMap_rectangle_eq_linearPart, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply]


omit [Finite I] in
private theorem tensorGlued_zero
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (f : V → ℝ)
    (hf : R.tensorInterp G₂ f ∈ SobolevEuclideanZero 2 1 2 Ω) :
    EqOn (R.tensorGlued G₂ f) 0 (frontier (Ω : Set V)) := by
  let Q := R.triangulation
  let T := Q.traceFamily (Q.interiorEdgesSubset_of_regularOpen hreg)
  have he := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _
    (R.fn_tensorInterp G₂ f) (R.continuousOn_tensorGlued G₂ f)
  rw [T.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hf] at he
  have hz := (Lp.coeFn_zero ℝ 2 Q.boundaryMeasure).symm.trans he
  intro x hx
  rw [Q.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg] at hx
  obtain ⟨⟨t, a⟩, ht, hx⟩ := mem_iUnion₂.mp hx
  have hB := Triangulation.mem_boundaryEdges.mp ht
  have hsub := Q.segment_subset_frontier_of_isBoundaryEdge hB
  exact eqOn_segment_of_ae_eq (Triangulation.vertex_ne_vertex_add_one t a)
    ((R.continuousOn_tensorGlued G₂ f).mono (hsub.trans frontier_subset_closure))
    continuousOn_const (hz.symm.filter_mono (ae_mono
      (Triangulation.edgeMeasure_le_boundaryMeasure hB))) hx

/-- The homogeneous rectangular physical Q₂ carrier embeds in the fitted
quadrilateral Q₂ carrier when the ordered vertices match. -/
theorem stokesRectangleQ2VelocitySpace_le_fittedQuadrilateral
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hvertex : ∀ i, M.vertex i = (R.cells i).vertex) :
    stokesRectangleQ2VelocitySpace R ≤ stokesQuadrilateralQ2VelocitySpace M := by
  intro v hv a
  obtain ⟨⟨f, hf⟩, hzero⟩ := hv a
  change R.tensorInterp G₂ f = v a at hf
  rw [← hf] at hzero
  let g := R.tensorGlued G₂ f
  obtain ⟨u, hu⟩ := M.q2Assembly.interpolate_exists_mem_space (by decide) g
    (tensorGlued_zero R hreg f hzero)
  refine ⟨u.val, u.property, ?_⟩
  apply ext_of_fn_ae_eq
  refine hu.trans ?_
  rw [← hf]
  refine EventuallyEq.trans ?_ (R.fn_tensorInterp G₂ f).symm
  rw [← Measure.restrict_congr_set M.partition.iUnion_cell_ae_eq,
    Measure.restrict_iUnion M.partition.cell_disjoint
      (fun i => (M.partition.cell i).isOpen.measurableSet)]
  refine Measure.ae_sum_iff.mpr fun i => ?_
  filter_upwards [ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx
  have hc : x ∈ closure ((R.cells i).cell : Set V) := by
    rw [← rectangle_cell_eq R M hvertex i]
    exact subset_closure hx
  rw [tensor_rect_eq M (hvertex i) g hc, R.tensorGlued_on_cell G₂ f i hc]
  apply congrFun ((R.cells i).tensorInterpolate_congr_nodes G₂ ?_) x
  intro b
  rw [show g = R.tensorGlued G₂ f from rfl,
    R.tensorGlued_on_cell G₂ f i ((R.cells i).tensorNode_mem_closure_cell G₂ b)]
  exact (R.cells i).tensorInterpolate_apply_node (G₂).injective f b


/-- On the same fitted rectangular charts the existing conservative Q₂
transfer gives an actual homogeneous mapped velocity with the same bound
and exact weak divergence moments on all fine cells. -/
theorem stokesFittedQuadrilateral_smoothConservativeTransfer [Nonempty I]
    (S : PoissonRectangleSideRefinement R)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hvertex : ∀ i, M.vertex i = (R.cells i).vertex)
    {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α) (ha : ∀ i, (R.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (u : stokesZeroBoundaryVelocity Ω) (hu : u ∈ stokesSmoothZeroBoundaryVelocities Ω) :
    ∃ v : stokesQuadrilateralQ2VelocitySpace M,
      ‖v‖ ≤ (496 * ρ / Real.sqrt α) * ‖u‖ ∧
      ∀ i, (∫ x in (M.partition.cell i : Set V), stokesDivergence Ω v x) =
        ∫ x in (M.partition.cell i : Set V), stokesDivergence Ω u x := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨f, hf, hrep, hzero⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω u hu
  have hfrontier : frontier (Ω : Set V) =
      R.essentialSides (poissonRectangleDirichletSides R S) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      R.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hz k e (he : e ∈ poissonRectangleDirichletSides R S) :
      EqOn (f k) 0 ((R.cells e.1).edge e.2) := by
    intro x hx
    apply hzero k
    rw [hfrontier]
    exact mem_iUnion₂.mpr ⟨e, he, hx⟩
  obtain ⟨v, hn, hp⟩ :=
    stokesRectangleQ2_smoothPZeroTransfer (R := S) hreg hρ hα ha hcoer u f hf hrep hz
  refine ⟨⟨v, stokesRectangleQ2VelocitySpace_le_fittedQuadrilateral R M hreg hvertex v.property⟩,
    hn, fun i => ?_⟩
  have hc := hp (fun j => if j = i then 1 else 0)
  simp only [stokesPressureForm_rectanglePZeroExpansion] at hc
  rw [rectangle_cell_eq R M hvertex i]
  simpa [Finset.sum_ite_eq', Finset.sum_ite_eq] using hc

end
end ElmanSilvesterWathen.Chapter03
