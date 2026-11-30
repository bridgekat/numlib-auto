/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Support
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralNodalAssembly
import Numlib.NumericalAnalysis.FiniteElement.Conforming.AffineNodalSobolev

/-!
# Elman, Silvester and Wathen, Chapter 1: Essential nodal values for mapped Q₁ elements

The restriction of a mapped Q₁ interpolant to each physical side is the affine interpolation of the
two endpoint values. This describes the homogeneous test space and the affine trial space for any
selected collection of boundary sides. This material accompanies Chapter 1 of [elman2014finite].
-/

open Approximation MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter01

local notation "V" => FlowSpace 2

private theorem referenceQ1_affineEdgePoint (u : V → ℝ) (a : Fin 4) (t : ℝ) :
    poissonReferenceTensor q1Axis u
      (affineEdgePoint (quadrilateralReferenceVertex a) (quadrilateralReferenceVertex (a + 1)) t) =
      ((1 - t) / 2) * u (quadrilateralReferenceVertex a) +
        ((1 + t) / 2) * u (quadrilateralReferenceVertex (a + 1)) := by
  let x := affineEdgePoint (quadrilateralReferenceVertex a) (quadrilateralReferenceVertex (a + 1)) t
  let e := Equiv.ofBijective quadrilateralVertexIndex (by decide)
  have hmap : poissonReferenceTensor q1Axis u x =
      quadrilateralMap (u ∘ quadrilateralReferenceVertex) (WithLp.ofLp x) := by
    simpa only [poissonReferenceTensor, nodalInterp_apply, quadrilateralMap, quadrilateralShape,
      Function.comp_apply, quadrilateralReferenceVertex, poissonReferenceTensorNode,
      TensorLagrange.node, e, Equiv.ofBijective_apply] using
      (e.sum_comp (fun i => TensorLagrange.shape q1Axis i (fun j => x j) •
        u (poissonReferenceTensorNode q1Axis i))).symm
  change poissonReferenceTensor q1Axis u x = _
  rw [hmap]
  have hcoords : WithLp.ofLp x = ![![t, -1], ![1, t], ![-t, 1], ![-1, -t]] a := by
    funext j
    exact quadrilateralReferenceEdgePoint_coords a t j
  rw [hcoords]
  fin_cases a <;>
    norm_num [quadrilateralMap_bottom, quadrilateralMap_right, quadrilateralMap_top,
      quadrilateralMap_left, smul_eq_mul] <;> ring

private theorem elementMap_apply_referenceVertex (v : Fin 4 → V) (a : Fin 4) :
    quadrilateralElementMap v (quadrilateralReferenceVertex a) = v a := by
  simpa [affineEdgePoint] using quadrilateralElementMap_affineEdgePoint v a (-1)

namespace PoissonConvexQuadrilateralMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

/-- A finite selection of whole sides lying in the physical boundary. -/
structure EssentialBoundarySides where
  sides : Finset (I × Fin 4)
  subset_frontier : ∀ e ∈ sides,
    segment ℝ (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1)) ⊆ frontier (Ω : Set V)

namespace EssentialBoundarySides

variable {M} (D : M.EssentialBoundarySides)

/-- The essential portion of the boundary, including the endpoints. -/
def carrier : Set V :=
  ⋃ e ∈ D.sides, segment ℝ (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1))

/-- The set of vertices at which the essential values are prescribed. -/
def vertices : Set V :=
  ⋃ e ∈ D.sides, {M.vertex e.1 e.2, M.vertex e.1 (e.2 + 1)}

/-- The union of the selected quadrilateral sides is measurable. -/
theorem measurableSet_carrier : MeasurableSet D.carrier :=
  MeasurableSet.biUnion D.sides.countable_toSet fun _ _ => EuclideanSpace.measurableSet_segment _ _

/-- Every selected boundary side lies on the frontier of the domain. -/
theorem carrier_subset_frontier : D.carrier ⊆ frontier (Ω : Set V) :=
  iUnion₂_subset D.subset_frontier

/-- The initial endpoint of each selected side belongs to the selected vertex set. -/
theorem left_mem_vertices {e : I × Fin 4} (he : e ∈ D.sides) :
    M.vertex e.1 e.2 ∈ D.vertices :=
  mem_iUnion₂.mpr ⟨e, he, by simp⟩

/-- The terminal endpoint of each selected side belongs to the selected vertex set. -/
theorem right_mem_vertices {e : I × Fin 4} (he : e ∈ D.sides) :
    M.vertex e.1 (e.2 + 1) ∈ D.vertices :=
  mem_iUnion₂.mpr ⟨e, he, by simp⟩

/-- Every selected vertex lies on one of the selected sides. -/
theorem vertices_subset_carrier : D.vertices ⊆ D.carrier := by
  intro x hx
  obtain ⟨e, he, h⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨e, he, ?_⟩
  rcases mem_insert_iff.mp h with rfl | h
  · exact left_mem_segment ℝ _ _
  · obtain rfl := mem_singleton_iff.mp h
    exact right_mem_segment ℝ _ _

/-- The essential sides are in the support of the restricted boundary measure
if each selected side's arclength is absolutely continuous with respect to
the full boundary measure. -/
theorem carrier_subset_support_of_edgeMeasure_ac (μ : Measure V)
    (hμ : ∀ e ∈ D.sides,
      EuclideanSpace.edgeMeasure (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1)) ≪ μ) :
    D.carrier ⊆ (μ.restrict D.carrier).support := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
  let p := M.vertex e.1 e.2
  let q := M.vertex e.1 (e.2 + 1)
  have he₀ : e.2 + 3 ≠ e.2 := by
    generalize e.2 = a
    fin_cases a <;> decide
  have he₁ : e.2 + 3 ≠ e.2 + 1 := by
    generalize e.2 = a
    fin_cases a <;> decide
  have hpq : p ≠ q := by
    have hn : (triangleJacobian p q (M.vertex e.1 (e.2 + 3))).det ≠ 0 :=
      (M.strictConvex e.1).elim (fun h => (h e.2 (e.2 + 3) he₀ he₁).ne')
        (fun h => (h e.2 (e.2 + 3) he₀ he₁).ne)
    intro h
    apply hn
    simp [triangleJacobian_det, h]
  have hsupport : x ∈ (EuclideanSpace.edgeMeasure p q).support := by
    rw [Measure.support_eq_forall_isOpen]
    intro U hxU hU
    have hxcl : x ∈ closure (openSegment ℝ p q) := by
      rw [closure_openSegment]
      exact hxe
    exact EuclideanSpace.edgeMeasure_pos_of_isOpen hpq hU (mem_closure_iff.mp hxcl U hU hxU)
  have hsub : segment ℝ p q ⊆ D.carrier := subset_iUnion₂_of_subset e he subset_rfl
  have heq : (EuclideanSpace.edgeMeasure p q).restrict D.carrier = EuclideanSpace.edgeMeasure p q :=
    Measure.restrict_eq_self_of_ae_mem ((EuclideanSpace.ae_mem_segment p q).mono hsub)
  have hac := (hμ e he).restrict D.carrier
  change (EuclideanSpace.edgeMeasure p q).restrict D.carrier ≪ μ.restrict D.carrier at hac
  rw [heq] at hac
  exact hac.support_mono hsupport

end EssentialBoundarySides

variable [Finite I]

/-- The mapped Q₁ interpolant is affine on each physical element side. -/
theorem q1Assembly_interpolate_affineEdgePoint (i : I) (a : Fin 4) (u : V → ℝ)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    M.q1Assembly.interpolate u (affineEdgePoint (M.vertex i a) (M.vertex i (a + 1)) t) =
      ((1 - t) / 2) * u (M.vertex i a) + ((1 + t) / 2) * u (M.vertex i (a + 1)) := by
  let G := PoissonRectangleNodalGrid.evenlySpaced (k := 1) (by decide)
  have hG : G.axis = q1Axis := PoissonRectangleNodalGrid.evenlySpaced_one_axis
  let x := affineEdgePoint (quadrilateralReferenceVertex a) (quadrilateralReferenceVertex (a + 1)) t
  have hx : x ∈ quadrilateralReferenceCell := quadrilateralReferenceEdgePoint_mem a ht
  rw [← quadrilateralElementMap_affineEdgePoint]
  change M.q1Assembly.interpolate u (quadrilateralElementMap (M.vertex i) x) = _
  have he := M.referenceInterpolate_on_cell G
    (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide)) i u
    (show quadrilateralElementMap (M.vertex i) x ∈ quadrilateralCell (M.vertex i) from ⟨x, hx, rfl⟩)
  change M.q1Assembly.interpolate u (quadrilateralElementMap (M.vertex i) x) =
    M.referenceInterpolate G i u
    (quadrilateralReferenceCoords (M.strictConvex i) (quadrilateralElementMap (M.vertex i) x)) at he
  rw [he, quadrilateralReferenceCoords_leftInvOn (M.strictConvex i) hx,
    referenceInterpolate, hG]
  simpa only [x, Function.comp_apply, elementMap_apply_referenceVertex] using
    referenceQ1_affineEdgePoint (u ∘ quadrilateralElementMap (M.vertex i)) a t

/-- The assembled interpolant takes the given value at each physical vertex. -/
theorem q1Assembly_interpolate_vertex (i : I) (a : Fin 4) (u : V → ℝ) :
    M.q1Assembly.interpolate u (M.vertex i a) = u (M.vertex i a) := by
  simpa [affineEdgePoint] using
    M.q1Assembly_interpolate_affineEdgePoint i a u (t := -1) (by norm_num)

/-- The boundary restriction of the interpolant depends only on the essential
vertices, and equals the affine interpolation of their values on each side. -/
theorem q1Assembly_interpolate_eqOn_essentialSides (D : M.EssentialBoundarySides)
    {u g : V → ℝ} (h : EqOn u g D.vertices) :
    EqOn (M.q1Assembly.interpolate u) (M.q1Assembly.interpolate g) D.carrier := by
  intro y hy
  obtain ⟨e, he, hye⟩ := mem_iUnion₂.mp hy
  rw [← affineEdgePoint_image] at hye
  obtain ⟨t, ht, rfl⟩ := hye
  rw [M.q1Assembly_interpolate_affineEdgePoint _ _ _ ht,
    M.q1Assembly_interpolate_affineEdgePoint _ _ _ ht,
    h (D.left_mem_vertices he), h (D.right_mem_vertices he)]

/-- The mapped Q₁ nodal interpolant with values in the ambient Sobolev space. -/
abbrev q1SobolevInterpolate : (V → ℝ) →ₗ[ℝ] SobolevEuclidean 2 1 2 Ω :=
  M.q1Assembly.sobolevInterpolate (by decide) 2

/-- The interpolant with the prescribed essential nodal values and zero values
at the other nodes. -/
def q1EssentialLift (D : M.EssentialBoundarySides) (g : V → ℝ) : SobolevEuclidean 2 1 2 Ω :=
  M.q1SobolevInterpolate (D.vertices.indicator g)

/-- The actual assembled Q₁ space with zero prescribed essential nodal values. -/
def q1EssentialTestSpace (D : M.EssentialBoundarySides) :
    Submodule ℝ (SobolevEuclidean 2 1 2 Ω) :=
  (LinearMap.funLeft ℝ ℝ ((↑) : D.vertices → V)).ker.map M.q1SobolevInterpolate

/-- A Sobolev function lies in the essential Q1 test space exactly when it is the
interpolant of a function vanishing at every selected vertex. -/
theorem mem_q1EssentialTestSpace_iff (D : M.EssentialBoundarySides)
    (w : SobolevEuclidean 2 1 2 Ω) :
    w ∈ M.q1EssentialTestSpace D ↔
      ∃ a : V → ℝ, EqOn a 0 D.vertices ∧ M.q1SobolevInterpolate a = w := by
  rw [q1EssentialTestSpace, Submodule.mem_map]
  refine exists_congr fun a => and_congr_left' ?_
  rw [LinearMap.mem_ker]
  exact ⟨fun h _ hx => congrFun h ⟨_, hx⟩, fun h => funext fun x => h x.property⟩

/-- The essential Q1 test space is contained in the range of the Q1 Sobolev interpolation
map. -/
theorem q1EssentialTestSpace_le_range (D : M.EssentialBoundarySides) :
    M.q1EssentialTestSpace D ≤ LinearMap.range M.q1SobolevInterpolate := by
  intro w hw
  obtain ⟨a, _, rfl⟩ := (M.mem_q1EssentialTestSpace_iff D w).mp hw
  exact ⟨a, rfl⟩

instance (D : M.EssentialBoundarySides) : FiniteDimensional ℝ (M.q1EssentialTestSpace D) := by
  let _ : FiniteDimensional ℝ (LinearMap.range M.q1SobolevInterpolate) :=
    M.q1Assembly.finiteDimensional_range_sobolevInterpolate (by decide) 2
  exact Submodule.finiteDimensional_of_le (M.q1EssentialTestSpace_le_range D)

/-- The fully homogeneous free-nodal assembly embeds into the mixed test space. -/
theorem freeExpansion_mem_q1EssentialTestSpace (D : M.EssentialBoundarySides)
    (a : M.q1Assembly.freeNodes → ℝ) :
    (M.q1Assembly.freeExpansion (by decide) a).val ∈ M.q1EssentialTestSpace D := by
  refine (M.mem_q1EssentialTestSpace_iff D _).mpr ⟨M.q1Assembly.freeData a, ?_,
    M.q1Assembly.sobolevInterpolate_freeData (by decide) a⟩
  intro x hx
  exact M.q1Assembly.freeData_eqOn_zero a
    (fun h => h.2 (D.carrier_subset_frontier (D.vertices_subset_carrier hx)))

/-- The Sobolev trace of an interpolant is its physical boundary interpolant. -/
theorem q1SobolevInterpolate_trace_ae_eq {B : BoundaryData Ω} (tr : B.TraceFamily)
    (Γ : Set V) (u : V → ℝ) :
    (poissonBoundaryTrace tr Γ (M.q1SobolevInterpolate u) : V → ℝ) =ᵐ[B.σ.restrict Γ]
      M.q1Assembly.interpolate u :=
  (poissonBoundaryTrace_ae_eq tr Γ _).trans
    (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _
      (M.q1Assembly.fn_sobolevInterpolate (by decide) 2 u)
      (M.q1Assembly.interpolate_continuousOn u)))

/-- Every assembled test function has zero trace on the selected essential sides. -/
theorem q1EssentialTestSpace_le_traceKer {B : BoundaryData Ω} (tr : B.TraceFamily)
    (D : M.EssentialBoundarySides) :
    M.q1EssentialTestSpace D ≤ (poissonBoundaryTrace tr D.carrier).ker := by
  intro w hw
  obtain ⟨a, ha, rfl⟩ := (M.mem_q1EssentialTestSpace_iff D w).mp hw
  rw [LinearMap.mem_ker]
  apply Lp.ext
  have ha₀ : M.q1Assembly.interpolate a =ᵐ[B.σ.restrict D.carrier] (0 : V → ℝ) := by
    filter_upwards [ae_restrict_mem D.measurableSet_carrier] with x hx
    have he := M.q1Assembly_interpolate_eqOn_essentialSides D ha hx
    simpa only [map_zero] using he
  exact (M.q1SobolevInterpolate_trace_ae_eq tr D.carrier a).trans
    (ha₀.trans (Lp.coeFn_zero _ _ _).symm)

/-- The affine discrete trial space consists exactly of the assembled functions
with the prescribed essential endpoint values. -/
theorem mem_q1EssentialTrial_iff (D : M.EssentialBoundarySides)
    (g : V → ℝ) (w : SobolevEuclidean 2 1 2 Ω) :
    w ∈ poissonDiscreteSpaces (M.q1EssentialTestSpace D) (M.q1EssentialLift D g) ↔
      ∃ a : V → ℝ, EqOn a g D.vertices ∧ M.q1SobolevInterpolate a = w := by
  change w - M.q1EssentialLift D g ∈ M.q1EssentialTestSpace D ↔ _
  rw [M.mem_q1EssentialTestSpace_iff]
  constructor
  · rintro ⟨a, ha, hw⟩
    refine ⟨a + D.vertices.indicator g, ?_, ?_⟩
    · intro x hx
      simp only [Pi.add_apply, ha hx, Pi.zero_apply, indicator_of_mem hx, zero_add]
    · rw [map_add, hw, ← q1EssentialLift, sub_add_cancel]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a - D.vertices.indicator g, ?_, by rw [map_sub, q1EssentialLift]⟩
    intro x hx
    simp only [Pi.sub_apply, indicator_of_mem hx, ha hx, sub_self, Pi.zero_apply]

/-- Matching the prescribed endpoint values makes the assembled interpolant an
admissible discrete trial function. -/
theorem q1SobolevInterpolate_mem_trial (D : M.EssentialBoundarySides) {u g : V → ℝ}
    (h : EqOn u g D.vertices) :
    M.q1SobolevInterpolate u ∈
      poissonDiscreteSpaces (M.q1EssentialTestSpace D) (M.q1EssentialLift D g) :=
  (M.mem_q1EssentialTrial_iff D g _).mpr ⟨u, h, rfl⟩

end PoissonConvexQuadrilateralMesh

private theorem eqOn_inter_support_of_ae_eq_restrict {μ : Measure V} {Γ : Set V}
    (hΓ : MeasurableSet Γ) {u g : V → ℝ} (hu : ContinuousOn u Γ) (hg : ContinuousOn g Γ)
    (he : u =ᵐ[μ.restrict Γ] g) : EqOn u g (Γ ∩ (μ.restrict Γ).support) := by
  have hc : ContinuousOn (fun x => u x - g x) Γ := hu.sub hg
  intro x hx
  by_contra hn
  obtain ⟨U, hU, hUeq⟩ := (continuousOn_iff'.mp hc) ({0} : Set ℝ)ᶜ
    isClosed_singleton.isOpen_compl
  have hxU : x ∈ U := by
    have h : x ∈ (fun y => u y - g y) ⁻¹' ({0} : Set ℝ)ᶜ ∩ Γ :=
      ⟨fun hz => hn (sub_eq_zero.mp hz), hx.1⟩
    rw [hUeq] at h
    exact h.1
  have hpos := (Measure.mem_support_iff_forall x).mp hx.2 U (hU.mem_nhds hxU)
  have hzero : Uᶜ ∈ ae (μ.restrict Γ) := by
    filter_upwards [he, ae_restrict_mem hΓ] with y hy hyΓ hyU
    have h : y ∈ U ∩ Γ := ⟨hyU, hyΓ⟩
    rw [← hUeq] at h
    exact h.1 (sub_eq_zero.mpr hy)
  exact hpos.ne' (compl_mem_ae_iff.mp hzero)

namespace PoissonConvexQuadrilateralMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

/-- Agreement of the continuous Dirichlet data in the physical trace implies
agreement at every essential interpolation vertex in the support of that trace. -/
theorem agreeOn_essentialVertices_of_trace {B : BoundaryData Ω} (tr : B.TraceFamily)
    (D : M.EssentialBoundarySides)
    (hσ : D.vertices ⊆ (B.σ.restrict D.carrier).support)
    (w : SobolevEuclidean 2 1 2 Ω) {v g : V → ℝ}
    (hv : fn w =ᵐ[volume.restrict (Ω : Set V)] v)
    (hcv : ContinuousOn v (closure (Ω : Set V))) (hcg : ContinuousOn g D.carrier)
    (ht : (poissonBoundaryTrace tr D.carrier w : V → ℝ) =ᵐ[B.σ.restrict D.carrier] g) :
    EqOn v g D.vertices := by
  have hev : (poissonBoundaryTrace tr D.carrier w : V → ℝ) =ᵐ[B.σ.restrict D.carrier] v :=
    (poissonBoundaryTrace_ae_eq tr D.carrier w).trans
      (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top w v hv hcv))
  have hcl := D.carrier_subset_frontier.trans frontier_subset_closure
  exact (eqOn_inter_support_of_ae_eq_restrict D.measurableSet_carrier
    (hcv.mono hcl) hcg (hev.symm.trans ht)).mono
    (subset_inter D.vertices_subset_carrier hσ)

/-- The essential trace of the nodal lift is represented by the piecewise-affine
interpolation of the given boundary data on the selected sides. -/
theorem q1EssentialLift_trace_ae_eq [Finite I] {B : BoundaryData Ω} (tr : B.TraceFamily)
    (D : M.EssentialBoundarySides) (g : V → ℝ) :
    (poissonBoundaryTrace tr D.carrier (M.q1EssentialLift D g) : V → ℝ)
      =ᵐ[B.σ.restrict D.carrier] M.q1Assembly.interpolate g := by
  apply (M.q1SobolevInterpolate_trace_ae_eq tr D.carrier (D.vertices.indicator g)).trans
  have he := M.q1Assembly_interpolate_eqOn_essentialSides D
    (u := D.vertices.indicator g) (g := g) (fun _ hx => indicator_of_mem hx _)
  filter_upwards [ae_restrict_mem D.measurableSet_carrier] with x hx
  exact he hx

/-- All functions in the affine trial space have the piecewise-affine essential trace
of the nodal lift. -/
theorem q1EssentialTrial_trace_ae_eq [Finite I] {B : BoundaryData Ω} (tr : B.TraceFamily)
    (D : M.EssentialBoundarySides) (g : V → ℝ) {w : SobolevEuclidean 2 1 2 Ω}
    (hw : w ∈ poissonDiscreteSpaces (M.q1EssentialTestSpace D) (M.q1EssentialLift D g)) :
    (poissonBoundaryTrace tr D.carrier w : V → ℝ)
      =ᵐ[B.σ.restrict D.carrier] M.q1Assembly.interpolate g := by
  have ht := poissonDiscreteSpaces_subset_trace (M.q1EssentialTestSpace_le_traceKer tr D)
    (M.q1EssentialLift D g) hw
  rw [(mem_poissonEssentialTraceSpaces Ω).mp ht]
  exact M.q1EssentialLift_trace_ae_eq tr D g

/-- When every essential vertex lies in the support of the essential measure, the
nodal test space agrees with the kernel of the essential trace within assembled Q₁. -/
theorem q1EssentialTestSpace_eq_inf_of_support [Finite I] {B : BoundaryData Ω} (tr : B.TraceFamily)
    (D : M.EssentialBoundarySides) (hσ : D.vertices ⊆ (B.σ.restrict D.carrier).support) :
    M.q1EssentialTestSpace D =
      LinearMap.range M.q1SobolevInterpolate ⊓ (poissonBoundaryTrace tr D.carrier).ker := by
  apply le_antisymm
  · intro w hw
    exact ⟨M.q1EssentialTestSpace_le_range D hw, M.q1EssentialTestSpace_le_traceKer tr D hw⟩
  · rintro w ⟨⟨a, rfl⟩, ht⟩
    change poissonBoundaryTrace tr D.carrier (M.q1SobolevInterpolate a) = 0 at ht
    have hzero : (poissonBoundaryTrace tr D.carrier (M.q1SobolevInterpolate a) : V → ℝ)
        =ᵐ[B.σ.restrict D.carrier] (0 : V → ℝ) := by
      rw [ht]
      exact Lp.coeFn_zero _ _ _
    have hnod : EqOn (M.q1Assembly.interpolate a) (0 : V → ℝ) D.vertices :=
      M.agreeOn_essentialVertices_of_trace tr D hσ (M.q1SobolevInterpolate a)
        (M.q1Assembly.fn_sobolevInterpolate (by decide) 2 a)
        (M.q1Assembly.interpolate_continuousOn a) continuousOn_const hzero
    refine (M.mem_q1EssentialTestSpace_iff D _).mpr ⟨a, ?_, rfl⟩
    intro x hx
    have he := hnod hx
    obtain ⟨e, he', hxe⟩ := mem_iUnion₂.mp hx
    rcases mem_insert_iff.mp hxe with rfl | hxe
    · rw [M.q1Assembly_interpolate_vertex] at he
      exact he
    · obtain rfl := mem_singleton_iff.mp hxe
      rw [M.q1Assembly_interpolate_vertex] at he
      exact he

end PoissonConvexQuadrilateralMesh

end ElmanSilvesterWathen.Chapter01
