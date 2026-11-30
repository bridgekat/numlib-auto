/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralMeshGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import Numlib.NumericalAnalysis.FiniteElement.Assembly.AffineNodalAssembly

/-!
# Elman, Silvester and Wathen, Chapter 1: Conforming mapped Q₁ and Q₂ elements

Matching physical vertex and edge values determine the same polynomial trace from either adjacent
cell. The conforming nodal spaces and their weak Dirichlet form follow by assembly over the physical
mesh. This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation ContinuousLinearMap EuclideanSpace Filter Matrix MeasureTheory Metric Set
open SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Gradient Topology

noncomputable section

local notation "V" => FlowSpace 2

namespace PoissonConvexQuadrilateralMesh

variable {Ω : Opens V} {I : Type*} {k : ℕ}
variable (M : PoissonConvexQuadrilateralMesh Ω I) (G : PoissonRectangleNodalGrid k)

private def smoothCoords (i : I) : V → V :=
  (exists_contDiff_quadrilateralReferenceCoords (M.strictConvex i)).choose

private theorem smoothCoords_contDiff (i : I) : ContDiff ℝ 1 (M.smoothCoords i) :=
  (exists_contDiff_quadrilateralReferenceCoords (M.strictConvex i)).choose_spec.1

private theorem smoothCoords_eqOn (i : I) :
    EqOn (M.smoothCoords i) (quadrilateralReferenceCoords (M.strictConvex i))
      (quadrilateralCell (M.vertex i)) :=
  (exists_contDiff_quadrilateralReferenceCoords (M.strictConvex i)).choose_spec.2

/-- The physical image of a Cartesian reference node. -/
def node (i : I) (a : Fin 2 → Fin (k + 1)) : V :=
  quadrilateralElementMap (M.vertex i) (poissonReferenceTensorNode G.axis a)

private theorem refNode_mem (a : Fin 2 → Fin (k + 1)) :
    poissonReferenceTensorNode G.axis a ∈ quadrilateralReferenceCell :=
  fun j => G.mem_interval (a j)

private theorem node_mem (i : I) (a : Fin 2 → Fin (k + 1)) :
    M.node G i a ∈ quadrilateralCell (M.vertex i) :=
  ⟨_, refNode_mem G a, rfl⟩

/-- Smooth representative of the physical shape obtained by inverse pullback. -/
def shape (i : I) (a : Fin 2 → Fin (k + 1)) (x : V) : ℝ :=
  TensorLagrange.shape G.axis a (fun j => M.smoothCoords i x j)

/-- On the closed physical cell the assembled nodal shape is the reference
tensor shape in the geometric inverse coordinates. -/
theorem shape_apply_of_mem_cell (i : I) (a : Fin 2 → Fin (k + 1)) {x : V}
    (hx : x ∈ quadrilateralCell (M.vertex i)) :
    M.shape G i a x =
      TensorLagrange.shape G.axis a
        (fun j => quadrilateralReferenceCoords (M.strictConvex i) x j) := by
  unfold shape
  rw [M.smoothCoords_eqOn i hx]

private theorem shape_pullback (i : I) (a : Fin 2 → Fin (k + 1)) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) :
    M.shape G i a (quadrilateralElementMap (M.vertex i) x) =
      TensorLagrange.shape G.axis a (fun j => x j) := by
  unfold shape
  rw [M.smoothCoords_eqOn i ⟨x, hx, rfl⟩,
    quadrilateralReferenceCoords_leftInvOn (M.strictConvex i) hx]

private theorem nodal (i : I) : IsNodalBasis (M.node G i) (M.shape G i) := by
  constructor
  · intro a
    rw [node, M.shape_pullback G i a (refNode_mem G a)]
    exact (TensorLagrange.isNodalBasis G.injective).eval_self a
  · intro a b hab
    rw [node, M.shape_pullback G i a (refNode_mem G b)]
    exact (TensorLagrange.isNodalBasis G.injective).eval_of_ne a b hab

private theorem shape_contDiff (i : I) (a : Fin 2 → Fin (k + 1)) :
    ContDiff ℝ 1 (M.shape G i a) :=
  (referenceTensorShape_contDiff G.axis a 1).comp (M.smoothCoords_contDiff i)

/-- An edge abscissa and its Cartesian grid index in the cyclic orientation. -/
private def edgeIndex (a : Fin 4) (b : Fin (k + 1)) : Fin 2 → Fin (k + 1) :=
  ![![b, G.left], ![G.right, b], ![b.rev, G.right], ![G.left, b.rev]] a

variable (hrev : ∀ b, G.axis b.rev = -G.axis b)

include hrev in
private theorem node_edge (i : I) (a : Fin 4) (b : Fin (k + 1)) :
    M.node G i (edgeIndex G a b) =
      affineEdgePoint (M.vertex i a) (M.vertex i (a + 1)) (G.axis b) := by
  have he : poissonReferenceTensorNode G.axis (edgeIndex G a b) =
      affineEdgePoint (quadrilateralReferenceVertex a)
        (quadrilateralReferenceVertex (a + 1)) (G.axis b) := by
    ext j
    rw [quadrilateralReferenceEdgePoint_coords]
    fin_cases a <;> fin_cases j <;>
      simp [poissonReferenceTensorNode, TensorLagrange.node, edgeIndex, G.axis_left,
        G.axis_right, hrev, PiLp.toLp_apply]
  rw [node, he, quadrilateralElementMap_affineEdgePoint]

include hrev in
private theorem node_corner (i : I) (a : Fin 4) :
    M.node G i (edgeIndex G a G.left) = M.vertex i a := by
  rw [M.node_edge G hrev i a, G.axis_left]
  simp [affineEdgePoint]

private theorem shape_exists_edgeTrace (i : I) (a : Fin 4) (b : Fin 2 → Fin (k + 1)) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        p.eval t = M.shape G i b (affineEdgePoint (M.vertex i a) (M.vertex i (a + 1)) t) := by
  obtain ⟨p, hp, h⟩ := quadrilateralTensorPolynomial_exists_edgeRestriction G.injective b a
  refine ⟨p, hp, fun t ht => ?_⟩
  rw [← quadrilateralElementMap_affineEdgePoint, M.shape_pullback G i b
    (quadrilateralReferenceEdgePoint_mem a ht), h, eval_quadrilateralTensorPolynomial]

private theorem interpolate_exists_edgeTrace (i : I) (u : V → ℝ) (a : Fin 4) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      p.eval t = nodalInterp (M.node G i) (M.shape G i) u
        (affineEdgePoint (M.vertex i a) (M.vertex i (a + 1)) t) := by
  choose p hp hval using M.shape_exists_edgeTrace G i a
  refine ⟨∑ b, p b * Polynomial.C (u (M.node G i b)), ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ =>
      (Polynomial.natDegree_mul_le).trans (by simpa using hp b)
  · intro t ht
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      nodalInterp_apply, smul_eq_mul, hval _ t ht]

private theorem edgeTrace_ext {p q : Polynomial ℝ} (hp : p.natDegree ≤ k)
    (hq : q.natDegree ≤ k) (he : ∀ b, p.eval (G.axis b) = q.eval (G.axis b)) : p = q := by
  have bound (r : Polynomial ℝ) (hr : r.natDegree ≤ k) :
      r.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    calc
      r.degree ≤ (r.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ < (Finset.univ : Finset (Fin (k + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr)
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ G.injective.injOn
    (bound p hp) (bound q hq) (fun b _ => he b)

private theorem affineEdgePoint_reverse (A B : V) (t : ℝ) :
    affineEdgePoint B A (-t) = affineEdgePoint A B t := by
  simp only [affineEdgePoint, AffineMap.lineMap_apply_module]
  module

include hrev in
private theorem interpolate_eq_atCorner (i : I) (u : V → ℝ) (a : Fin 4) :
    nodalInterp (M.node G i) (M.shape G i) u (M.vertex i a) = u (M.vertex i a) := by
  rw [← M.node_corner G hrev i a, (M.nodal G i).nodalInterp_apply_node]

include hrev in
private theorem interpolate_eq_atEdgeNode (i : I) (u : V → ℝ) (a : Fin 4)
    (b : Fin (k + 1)) :
    let x := affineEdgePoint (M.vertex i a) (M.vertex i (a + 1)) (G.axis b)
    nodalInterp (M.node G i) (M.shape G i) u x = u x := by
  dsimp only
  rw [← M.node_edge G hrev i a b, (M.nodal G i).nodalInterp_apply_node]

include hrev in
private theorem interpolate_eq_sharedEdge (i j : I) (u : V → ℝ) (a b : Fin 4)
    (hA : M.vertex i a = M.vertex j b) (hB : M.vertex i (a + 1) = M.vertex j (b + 1)) :
    EqOn (nodalInterp (M.node G i) (M.shape G i) u)
      (nodalInterp (M.node G j) (M.shape G j) u)
      (segment ℝ (M.vertex i a) (M.vertex i (a + 1))) := by
  obtain ⟨p, hp, hpi⟩ := M.interpolate_exists_edgeTrace G i u a
  obtain ⟨q, hq, hqj⟩ := M.interpolate_exists_edgeTrace G j u b
  have he : p = q := edgeTrace_ext G hp hq (fun c => by
    rw [hpi _ (G.mem_interval c), hqj _ (G.mem_interval c),
      M.interpolate_eq_atEdgeNode G hrev i u a c, M.interpolate_eq_atEdgeNode G hrev j u b c,
      hA, hB])
  rw [← affineEdgePoint_image]
  rintro _ ⟨t, ht, rfl⟩
  rw [← hpi t ht, hA, hB, ← hqj t ht, he]

include hrev in
private theorem interpolate_eq_sharedEdge_rev (i j : I) (u : V → ℝ) (a b : Fin 4)
    (hA : M.vertex i a = M.vertex j (b + 1)) (hB : M.vertex i (a + 1) = M.vertex j b) :
    EqOn (nodalInterp (M.node G i) (M.shape G i) u)
      (nodalInterp (M.node G j) (M.shape G j) u)
      (segment ℝ (M.vertex i a) (M.vertex i (a + 1))) := by
  obtain ⟨p, hp, hpi⟩ := M.interpolate_exists_edgeTrace G i u a
  obtain ⟨q, hq, hqj⟩ := M.interpolate_exists_edgeTrace G j u b
  let qrev := q.comp (-Polynomial.X)
  have hqrev : qrev.natDegree ≤ k := Polynomial.natDegree_comp_le.trans (by simpa using hq)
  have hre (t : ℝ) : qrev.eval t = q.eval (-t) := by
    simp [qrev, Polynomial.eval_comp]
  have he : p = qrev := edgeTrace_ext G hp hqrev (fun c => by
    rw [hpi _ (G.mem_interval c), hre, ← hrev c, hqj _ (G.mem_interval c.rev),
      M.interpolate_eq_atEdgeNode G hrev i u a c, M.interpolate_eq_atEdgeNode G hrev j u b c.rev,
      hrev c, ← hA, ← hB, affineEdgePoint_reverse])
  rw [← affineEdgePoint_image]
  rintro _ ⟨t, ht, rfl⟩
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← hpi t ht, ← affineEdgePoint_reverse, hA, hB, ← hqj (-t) hn, he, hre]

include hrev in
private theorem interpolate_zero_boundaryEdge (i : I) (u : V → ℝ) (a : Fin 4)
    (hu : EqOn u 0 (segment ℝ (M.vertex i a) (M.vertex i (a + 1)))) :
    EqOn (nodalInterp (M.node G i) (M.shape G i) u) 0
      (segment ℝ (M.vertex i a) (M.vertex i (a + 1))) := by
  obtain ⟨p, hp, hpi⟩ := M.interpolate_exists_edgeTrace G i u a
  have he : p = 0 := edgeTrace_ext G hp (by simp) (fun c => by
    rw [hpi _ (G.mem_interval c), M.interpolate_eq_atEdgeNode G hrev i u a c, Polynomial.eval_zero]
    exact hu (affineEdgePoint_image (M.vertex i a) (M.vertex i (a + 1)) ▸
      ⟨_, G.mem_interval c, rfl⟩))
  rw [← affineEdgePoint_image]
  rintro _ ⟨t, ht, rfl⟩
  rw [← hpi t ht, he, Polynomial.eval_zero]
  rfl

variable [Finite I]

include hrev in
private theorem compatible (u : V → ℝ) :
    M.partition.Compatible fun i => nodalInterp (M.node G i) (M.shape G i) u := by
  intro i j x hx
  by_cases hij : i = j
  · subst j
    rfl
  · change x ∈ closure (quadrilateralOpenCell (M.vertex i) : Set V) ∩
      closure (quadrilateralOpenCell (M.vertex j) : Set V) at hx
    rw [closure_quadrilateralOpenCell (M.strictConvex i),
      closure_quadrilateralOpenCell (M.strictConvex j)] at hx
    rcases M.shared_faces hij x hx with ⟨a, b, hxa, hxb⟩ | ⟨a, b, he, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
    · change nodalInterp (M.node G i) (M.shape G i) u x =
        nodalInterp (M.node G j) (M.shape G j) u x
      calc
        _ = u x := hxa ▸ M.interpolate_eq_atCorner G hrev i u a
        _ = _ := (hxb ▸ M.interpolate_eq_atCorner G hrev j u b).symm
    · exact M.interpolate_eq_sharedEdge G hrev i j u a b hA hB he
    · exact M.interpolate_eq_sharedEdge_rev G hrev i j u a b hA hB he

/-- Conforming assembly of tensor nodal functions on strictly convex bilinear cells. -/
def assembly : AffineNodalAssembly M.partition (Fin 2 → Fin (k + 1)) where
  node := M.node G
  shape := M.shape G
  node_mem i b := (closure_quadrilateralOpenCell (M.strictConvex i)).symm ▸ M.node_mem G i b
  nodal := M.nodal G
  smooth := M.shape_contDiff G
  compatible := M.compatible G hrev
  zero_trace u hu x hx := by
    obtain ⟨i, a, ha, hb⟩ := M.boundary_faces x hx
    have hi : x ∈ closure (M.partition.cell i : Set V) :=
      (closure_quadrilateralOpenCell (M.strictConvex i)).symm ▸ quadrilateralEdge_subset_cell _ _ ha
    exact (M.partition.glue_eqOn (M.compatible G hrev u) i hi).trans
      (M.interpolate_zero_boundaryEdge G hrev i u a (hu.mono hb) ha)

end PoissonConvexQuadrilateralMesh

namespace PoissonConvexQuadrilateralMesh

variable {Ω : Opens V} {I : Type*} {k : ℕ}
variable (M : PoissonConvexQuadrilateralMesh Ω I) (G : PoissonRectangleNodalGrid k)
variable (hrev : ∀ b, G.axis b.rev = -G.axis b)

private def cellRestriction (i : I) :
    SobolevEuclidean 2 1 2 Ω →L[ℝ] SobolevEuclidean 2 1 2 (quadrilateralOpenCell (M.vertex i)) :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)

private theorem dirichletForm_eq_sum [Fintype I] (u w : SobolevEuclidean 2 1 2 Ω) :
    Elliptic.dirichletForm Ω u w = ∑ i, Elliptic.dirichletForm (quadrilateralOpenCell (M.vertex i))
      (M.cellRestriction i u) (M.cellRestriction i w) := by
  let f : V → ℝ := fun x => ∑ j : Fin 2, weakDeriv u (MultiIndexLE.single j) x *
    weakDeriv w (MultiIndexLE.single j) x
  have hf : Integrable f (volume.restrict (Ω : Set V)) :=
    integrable_finsetSum _ fun j _ =>
      (Lp.memLp (weakDeriv u (MultiIndexLE.single j))).integrable_mul
        (Lp.memLp (weakDeriv w (MultiIndexLE.single j)))
  rw [Elliptic.dirichletForm_apply]
  change (∫ x, f x ∂volume.restrict (Ω : Set V)) = _
  have hμ : (∫ x, f x ∂volume.restrict (Ω : Set V)) =
      ∫ x, f x ∂(∑ i, volume.restrict (M.partition.cell i : Set V)) :=
    congrArg (fun μ : Measure V => ∫ x, f x ∂μ) M.partition.volume_restrict_eq_sum
  refine hμ.trans ((integral_finsetSum_measure fun i _ =>
    hf.mono_measure (Measure.restrict_mono (M.cell_le i) le_rfl)).trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Elliptic.dirichletForm_apply]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (fun j : Fin 2 => weakDeriv_restrictL (M.cell_le i) u
    (MultiIndexLE.single j)), ae_all_iff.2 (fun j : Fin 2 => weakDeriv_restrictL (M.cell_le i) w
    (MultiIndexLE.single j))] with x hu hw
  exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (hu j).symm (hw j).symm

/-- The cell's reference interpolant for data sampled at its physical nodes. -/
def referenceInterpolate (i : I) (u : V → ℝ) : V → ℝ :=
  poissonReferenceTensor G.axis (u ∘ quadrilateralElementMap (M.vertex i))

private theorem referenceInterpolate_contDiff (i : I) (u : V → ℝ) :
    ContDiff ℝ 1 (M.referenceInterpolate G i u) := by
  unfold referenceInterpolate poissonReferenceTensor nodalInterp
  exact ContDiff.sum fun b _ => (referenceTensorShape_contDiff G.axis b 1).smul contDiff_const

include hrev in
/-- The assembled function restricts to its inverse-mapped reference interpolant. -/
theorem referenceInterpolate_on_cell [Finite I] (i : I) (u : V → ℝ) :
    EqOn ((M.assembly G hrev).interpolate u)
      (M.referenceInterpolate G i u ∘ quadrilateralReferenceCoords (M.strictConvex i))
      (quadrilateralCell (M.vertex i)) := by
  intro x hx
  have hc : x ∈ closure (M.partition.cell i : Set V) :=
    (closure_quadrilateralOpenCell (M.strictConvex i)).symm ▸ hx
  calc
    _ = nodalInterp (M.node G i) (M.shape G i) u x :=
      (M.assembly G hrev).interpolate_eqOn u i hc
    _ = _ := by
      simp only [referenceInterpolate, poissonReferenceTensor, nodalInterp_apply,
        Function.comp_apply, shape, M.smoothCoords_eqOn i hx, node]

include hrev in
private theorem referenceInterpolate_ae_restrict [Finite I] (i : I) {u : SobolevEuclidean 2 1 2 Ω}
    {a : V → ℝ} (hu : fn u =ᵐ[volume.restrict (Ω : Set V)] (M.assembly G hrev).interpolate a) :
    fn (M.cellRestriction i u) =ᵐ[volume.restrict (quadrilateralOpenCell (M.vertex i) : Set V)]
      M.referenceInterpolate G i a ∘ quadrilateralReferenceCoords (M.strictConvex i) := by
  refine (fn_restrictL (M.cell_le i) u).trans ?_
  have hle : volume.restrict (quadrilateralOpenCell (M.vertex i) : Set V) ≤
      volume.restrict (Ω : Set V) := Measure.restrict_mono (M.cell_le i) le_rfl
  filter_upwards [hu.filter_mono (ae_mono hle),
    ae_restrict_mem (quadrilateralOpenCell (M.vertex i)).isOpen.measurableSet] with x hx hcell
  exact hx.trans (M.referenceInterpolate_on_cell G hrev i a (interior_subset hcell))

/-- **Equations (1.49)–(1.50)** of [elman2014finite]. The assembled Dirichlet
form for two conforming mapped interpolants is the sum of reference element
stiffness integrals over the bilinear cells. The representatives are glued
using edge and vertex data, and the gradients in the global form are weak. -/
theorem quadrilateralMappedShapeStiffness [Fintype I] (u w : SobolevEuclidean 2 1 2 Ω) {a b : V → ℝ}
    (hu : fn u =ᵐ[volume.restrict (Ω : Set V)] (M.assembly G hrev).interpolate a)
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)] (M.assembly G hrev).interpolate b) :
    Elliptic.dirichletForm Ω u w = ∑ i,
      ∫ x in quadrilateralReferenceCell, |(quadrilateralJacobian (M.vertex i) x).det| *
        ⟪(quadrilateralJacobian (M.vertex i) x)⁻¹.toEuclideanLin
            (gradient (M.referenceInterpolate G i a) x),
          (quadrilateralJacobian (M.vertex i) x)⁻¹.toEuclideanLin
            (gradient (M.referenceInterpolate G i b) x)⟫_ℝ := by
  rw [M.dirichletForm_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨ui, wi, hui, hwi, hstiff⟩ := quadrilateralMappedShape_localStiffness (M.strictConvex i)
    (M.referenceInterpolate_contDiff G i a) (M.referenceInterpolate_contDiff G i b)
  have heU : M.cellRestriction i u = ui := ext_of_fn_ae_eq
    ((M.referenceInterpolate_ae_restrict G hrev i hu).trans hui.symm)
  have heW : M.cellRestriction i w = wi := ext_of_fn_ae_eq
    ((M.referenceInterpolate_ae_restrict G hrev i hw).trans hwi.symm)
  rw [heU, heW]
  exact hstiff

end PoissonConvexQuadrilateralMesh


namespace PoissonConvexQuadrilateralMesh

open PoissonRectangleNodalGrid

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)

/-- The mapped bilinear vertex assembly of [elman2014finite, §1.3.2]. -/
def q1Assembly : AffineNodalAssembly M.partition (Fin 2 → Fin 2) :=
  M.assembly (evenlySpaced (k := 1) (by decide)) (evenlySpaced_axis_rev (by decide))

/-- The mapped biquadratic vertex, side and cell-node assembly of [elman2014finite, §1.3.2]. -/
def q2Assembly : AffineNodalAssembly M.partition (Fin 2 → Fin 3) :=
  M.assembly (evenlySpaced (k := 2) (by decide)) (evenlySpaced_axis_rev (by decide))

end PoissonConvexQuadrilateralMesh

/-- **Section 1.3.2** of [elman2014finite]. The global mapped Q₁ and Q₂ spaces
use the common physical nodes of a fitted mesh of convex quadrilaterals.
Their continuous representatives include all boundary nodes. For homogeneous
Dirichlet data the associated assemblies give the free-node Sobolev spaces. -/
def globalQuadrilateralNodalSpaces {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonConvexQuadrilateralMesh Ω I) : Submodule ℝ (V → ℝ) × Submodule ℝ (V → ℝ) :=
  (M.q1Assembly.physicalSpace, M.q2Assembly.physicalSpace)

end
end ElmanSilvesterWathen.Chapter01
