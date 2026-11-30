/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05

/-!
# Elman, Silvester and Wathen, Chapter 1: Conforming higher-order elements on rectangular Poisson meshes

The restriction of a Cartesian tensor interpolant to a physical rectangle side is its
one-dimensional nodal interpolant. On a fitted edge-to-edge rectangular mesh, this gives matching
traces, a conforming Sobolev interpolant, and a nodal basis indexed by the distinct physical grid
nodes. The Galerkin error estimate of Theorem 1.21 then applies with the interpolated lift on
selected Dirichlet sides.

The construction uses the certified triangular refinement of the rectangular mesh for Sobolev gluing
and for the polygonal boundary trace. This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {k : ℕ} {axis : Fin (k + 1) → ℝ}
local notation "L" => Lagrange.basis Finset.univ axis

private theorem basis_endpoint (hi : Function.Injective axis) (a b : Fin (k + 1)) :
    (L a).eval (axis b) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst a
    simp [Lagrange.eval_basis_self hi.injOn]
  · simp [h, Lagrange.eval_basis_of_ne h]

private theorem referenceTensor_first (haxis : Function.Injective axis) (u : Plane → ℝ)
    (x : Plane) (b : Fin (k + 1)) (hx : x 0 = axis b) :
    poissonReferenceTensor axis u x =
      ∑ a, (L a).eval (x 1) * u (poissonReferenceTensorNode axis ![b, a]) := by
  let f (p : Fin 2 → Fin (k + 1)) : ℝ :=
    TensorLagrange.shape axis p (fun j => x j) * u (poissonReferenceTensorNode axis p)
  change (∑ p, f p) = _
  rw [← (finTwoArrowEquiv (Fin (k + 1))).symm.sum_comp f]
  rw [Fintype.sum_prod_type]
  dsimp only [f, finTwoArrowEquiv]
  simp only [TensorLagrange.shape, Fin.prod_univ_two, hx, basis_endpoint haxis,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

private theorem referenceTensor_second (haxis : Function.Injective axis) (u : Plane → ℝ)
    (x : Plane) (b : Fin (k + 1)) (hx : x 1 = axis b) :
    poissonReferenceTensor axis u x =
      ∑ a, (L a).eval (x 0) * u (poissonReferenceTensorNode axis ![a, b]) := by
  let f (p : Fin 2 → Fin (k + 1)) : ℝ :=
    TensorLagrange.shape axis p (fun j => x j) * u (poissonReferenceTensorNode axis p)
  change (∑ p, f p) = _
  rw [← (finTwoArrowEquiv (Fin (k + 1))).symm.sum_comp f]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only [f, finTwoArrowEquiv]
  simp only [TensorLagrange.shape, Fin.prod_univ_two, hx, basis_endpoint haxis,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

namespace PoissonRectangle

private theorem tensorRefEdge_node (lo hi : Fin (k + 1)) (hl : axis lo = -1) (hh : axis hi = 1)
    (e : Fin 4) (a : Fin (k + 1)) :
    AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e))
        ((axis a + 1) / 2) =
      poissonReferenceTensorNode axis (![![a, lo], ![hi, a], ![a, hi], ![lo, a]] e) := by
  ext j
  change (fun i => AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e))
      ((axis a + 1) / 2) i) j = _
  rw [refEdge_coords]
  fin_cases e <;> fin_cases j <;>
    simp [poissonReferenceTensorNode, TensorLagrange.node, hl, hh] <;> ring

private theorem referenceTensor_edge (haxis : Function.Injective axis)
    (lo hi : Fin (k + 1)) (hl : axis lo = -1) (hh : axis hi = 1)
    (u : Plane → ℝ) (e : Fin 4) (t : ℝ) :
    poissonReferenceTensor axis u
      (AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e)) t) =
      ∑ a, (L a).eval (2 * t - 1) *
        u (AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e))
          ((axis a + 1) / 2)) := by
  let x := AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e)) t
  change poissonReferenceTensor axis u x = _
  simp_rw [tensorRefEdge_node lo hi hl hh]
  have hx := refEdge_coords e t
  fin_cases e
  · have h0 : x 0 = 2 * t - 1 := congrFun hx 0
    have h1 : x 1 = axis lo := (congrFun hx 1).trans hl.symm
    rw [referenceTensor_second haxis u x lo h1, h0]
    rfl
  · have h0 : x 0 = axis hi := (congrFun hx 0).trans hh.symm
    have h1 : x 1 = 2 * t - 1 := congrFun hx 1
    rw [referenceTensor_first haxis u x hi h0, h1]
    rfl
  · have h0 : x 0 = 2 * t - 1 := congrFun hx 0
    have h1 : x 1 = axis hi := (congrFun hx 1).trans hh.symm
    rw [referenceTensor_second haxis u x hi h1, h0]
    rfl
  · have h0 : x 0 = axis lo := (congrFun hx 0).trans hl.symm
    have h1 : x 1 = 2 * t - 1 := congrFun hx 1
    rw [referenceTensor_first haxis u x lo h0, h1]
    rfl

/-- On a physical rectangle side the tensor interpolant restricts to the
one-dimensional nodal interpolant along the common increasing parametrization. -/
theorem tensorInterpolate_lineMap (T : PoissonRectangle) (haxis : Function.Injective axis)
    (lo hi : Fin (k + 1)) (hl : axis lo = -1) (hh : axis hi = 1)
    (u : Plane → ℝ) (e : Fin 4) (t : ℝ) :
    let p := AffineMap.lineMap (T.vertex (edgeStart e)) (T.vertex (edgeEnd e))
    T.tensorInterpolate axis u (p t) =
      ∑ a, (L a).eval (2 * t - 1) * u (p ((axis a + 1) / 2)) := by
  dsimp only
  rw [show AffineMap.lineMap (T.vertex (edgeStart e)) (T.vertex (edgeEnd e)) t =
      T.linearPart (AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e)) t)
        + T.center from (affine_lineMap_image T _ _ _).symm]
  change T.pullback (T.tensorInterpolate axis u) _ = _
  rw [T.pullback_tensorInterpolate, referenceTensor_edge haxis lo hi hl hh]
  simp only [PoissonRectangle.pullback, affine_lineMap_image]
  rfl

end PoissonRectangle

/-- A Cartesian Qₖ grid uses the same one-dimensional nodes on both axes.
Its two endpoints provide the degrees of freedom on the sides of the square. -/
structure PoissonRectangleNodalGrid (k : ℕ) where
  axis : Fin (k + 1) → ℝ
  injective : Function.Injective axis
  mem_interval : ∀ a, axis a ∈ Icc (-1 : ℝ) 1
  left : Fin (k + 1)
  right : Fin (k + 1)
  axis_left : axis left = -1
  axis_right : axis right = 1

namespace PoissonRectangleNodalGrid

/-- Equally spaced nodes on the reference interval of a positive-degree element. -/
noncomputable def evenlySpaced (hk : 1 ≤ k) : PoissonRectangleNodalGrid k where
  axis a := 2 * (a.val : ℝ) / k - 1
  injective := by
    intro a b h
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    apply Fin.ext
    have h' : (a.val : ℝ) = b.val := by
      have hdiv : 2 * (a.val : ℝ) / k = 2 * (b.val : ℝ) / k := by
        change 2 * (a.val : ℝ) / k - 1 = 2 * (b.val : ℝ) / k - 1 at h
        linarith only [h]
      linarith only [(div_left_inj' (ne_of_gt hk')).mp hdiv]
    exact_mod_cast h'
  mem_interval a := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have ha1 : (a.val : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ a.isLt)
    have hnonneg : 0 ≤ 2 * (a.val : ℝ) / k := div_nonneg (by positivity) hk'.le
    refine ⟨by linarith, ?_⟩
    linarith [(div_le_iff₀ hk').mpr (show 2 * (a.val : ℝ) ≤ 2 * k by linarith)]
  left := 0
  right := Fin.last k
  axis_left := by simp
  axis_right := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    change 2 * (k : ℝ) / k - 1 = 1
    field_simp
    ring

/-- Reversing the equally spaced node index negates its abscissa. -/
theorem evenlySpaced_axis_rev {k : ℕ} (hk : 1 ≤ k) (a : Fin (k + 1)) :
    (evenlySpaced hk).axis a.rev = -(evenlySpaced hk).axis a := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have ha : a.val ≤ k := Nat.le_of_lt_succ a.isLt
  change 2 * (a.rev.val : ℝ) / k - 1 = -(2 * (a.val : ℝ) / k - 1)
  rw [Fin.val_rev, show k + 1 - (a.val + 1) = k - a.val by omega, Nat.cast_sub ha]
  field_simp
  ring

/-- Degree one gives the two endpoint abscissae of Q₁. -/
theorem evenlySpaced_one_axis : (evenlySpaced (k := 1) (by decide)).axis = q1Axis := by
  funext a
  fin_cases a <;> norm_num [evenlySpaced, q1Axis]

/-- Degree two gives the endpoint and midpoint abscissae of Q₂. -/
theorem evenlySpaced_two_axis : (evenlySpaced (k := 2) (by decide)).axis = q2Axis := by
  funext a
  fin_cases a <;> norm_num [evenlySpaced, q2Axis]

end PoissonRectangleNodalGrid

namespace PoissonRectangle

variable (G : PoissonRectangleNodalGrid k)

/-- The physical position of a Cartesian tensor node. -/
def tensorNode (T : PoissonRectangle) (i : Fin 2 → Fin (k + 1)) : Plane :=
  T.linearPart (poissonReferenceTensorNode G.axis i) + T.center

/-- A physical side node, indexed in increasing order of the varying coordinate. -/
def sideNode (T : PoissonRectangle) (e : Fin 4) (a : Fin (k + 1)) : Plane :=
  AffineMap.lineMap (T.vertex (edgeStart e)) (T.vertex (edgeEnd e)) ((G.axis a + 1) / 2)

/-- Each side grid parameter lies in the closed physical segment. -/
theorem sideNode_mem_edge (T : PoissonRectangle) (e : Fin 4) (a : Fin (k + 1)) :
    T.sideNode G e a ∈ T.edge e := by
  rw [edge, segment_eq_image_lineMap]
  exact ⟨_, ⟨by linarith [(G.mem_interval a).1], by linarith [(G.mem_interval a).2]⟩, rfl⟩

/-- Every side node is one of the Cartesian tensor nodes of the cell. -/
theorem exists_tensorNode_eq_sideNode (T : PoissonRectangle) (e : Fin 4) (a : Fin (k + 1)) :
    ∃ i, T.tensorNode G i = T.sideNode G e a := by
  refine ⟨![![a, G.left], ![G.right, a], ![a, G.right], ![G.left, a]] e, ?_⟩
  rw [tensorNode, sideNode,
    ← tensorRefEdge_node G.left G.right G.axis_left G.axis_right e a,
    affine_lineMap_image]
  rfl

/-- Nodal agreement on a common edge implies equality of the two polynomial traces. -/
theorem tensorInterpolate_eqOn_shared_edge {T S : PoissonRectangle} {e f : Fin 4}
    {u v : Plane → ℝ}
    (h₀ : T.vertex (edgeStart e) = S.vertex (edgeStart f))
    (h₁ : T.vertex (edgeEnd e) = S.vertex (edgeEnd f))
    (huv : ∀ a, u (T.sideNode G e a) = v (S.sideNode G f a)) :
    EqOn (T.tensorInterpolate G.axis u) (S.tensorInterpolate G.axis v) (T.edge e) := by
  intro x hx
  rw [edge, segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  change T.tensorInterpolate G.axis u (AffineMap.lineMap _ _ t) =
    S.tensorInterpolate G.axis v (AffineMap.lineMap _ _ t)
  rw [T.tensorInterpolate_lineMap G.injective G.left G.right G.axis_left G.axis_right,
    h₀, h₁, S.tensorInterpolate_lineMap G.injective G.left G.right G.axis_left G.axis_right]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  simpa only [sideNode, h₀, h₁] using huv a

/-- The tensor interpolant takes the prescribed values at the rectangle corners. -/
theorem tensorInterpolate_vertex (T : PoissonRectangle) (u : Plane → ℝ) (i : Fin 4) :
    T.tensorInterpolate G.axis u (T.vertex i) = u (T.vertex i) := by
  let j (a : Fin 2) := if quadrilateralVertexIndex i a = 0 then G.left else G.right
  have h : poissonReferenceTensorNode G.axis j = refVertex i := by
    ext a
    change G.axis (j a) = q1Axis (quadrilateralVertexIndex i a)
    dsimp only [j]
    generalize quadrilateralVertexIndex i a = b
    fin_cases b <;> simp [q1Axis, G.axis_left, G.axis_right]
  change T.tensorInterpolate G.axis u (T.linearPart (refVertex i) + T.center) =
    u (T.linearPart (refVertex i) + T.center)
  rw [← h]
  exact T.tensorInterpolate_apply_node G.injective u j

/-- All mapped Cartesian tensor nodes lie in the closed physical cell. -/
theorem tensorNode_mem_closure_cell (T : PoissonRectangle) (i : Fin 2 → Fin (k + 1)) :
    T.tensorNode G i ∈ closure (T.cell : Set Plane) :=
  T.mappedTensorNode_mem_closure_cell G.axis G.mem_interval i

/-- Only the sampled Cartesian data affect the physical cell interpolant. -/
theorem tensorInterpolate_congr_nodes (T : PoissonRectangle) {u v : Plane → ℝ}
    (h : ∀ i, u (T.tensorNode G i) = v (T.tensorNode G i)) :
    T.tensorInterpolate G.axis u = T.tensorInterpolate G.axis v := by
  funext x
  simp only [tensorInterpolate, poissonReferenceTensor, Function.comp_apply, nodalInterp_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (h a)

end PoissonRectangle

namespace PoissonRectangleQ1Mesh

variable {D : Opens Plane} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
  (G : PoissonRectangleNodalGrid k)

private theorem tensorCompatible (u : Plane → ℝ) :
    M.triangulation.Compatible (fun t => (M.cells (M.owner t)).tensorInterpolate G.axis u) := by
  intro t s x ht hs
  change (M.cells (M.owner t)).tensorInterpolate G.axis u x =
    (M.cells (M.owner s)).tensorInterpolate G.axis u x
  by_cases h : M.owner t = M.owner s
  · rw [h]
  rcases M.meet (M.owner t) (M.owner s) h x (M.triangle_in_cell t ht)
      (M.triangle_in_cell s hs) with ⟨a, b, ha, hb⟩ | ⟨e, f, h₀, h₁, hx⟩
  · calc
      _ = u x := by rw [ha, PoissonRectangle.tensorInterpolate_vertex]
      _ = _ := by rw [hb, PoissonRectangle.tensorInterpolate_vertex]
  · apply PoissonRectangle.tensorInterpolate_eqOn_shared_edge G h₀ h₁ _ hx
    intro a
    rw [PoissonRectangle.sideNode, PoissonRectangle.sideNode, h₀, h₁]

/-- The pointwise tensor interpolant on the fitted rectangular mesh. -/
noncomputable def tensorGlued (u : Plane → ℝ) : Plane → ℝ :=
  M.triangulation.glue (fun t => (M.cells (M.owner t)).tensorInterpolate G.axis u)

/-- The assembled representative restricts pointwise to each closed rectangle. -/
theorem tensorGlued_on_cell (u : Plane → ℝ) (i : I) :
    EqOn (M.tensorGlued G u) ((M.cells i).tensorInterpolate G.axis u)
      (closure ((M.cells i).cell : Set Plane)) := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := M.cell_covered i x hx
  exact (M.triangulation.glue_eq_of_mem_closedK (M.tensorCompatible G u) t hxt).trans
    (congrArg (fun j => (M.cells j).tensorInterpolate G.axis u x) ht)

/-- Matching polynomial traces give continuity on the closed domain. -/
theorem continuousOn_tensorGlued (u : Plane → ℝ) :
    ContinuousOn (M.tensorGlued G u) (closure (D : Set Plane)) :=
  M.triangulation.continuousOn_glue (M.tensorCompatible G u)
    (fun t => ((M.cells (M.owner t)).tensorInterpolate_contDiff G.axis u 1).continuous.continuousOn)

private theorem exists_tensorInterp (u : Plane → ℝ) :
    ∃ w : SobolevEuclidean 2 1 2 D,
      fn w =ᵐ[volume.restrict (D : Set Plane)] M.tensorGlued G u :=
  ((M.triangulation.memSobolev_glue (M.tensorCompatible G u)
    (fun t => (M.cells (M.owner t)).tensorInterpolate_contDiff G.axis u 1) 2).memSobolevMultiIndex
      (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

/-- The assembled tensor interpolant as a weak H¹ function on the polygon. -/
noncomputable def tensorInterp (u : Plane → ℝ) : SobolevEuclidean 2 1 2 D :=
  (M.exists_tensorInterp G u).choose

/-- The weak interpolant has the glued tensor polynomial as its almost-everywhere representative. -/
theorem fn_tensorInterp (u : Plane → ℝ) :
    fn (M.tensorInterp G u) =ᵐ[volume.restrict (D : Set Plane)] M.tensorGlued G u :=
  (M.exists_tensorInterp G u).choose_spec

/-- The weak interpolant has the physical tensor interpolant as its cellwise representative. -/
theorem fn_tensorInterp_on_cell (u : Plane → ℝ) (i : I) :
    fn (M.tensorInterp G u) =ᵐ[volume.restrict ((M.cells i).cell : Set Plane)]
      (M.cells i).tensorInterpolate G.axis u := by
  have h : fn (M.tensorInterp G u) =ᵐ[volume.restrict ((M.cells i).cell : Set Plane)]
      M.tensorGlued G u :=
    ae_restrict_of_ae_restrict_of_subset (M.cell_le i) (M.fn_tensorInterp G u)
  exact h.trans ((ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono
    (fun _ hx => M.tensorGlued_on_cell G u i (subset_closure hx)))

/-- The linear interpolation operator from pointwise data to the conforming space. -/
noncomputable def tensorInterpLinear : (Plane → ℝ) →ₗ[ℝ] SobolevEuclidean 2 1 2 D where
  toFun := M.tensorInterp G
  map_add' u v := by
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    filter_upwards [M.fn_tensorInterp G (u + v), M.fn_tensorInterp G u, M.fn_tensorInterp G v,
      SobolevMultiIndex.fn_add (M.tensorInterp G u) (M.tensorInterp G v),
      ae_restrict_mem D.isOpen.measurableSet] with x huv hu hv ha hx
    rw [huv, ha, Pi.add_apply, hu, hv]
    obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
    have hcell := M.triangle_in_cell t ht
    rw [M.tensorGlued_on_cell G _ _ hcell, M.tensorGlued_on_cell G u _ hcell,
      M.tensorGlued_on_cell G v _ hcell, PoissonRectangle.tensorInterpolate_add]
  map_smul' a u := by
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    filter_upwards [M.fn_tensorInterp G (a • u), M.fn_tensorInterp G u,
      SobolevMultiIndex.fn_smul a (M.tensorInterp G u),
      ae_restrict_mem D.isOpen.measurableSet] with x hau hu ha hx
    change fn (M.tensorInterp G (a • u)) x = fn (a • M.tensorInterp G u) x
    rw [hau, ha, Pi.smul_apply, hu]
    obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
    have hcell := M.triangle_in_cell t ht
    rw [M.tensorGlued_on_cell G _ _ hcell, M.tensorGlued_on_cell G u _ hcell,
      PoissonRectangle.tensorInterpolate_smul, smul_eq_mul]

/-- The conforming rectangular Qₖ subspace of weak H¹ functions. -/
noncomputable def tensorSpace : Submodule ℝ (SobolevEuclidean 2 1 2 D) :=
  (M.tensorInterpLinear G).range

/-- The conforming tensor interpolant belongs to the assembled tensor finite element space. -/
theorem tensorInterp_mem (u : Plane → ℝ) : M.tensorInterp G u ∈ M.tensorSpace G := ⟨u, rfl⟩


/-- Global Cartesian nodes identify every coincident pair of physical cell nodes. -/
def tensorNodeSet : Set Plane :=
  range (fun p : I × (Fin 2 → Fin (k + 1)) => (M.cells p.1).tensorNode G p.2)

/-- The subtype of physical points that occur as tensor nodes of the mesh. -/
abbrev TensorNode := {x : Plane // x ∈ M.tensorNodeSet G}

/-- The physical tensor node subtype is finite whenever the cell index type is finite. -/
@[instance_reducible] noncomputable def tensorNodeFintype [Finite I] : Fintype (M.TensorNode G) :=
  (finite_range (fun p : I × (Fin 2 → Fin (k + 1)) => (M.cells p.1).tensorNode G p.2)).fintype

/-- At a physical Cartesian node, the glued interpolant takes the prescribed datum. -/
theorem tensorGlued_node (u : Plane → ℝ) (i : I) (j : Fin 2 → Fin (k + 1)) :
    M.tensorGlued G u ((M.cells i).tensorNode G j) = u ((M.cells i).tensorNode G j) :=
  (M.tensorGlued_on_cell G u i ((M.cells i).tensorNode_mem_closure_cell G j)).trans
    ((M.cells i).tensorInterpolate_apply_node G.injective u j)

/-- The weak interpolant is determined by the data at the identified physical nodes. -/
theorem tensorInterp_congr_nodes {u v : Plane → ℝ} (h : EqOn u v (M.tensorNodeSet G)) :
    M.tensorInterp G u = M.tensorInterp G v := by
  have hg : M.tensorGlued G u = M.tensorGlued G v := by
    apply congrArg M.triangulation.glue
    funext t
    exact (M.cells (M.owner t)).tensorInterpolate_congr_nodes G
      (fun j => h ⟨(M.owner t, j), rfl⟩)
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  exact (M.fn_tensorInterp G u).trans (hg.symm ▸ (M.fn_tensorInterp G v).symm)

open Classical in
/-- Extend the physical tensor coefficients by zero off their common nodal set. -/
noncomputable def tensorNodalData : (M.TensorNode G → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun a x := if hx : x ∈ M.tensorNodeSet G then a ⟨x, hx⟩ else 0
  map_add' a b := by
    funext x
    by_cases hx : x ∈ M.tensorNodeSet G <;> simp [hx]
  map_smul' a b := by
    funext x
    by_cases hx : x ∈ M.tensorNodeSet G <;> simp [hx]

/-- The extension restricts to the prescribed data at each physical tensor node. -/
theorem tensorNodalData_apply (a : M.TensorNode G → ℝ) (x : M.TensorNode G) :
    M.tensorNodalData G a x.val = a x := by
  classical
  simp [tensorNodalData, x.property]

private theorem tensorGlued_tensorNodalData (a : M.TensorNode G → ℝ) (x : M.TensorNode G) :
    M.tensorGlued G (M.tensorNodalData G a) x.val = a x := by
  obtain ⟨⟨i, j⟩, hx⟩ := x.property
  change (M.cells i).tensorNode G j = x.val at hx
  rw [← hx, M.tensorGlued_node, hx, M.tensorNodalData_apply G a x]

/-- The conforming Qₖ space has a single degree of freedom at each
identified physical node. The nodal equivalence determines its Lagrange basis. -/
noncomputable def tensorNodalInterpolation : (M.TensorNode G → ℝ) ≃ₗ[ℝ] M.tensorSpace G := by
  let interpolation := ((M.tensorInterpLinear G).comp (M.tensorNodalData G)).codRestrict
    (M.tensorSpace G) (fun a => M.tensorInterp_mem G (M.tensorNodalData G a))
  refine LinearEquiv.ofBijective interpolation ⟨?_, ?_⟩
  · intro a b hab
    have hw : M.tensorInterp G (M.tensorNodalData G a) =
        M.tensorInterp G (M.tensorNodalData G b) :=
      congrArg Subtype.val hab
    have hrep : M.tensorGlued G (M.tensorNodalData G a) =ᵐ[volume.restrict (D : Set Plane)]
        M.tensorGlued G (M.tensorNodalData G b) :=
      (M.fn_tensorInterp G _).symm.trans (hw.symm ▸ M.fn_tensorInterp G _)
    have he := (M.continuousOn_tensorGlued G (M.tensorNodalData G a)).eqOn_closure_of_ae_eq
      D.isOpen (M.continuousOn_tensorGlued G (M.tensorNodalData G b)) hrep
    funext x
    obtain ⟨⟨i, j⟩, hx⟩ := x.property
    change (M.cells i).tensorNode G j = x.val at hx
    have hmem : x.val ∈ closure (D : Set Plane) :=
      hx ▸ closure_mono (M.cell_le i) ((M.cells i).tensorNode_mem_closure_cell G j)
    exact (M.tensorGlued_tensorNodalData G a x).symm.trans
      ((he hmem).trans (M.tensorGlued_tensorNodalData G b x))
  · rintro ⟨w, ⟨u, rfl⟩⟩
    refine ⟨fun x => u x.val, Subtype.ext ?_⟩
    apply M.tensorInterp_congr_nodes G
    intro x hx
    exact M.tensorNodalData_apply G _ ⟨x, hx⟩

/-- The global Cartesian Lagrange basis of the assembled conforming space. -/
noncomputable def tensorNodalBasis [Finite I] :
    Module.Basis (M.TensorNode G) ℝ (M.tensorSpace G) := by
  letI := M.tensorNodeFintype G
  exact Module.Basis.ofEquivFun (M.tensorNodalInterpolation G).symm

/-- The Qₖ nodal equivalence interpolates the data on the closure of the polygon. -/
theorem tensorNodalInterpolation_hasRepresentative (a : M.TensorNode G → ℝ) :
    ∃ v : Plane → ℝ, ContinuousOn v (closure (D : Set Plane)) ∧
      fn (M.tensorNodalInterpolation G a).val =ᵐ[volume.restrict (D : Set Plane)] v ∧
      ∀ x : M.TensorNode G, v x.val = a x :=
  ⟨M.tensorGlued G (M.tensorNodalData G a), M.continuousOn_tensorGlued G _,
    M.fn_tensorInterp G _, M.tensorGlued_tensorNodalData G a⟩

/-- The glued interpolant takes the prescribed datum at each side node. -/
theorem tensorGlued_sideNode (u : Plane → ℝ) (i : I) (e : Fin 4) (a : Fin (k + 1)) :
    M.tensorGlued G u ((M.cells i).sideNode G e a) = u ((M.cells i).sideNode G e a) := by
  obtain ⟨j, hj⟩ := (M.cells i).exists_tensorNode_eq_sideNode G e a
  rw [← hj, M.tensorGlued_node]

/-- Data agree at the higher-order nodes of each selected boundary side. -/
def AgreeOnSideNodes (sides : Finset (I × Fin 4)) (u v : Plane → ℝ) : Prop :=
  ∀ e ∈ sides, ∀ a, u ((M.cells e.1).sideNode G e.2 a) = v ((M.cells e.1).sideNode G e.2 a)

/-- The homogeneous tensor space for the selected polygonal essential trace. -/
noncomputable def tensorTestSpace {B : BoundaryData D} (tr : B.TraceFamily)
    (sides : Finset (I × Fin 4)) : Submodule ℝ (SobolevEuclidean 2 1 2 D) :=
  M.tensorSpace G ⊓ (poissonBoundaryTrace tr (M.essentialSides sides)).ker

/-- The actual discrete essential lift obtained from the tensor nodal data. -/
noncomputable def tensorEssentialLift (g : Plane → ℝ) : SobolevEuclidean 2 1 2 D :=
  M.tensorInterp G g

/-- The essential trace of the interpolant depends only on the selected side data. -/
theorem tensorInterp_trace_eq_of_agree {B : BoundaryData D} (tr : B.TraceFamily)
    (sides : Finset (I × Fin 4)) {u v : Plane → ℝ} (huv : M.AgreeOnSideNodes G sides u v) :
    poissonBoundaryTrace tr (M.essentialSides sides) (M.tensorInterp G u) =
      poissonBoundaryTrace tr (M.essentialSides sides) (M.tensorInterp G v) := by
  let Γ := M.essentialSides sides
  have htrace (w : Plane → ℝ) :
      (poissonBoundaryTrace tr Γ (M.tensorInterp G w) : Plane → ℝ)
        =ᵐ[B.σ.restrict Γ] M.tensorGlued G w :=
    (poissonBoundaryTrace_ae_eq tr Γ (M.tensorInterp G w)).trans
      (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _
        (M.fn_tensorInterp G w) (M.continuousOn_tensorGlued G w)))
  have hrepr : M.tensorGlued G u =ᵐ[B.σ.restrict Γ] M.tensorGlued G v := by
    filter_upwards [ae_restrict_mem (M.measurableSet_essentialSides sides)] with x hx
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    have hcell := (M.cells e.1).edge_subset_closure_cell e.2 hx
    rw [M.tensorGlued_on_cell G u e.1 hcell, M.tensorGlued_on_cell G v e.1 hcell]
    exact PoissonRectangle.tensorInterpolate_eqOn_shared_edge G rfl rfl (huv e he) hx
  exact Lp.ext ((htrace u).trans (hrepr.trans (htrace v).symm))

/-- Agreement at the selected side nodes makes the interpolant admissible
for the affine discrete trial space with the tensor lift. -/
theorem tensorInterp_mem_trial {B : BoundaryData D} (tr : B.TraceFamily)
    (sides : Finset (I × Fin 4)) {u g : Plane → ℝ} (h : M.AgreeOnSideNodes G sides u g) :
    M.tensorInterp G u ∈
      poissonDiscreteSpaces (M.tensorTestSpace G tr sides) (M.tensorEssentialLift G g) := by
  refine ⟨(M.tensorSpace G).sub_mem (M.tensorInterp_mem G u) (M.tensorInterp_mem G g), ?_⟩
  change poissonBoundaryTrace tr (M.essentialSides sides)
    (M.tensorInterp G u - M.tensorInterp G g) = 0
  rw [map_sub, M.tensorInterp_trace_eq_of_agree G tr sides h, sub_self]

/-- Equality of continuous boundary data in trace gives equality at every selected side node. -/
theorem agreeOnSideNodes_of_trace (hI : M.triangulation.InteriorEdgesSubset)
    (sides : Finset (I × Fin 4)) (hside : M.AreBoundarySides sides)
    (u : SobolevEuclidean 2 1 2 D) {v g : Plane → ℝ}
    (hv : fn u =ᵐ[volume.restrict (D : Set Plane)] v)
    (hcv : ContinuousOn v (closure (D : Set Plane)))
    (hcg : ContinuousOn g (M.essentialSides sides))
    (ht : (poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides) u :
      Plane → ℝ) =ᵐ[M.triangulation.boundaryMeasure.restrict (M.essentialSides sides)] g) :
    M.AgreeOnSideNodes G sides v g := by
  intro e he a
  exact M.eqOn_essentialSides_of_trace hI sides hside u hv hcv hcg ht
    (mem_iUnion₂.mpr ⟨e, he, (M.cells e.1).sideNode_mem_edge G e.2 a⟩)

end PoissonRectangleQ1Mesh

/-- For a fixed conforming tensor nodal grid of any positive degree, the assembled
interpolant of an $H^2$ function with a continuous representative on the closed domain has
first-order gradient error. The constant depends only on the fixed reference grid. -/
theorem poissonQmInterpolation_gradNorm_le_of_H2 (hk : 1 ≤ k)
    (G : PoissonRectangleNodalGrid k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D I) (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) →
      gradNorm (poissonH2ToH1 u - M.tensorInterp G v) ≤
        C * β * M.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := poissonTensorInterpolation_gradNorm_le_of_order
    (j := 1) le_rfl hk G.axis G.injective G.mem_interval
  refine ⟨C / 2, by positivity, ?_⟩
  intro D I _ _ M u v hu hv β hβ hasp
  have hsize : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have h := hrate M.toPoissonRectanglePartition u v hu hv (M.tensorInterp G v)
    (M.fn_tensorInterp_on_cell G v) β M.meshSize hβ hsize hasp M.size_le_meshSize
  change gradNorm (poissonH2ToH1 u - M.tensorInterp G v) ≤
    C * β * (M.meshSize / 2) ^ 1 * Real.sqrt (poissonHessianSq u) at h
  convert h using 1
  rw [pow_one]
  ring

/-- **Theorem 1.21** of [elman2014finite] for the assembled positive-degree Qₖ
space on a fitted rectangular grid. The prescribed continuous Dirichlet data
give the actual nodal lift on selected sides. The geometry and trace identify
its boundary nodes with the continuous representative of the exact solution. -/
theorem poissonQmConformingAssembly (hk : 1 ≤ k) (G : PoissonRectangleNodalGrid k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D I) (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      IsSobolevExtensionDomainAll 2 D →
      ∀ (u : SobolevEuclidean 2 (k + 1) 2 D) (g : Plane → ℝ),
      ContinuousOn g (M.essentialSides sides) →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) →
      ∀ {σN : Measure Plane} (traceN : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σN)
        {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides sides))}
        {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (D : Set Plane))}
        {uh : SobolevEuclidean 2 1 2 D},
      (gD : Plane → ℝ) =ᵐ[M.triangulation.boundaryMeasure.restrict (M.essentialSides sides)] g →
      isWeakPoissonSolution D
        (poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides))
        traceN gD gN f (poissonHigherToH1 u) →
      isPoissonGalerkinSolution (M.tensorTestSpace G (M.triangulation.traceFamily hI) sides)
        (M.tensorEssentialLift G g) (poissonLoad traceN f gN) uh →
      gradNorm (poissonHigherToH1 u - uh) ≤
        C * β * (M.meshSize / 2) ^ k * Real.sqrt (poissonTopDerivativeSq u) := by
  obtain ⟨C, hC, hrate⟩ := theorem_1_21_rectangular hk G.axis G.injective G.mem_interval
  refine ⟨C, hC, fun {D I} _ _ M hI sides hs hExt u g hcg β hβ ha
    {σN} traceN {gD gN f uh} hdata hweak hdisc => ?_⟩
  obtain ⟨v, hv, hcv⟩ := exists_poissonHigher_continuous_representative hk hExt
    M.triangulation.isBounded u
  let tr := M.triangulation.traceFamily hI
  have hsize : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have htrace : poissonBoundaryTrace tr (M.essentialSides sides) (poissonHigherToH1 u) = gD :=
    (mem_poissonEssentialTraceSpaces D).mp hweak.1
  have hagree := M.agreeOnSideNodes_of_trace G hI sides hs (poissonHigherToH1 u) hv hcv hcg
    (htrace.symm ▸ hdata)
  exact hrate M.toPoissonRectanglePartition u v hv hcv (M.tensorInterp G v)
    (M.fn_tensorInterp_on_cell G v) β M.meshSize hβ hsize ha M.size_le_meshSize inf_le_right
    (M.tensorInterp_mem_trial G tr sides hagree) hweak hdisc

end
end ElmanSilvesterWathen.Chapter01
