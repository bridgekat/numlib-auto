/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodGeometry

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical tangential midpoint tests for triangular Taylor–Hood elements

This module accompanies Chapter 3 of [elman2014finite]. An oriented whole interior edge, together
with its two incident triangles. The intersection condition excludes any further cell at the
midpoint.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01 EuclideanSpace
open MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} (T : Triangulation Ω)

/-- An oriented whole interior edge, together with its two incident triangles.
The intersection condition excludes any further cell at the midpoint. -/
structure StokesTriangleInteriorEdge where
  left : T.elems
  right : T.elems
  ne_cells : left ≠ right
  leftStart : Fin 3
  leftEnd : Fin 3
  rightStart : Fin 3
  rightEnd : Fin 3
  left_ne : leftStart ≠ leftEnd
  right_ne : rightStart ≠ rightEnd
  start_eq : right.val rightStart = left.val leftStart
  end_eq : right.val rightEnd = left.val leftEnd
  midpoint_mem : midpoint ℝ (left.val leftStart) (left.val leftEnd) ∈ Ω
  incident : ∀ i : T.elems,
    midpoint ℝ (left.val leftStart) (left.val leftEnd) ∈ T.closedK i →
      i = left ∨ i = right

namespace StokesTriangleInteriorEdge

variable {T} (e : StokesTriangleInteriorEdge T)

/-- The oriented endpoint difference, with its physical length. -/
def tangent : V := e.left.val e.leftEnd - e.left.val e.leftStart

/-- The physical midpoint is a free quadratic node. -/
def node (hfront : T.FrontierSubsetEdges) : (stokesTriangleP2Assembly T hfront).freeNodes :=
  ⟨midpoint ℝ (e.left.val e.leftStart) (e.left.val e.leftEnd),
    ⟨⟨(e.left, triangleP2MidpointIndex e.leftStart e.leftEnd e.left_ne),
        triangleP2PhysicalNode_midpoint T e.left e.leftStart e.leftEnd e.left_ne⟩,
      fun h => Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen)
        h e.midpoint_mem⟩⟩

/-- The scalar Sobolev midpoint hat from the assembled quadratic basis. -/
def hat (hfront : T.FrontierSubsetEdges) : SobolevEuclideanZero 2 1 2 Ω :=
  ((stokesTriangleP2Assembly T hfront).basis (by decide) (e.node hfront)).val

/-- The conforming quadratic midpoint hat multiplied by a constant vector. -/
def midpointVelocity (hfront : T.FrontierSubsetEdges) (direction : V) :
    stokesTriangleP2Velocity T hfront :=
  ⟨WithLp.toLp 2 fun a => direction a • (e.hat hfront).val, by
    change (fun a : Fin 2 => direction a • (e.hat hfront).val) ∈ Submodule.pi univ _
    apply Submodule.mem_pi.mpr
    intro a _
    refine ⟨direction a • e.hat hfront, Submodule.smul_mem _ _
      ((stokesTriangleP2Assembly T hfront).basis (by decide) (e.node hfront)).property, rfl⟩⟩

/-- The conforming vector midpoint hat multiplied by the oriented edge vector. -/
def test (hfront : T.FrontierSubsetEdges) : stokesTriangleP2Velocity T hfront :=
  e.midpointVelocity hfront e.tangent

private theorem hat_eqOn_shape (hfront : T.FrontierSubsetEdges)
    (i : T.elems) (j : Fin (Fintype.card (SimplexLagrange.P2Index 2)))
    (hj : (stokesTriangleP2Assembly T hfront).node i j = (e.node hfront).val) :
    EqOn ((stokesTriangleP2Assembly T hfront).nodalHat (e.node hfront))
      ((stokesTriangleP2Assembly T hfront).shape i j) (T.closedK i) := by
  classical
  let E := stokesTriangleP2Assembly T hfront
  let j₀ := e.node hfront
  intro x hx
  have hx' : x ∈ closure (T.K i) := by rwa [T.closure_K]
  change E.interpolate (E.freeData (Pi.single j₀ 1)) x = E.shape i j x
  rw [E.interpolate_eqOn _ i hx', nodalInterp_apply]
  rw [Finset.sum_eq_single j]
  · have h := E.freeData_at (Pi.single j₀ 1) j₀
    rw [hj]
    rw [h, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro k _ hk
    have hn : E.node i k ≠ j₀.val := fun h =>
      hk ((E.node_injective i) (h.trans hj.symm))
    have hzero := E.freeData_eqOn_zero (Pi.single j₀ 1)
    have hdata : E.freeData (Pi.single j₀ 1) (E.node i k) = 0 := by
      by_cases hm : E.node i k ∈ E.freeNodes
      · rw [E.freeData_at (Pi.single j₀ 1) ⟨E.node i k, hm⟩,
          Pi.single_eq_of_ne (fun h => hn (congrArg Subtype.val h))]
      · exact hzero hm
    simp [hdata]
  · simp

private theorem hat_ae_on_cell (hfront : T.FrontierSubsetEdges)
    (i : T.elems) (a b : Fin 3) (hab : a ≠ b)
    (hj : midpoint ℝ (i.val a) (i.val b) = (e.node hfront).val) :
    fn (e.hat hfront).val =ᵐ[volume.restrict (T.K i)] stokesTriangleMidpointShape T i a b := by
  let E := stokesTriangleP2Assembly T hfront
  let j := triangleP2MidpointIndex a b hab
  have h := ((E.basis_ae_eq (by decide) (e.node hfront))).filter_mono
    (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))
  refine h.trans ?_
  filter_upwards [ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx
  rw [e.hat_eqOn_shape hfront i j ((triangleP2PhysicalNode_midpoint T i a b hab).trans hj)
    (T.K_subset_closedK i hx)]
  exact quadraticTriangleShape_midpoint a b hab _

/-- The two physical pieces of the midpoint hat, expressed with the local
barycentric endpoint functions. -/
theorem hat_ae_left (hfront : T.FrontierSubsetEdges) :
    fn (e.hat hfront).val =ᵐ[volume.restrict (T.K e.left)]
      stokesTriangleMidpointShape T e.left e.leftStart e.leftEnd :=
  e.hat_ae_on_cell hfront e.left e.leftStart e.leftEnd e.left_ne rfl

/-- The right restriction uses the shared endpoints in the same orientation. -/
theorem hat_ae_right (hfront : T.FrontierSubsetEdges) :
    fn (e.hat hfront).val =ᵐ[volume.restrict (T.K e.right)]
      stokesTriangleMidpointShape T e.right e.rightStart e.rightEnd :=
  e.hat_ae_on_cell hfront e.right e.rightStart e.rightEnd e.right_ne (by
    change midpoint ℝ _ _ = midpoint ℝ _ _
    rw [e.start_eq, e.end_eq])

/-- The assembled midpoint hat vanishes on every other open triangle. -/
theorem hat_ae_zero (hfront : T.FrontierSubsetEdges) (i : T.elems)
    (hi : i ≠ e.left) (hj : i ≠ e.right) :
    fn (e.hat hfront).val =ᵐ[volume.restrict (T.K i)] 0 := by
  let E := stokesTriangleP2Assembly T hfront
  have h := (E.basis_ae_eq (by decide) (e.node hfront)).filter_mono
    (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))
  refine h.trans ?_
  classical
  filter_upwards [ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx
  have hc : x ∈ closure (T.K i) := subset_closure hx
  change E.interpolate (E.freeData (Pi.single (e.node hfront) 1)) x = 0
  rw [E.interpolate_eqOn _ i hc, nodalInterp_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  let m := e.node hfront
  have hn : E.node i j ≠ m.val := by
    intro he
    have hmem := E.node_mem i j
    change E.node i j ∈ closure (T.K i) at hmem
    rw [he, T.closure_K] at hmem
    exact (e.incident i hmem).elim hi hj
  by_cases hm : E.node i j ∈ E.freeNodes
  · rw [E.freeData_at (Pi.single m 1) ⟨E.node i j, hm⟩,
      Pi.single_eq_of_ne (fun h => hn (congrArg Subtype.val h))]
    simp
  · rw [E.freeData_eqOn_zero _ hm]
    simp

end StokesTriangleInteriorEdge

/-- The discrete pressure representative is its affine nodal interpolant on
each physical triangle, including its vertices. -/
theorem stokesTriangleP1Pressure_cell (w : T.polySpace 2 1) (i : T.elems) {x : V}
    (hx : x ∈ T.closedK i) :
    T.polySpaceRep 2 w x =
      ∑ j, T.polySpaceRep 2 w (i.val j) * stokesTriangleLocalBarycentric T i j x := by
  let E := conformingTriangleP1 T
  have h := globalNodalInterp_on_cell E (globalSimplicialNodalSpaces E w) i hx
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [globalSimplicialNodalSpaces_apply, mul_comm]
  change T.polySpaceRep 2 w (T.linearPart i (referenceTriangleVertex j) + i.val 0) * _ = _
  rw [T.affine_referenceTriangleVertex]
  rfl


/-- A smooth scalar cell shape multiplied by a fixed vector has directional weak divergence. -/
theorem stokesTriangleDivergence_ae_on_cell_of_components (i : T.elems) (w : StokesVelocity Ω)
    (f : V → ℝ) (d : V) (hf : ContDiff ℝ 1 f)
    (hw : ∀ a, fn (w a) =ᵐ[volume.restrict (T.K i)] fun x => d a * f x) :
    (stokesDivergence Ω w : V → ℝ) =ᵐ[volume.restrict (T.K i)]
      fun x => fderiv ℝ f x d := by
  let M := StokesElementPartition.ofTriangulation T
  have hd (a : Fin 2) := M.weakDeriv_eq_fderiv i (w a)
    ((contDiff_const (c := d a)).mul hf).contDiffOn (hw a) a
  rw [stokesDivergence_apply]
  filter_upwards [(Lp.coeFn_finsetSum Finset.univ fun a : Fin 2 =>
    weakDeriv (w a) (MultiIndexLE.single a)).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl)),
    ae_all_iff.2 hd] with x hsum hderiv
  rw [hsum, Finset.sum_apply]
  simp_rw [hderiv, ((hf.differentiable (by decide) x).hasFDerivAt.const_mul _).fderiv, smul_apply,
    ← map_smul]
  rw [← map_sum]
  congr 1
  ext a
  fin_cases a <;> simp [Fin.sum_univ_two, PiLp.smul_apply]

namespace StokesTriangleInteriorEdge

variable {T} (e : StokesTriangleInteriorEdge T)

/-- The component of a directed midpoint velocity is the scalar hat times that component
of the direction. -/
theorem midpointVelocity_component (hfront : T.FrontierSubsetEdges) (direction : V) (a : Fin 2) :
    (e.midpointVelocity hfront direction).val a = direction a • (e.hat hfront).val :=
  rfl

/-- On the left triangle, the weak divergence is the directional derivative of the
physical midpoint shape. -/
theorem midpointVelocity_divergence_ae_left (hfront : T.FrontierSubsetEdges) (direction : V) :
    (stokesDivergence Ω (e.midpointVelocity hfront direction).val : V → ℝ)
      =ᵐ[volume.restrict (T.K e.left)] fun x =>
        fderiv ℝ (stokesTriangleMidpointShape T e.left e.leftStart e.leftEnd) x direction := by
  apply stokesTriangleDivergence_ae_on_cell_of_components T
  · exact (contDiff_const (c := (4 : ℝ))).mul
      ((stokesTriangleLocalBarycentric_contDiff T e.left e.leftStart).mul
        (stokesTriangleLocalBarycentric_contDiff T e.left e.leftEnd))
  · intro a
    rw [e.midpointVelocity_component]
    exact ((fn_smul (direction a) (e.hat hfront).val).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset e.left) le_rfl))).trans
      ((e.hat_ae_left hfront).mono fun _ hx => congrArg (direction a * ·) hx)

/-- The weak divergence vanishes on every triangle off the two-cell support. -/
theorem midpointVelocity_divergence_ae_zero (hfront : T.FrontierSubsetEdges) (direction : V)
    (i : T.elems) (hi : i ≠ e.left) (hj : i ≠ e.right) :
    (stokesDivergence Ω (e.midpointVelocity hfront direction).val : V → ℝ)
      =ᵐ[volume.restrict (T.K i)] 0 := by
  have hv (a : Fin 2) : fn ((e.midpointVelocity hfront direction).val a)
      =ᵐ[volume.restrict (T.K i)] fun _ => direction a * (0 : ℝ) := by
    rw [e.midpointVelocity_component]
    exact ((fn_smul (direction a) (e.hat hfront).val).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).trans
      ((e.hat_ae_zero hfront i hi hj).mono fun _ hx => congrArg (direction a * ·) hx)
  change _ =ᵐ[volume.restrict (T.K i)] (fun _ => (0 : ℝ))
  simpa only [fderiv_const_apply, zero_apply] using
    stokesTriangleDivergence_ae_on_cell_of_components T i (e.midpointVelocity hfront direction).val
      (fun _ => (0 : ℝ)) direction contDiff_const hv

end StokesTriangleInteriorEdge

/-- Summing the physical cell pairings gives the exact global tangential
Taylor–Hood moment. The direction runs from the start to the end vertex and
the sign is for the positive pressure-divergence pairing. -/
theorem StokesTriangleInteriorEdge.test_row {T} (e : StokesTriangleInteriorEdge T)
    (hfront : T.FrontierSubsetEdges) (w : T.polySpace 2 1) :
    stokesPressureForm Ω (weakDeriv (w : SobolevEuclidean 2 1 2 Ω) 0)
        (e.test hfront).val =
      (stokesTriangleTwiceArea T e.left + stokesTriangleTwiceArea T e.right) / 6 *
        (T.polySpaceRep 2 w (e.left.val e.leftStart) -
          T.polySpaceRep 2 w (e.left.val e.leftEnd)) := by
  classical
  let p := weakDeriv (w : SobolevEuclidean 2 1 2 Ω) 0
  let v : StokesVelocity Ω := (e.test hfront).val
  let q := stokesDivergence Ω v
  let M := StokesElementPartition.ofTriangulation T
  let c (i : T.elems) (a : Fin 3) := T.polySpaceRep 2 w (i.val a)
  have hp (i : T.elems) : (p : V → ℝ) =ᵐ[volume.restrict (T.K i)]
      fun x => ∑ j, c i j * stokesTriangleLocalBarycentric T i j x := by
    refine ((T.fn_ae_eq_polySpaceRep 2 w).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).trans ?_
    filter_upwards [ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx
    exact stokesTriangleP1Pressure_cell T w i (T.K_subset_closedK i hx)
  have hcell (i : T.elems) {a b : Fin 3} (hab : a ≠ b)
      (ht : e.tangent = i.val b - i.val a)
      (hh : fn (e.hat hfront).val =ᵐ[volume.restrict (T.K i)]
        stokesTriangleMidpointShape T i a b) :
      (∫ x in T.K i, p x * q x) = stokesTriangleTwiceArea T i / 6 * (c i a - c i b) := by
    have hs : ContDiff ℝ 1 (stokesTriangleMidpointShape T i a b) :=
      (contDiff_const (c := (4 : ℝ))).mul
        ((stokesTriangleLocalBarycentric_contDiff T i a).mul
          (stokesTriangleLocalBarycentric_contDiff T i b))
    have hv (j : Fin 2) : fn (v j) =ᵐ[volume.restrict (T.K i)]
        fun x => e.tangent j * stokesTriangleMidpointShape T i a b x :=
      ((fn_smul (e.tangent j) (e.hat hfront).val).filter_mono
        (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).trans
          (hh.mono fun _ hx => congrArg ((e.tangent j) * ·) hx)
    have hq := stokesTriangleDivergence_ae_on_cell_of_components T i v _ _ hs hv
    rw [ht] at hq
    exact (integral_congr_ae ((hp i).mul hq)).trans
      (stokesTriangleMidpoint_tangential_cell T i hab (c i))
  have hzero (i : T.elems) (hi : i ≠ e.left) (hj : i ≠ e.right) :
      (∫ x in T.K i, p x * q x) = 0 := by
    have hq := e.midpointVelocity_divergence_ae_zero hfront e.tangent i hi hj
    exact (integral_congr_ae (hq.mono fun x hx => congrArg (p x * ·) hx)).trans
      (by simp)
  change ⟪p, q⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, M.integral_mul_eq_sum p q]
  rw [← Finset.sum_subset (Finset.subset_univ ({e.left, e.right} : Finset T.elems))]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using e.ne_cells),
      Finset.sum_singleton]
    change (∫ x in T.K e.left, p x * q x) + (∫ x in T.K e.right, p x * q x) = _
    rw [hcell e.left e.left_ne rfl (e.hat_ae_left hfront),
      hcell e.right e.right_ne
        (by unfold StokesTriangleInteriorEdge.tangent; rw [e.start_eq, e.end_eq])
        (e.hat_ae_right hfront)]
    simp only [c, e.start_eq, e.end_eq]
    ring
  · intro i _ hi
    exact hzero i (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))

end

end ElmanSilvesterWathen.Chapter03
