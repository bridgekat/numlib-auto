/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Numlib.NumericalAnalysis.FiniteElement.Assembly.AffineNodalAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodRows
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity

/-!
# Elman, Silvester and Wathen, Chapter 3: Assembled triangular Taylor–Hood spaces

This module accompanies Chapter 3 of [elman2014finite]. The open triangles as an affine partition
with the physical side lines.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
variable {Ω : Opens V} (T : Triangulation Ω)

private def sideLine (e : T.elems × Fin 3) : AffineSubspace ℝ V :=
  affineSpan ℝ {e.1.val e.2, e.1.val (e.2 + 1)}

private theorem sideLine_proper (e : T.elems × Fin 3) : sideLine T e ≠ ⊤ := by
  intro h
  have he := congrArg (fun s : AffineSubspace ℝ V => Module.finrank ℝ s.direction) h
  rw [sideLine, direction_affineSpan, vectorSpan_pair_rev, AffineSubspace.direction_top,
    finrank_top, finrank_euclideanSpace, Fintype.card_fin] at he
  by_cases hv : e.1.val (e.2 + 1) -ᵥ e.1.val e.2 = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot] at he
    omega
  · rw [finrank_span_singleton hv] at he
    omega

private theorem segment_subset_sideLine (e : T.elems × Fin 3) :
    segment ℝ (e.1.val e.2) (e.1.val (e.2 + 1)) ⊆ sideLine T e :=
  (segment_subset_convexHull (s := {e.1.val e.2, e.1.val (e.2 + 1)})
    (by simp) (by simp)).trans (convexHull_subset_affineSpan _)

/-- The open triangles as an affine partition with the physical side lines. -/
def stokesTriangleAffinePartition :
    AffineCellPartition Ω T.elems (T.elems × Fin 3) where
  cell := T.Kopens
  face := sideLine T
  cell_le := T.Kopens_le
  closure_eq := by simpa only [Triangulation.coe_Kopens, T.closure_K] using
    T.closure_eq_iUnion_closedK
  cell_disjoint := T.pairwise_disjoint_K
  bounded := T.isBounded
  face_proper := sideLine_proper T
  cell_frontier_subset := by
    intro i x hx
    rcases frontier_openTriangle_subset _ _ _ (T.li i) hx with (h | h) | h
    · exact Set.mem_iUnion.mpr ⟨(i, 0), segment_subset_sideLine T (i, 0) h⟩
    · exact Set.mem_iUnion.mpr ⟨(i, 1), segment_subset_sideLine T (i, 1) h⟩
    · exact Set.mem_iUnion.mpr ⟨(i, 2), segment_subset_sideLine T (i, 2) h⟩

/-- Transfer a conforming polynomial triangle element into affine nodal assembly
when the domain frontier is fitted and the reference edge is unisolvent. -/
def stokesTriangleNodalAssembly {k n : ℕ} (E : ConformingTriangleElement T k n)
    (hfront : T.FrontierSubsetEdges) (hEdge : IsEdgeUnisolvent E.node E.shape) :
    AffineNodalAssembly (stokesTriangleAffinePartition T) (Fin n) where
  node := trianglePhysicalNode T E.node
  shape i j x := E.shape j ((T.linearPart i).symm (x - i.val 0))
  node_mem i j := by
    change _ ∈ closure (T.K i)
    rw [T.closure_K]
    exact T.node_mem_closedK E.node E.node_mem i j
  nodal := T.isNodalBasis_local E.node E.shape E.nodal
  smooth i j := by
    obtain ⟨q, _, hq⟩ := E.polynomial j
    simp only [hq]
    exact T.contDiff_eval_symm i q
  compatible := by
    intro data i j x hx
    change x ∈ closure (T.K i) ∩ closure (T.K j) at hx
    rw [T.closure_K, T.closure_K] at hx
    exact E.conforming data i j x hx.1 hx.2
  zero_trace := by
    intro data hd x hx
    obtain ⟨i, a, b, hab, hseg, hside⟩ := hfront x hx
    have hi : x ∈ closure (T.K i) := by
      rw [T.closure_K]
      exact T.segment_subset_closedK i a b hseg
    have hcomp : (stokesTriangleAffinePartition T).Compatible
        (fun i => T.localInterp E.node E.shape i data) := by
      intro i j x h
      change x ∈ closure (T.K i) ∩ closure (T.K j) at h
      rw [T.closure_K, T.closure_K] at h
      exact E.conforming data i j x h.1 h.2
    change (stokesTriangleAffinePartition T).glue
      (fun i => T.localInterp E.node E.shape i data) x = 0
    rw [(stokesTriangleAffinePartition T).glue_eqOn hcomp i hi]
    exact T.localInterp_eq_zero_of_mem_segment E.node E.shape hEdge i hab
      (fun y hy => hd (hside hy)) hseg

/-- The affine nodal assembly of the linear triangle. -/
def stokesTriangleP1Assembly (hfront : T.FrontierSubsetEdges) :
    AffineNodalAssembly (stokesTriangleAffinePartition T) (Fin 3) :=
  stokesTriangleNodalAssembly T (conformingTriangleP1 T) hfront poissonP1_isEdgeUnisolvent

/-- The affine nodal assembly of the six-node quadratic triangle. -/
def stokesTriangleP2Assembly (hfront : T.FrontierSubsetEdges) :
    AffineNodalAssembly (stokesTriangleAffinePartition T)
      (Fin (Fintype.card (SimplexLagrange.P2Index 2))) :=
  stokesTriangleNodalAssembly T (conformingTriangleP2 T) hfront poissonP2_isEdgeUnisolvent

/-- The fully assembled conforming quadratic velocity with zero exterior trace. -/
def stokesTriangleP2Velocity (hfront : T.FrontierSubsetEdges) : Submodule ℝ (StokesVelocity Ω) :=
  (Submodule.pi univ fun _ : Fin 2 =>
    ((stokesTriangleP2Assembly T hfront).space (by decide)).map
      (SobolevEuclideanZero 2 1 2 Ω).subtype).comap
        (WithLp.linearEquiv 2 ℝ (Fin 2 → SobolevEuclidean 2 1 2 Ω)).toLinearMap

/-- The quadratic velocity test space lies in the homogeneous Sobolev space. -/
theorem stokesTriangleP2Velocity_le_zeroBoundary (hfront : T.FrontierSubsetEdges) :
    stokesTriangleP2Velocity T hfront ≤ stokesZeroBoundaryVelocity Ω := by
  intro u hu a
  change (WithLp.ofLp u) ∈ Submodule.pi univ _ at hu
  obtain ⟨w, _, hw⟩ := (Submodule.mem_pi.mp hu) a (Set.mem_univ a)
  change w.val = u a at hw
  exact hw ▸ w.property

/-- The physical continuous, piecewise affine pressure in volume (L^2). -/
def stokesTriangleP1Pressure : Submodule ℝ (StokesPressure Ω) :=
  (T.polySpace 2 1).map (SobolevMultiIndex.weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis
    1 2 Ω volume 0).toLinearMap

/-- The pressure gauge for an enclosed triangular Taylor–Hood discretization. -/
def stokesTriangleP1MeanZero [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    Submodule ℝ (StokesPressure Ω) :=
  stokesTriangleP1Pressure T ⊓ stokesMeanZeroPressure Ω


private theorem interpolate_eqOn_globalInterp {k n : ℕ} (E : ConformingTriangleElement T k n)
    (hfront : T.FrontierSubsetEdges) (hEdge : IsEdgeUnisolvent E.node E.shape)
    (data : V → ℝ) :
    EqOn ((stokesTriangleNodalAssembly T E hfront hEdge).interpolate data)
      (T.globalInterp E.node E.shape data) (closure (Ω : Set V)) := by
  intro x hx
  rw [T.closure_eq_iUnion_closedK, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  have hi' : x ∈ closure (T.K i) := by rwa [T.closure_K]
  rw [(stokesTriangleNodalAssembly T E hfront hEdge).interpolate_eqOn _ i hi',
    T.globalInterp_eq_of_mem_closedK E.node E.shape E.conforming i data hi]
  rfl

/-- Free node data generate exactly the homogeneous continuous piecewise
polynomials of the given degree on a fitted triangulation. -/
theorem stokesTriangleNodalAssembly_space_eq {k n : ℕ} (E : ConformingTriangleElement T k n)
    (hfront : T.FrontierSubsetEdges) (hEdge : IsEdgeUnisolvent E.node E.shape) :
    (stokesTriangleNodalAssembly T E hfront hEdge).space (by decide) = T.polySpaceZero 2 k := by
  let A := stokesTriangleNodalAssembly T E hfront hEdge
  have hae (data : V → ℝ) : A.interpolate data =ᵐ[volume.restrict (Ω : Set V)]
      T.globalInterp E.node E.shape data :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      interpolate_eqOn_globalInterp T E hfront hEdge data (subset_closure hx)
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    let data := A.freeData a
    have hz : EqOn data 0 (frontier (Ω : Set V)) :=
      fun _ hx => A.freeData_eqOn_zero a (fun h => h.2 hx)
    have hs (i : Fin n) : Continuous (E.shape i) := by
      obtain ⟨q, _, hq⟩ := E.polynomial i
      rw [funext hq]
      exact q.continuous_eval.comp (continuous_pi fun j => (EuclideanSpace.proj j).continuous)
    exact ⟨_, T.continuousOn_globalInterp E.node E.shape E.conforming hs data,
      T.globalInterp_isPiecewisePoly E.conforming E.polynomial data,
      T.globalInterp_eqOn_frontier E.node E.shape hfront E.conforming hEdge hz,
      (A.freeExpansion_ae_eq (by decide) a).trans (hae data)⟩
  · rintro ⟨v, _, hvpoly, hvzero, hrep⟩
    let a : A.freeNodes → ℝ := fun x => v x.val
    let data := A.freeData a
    have he : EqOn data v A.nodes := by
      intro x hx
      by_cases h : x ∈ frontier (Ω : Set V)
      · exact (A.freeData_eqOn_zero a (fun hn => hn.2 h)).trans (hvzero h).symm
      · exact A.freeData_at a ⟨x, hx, h⟩
    have hg : EqOn (T.globalInterp E.node E.shape data) v (closure (Ω : Set V)) := by
      intro x hx
      have h := T.globalInterp_congr E.node E.shape (v := data) (w := v) (by
        intro i j
        exact he ⟨(i, j), rfl⟩)
      rw [h]
      exact T.globalInterp_eqOn_closure_of_isPiecewisePoly E.conforming E.node_mem
        E.reproduce hvpoly hx
    refine ⟨a, Subtype.ext (SobolevMultiIndex.ext_of_fn_ae_eq ?_)⟩
    have hgv : T.globalInterp E.node E.shape data =ᵐ[volume.restrict (Ω : Set V)] v :=
      (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hg (subset_closure hx)
    exact (A.freeExpansion_ae_eq (by decide) a).trans ((hae data).trans (hgv.trans hrep.symm))

/-- Membership in the assembled velocity space is componentwise membership
in the physical, homogeneous quadratic polynomial space. -/
theorem mem_stokesTriangleP2Velocity_iff (hfront : T.FrontierSubsetEdges)
    (u : StokesVelocity Ω) :
    u ∈ stokesTriangleP2Velocity T hfront ↔
      ∀ a : Fin 2, u a ∈ (T.polySpaceZero 2 2).map (SobolevEuclideanZero 2 1 2 Ω).subtype := by
  change WithLp.ofLp u ∈ Submodule.pi univ _ ↔ _
  rw [Submodule.mem_pi]
  simp only [mem_univ, forall_true_left, stokesTriangleP2Assembly]
  rw [stokesTriangleNodalAssembly_space_eq T (conformingTriangleP2 T) hfront
    poissonP2_isEdgeUnisolvent]


end

end ElmanSilvesterWathen.Chapter03
