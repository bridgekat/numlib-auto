/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.FiniteElement.Conforming.AffineCellPartition
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedronInterpolation

/-!
# Elman, Silvester and Wathen, Chapter 1: Physical geometry of face-to-face affine tetrahedral meshes

This module accompanies Chapter 1 of [elman2014finite]. The open physical tetrahedron of an
invertible affine chart.
-/

open Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "K̂" => EuclideanSpace.referenceTetrahedron

/-- The open physical tetrahedron of an invertible affine chart. -/
def poissonAffineTetrahedron (T : V ≃L[ℝ] V) (c : V) : Opens V :=
  affinePreimage T.symm (-T.symm c) K̂

/-- The physical tetrahedron is exactly the affine image of the reference tetrahedron. -/
theorem poissonAffineTetrahedron_image (T : V ≃L[ℝ] V) (c : V) :
    (fun x => T x + c) '' (K̂ : Set V) = poissonAffineTetrahedron T c :=
  affine_image_eq_affine_symm_preimage T c _

/-- The closure of a physical tetrahedron pulls back to the closed reference simplex. -/
theorem mem_poissonAffineTetrahedron_closure (T : V ≃L[ℝ] V) (c x : V) :
    x ∈ closure (poissonAffineTetrahedron T c : Set V) ↔
      T.symm (x - c) ∈ closure (K̂ : Set V) := by
  rw [poissonAffineTetrahedron, closure_affinePreimage]
  simp only [Set.mem_preimage, sub_eq_add_neg, map_add, map_neg]

private def tetraCoordinateSum : V →ₗ[ℝ] ℝ :=
  ((EuclideanSpace.proj 0 : V →L[ℝ] ℝ) + EuclideanSpace.proj 1 +
    EuclideanSpace.proj 2).toLinearMap

private def tetraReferenceBarycentric (i : Fin 4) : V →ᵃ[ℝ] ℝ :=
  Fin.cases (AffineMap.const ℝ V 1 - tetraCoordinateSum.toAffineMap)
    (fun j : Fin 3 => (EuclideanSpace.proj j : V →L[ℝ] ℝ).toLinearMap.toAffineMap) i

private theorem tetraReferenceBarycentric_zero (x : V) :
    tetraReferenceBarycentric 0 x = 1 - (x 0 + x 1 + x 2) := rfl

private theorem tetraReferenceBarycentric_succ (j : Fin 3) (x : V) :
    tetraReferenceBarycentric j.succ x = x j := rfl

private def tetrahedronAffineEquiv (T : V ≃L[ℝ] V) (c : V) : V ≃ᵃ[ℝ] V :=
  T.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ V c)

private theorem tetrahedronAffineEquiv_apply (T : V ≃L[ℝ] V) (c x : V) :
    tetrahedronAffineEquiv T c x = T x + c := by
  change c + T x = T x + c
  exact add_comm _ _

private theorem tetrahedronAffineEquiv_symm_apply (T : V ≃L[ℝ] V) (c x : V) :
    (tetrahedronAffineEquiv T c).symm x = T.symm (x - c) := by
  apply (tetrahedronAffineEquiv T c).injective
  rw [AffineEquiv.apply_symm_apply, tetrahedronAffineEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]

/-- The four affine planes containing the faces of a physical tetrahedron. -/
def poissonTetrahedronFacePlane (T : V ≃L[ℝ] V) (c : V) (i : Fin 4) : AffineSubspace ℝ V :=
  ({(0 : ℝ)} : AffineSubspace ℝ ℝ).comap
    ((tetraReferenceBarycentric i).comp (tetrahedronAffineEquiv T c).symm.toAffineMap)

private theorem mem_poissonTetrahedronFacePlane (T : V ≃L[ℝ] V) (c x : V) (i : Fin 4) :
    x ∈ poissonTetrahedronFacePlane T c i ↔
      tetraReferenceBarycentric i (T.symm (x - c)) = 0 := by
  rw [poissonTetrahedronFacePlane, AffineSubspace.mem_comap, AffineMap.comp_apply]
  simp only [AffineEquiv.coe_toAffineMap, tetrahedronAffineEquiv_symm_apply]
  change _ ∈ ({0} : Set ℝ) ↔ _
  exact Set.mem_singleton_iff

/-- Each face plane of a nondegenerate affine tetrahedron is proper. -/
theorem poissonTetrahedronFacePlane_ne_top (T : V ≃L[ℝ] V) (c : V) (i : Fin 4) :
    poissonTetrahedronFacePlane T c i ≠ ⊤ := by
  let y (a : Fin 4) : V := Fin.cases 0 (fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)) a
  have h (a : Fin 4) : tetraReferenceBarycentric a (y a) = 1 := by
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [y, tetraReferenceBarycentric_zero]
    · simp [y, tetraReferenceBarycentric_succ]
  intro he
  have hx : T (y i) + c ∈ poissonTetrahedronFacePlane T c i := by
    rw [he]
    exact AffineSubspace.mem_top ℝ V _
  rw [mem_poissonTetrahedronFacePlane, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply, h i] at hx
  exact one_ne_zero hx

/-- Every boundary point of the physical tetrahedron lies on a face plane. -/
theorem poissonAffineTetrahedron_frontier_subset (T : V ≃L[ℝ] V) (c : V) :
    frontier (poissonAffineTetrahedron T c : Set V) ⊆
      ⋃ i, (poissonTetrahedronFacePlane T c i : Set V) := by
  intro x hx
  rw [frontier, (poissonAffineTetrahedron T c).isOpen.interior_eq] at hx
  obtain ⟨hcl, hout⟩ := hx
  let y := T.symm (x - c)
  have hyn : y ∉ K̂ := by
    intro hy
    apply hout
    change T.symm x + -T.symm c ∈ K̂
    simpa only [y, map_sub, sub_eq_add_neg] using hy
  obtain ⟨hcoord, hsum⟩ := mem_closure_referenceTetrahedron_iff.1
    ((mem_poissonAffineTetrahedron_closure T c x).1 hcl)
  by_cases he : ∃ j : Fin 3, y j = 0
  · obtain ⟨j, hj⟩ := he
    exact Set.mem_iUnion.2 ⟨j.succ, (mem_poissonTetrahedronFacePlane T c x j.succ).2
      (by simpa only [tetraReferenceBarycentric_succ] using hj)⟩
  · have hpos (j : Fin 3) : 0 < y j := lt_of_le_of_ne (hcoord j) (fun hh => he ⟨j, hh.symm⟩)
    have hbound : y 0 + y 1 + y 2 = 1 := le_antisymm hsum
      (not_lt.1 (fun h => hyn (mem_referenceTetrahedron.2 ⟨hpos, h⟩)))
    exact Set.mem_iUnion.2 ⟨0, (mem_poissonTetrahedronFacePlane T c x 0).2
      (by rw [show T.symm (x - c) = y from rfl, tetraReferenceBarycentric_zero, hbound,
        sub_self])⟩

/-- A closed physical face described by the subset of reference vertices. -/
def poissonTetrahedronFace (T : V ≃L[ℝ] V) (c : V) (s : Finset (Fin 4)) : Set V :=
  {x | (fun i => T.symm (x - c) i) ∈ SimplexLagrange.referenceFace s}

/-- The four physical vertices, indexed by the reference linear nodes. -/
def poissonTetrahedronVertex (T : V ≃L[ℝ] V) (c : V) (i : Fin 4) : V :=
  T (WithLp.toLp 2 (SimplexLagrange.p1Node i)) + c

/-- Geometry of a finite face-to-face affine tetrahedral partition. -/
structure PoissonTetrahedralMesh (Ω : Opens V) (I : Type*) where
  linear : I → V ≃L[ℝ] V
  origin : I → V
  cell_le : ∀ i, poissonAffineTetrahedron (linear i) (origin i) ≤ Ω
  closure_eq : closure (Ω : Set V) =
    ⋃ i, closure (poissonAffineTetrahedron (linear i) (origin i) : Set V)
  cell_disjoint : Pairwise (fun i j =>
    Disjoint (poissonAffineTetrahedron (linear i) (origin i) : Set V)
      (poissonAffineTetrahedron (linear j) (origin j) : Set V))
  bounded : Bornology.IsBounded (Ω : Set V)
  shared_faces : ∀ i j, ∃ s t : Finset (Fin 4),
    closure (poissonAffineTetrahedron (linear i) (origin i) : Set V) ∩
        closure (poissonAffineTetrahedron (linear j) (origin j) : Set V) =
        poissonTetrahedronFace (linear i) (origin i) s ∧
      poissonTetrahedronVertex (linear i) (origin i) '' (s : Set (Fin 4)) =
        poissonTetrahedronVertex (linear j) (origin j) '' (t : Set (Fin 4))
  boundary_faces : ∀ x ∈ frontier (Ω : Set V), ∃ i s,
    x ∈ poissonTetrahedronFace (linear i) (origin i) s ∧
      poissonTetrahedronFace (linear i) (origin i) s ⊆ frontier (Ω : Set V)

namespace PoissonTetrahedralMesh

/-- The affine cell partition of a face-to-face tetrahedral mesh. -/
def partition {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I) :
    AffineCellPartition Ω I (I × Fin 4) where
  cell i := poissonAffineTetrahedron (M.linear i) (M.origin i)
  face j := poissonTetrahedronFacePlane (M.linear j.1) (M.origin j.1) j.2
  cell_le := M.cell_le
  closure_eq := M.closure_eq
  cell_disjoint := M.cell_disjoint
  bounded := M.bounded
  face_proper j := poissonTetrahedronFacePlane_ne_top _ _ _
  cell_frontier_subset i x hx := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (poissonAffineTetrahedron_frontier_subset _ _ hx)
    exact Set.mem_iUnion.2 ⟨(i, j), hj⟩

end PoissonTetrahedralMesh

end
end ElmanSilvesterWathen.Chapter01
