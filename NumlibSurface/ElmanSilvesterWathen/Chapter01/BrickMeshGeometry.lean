/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.AffineCellPartition
import Numlib.NumericalAnalysis.FiniteElement.Lagrange.TensorSignedFaces
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickInterpolation

/-!
# Elman, Silvester and Wathen, Chapter 1: Face-to-face affine brick mesh geometry

This module accompanies Chapter 1 of [elman2014finite]. The open affine image of the reference
brick.
-/

namespace ElmanSilvesterWathen.Chapter01

open Set TopologicalSpace Approximation EuclideanSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The open affine image of the reference brick. -/
def poissonAffineBrick (T : V ≃L[ℝ] V) (c : V) : Opens V :=
  affinePreimage T.symm (-T.symm c) poissonReferenceBrick

/-- The affine map gives the image description of the open brick. -/
theorem poissonAffineBrick_image (T : V ≃L[ℝ] V) (c : V) :
    (fun x => T x + c) '' (poissonReferenceBrick : Set V) = poissonAffineBrick T c :=
  affine_image_eq_affine_symm_preimage T c _

/-- The three coordinates of a physical point in an inverse brick chart. -/
def poissonBrickCoords (T : V ≃L[ℝ] V) (c x : V) : Fin 3 → ℝ :=
  fun i => T.symm (x - c) i

/-- The affine reference coordinates of the image point $T(x)+c$ are the original
coordinates $x$. -/
@[simp]
theorem poissonBrickCoords_apply_map (T : V ≃L[ℝ] V) (c : V) (x : V) :
    poissonBrickCoords T c (T x + c) = WithLp.ofLp x := by
  funext i
  simp [poissonBrickCoords]

/-- The closed physical brick has every reference coordinate in $[-1,1]$. -/
theorem mem_poissonAffineBrick_closure (T : V ≃L[ℝ] V) (c x : V) :
    x ∈ closure (poissonAffineBrick T c : Set V) ↔
      ∀ i, poissonBrickCoords T c x i ∈ Icc (-1 : ℝ) 1 := by
  rw [poissonAffineBrick, closure_affinePreimage]
  change T.symm x + -T.symm c ∈ closure (poissonReferenceBrick : Set V) ↔ _
  rw [← map_neg, ← map_add, ← sub_eq_add_neg]
  exact mem_closure_axisBox_iff (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)

/-- The reference endpoint associated with a side of the brick. -/
def poissonBrickEndpoint (side : Bool) : ℝ := if side then 1 else -1

/-- A closed brick face is specified by its fixed reference coordinates.
The unrestricted coordinates vary over the full closed reference interval. -/
def poissonBrickFace (T : V ≃L[ℝ] V) (c : V) (side : Fin 3 → Option Bool) : Set V :=
  {x ∈ closure (poissonAffineBrick T c : Set V) |
    ∀ i b, side i = some b → poissonBrickCoords T c x i = poissonBrickEndpoint b}

private def brickChart (T : V ≃L[ℝ] V) (c : V) : V ≃ᵃ[ℝ] V :=
  T.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ V c)

private theorem brickChart_apply (T : V ≃L[ℝ] V) (c x : V) :
    brickChart T c x = T x + c :=
  add_comm _ _

private theorem brickChart_symm_apply (T : V ≃L[ℝ] V) (c x : V) :
    (brickChart T c).symm x = T.symm (x - c) := by
  apply (brickChart T c).injective
  rw [AffineEquiv.apply_symm_apply, brickChart_apply,
    ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]

/-- The affine plane containing a rectangular side of the physical brick. -/
def poissonBrickFacePlane (T : V ≃L[ℝ] V) (c : V) (j : Fin 3 × Bool) :
    AffineSubspace ℝ V :=
  ({poissonBrickEndpoint j.2} : AffineSubspace ℝ ℝ).comap
    (((EuclideanSpace.proj j.1 : V →L[ℝ] ℝ).toLinearMap.toAffineMap).comp
      (brickChart T c).symm.toAffineMap)

private theorem mem_poissonBrickFacePlane (T : V ≃L[ℝ] V) (c x : V) (j : Fin 3 × Bool) :
    x ∈ poissonBrickFacePlane T c j ↔ poissonBrickCoords T c x j.1 = poissonBrickEndpoint j.2 := by
  rw [poissonBrickFacePlane, AffineSubspace.mem_comap, AffineMap.comp_apply]
  simp only [AffineEquiv.coe_toAffineMap, brickChart_symm_apply]
  change _ ∈ ({poissonBrickEndpoint j.2} : Set ℝ) ↔ _
  exact Set.mem_singleton_iff

/-- Every brick side lies in a proper affine plane. -/
theorem poissonBrickFacePlane_ne_top (T : V ≃L[ℝ] V) (c : V) (j : Fin 3 × Bool) :
    poissonBrickFacePlane T c j ≠ ⊤ := by
  intro he
  have hc : c ∈ poissonBrickFacePlane T c j := he ▸ AffineSubspace.mem_top ℝ V c
  have hx := (mem_poissonBrickFacePlane T c c j).1 hc
  cases h : j.2 <;> norm_num [poissonBrickCoords, poissonBrickEndpoint, h] at hx

/-- The physical brick boundary lies in the six affine side planes. -/
theorem poissonAffineBrick_frontier_subset (T : V ≃L[ℝ] V) (c : V) :
    frontier (poissonAffineBrick T c : Set V) ⊆
      ⋃ j : Fin 3 × Bool, poissonBrickFacePlane T c j := by
  intro x hx
  rw [frontier, (poissonAffineBrick T c).isOpen.interior_eq] at hx
  obtain ⟨hcl, hn⟩ := hx
  have hb := (mem_poissonAffineBrick_closure T c x).1 hcl
  have hnot : ¬∀ i, -1 < poissonBrickCoords T c x i ∧ poissonBrickCoords T c x i < 1 := by
    intro hi
    apply hn
    change T.symm x + -T.symm c ∈ (poissonReferenceBrick : Set V)
    rw [← map_neg, ← map_add, ← sub_eq_add_neg]
    exact mem_axisBox.2 hi
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  by_cases hL : poissonBrickCoords T c x i = -1
  · exact Set.mem_iUnion.2 ⟨(i, false), (mem_poissonBrickFacePlane T c x (i, false)).2 hL⟩
  · have hpos := lt_of_le_of_ne (hb i).1 (Ne.symm hL)
    have hU := le_antisymm (hb i).2 (hi hpos)
    exact Set.mem_iUnion.2 ⟨(i, true), (mem_poissonBrickFacePlane T c x (i, true)).2 hU⟩

/-- A face-to-face brick partition. On each shared face, the two affine charts
differ by a signed coordinate permutation. The same data cover shared edges
and vertices by fixing two or three coordinates. -/
structure PoissonBrickMesh (Ω : Opens V) (I : Type*) where
  linear : I → V ≃L[ℝ] V
  origin : I → V
  cell_le : ∀ i, poissonAffineBrick (linear i) (origin i) ≤ Ω
  closure_eq : closure (Ω : Set V) =
    ⋃ i, closure (poissonAffineBrick (linear i) (origin i) : Set V)
  cell_disjoint : Pairwise fun i j =>
    Disjoint (poissonAffineBrick (linear i) (origin i) : Set V)
      (poissonAffineBrick (linear j) (origin j) : Set V)
  bounded : Bornology.IsBounded (Ω : Set V)
  shared_faces : ∀ i j,
    Disjoint (closure (poissonAffineBrick (linear i) (origin i) : Set V))
      (closure (poissonAffineBrick (linear j) (origin j) : Set V)) ∨
      ∃ (side : Fin 3 → Option Bool) (σ : Equiv.Perm (Fin 3)) (rev : Fin 3 → Bool),
        closure (poissonAffineBrick (linear i) (origin i) : Set V) ∩
            closure (poissonAffineBrick (linear j) (origin j) : Set V) =
          poissonBrickFace (linear i) (origin i) side ∧
        ∀ x ∈ poissonBrickFace (linear i) (origin i) side,
          poissonBrickCoords (linear j) (origin j) x =
            TensorLagrange.signedReindex σ rev (poissonBrickCoords (linear i) (origin i) x)
  boundary_faces : ∀ x ∈ frontier (Ω : Set V), ∃ i side,
    x ∈ poissonBrickFace (linear i) (origin i) side ∧
      poissonBrickFace (linear i) (origin i) side ⊆ frontier (Ω : Set V)

namespace PoissonBrickMesh

/-- The affine cell partition and skeleton of the brick mesh. -/
def partition {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I) :
    AffineCellPartition Ω I (I × Fin 3 × Bool) where
  cell i := poissonAffineBrick (M.linear i) (M.origin i)
  face j := poissonBrickFacePlane (M.linear j.1) (M.origin j.1) j.2
  cell_le := M.cell_le
  closure_eq := M.closure_eq
  cell_disjoint := M.cell_disjoint
  bounded := M.bounded
  face_proper j := poissonBrickFacePlane_ne_top _ _ _
  cell_frontier_subset i x hx := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (poissonAffineBrick_frontier_subset _ _ hx)
    exact Set.mem_iUnion.2 ⟨(i, j), hj⟩

end PoissonBrickMesh

end
end ElmanSilvesterWathen.Chapter01
