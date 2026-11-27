/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FiveTetrahedralCubeCorner

/-! # The four affine children of the central tetrahedron -/

namespace ElmanSilvesterWathen.Chapter03.FiveTetrahedralCube.CentroidSplit

open Approximation Chapter01 EuclideanSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "oldLinear" => FiveTetrahedralCube.linear
local notation "oldOrigin" => FiveTetrahedralCube.origin
local notation "oldVertex" => FiveTetrahedralCube.vertex

/-- The inserted physical centroid is the center of the unit cube. -/
def center : V := WithLp.toLp 2 (fun _ => 1 / 2)

private theorem refNode_zero :
    (WithLp.toLp 2 (SimplexLagrange.p1Node (0 : Fin 4)) : V) = 0 := by
  ext k
  simp [SimplexLagrange.p1Node, SimplexLagrange.point]

private theorem refNode_succ (k : Fin 3) :
    (WithLp.toLp 2 (SimplexLagrange.p1Node k.succ) : V) = EuclideanSpace.single k 1 := by
  ext i
  by_cases h : i = k <;>
    simp [SimplexLagrange.p1Node, SimplexLagrange.point, EuclideanSpace.single, h]

private def succComplement : Fin 3 ≃ {a : Fin 4 // a ≠ 0} :=
  Equiv.ofBijective (fun k => ⟨k.succ, Fin.succ_ne_zero k⟩)
    ⟨fun _ _ h => Fin.succ_inj.1 (congrArg Subtype.val h), by
      rintro ⟨a, ha⟩
      revert ha
      refine Fin.cases (fun h => (h rfl).elim) (fun k _ => ⟨k, rfl⟩) a⟩

private theorem central_affineIndependent : AffineIndependent ℝ (oldVertex none) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (oldLinear none).toLinearEquiv
  have h (k : Fin 3) : B k = oldVertex none k.succ - oldVertex none 0 := by
    simp only [B, Module.Basis.map_apply, EuclideanSpace.basisFun_toBasis_apply,
      poissonTetrahedronVertex, refNode_zero, refNode_succ, map_zero, zero_add,
      add_sub_cancel_right]
    rfl
  convert B.linearIndependent.comp succComplement.symm succComplement.symm.injective using 1
  funext a
  change oldVertex none a.val - oldVertex none 0 = B (succComplement.symm a)
  rw [h]
  have he : (succComplement.symm a).succ = a.val := congrArg Subtype.val
    (succComplement.apply_symm_apply a)
  rw [he]

private def centralSimplex : Affine.Simplex ℝ V 3 :=
  ⟨oldVertex none, central_affineIndependent⟩

private theorem central_centroid_eq : centralSimplex.centroid = center := by
  rw [centralSimplex.centroid_eq_smul_sum_vsub_vadd 0]
  ext k
  change (((3 : ℝ) + 1)⁻¹ • ∑ a : Fin 4, (oldVertex none a - oldVertex none 0) +
    oldVertex none 0) k = _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, vertex_coordinate,
    Fin.sum_univ_four]
  change _ = (1 / 2 : ℝ)
  fin_cases k <;> norm_num [vertexCoord]

/-- The child opposite index $s$ replaces that vertex by the centroid and
keeps the three vertices of the corresponding original face. -/
def childVertex (s : Fin 4) : Fin 4 → V := Function.update (oldVertex none) s center

private theorem child_affineIndependent (s : Fin 4) : AffineIndependent ℝ (childVertex s) := by
  rw [childVertex, ← central_centroid_eq]
  exact centralSimplex.affineIndependent_points_update_centroid s

private def childBasis (s : Fin 4) : Module.Basis (Fin 3) ℝ V := by
  let p := childVertex s
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ p (0 : Fin 4)).1
    (child_affineIndependent s)
  have h' : LinearIndependent ℝ (fun k : Fin 3 => p k.succ - p 0) :=
    h.comp succComplement succComplement.injective
  exact basisOfLinearIndependentOfCardEqFinrank h' (by simp)

/-- The physical linear part of an affine centroid child. -/
def childLinear (s : Fin 4) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv (childBasis s) (Equiv.refl _))

/-- The image of the reference origin for a centroid child. -/
def childOrigin (s : Fin 4) : V := childVertex s 0

/-- The affine chart maps every reference vertex to its specified physical child vertex. -/
theorem child_vertex (s a : Fin 4) :
    poissonTetrahedronVertex (childLinear s) (childOrigin s) a = childVertex s a := by
  refine Fin.cases ?_ (fun k => ?_) a
  · rw [poissonTetrahedronVertex, refNode_zero, map_zero, zero_add, childOrigin]
  · rw [poissonTetrahedronVertex, refNode_succ]
    change (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv (childBasis s) (Equiv.refl _)
      (EuclideanSpace.single k 1) + childVertex s 0 = _
    rw [← EuclideanSpace.basisFun_toBasis_apply, Module.Basis.equiv_apply]
    change childBasis s k + childVertex s 0 = _
    have hb : childBasis s k = childVertex s k.succ - childVertex s 0 :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ (by simp)) k
    rw [hb, sub_add_cancel]

local notation "w[" x "," b "]" => tetrahedralAffineWeight (oldLinear none) (oldOrigin none) x b
local notation "u[" s "," x "," b "]" => tetrahedralAffineWeight (childLinear s) (childOrigin s) x b

private theorem central_weight_center (a : Fin 4) : w[center,a] = 1 / 4 := by
  rw [central_weight]
  fin_cases a <;> norm_num [cornerDistance, center]

private theorem weight_childVertex (s a b : Fin 4) :
    w[childVertex s a,b] = if a = s then 1 / 4 else if b = a then 1 else 0 := by
  by_cases ha : a = s
  · simp [childVertex, ha, central_weight_center]
  · rw [ite_eq_right ha, childVertex, Function.update_of_ne ha, tetrahedralAffine_weight_vertex]

private theorem weight_before_split (s b : Fin 4) (x : V) :
    w[x,b] = if b = s then u[s,x,s] / 4 else u[s,x,b] + u[s,x,s] / 4 := by
  rw [← tetrahedralAffine_weighted_weight (childLinear s) (oldLinear none)
    (childOrigin s) (oldOrigin none) x b]
  simp only [child_vertex, weight_childVertex]
  by_cases h : b = s
  · subst b
    rw [ite_eq_left rfl, Fintype.sum_eq_single s]
    · simp
      ring
    · intro a ha
      simp [ha, Ne.symm ha]
  · rw [ite_eq_right h, ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    rw [Finset.sum_eq_single b]
    · simp [h]
      ring
    · intro a ha hab
      have has := (Finset.mem_erase.1 ha).1
      simp [has, Ne.symm hab]
    · simp [h]

/-- The child's weight at the new vertex is four times its original
weight. At an unchanged vertex, subtract the weight of the replaced one. -/
theorem child_weight (s a : Fin 4) (x : V) :
    u[s,x,a] = if a = s then 4 * w[x,s] else w[x,a] - w[x,s] := by
  have hs := weight_before_split s s x
  rw [ite_eq_left rfl] at hs
  have h := weight_before_split s a x
  by_cases he : a = s
  · subst a
    rw [ite_eq_left rfl]
    linarith
  · rw [ite_eq_right he] at h ⊢
    linarith

end
end ElmanSilvesterWathen.Chapter03.FiveTetrahedralCube.CentroidSplit
