/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BrickMeshGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section03

/-!
# Elman, Silvester and Wathen, Chapter 1: Physical tensor interpolation on matched brick faces

This module accompanies Chapter 1 of [elman2014finite]. The univariate grid data shared by all
tensor elements of a brick mesh.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Nodes" k => (Fin 3 → Fin (k + 1))

/-- The univariate grid data shared by all tensor elements of a brick mesh. -/
structure PoissonBrickNodalFamily (k : ℕ) where
  axis : Fin (k + 1) → ℝ
  axis_injective : Function.Injective axis
  axis_mem : ∀ a, axis a ∈ Icc (-1 : ℝ) 1
  endpoint : Bool → Fin (k + 1)
  axis_endpoint : ∀ b, axis (endpoint b) = poissonBrickEndpoint b
  reflect : Equiv.Perm (Fin (k + 1))
  axis_reflect : ∀ a, axis (reflect a) = -axis a

/-- The endpoint grid defines the trilinear brick element. -/
def poissonQ1BrickFamily : PoissonBrickNodalFamily 1 where
  axis := q1Axis
  axis_injective := q1Axis_injective
  axis_mem i := by fin_cases i <;> norm_num [q1Axis]
  endpoint b := if b then 1 else 0
  axis_endpoint b := by cases b <;> rfl
  reflect := Fin.revPerm
  axis_reflect i := by fin_cases i <;> norm_num [q1Axis, Fin.revPerm]

/-- The endpoint and midpoint grid defines the triquadratic brick element. -/
def poissonQ2BrickFamily : PoissonBrickNodalFamily 2 where
  axis := q2Axis
  axis_injective := q2Axis_injective
  axis_mem i := by fin_cases i <;> norm_num [q2Axis]
  endpoint b := if b then 2 else 0
  axis_endpoint b := by cases b <;> rfl
  reflect := Fin.revPerm
  axis_reflect i := by fin_cases i <;> norm_num [q2Axis, Fin.revPerm]

namespace PoissonBrickNodalFamily

variable {k : ℕ} (F : PoissonBrickNodalFamily k)

/-- The physical grid node with specified endpoint and midpoint indices. -/
def node (T : V ≃L[ℝ] V) (c : V) (a : Nodes k) : V :=
  T (poissonReferenceBrickTensorNode F.axis a) + c

/-- The physical tensor nodal shape under the brick chart. -/
def shape (T : V ≃L[ℝ] V) (c : V) (a : Nodes k) (x : V) : ℝ :=
  TensorLagrange.shape F.axis a (poissonBrickCoords T c x)

/-- Every mapped grid node belongs to the closed physical brick. -/
theorem node_mem_closure (T : V ≃L[ℝ] V) (c : V) (a : Nodes k) :
    F.node T c a ∈ closure (poissonAffineBrick T c : Set V) := by
  apply (mem_poissonAffineBrick_closure T c _).2
  rw [node, poissonBrickCoords_apply_map]
  exact fun j => F.axis_mem (a j)

/-- The mapped tensor shapes retain the Kronecker delta values at each physical node. -/
theorem isNodal (T : V ≃L[ℝ] V) (c : V) : IsNodalBasis (F.node T c) (F.shape T c) := by
  have h := TensorLagrange.isNodalBasis (ι := Fin 3) F.axis_injective
  constructor
  · intro a
    simpa only [shape, node, poissonBrickCoords_apply_map, poissonReferenceBrickTensorNode,
      WithLp.ofLp_toLp] using h.eval_self a
  · intro a b hab
    simpa only [shape, node, poissonBrickCoords_apply_map, poissonReferenceBrickTensorNode,
      WithLp.ofLp_toLp] using h.eval_of_ne a b hab

private theorem node_mem_face (T : V ≃L[ℝ] V) (c : V) (side : Fin 3 → Option Bool)
    (a : Nodes k) (ha : ∀ i b, (side i).map F.endpoint = some b → a i = b) :
    F.node T c a ∈ poissonBrickFace T c side := by
  refine ⟨F.node_mem_closure T c a, fun i b hi => ?_⟩
  rw [node, poissonBrickCoords_apply_map, poissonReferenceBrickTensorNode, WithLp.ofLp_toLp]
  have h := ha i (F.endpoint b) (by simp [hi])
  change F.axis (a i) = poissonBrickEndpoint b
  rw [h, F.axis_endpoint]

private theorem eval_coords_at_face {T : V ≃L[ℝ] V} {c : V} {side : Fin 3 → Option Bool}
    {x : V} (hx : x ∈ poissonBrickFace T c side) :
    ∀ i b, (side i).map F.endpoint = some b → poissonBrickCoords T c x i = F.axis b := by
  intro i b hb
  cases hi : side i with
  | none => simp [hi] at hb
  | some d =>
    simp only [hi, Option.map_some, Option.some.injEq] at hb
    rw [← hb, F.axis_endpoint]
    exact hx.2 i d hi

/-- The two physical tensor interpolants agree along a matched brick face. -/
theorem interpolate_eqOn_face (T S : V ≃L[ℝ] V) (c d : V)
    (side : Fin 3 → Option Bool) (σ : Equiv.Perm (Fin 3)) (rev : Fin 3 → Bool)
    (hm : ∀ x ∈ poissonBrickFace T c side,
      poissonBrickCoords S d x =
        TensorLagrange.signedReindex σ rev (poissonBrickCoords T c x)) (u : V → ℝ) :
    EqOn (poissonBrickTensorInterpolate T c F.axis u)
      (poissonBrickTensorInterpolate S d F.axis u) (poissonBrickFace T c side) := by
  let f (v : Fin 3 → ℝ) := u (T (WithLp.toLp 2 v) + c)
  let g (v : Fin 3 → ℝ) := u (S (WithLp.toLp 2 v) + d)
  intro x hx
  change nodalInterp (TensorLagrange.node F.axis) (TensorLagrange.shape F.axis) f
      (poissonBrickCoords T c x) =
    nodalInterp (TensorLagrange.node F.axis) (TensorLagrange.shape F.axis) g
      (poissonBrickCoords S d x)
  rw [hm x hx]
  refine TensorLagrange.nodalInterp_eq_of_signedReindex_on_face F.axis F.reflect
    F.axis_reflect σ rev (fun i => (side i).map F.endpoint) (fun a ha => ?_)
    (F.eval_coords_at_face hx)
  have hz := F.node_mem_face T c side a ha
  have he := hm (F.node T c a) hz
  rw [node, poissonBrickCoords_apply_map, poissonReferenceBrickTensorNode,
    WithLp.ofLp_toLp, ← TensorLagrange.node_signedNodeReindex F.axis F.reflect F.axis_reflect]
    at he
  change u (F.node T c a) = u (S (WithLp.toLp 2 (TensorLagrange.node F.axis
    (TensorLagrange.signedNodeReindex F.reflect σ rev a))) + d)
  rw [← he]
  change u (F.node T c a) = u (S (S.symm (F.node T c a - d)) + d)
  rw [ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]

/-- A physical brick interpolant vanishes on a face when its nodal data vanish there. -/
theorem interpolate_zero_on_face (T : V ≃L[ℝ] V) (c : V) (side : Fin 3 → Option Bool)
    {u : V → ℝ} (hu : EqOn u 0 (poissonBrickFace T c side)) :
    EqOn (poissonBrickTensorInterpolate T c F.axis u) 0 (poissonBrickFace T c side) := by
  classical
  intro x hx
  simp only [poissonBrickTensorInterpolate, nodalInterp_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : ∀ i b, (side i).map F.endpoint = some b → a i = b
  · have he : u (F.node T c a) = 0 := hu (F.node_mem_face T c side a ha)
    change TensorLagrange.shape F.axis a (poissonBrickCoords T c x) • u (F.node T c a) = 0
    rw [he, smul_zero]
  · push Not at ha
    obtain ⟨i, b, hb, hne⟩ := ha
    change TensorLagrange.shape F.axis a (poissonBrickCoords T c x) • _ = 0
    rw [TensorLagrange.shape_eq_zero_of_off_coordinate F.axis a hne
      (F.eval_coords_at_face hx i b hb), zero_smul]

end PoissonBrickNodalFamily

end
end ElmanSilvesterWathen.Chapter01
