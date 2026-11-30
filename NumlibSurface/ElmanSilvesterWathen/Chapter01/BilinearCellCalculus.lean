/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.MappedQuadrilateralStiffness

/-!
# Elman, Silvester and Wathen, Chapter 1: Interpolation and the second derivative on bilinear quadrilaterals

This module accompanies Chapter 1 of [elman2014finite]. The bilinear geometry map is smooth on the
ambient plane.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation ContinuousLinearMap EuclideanSpace Set TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 2

/-- The bilinear geometry map is smooth on the ambient plane. -/
theorem quadrilateralElementMap_contDiff_order (v : Fin 4 → V) (n : ℕ∞ω) :
    ContDiff ℝ n (quadrilateralElementMap v) := by
  unfold quadrilateralElementMap quadrilateralMap
  apply ContDiff.sum
  intro i _
  have hφ : ContDiff ℝ n (fun x : V => quadrilateralShape i x.ofLp) := by
    simp only [quadrilateralShape, TensorLagrange.shape, Fin.prod_univ_two]
    exact ((Polynomial.contDiff_eval _ _).comp (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff).mul
      ((Polynomial.contDiff_eval _ _).comp (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff)
  exact hφ.smul contDiff_const

/-- The mapped Q₁ nodal interpolant evaluates the reference tensor interpolant
in inverse quadrilateral coordinates. -/
def bilinearQ1Interpolate {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
    (u : V → ℝ) : V → ℝ :=
  poissonReferenceTensor q1Axis (u ∘ quadrilateralElementMap v) ∘ quadrilateralReferenceCoords hv

/-- On the reference square the physical Q₁ interpolant pulls back to its tensor interpolant. -/
theorem bilinearQ1Interpolate_pullback {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
    (u : V → ℝ) :
    EqOn (bilinearQ1Interpolate hv u ∘ quadrilateralElementMap v)
      (poissonReferenceTensor q1Axis (u ∘ quadrilateralElementMap v))
      quadrilateralReferenceCell := by
  intro x hx
  simp only [bilinearQ1Interpolate, Function.comp_apply,
    quadrilateralReferenceCoords_leftInvOn hv hx]

/-- The reference nodal polynomial is smooth for any vertex values. -/
theorem referenceQ1_contDiff (u : V → ℝ) (n : ℕ) :
    ContDiff ℝ n (poissonReferenceTensor q1Axis u) := by
  unfold poissonReferenceTensor nodalInterp
  exact ContDiff.sum fun b _ => (referenceTensorShape_contDiff q1Axis b n).smul contDiff_const

/-- Reference tensor Q₁ is the bilinear map of its four cyclic vertex values. -/
theorem poissonReferenceQ1_eq_quadMap (u : V → ℝ) (x : V) :
    poissonReferenceTensor q1Axis u x =
      quadrilateralMap (u ∘ quadrilateralReferenceVertex) (fun i => x i) := by
  let e := Equiv.ofBijective quadrilateralVertexIndex (by decide)
  simpa only [poissonReferenceTensor, Approximation.nodalInterp_apply, quadrilateralMap,
    quadrilateralShape, Function.comp_apply, quadrilateralReferenceVertex,
    poissonReferenceTensorNode, TensorLagrange.node, e, Equiv.ofBijective_apply] using
    (e.sum_comp (fun i => TensorLagrange.shape q1Axis i (fun j => x j) •
      u (poissonReferenceTensorNode q1Axis i))).symm

private theorem elementMap_referenceVertex (v : Fin 4 → V) (i : Fin 4) :
    quadrilateralElementMap v (quadrilateralReferenceVertex i) = v i := by
  have he : affineEdgePoint (quadrilateralReferenceVertex i)
      (quadrilateralReferenceVertex (i + 1)) (-1) = quadrilateralReferenceVertex i := by
    simp [affineEdgePoint]
  rw [← he, quadrilateralElementMap_affineEdgePoint]
  simp [affineEdgePoint]

private theorem quadrilateralShape_sum_one (x : V) :
    ∑ i : Fin 4, quadrilateralShape i x.ofLp = 1 := by
  have hx : (x.ofLp : Fin 2 → ℝ) = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  simp [Fin.sum_univ_four, equation_1_26]
  ring

/-- A physical affine function pulls back to a Q₁ function for every bilinear map. -/
theorem referenceQ1_reproduces_bilinear_affine (v : Fin 4 → V) (L : V →L[ℝ] ℝ) (c : ℝ) :
    poissonReferenceTensor q1Axis ((fun y => L y + c) ∘ quadrilateralElementMap v) =
      (fun y => L y + c) ∘ quadrilateralElementMap v := by
  funext x
  have hd : (((fun y => L y + c) ∘ quadrilateralElementMap v) ∘ quadrilateralReferenceVertex) =
      fun i => L (v i) + c := by
    funext i
    simp only [Function.comp_apply, elementMap_referenceVertex]
  rw [poissonReferenceQ1_eq_quadMap, hd]
  change quadrilateralMap (fun i => L (v i) + c) x.ofLp = L (quadrilateralElementMap v x) + c
  simp only [quadrilateralElementMap, quadrilateralMap, map_sum, map_smul]
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [quadrilateralShape_sum_one, one_mul]

/-- The physical Q₁ interpolant reproduces affine functions on the closed cell. -/
theorem bilinearQ1Interpolate_reproduces_affine {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (L : V →L[ℝ] ℝ) (c : ℝ) :
    EqOn (bilinearQ1Interpolate hv (fun y => L y + c)) (fun y => L y + c)
      (quadrilateralCell v) := by
  intro y hy
  simp only [bilinearQ1Interpolate, referenceQ1_reproduces_bilinear_affine, Function.comp_apply,
    quadrilateralReferenceCoords_rightInvOn hv hy]

/-- Reference Q₁ interpolation is linear in its nodal data. -/
theorem referenceQ1_sub (u w : V → ℝ) :
    poissonReferenceTensor q1Axis (u - w) =
      poissonReferenceTensor q1Axis u - poissonReferenceTensor q1Axis w := by
  funext x
  simp only [poissonReferenceTensor, nodalInterp_apply, Pi.sub_apply, smul_sub,
    Finset.sum_sub_distrib]

/-- On each closed cell the assembled mapped Q₁ interpolant is the local mapped interpolant. -/
theorem PoissonConvexQuadrilateralMesh.q1Interpolate_eqOn_bilinear
    {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
    (i : I) (u : V → ℝ) :
    EqOn (M.q1Assembly.interpolate u) (bilinearQ1Interpolate (M.strictConvex i) u)
      (quadrilateralCell (M.vertex i)) := by
  let G := PoissonRectangleNodalGrid.evenlySpaced (k := 1) (by decide)
  have hG : G.axis = q1Axis := PoissonRectangleNodalGrid.evenlySpaced_one_axis
  intro x hx
  have he := M.referenceInterpolate_on_cell G
    (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide)) i u hx
  change M.q1Assembly.interpolate u x = _ at he
  simpa only [PoissonConvexQuadrilateralMesh.referenceInterpolate, hG, bilinearQ1Interpolate]
    using he

end

end ElmanSilvesterWathen.Chapter01
