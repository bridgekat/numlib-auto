/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1PressureRows

/-!
# Elman, Silvester and Wathen, Chapter 3: Divergence rows of the triangular Taylor–Hood edge test

This module accompanies Chapter 3 of [elman2014finite]. The physical barycentric function of a
vertex on the affine triangle.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01
open EuclideanSpace Matrix MeasureTheory MvPolynomial Set
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A])

/-- The physical barycentric function of a vertex on the affine triangle. -/
def stokesTriangleBarycentric (j : Fin 3) : V → ℝ :=
  triangleMappedPolynomial A B C h (bary j)

/-- The physical linear part of one inverse reference coordinate. -/
def stokesTriangleReferenceCoordinate (j : Fin 2) : V →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (triangleEquiv A B C h).symm.toContinuousLinearMap

private theorem stokesTriangleBarycentric_eval (j : Fin 3) (x : V) :
    stokesTriangleBarycentric A B C h j x =
      (![1 - stokesTriangleReferenceCoordinate A B C h 0 (x - A) -
          stokesTriangleReferenceCoordinate A B C h 1 (x - A),
        stokesTriangleReferenceCoordinate A B C h 0 (x - A),
        stokesTriangleReferenceCoordinate A B C h 1 (x - A)] : Fin 3 → ℝ) j := by
  let y := (triangleEquiv A B C h).symm (x - A)
  change evalBasis (basisFun (Fin 2) ℝ).toBasis (bary j) y =
    (![1 - y 0 - y 1, y 0, y 1] : Fin 3 → ℝ) j
  have hsum : ∑ k, (![1 - y 0 - y 1, y 0, y 1] : Fin 3 → ℝ) k = 1 := by
    simp [Fin.sum_univ_three]
    ring
  have hy : (basisFun (Fin 2) ℝ).toBasis.equivFun y = fun i => y i := by
    funext i
    change (basisFun (Fin 2) ℝ).repr y i = y i
    exact basisFun_repr (Fin 2) ℝ y i
  rw [evalBasis, hy]
  have hp : point (![1 - y 0 - y 1, y 0, y 1] : Fin 3 → ℝ) = fun i => y i := by
    funext i
    fin_cases i <;> rfl
  rw [← hp]
  exact eval_bary_point hsum j

private theorem stokesTriangleBarycentric_continuous (j : Fin 3) :
    Continuous (stokesTriangleBarycentric A B C h j) := by
  let L₀ := stokesTriangleReferenceCoordinate A B C h 0
  let L₁ := stokesTriangleReferenceCoordinate A B C h 1
  have he : stokesTriangleBarycentric A B C h j =
      fun x => (![1 - L₀ (x - A) - L₁ (x - A), L₀ (x - A), L₁ (x - A)] : Fin 3 → ℝ) j :=
    funext (stokesTriangleBarycentric_eval A B C h j)
  rw [he]
  have h₀ : Continuous (fun x : V => L₀ (x - A)) :=
    L₀.continuous.comp (continuous_id.sub continuous_const)
  have h₁ : Continuous (fun x : V => L₁ (x - A)) :=
    L₁.continuous.comp (continuous_id.sub continuous_const)
  fin_cases j
  · exact (continuous_const.sub h₀).sub h₁
  · exact h₀
  · exact h₁

private theorem stokesTriangleBarycentric_hasFDerivAt (j : Fin 2) (x : V) :
    HasFDerivAt (stokesTriangleBarycentric A B C h j.succ)
      (stokesTriangleReferenceCoordinate A B C h j) x := by
  have he : stokesTriangleBarycentric A B C h j.succ =
      fun y => stokesTriangleReferenceCoordinate A B C h j (y - A) := by
    funext y
    rw [stokesTriangleBarycentric_eval]
    fin_cases j <;> rfl
  rw [he]
  have hmap := (stokesTriangleReferenceCoordinate A B C h j).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const A)
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hmap

/-- The quadratic midpoint velocity shape on the side joining the
second and third vertices of the triangle. -/
def stokesTriangleEdgeMidpointShape (x : V) : ℝ :=
  4 * (stokesTriangleBarycentric A B C h 1 x * stokesTriangleBarycentric A B C h 2 x)

private theorem stokesTriangleEdgeMidpointShape_partial (x : V) (i : Fin 2) :
    fderiv ℝ (stokesTriangleEdgeMidpointShape A B C h) x (EuclideanSpace.single i 1) =
      4 * (stokesTriangleReferenceCoordinate A B C h 0 (EuclideanSpace.single i 1) *
        stokesTriangleBarycentric A B C h 2 x +
        stokesTriangleReferenceCoordinate A B C h 1 (EuclideanSpace.single i 1) *
          stokesTriangleBarycentric A B C h 1 x) := by
  have h₀ : HasFDerivAt (stokesTriangleBarycentric A B C h 1)
      (stokesTriangleReferenceCoordinate A B C h 0) x :=
    stokesTriangleBarycentric_hasFDerivAt A B C h 0 x
  have h₁ : HasFDerivAt (stokesTriangleBarycentric A B C h 2)
      (stokesTriangleReferenceCoordinate A B C h 1) x :=
    stokesTriangleBarycentric_hasFDerivAt A B C h 1 x
  have hf := (h₀.mul h₁).const_mul (4 : ℝ)
  have hf' := congrArg (fun f : V →L[ℝ] ℝ => f (EuclideanSpace.single i 1)) hf.fderiv
  change fderiv ℝ (stokesTriangleEdgeMidpointShape A B C h) x _ = _ at hf'
  rw [hf']
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The contribution of a triangle to the pressure-divergence transpose
row of its side-midpoint velocity shape. -/
def stokesTriangleP2P1EdgeCellRow (i : Fin 2) (j : Fin 3) : ℝ :=
  -(∫ x in openTriangle A B C, stokesTriangleBarycentric A B C h j x *
    fderiv ℝ (stokesTriangleEdgeMidpointShape A B C h) x (EuclideanSpace.single i 1))

set_option maxHeartbeats 2600000 in
-- The two barycentric products are integrated over the actual affine triangle.
/-- Each cell contribution in (3.97) and (3.98) is a weighted sum of two
physical linear-element mass entries. -/
theorem stokesTriangleP2P1EdgeCellRow_eq (i : Fin 2) (j : Fin 3) :
    stokesTriangleP2P1EdgeCellRow A B C h i j =
      -(4 * (stokesTriangleReferenceCoordinate A B C h 0 (EuclideanSpace.single i 1) *
          triangleP1Mass A B C h j 2 +
        stokesTriangleReferenceCoordinate A B C h 1 (EuclideanSpace.single i 1) *
          triangleP1Mass A B C h j 1)) := by
  let L₀ := stokesTriangleReferenceCoordinate A B C h 0 (EuclideanSpace.single i 1)
  let L₁ := stokesTriangleReferenceCoordinate A B C h 1 (EuclideanSpace.single i 1)
  let f (k : Fin 3) (x : V) :=
    stokesTriangleBarycentric A B C h j x * stokesTriangleBarycentric A B C h k x
  have hf (k : Fin 3) : Continuous (f k) :=
    (stokesTriangleBarycentric_continuous A B C h j).mul
      (stokesTriangleBarycentric_continuous A B C h k)
  have hB : Bornology.IsBounded (openTriangle A B C) := isBounded_openTriangle A B C
  have hI (k : Fin 3) : IntegrableOn (f k) (openTriangle A B C) :=
    ((hf k).continuousOn.integrableOn_compact hB.isCompact_closure).mono_set subset_closure
  have hrow (x : V) : stokesTriangleBarycentric A B C h j x *
      fderiv ℝ (stokesTriangleEdgeMidpointShape A B C h) x (EuclideanSpace.single i 1) =
      4 * (L₀ * f 2 x + L₁ * f 1 x) := by
    rw [stokesTriangleEdgeMidpointShape_partial]
    dsimp only [L₀, L₁, f]
    ring
  unfold stokesTriangleP2P1EdgeCellRow
  simp_rw [hrow]
  rw [integral_const_mul, integral_add ((hI 2).const_mul L₀) ((hI 1).const_mul L₁),
    integral_const_mul, integral_const_mul]
  rfl

section SplitRectangle

private theorem axesTriangle_independent (A B C : V) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hB₀ : B 0 - A 0 = a) (hB₁ : B 1 - A 1 = 0)
    (hC₀ : C 0 - A 0 = 0) (hC₁ : C 1 - A 1 = b) :
    LinearIndependent ℝ ![B - A, C - A] := by
  apply LinearIndependent.pair_iff.mpr
  intro x y h
  have h₀ := congrArg (fun z : V => z 0) h
  have h₁ := congrArg (fun z : V => z 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    hB₀, hB₁, hC₀, hC₁, mul_zero, zero_add, add_zero, PiLp.zero_apply] at h₀ h₁
  exact ⟨(mul_eq_zero.mp h₀).resolve_right ha, (mul_eq_zero.mp h₁).resolve_right hb⟩

private theorem axesTriangle_referenceCoordinates (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A])
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hB₀ : B 0 - A 0 = a) (hB₁ : B 1 - A 1 = 0)
    (hC₀ : C 0 - A 0 = 0) (hC₁ : C 1 - A 1 = b) (z : V) :
    stokesTriangleReferenceCoordinate A B C h 0 z = z 0 / a ∧
      stokesTriangleReferenceCoordinate A B C h 1 z = z 1 / b := by
  let y := (triangleEquiv A B C h).symm z
  have hy : triangleEquiv A B C h y = z := (triangleEquiv A B C h).apply_symm_apply z
  rw [triangleEquiv_apply] at hy
  have h₀ := congrArg (fun w : V => w 0) hy
  have h₁ := congrArg (fun w : V => w 1) hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    hB₀, hB₁, hC₀, hC₁, mul_zero, zero_add, add_zero] at h₀ h₁
  change y 0 = z 0 / a ∧ y 1 = z 1 / b
  exact ⟨(eq_div_iff ha).2 h₀, (eq_div_iff hb).2 h₁⟩

private theorem axesTriangle_edgeRow (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A])
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hB₀ : B 0 - A 0 = a) (hB₁ : B 1 - A 1 = 0)
    (hC₀ : C 0 - A 0 = 0) (hC₁ : C 1 - A 1 = b) (i : Fin 2) (j : Fin 3) :
    stokesTriangleP2P1EdgeCellRow A B C h i j =
      -(|a * b| / 6) *
        ((EuclideanSpace.single i (1 : ℝ) 0 / a) * (if j = 2 then 2 else 1) +
          (EuclideanSpace.single i (1 : ℝ) 1 / b) * (if j = 1 then 2 else 1)) := by
  obtain ⟨h₀, h₁⟩ := axesTriangle_referenceCoordinates A B C h ha hb hB₀ hB₁ hC₀ hC₁
    (EuclideanSpace.single i 1)
  rw [stokesTriangleP2P1EdgeCellRow_eq, h₀, h₁, triangleP1Mass_apply, triangleP1Mass_apply,
    triangleJacobian_det, hB₀, hB₁, hC₀, hC₁, zero_mul, sub_zero]
  ring

private theorem rectangleLowerTriangle_axes (T : PoissonRectangle) :
    T.vertex 1 0 - T.vertex 0 0 = T.width ∧ T.vertex 1 1 - T.vertex 0 1 = 0 ∧
      T.vertex 3 0 - T.vertex 0 0 = 0 ∧ T.vertex 3 1 - T.vertex 0 1 = T.height := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [PoissonRectangle.vertex_coordinate, quadrilateralVertexIndex, q1Axis]

private theorem rectangleUpperTriangle_axes (T : PoissonRectangle) :
    T.vertex 3 0 - T.vertex 2 0 = -T.width ∧ T.vertex 3 1 - T.vertex 2 1 = 0 ∧
      T.vertex 1 0 - T.vertex 2 0 = 0 ∧ T.vertex 1 1 - T.vertex 2 1 = -T.height := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [PoissonRectangle.vertex_coordinate, quadrilateralVertexIndex, q1Axis] <;> ring

private theorem rectangleLowerTriangle_independent (T : PoissonRectangle) :
    LinearIndependent ℝ ![T.vertex 1 - T.vertex 0, T.vertex 3 - T.vertex 0] := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := rectangleLowerTriangle_axes T
  exact axesTriangle_independent _ _ _ T.width_pos.ne' T.height_pos.ne' h₀ h₁ h₂ h₃

private theorem rectangleUpperTriangle_independent (T : PoissonRectangle) :
    LinearIndependent ℝ ![T.vertex 3 - T.vertex 2, T.vertex 1 - T.vertex 2] := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := rectangleUpperTriangle_axes T
  exact axesTriangle_independent _ _ _ (neg_ne_zero.mpr T.width_pos.ne')
    (neg_ne_zero.mpr T.height_pos.ne') h₀ h₁ h₂ h₃

/-- The pair of assembled pressure rows on the two triangles in Figure 3.16.
The common side joins the lower-right and upper-left vertices. -/
def stokesRectangleTriangularP2P1PressureRows (T : PoissonRectangle) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  let lower := stokesTriangleP2P1EdgeCellRow (T.vertex 0) (T.vertex 1) (T.vertex 3)
    (rectangleLowerTriangle_independent T)
  let upper := stokesTriangleP2P1EdgeCellRow (T.vertex 2) (T.vertex 3) (T.vertex 1)
    (rectangleUpperTriangle_independent T)
  Matrix.of fun i => ![lower i 0, lower i 1 + upper i 2, upper i 0, lower i 2 + upper i 1]

set_option maxHeartbeats 3200000 in
-- The two physical mass matrices carry opposite coordinate signs on the shared side.
/-- **Equation (3.99)** of [elman2014finite]. The two physical midpoint
divergence tests give the printed pressure rows on the split rectangle. -/
theorem stokesRectangleTriangularP2P1PressureRows_eq (T : PoissonRectangle) :
    stokesRectangleTriangularP2P1PressureRows T =
      !![-T.height / 6, T.height / 6, T.height / 6, -T.height / 6;
         -T.width / 6, -T.width / 6, T.width / 6, T.width / 6] := by
  obtain ⟨hL₀, hL₁, hL₂, hL₃⟩ := rectangleLowerTriangle_axes T
  obtain ⟨hU₀, hU₁, hU₂, hU₃⟩ := rectangleUpperTriangle_axes T
  have hL := axesTriangle_edgeRow _ _ _ (rectangleLowerTriangle_independent T)
    T.width_pos.ne' T.height_pos.ne' hL₀ hL₁ hL₂ hL₃
  have hU := axesTriangle_edgeRow _ _ _ (rectangleUpperTriangle_independent T)
    (neg_ne_zero.mpr T.width_pos.ne') (neg_ne_zero.mpr T.height_pos.ne') hU₀ hU₁ hU₂ hU₃
  ext i j
  simp only [stokesRectangleTriangularP2P1PressureRows, Matrix.of_apply, hL, hU]
  fin_cases i <;> fin_cases j <;>
    norm_num [PiLp.single_apply, abs_mul, abs_of_pos T.width_pos,
      abs_of_pos T.height_pos, abs_neg] <;>
    field_simp [T.width_pos.ne', T.height_pos.ne'] <;> ring

/-- On the split rectangular patch the two off-edge vertex pressures
agree, and the two pressures at the common-side endpoints agree. -/
theorem stokesRectangleTriangularP2P1PressureRows_kernel (T : PoissonRectangle) (p : Fin 4 → ℝ) :
    stokesRectangleTriangularP2P1PressureRows T *ᵥ p = 0 ↔
      p 0 = p 2 ∧ p 1 = p 3 := by
  have hscale : stokesRectangleTriangularP2P1PressureRows T =
      (3 / 4 : ℝ) • q2q1CenterPressureRows T.width T.height := by
    rw [stokesRectangleTriangularP2P1PressureRows_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [q2q1CenterPressureRows] <;> ring
  rw [hscale, smul_mulVec, smul_eq_zero_iff_right (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  exact q2q1CenterPressureRows_mulVec_eq_zero_iff T.width_pos T.height_pos p


end SplitRectangle

end
end ElmanSilvesterWathen.Chapter03
