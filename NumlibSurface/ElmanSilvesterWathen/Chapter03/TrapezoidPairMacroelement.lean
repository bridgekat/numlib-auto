/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearDistortion
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSimpsonQuadrature
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralMacroelementSimilarity

/-! # An enclosed two-cell trapezoid macroelement for Lemma 3.7

The charts retain a determinant margin throughout the closed slope interval.
The vertical midpoint row first identifies the two pressures on the common side.
Vertical center rows identify the two pressures on each outer vertical side.
The horizontal center rows then identify all three side values.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Matrix MeasureTheory MvPolynomial Set
  TopologicalSpace
open scoped Gradient InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3
local notation "L" => OrthogonalPolynomial.legendreMeasure

private def pt (x y : ℝ) : V := WithLp.toLp 2 ![x,y]

private def leftX (e : Fin 2) : ℝ := if e = 0 then -1 else 0

private def refX (e : Fin 2) (x : V) : ℝ := leftX e + (1 + x 0) / 2

/-- The two cells occupy the horizontal intervals $[-1,0]$ and $[0,1]$.
They have flat bottom and common affine roof $y=1+t x$. -/
def trapezoidPairVertex (t : ℝ) (e : Fin 2) : Fin 4 → V :=
  ![pt (leftX e) 0, pt (leftX e + 1) 0,
    pt (leftX e + 1) (1 + t * (leftX e + 1)), pt (leftX e) (1 + t * leftX e)]

private theorem point_fst (x y : ℝ) : pt x y 0 = x := rfl

private theorem point_snd (x y : ℝ) : pt x y 1 = y := rfl

/-- Every nonzero slope gives two genuinely nonparallelogram cells. -/
theorem trapezoidPair_not_parallelogram {t : ℝ} (ht : t ≠ 0) (e : Fin 2) :
    trapezoidPairVertex t e 0 + trapezoidPairVertex t e 2 ≠
      trapezoidPairVertex t e 1 + trapezoidPairVertex t e 3 := by
  intro h
  have he := congrArg (fun x : V => x 1) h
  change 0 + (1 + t * (leftX e + 1)) = 0 + (1 + t * leftX e) at he
  exact ht (by linear_combination he)

set_option maxHeartbeats 1200000 in
-- The four cyclic reference shapes give the two explicit chart coordinates.
/-- The bilinear chart on either cell keeps the horizontal coordinate affine
and scales the vertical coordinate by the physical roof height. -/
theorem trapezoidPair_elementMap (t : ℝ) (e : Fin 2) (x : V) :
    quadrilateralElementMap (trapezoidPairVertex t e) x =
      pt (refX e x) ((1 + x 1) * (1 + t * refX e x) / 2) := by
  have hx : (x.ofLp : Fin 2 → ℝ) = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  ext i
  change (∑ k : Fin 4, quadrilateralShape k x.ofLp • trapezoidPairVertex t e k) i = _
  rw [hx, Fin.sum_univ_four]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp [equation_1_26, trapezoidPairVertex, refX, point_fst, point_snd] <;> ring

private theorem refX_abs_le (e : Fin 2) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) : |refX e x| ≤ 1 := by
  have hr := hx 0
  change -1 ≤ x 0 ∧ x 0 ≤ 1 at hr
  rw [abs_le]
  fin_cases e <;> simp [refX, leftX] <;> constructor <;> linarith

private theorem roof_lower {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) {x : V} (hx : x ∈ quadrilateralReferenceCell) :
    1 / 2 ≤ 1 + t * refX e x := by
  have ha : |t| ≤ 1 / 2 := abs_le.mpr ht
  have h := mul_le_mul ha (refX_abs_le e hx) (abs_nonneg _) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← abs_mul, mul_one] at h
  linarith [(abs_le.mp h).1]

private def trapezoidJac (t : ℝ) (e : Fin 2) (x : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), t * (1 + x 1) / 4;
      0, (1 + t * refX e x) / 2]

set_option maxHeartbeats 1400000 in
-- Identify each column using the derivative of the corresponding physical coordinate.
/-- The source Jacobian is upper triangular for each of the two reference charts. -/
theorem trapezoidPair_jacobian (t : ℝ) (e : Fin 2) (x : V) :
    quadrilateralJacobian (trapezoidPairVertex t e) x = trapezoidJac t e x := by
  let X : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hx : HasFDerivAt (refX e) ((1 / 2 : ℝ) • X) x := by
    convert ((((X.hasFDerivAt (x := x)).const_add 1).const_mul (1 / 2 : ℝ)).const_add
      (leftX e)) using 1
    funext z
    change _ = leftX e + (1 / 2 : ℝ) * (1 + X z)
    change leftX e + (1 + X z) / 2 = _
    ring
  have hy := (((Y.hasFDerivAt (x := x)).const_add 1).mul
      ((hx.const_mul t).const_add 1)).const_mul (1 / 2 : ℝ)
  have hmap (j : Fin 2) :=
    ((EuclideanSpace.proj j : V →L[ℝ] ℝ).hasFDerivAt (x :=
      quadrilateralElementMap (trapezoidPairVertex t e) x)).comp x
      (quadrilateralElementJacobian (trapezoidPairVertex t e) x)
  have hcoord (j : Fin 2) : (fun z => (quadrilateralElementMap (trapezoidPairVertex t e) z) j) =
      fun z => pt (refX e z) ((1 + z 1) * (1 + t * refX e z) / 2) j := by
    funext z
    rw [trapezoidPair_elementMap]
  have hright : (fun z => (1 / 2 : ℝ) * ((1 + Y z) * (1 + t * refX e z))) =
      fun z => (1 + z 1) * (1 + t * refX e z) / 2 := by
    funext z
    change (1 / 2 : ℝ) * ((1 + z 1) * (1 + t * refX e z)) = _
    ring
  have hd := hy.fderiv
  change fderiv ℝ (fun z => (1 / 2 : ℝ) * ((1 + Y z) * (1 + t * refX e z))) x = _ at hd
  have h0 := (hmap 0).fderiv
  have h1 := (hmap 1).fderiv
  change fderiv ℝ (fun z => quadrilateralElementMap (trapezoidPairVertex t e) z 0) x = _ at h0
  change fderiv ℝ (fun z => quadrilateralElementMap (trapezoidPairVertex t e) z 1) x = _ at h1
  rw [hcoord, show (fun z => pt (refX e z) ((1 + z 1) * (1 + t * refX e z) / 2) 0) =
      refX e from rfl, hx.fderiv] at h0
  rw [hcoord, show (fun z => pt (refX e z) ((1 + z 1) * (1 + t * refX e z) / 2) 1) =
      (fun z => (1 + z 1) * (1 + t * refX e z) / 2) from rfl, ← hright, hd] at h1
  ext i j
  have he0 := congrArg (fun A : V →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) h0
  have he1 := congrArg (fun A : V →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) h1
  fin_cases i <;> fin_cases j <;>
    simp [X, Y, EuclideanSpace.single, Matrix.toEuclideanLin_apply, trapezoidJac,
      smul_eq_mul] at he0 he1 ⊢ <;> linarith only [he0, he1]

private theorem det_trapezoidJac (t : ℝ) (e : Fin 2) (x : V) :
    (trapezoidJac t e x).det = (1 + t * refX e x) / 4 := by
  simp [trapezoidJac, Matrix.det_fin_two]
  ring

/-- Every retained parameter has a positive determinant margin on the entire
reference cell. -/
theorem trapezoidPair_jacobian_margin {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) {x : V} (hx : x ∈ quadrilateralReferenceCell) :
    1 / 8 ≤ (quadrilateralJacobian (trapezoidPairVertex t e) x).det := by
  rw [trapezoidPair_jacobian, det_trapezoidJac]
  linarith [roof_lower ht e hx]

/-- The whole closed parameter interval retains strictly convex cells in counterclockwise order. -/
theorem trapezoidPair_strictConvex {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (e : Fin 2) :
    IsCyclicStrictConvexQuadrilateral (trapezoidPairVertex t e) := by
  apply (isCyclicStrictConvexQuadrilateral_iff_corner_det_sign _).mpr
  exact Or.inl fun j => (by norm_num : (0 : ℝ) < 1 / 8).trans_le
    (trapezoidPair_jacobian_margin ht e (quadrilateralReferenceVertex_mem_cell j))

private theorem edge_norm_le {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) (i : Fin 4) :
    ‖trapezoidPairVertex t e (i + 1) - trapezoidPairVertex t e i‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hs : t ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
  have hlo := ht.1
  have hhi := ht.2
  change -(1 / 2 : ℝ) ≤ t at hlo
  change t ≤ (1 / 2 : ℝ) at hhi
  fin_cases e <;> fin_cases i <;>
    simp [trapezoidPairVertex, leftX, PiLp.sub_apply, point_fst, point_snd] <;>
    nlinarith only [hs, hlo, hhi]

/-- A uniform lower bound on the sine of the physical angle at every corner.
Both acute and obtuse angles stay away from degeneracy. -/
theorem trapezoidPair_angle_margin {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) (i : Fin 4) :
    1 / 8 ≤ Real.sin (EuclideanGeometry.angle (trapezoidPairVertex t e (i + 1))
      (trapezoidPairVertex t e i) (trapezoidPairVertex t e (i + 3))) := by
  let v := trapezoidPairVertex t e
  let x := v (i + 1) - v i
  let y := v (i + 3) - v i
  have hdet := trapezoidPair_jacobian_margin ht e (quadrilateralReferenceVertex_mem_cell i)
  rw [quadrilateralJacobian_det_at_vertex, triangleJacobian_det] at hdet
  change 1 / 8 ≤ (x 0 * y 1 - x 1 * y 0) / 4 at hdet
  have hcross : |x 0 * y 1 - x 1 * y 0| =
      Real.sin (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) := by
    rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm]
    have h : ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, y⟫_ℝ =
        (x 0 * y 1 - x 1 * y 0) ^ 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      ring
    rw [h, Real.sqrt_sq_eq_abs]
  have hx : ‖x‖ ≤ 2 := edge_norm_le ht e i
  have hy : ‖y‖ ≤ 2 := by
    have he : i + 3 + 1 = i := by fin_cases i <;> decide
    have h := edge_norm_le ht e (i + 3)
    rw [he, norm_sub_rev] at h
    exact h
  change 1 / 8 ≤ Real.sin (InnerProductGeometry.angle x y)
  have hs := InnerProductGeometry.sin_angle_nonneg x y
  have hb : ‖x‖ * ‖y‖ ≤ 2 * 2 := mul_le_mul hx hy (norm_nonneg _) (by norm_num)
  have ha := mul_le_mul_of_nonneg_left hb hs
  rw [← hcross] at ha
  have hc := le_abs_self (x 0 * y 1 - x 1 * y 0)
  linarith

private def simpsonWeight (i : Fin 3) : ℝ := rectangleSimpsonWeight i / 3

private theorem simpson_exact :
    Quadrature.IsExactOnMeasure L simpsonWeight rectangleSimpsonNode 3 := by
  intro p hp
  rw [OrthogonalPolynomial.integral_legendreMeasure,
    Quadrature.integral_eq_simpson_of_natDegree_le (by norm_num)
      (Polynomial.natDegree_le_of_degree_le hp)]
  norm_num [simpsonWeight, rectangleSimpsonWeight, rectangleSimpsonNode, Fin.sum_univ_succ]
  ring

private theorem simpson_nodes (i : Fin 3) : rectangleSimpsonNode i ∈ Icc (-1 : ℝ) 1 := by
  fin_cases i <;> norm_num [rectangleSimpsonNode]

private def q2Factor (k : Fin 3) (r : ℝ) : ℝ :=
  ![(r ^ 2 - r) / 2, 1 - r ^ 2, (r ^ 2 + r) / 2] k

private def q2FactorDiff (k : Fin 3) (r : ℝ) : ℝ :=
  ![r - 1 / 2, -2 * r, r + 1 / 2] k

private theorem lagrange_eval_q2 (k : Fin 3) (r : ℝ) :
    (Lagrange.basis Finset.univ q2Axis k).eval r = q2Factor k r := by
  fin_cases k
  · change (Lagrange.basis Finset.univ q2Axis (0 : Fin 3)).eval r = q2Factor 0 r
    rw [Lagrange.basis, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]
    norm_num [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Lagrange.basisDivisor,
      q2Axis, q2Factor]
    ring
  · change (Lagrange.basis Finset.univ q2Axis (1 : Fin 3)).eval r = q2Factor 1 r
    rw [Lagrange.basis, show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]
    norm_num [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Lagrange.basisDivisor,
      q2Axis, q2Factor]
    ring
  · change (Lagrange.basis Finset.univ q2Axis (2 : Fin 3)).eval r = q2Factor 2 r
    rw [Lagrange.basis, show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
    norm_num [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Lagrange.basisDivisor,
      q2Axis, q2Factor]
    ring

set_option maxHeartbeats 1000000 in
-- Compute the reference derivative once for each Lagrange factor.
private theorem hasFDerivAt_q2Factor (k : Fin 3) (i : Fin 2) (x : V) :
    HasFDerivAt (fun y => q2Factor k (y i))
      (q2FactorDiff k (x i) • (EuclideanSpace.proj i : V →L[ℝ] ℝ)) x := by
  let X : V →L[ℝ] ℝ := EuclideanSpace.proj i
  have hX := X.hasFDerivAt (x := x)
  have hsq := hX.pow 2
  fin_cases k
  · convert (hsq.sub hX).const_mul (1 / 2 : ℝ) using 1
    · funext y
      change (y i ^ 2 - y i) / 2 = (1 / 2 : ℝ) * (X y ^ 2 - X y)
      change (y i ^ 2 - y i) / 2 = (1 / 2 : ℝ) * (y i ^ 2 - y i)
      ring
    · ext y
      simp [q2FactorDiff, X, smul_eq_mul]
      ring
  · convert hsq.const_sub 1 using 1
    · rfl
    · ext y
      simp [q2FactorDiff, X, smul_eq_mul]
  · convert (hsq.add hX).const_mul (1 / 2 : ℝ) using 1
    · funext y
      change (y i ^ 2 + y i) / 2 = (1 / 2 : ℝ) * (y i ^ 2 + y i)
      ring
    · ext y
      simp [q2FactorDiff, X, smul_eq_mul]
      ring

private def q2Grad (k : LV) (x : V) : V :=
  pt (q2FactorDiff (k 0) (x 0) * q2Factor (k 1) (x 1))
    (q2Factor (k 0) (x 0) * q2FactorDiff (k 1) (x 1))

private theorem gradient_q2Polynomial (k : LV) (x : V) :
    gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis
      (quadrilateralTensorPolynomial q2Axis k)) x = q2Grad k x := by
  have hfun : evalBasis (basisFun (Fin 2) ℝ).toBasis (quadrilateralTensorPolynomial q2Axis k) =
      fun x : V => q2Factor (k 0) (x 0) * q2Factor (k 1) (x 1) := by
    funext y
    simp [evalBasis_basisFun, eval_quadrilateralTensorPolynomial, TensorLagrange.shape,
      Fin.prod_univ_two, lagrange_eval_q2]
  rw [hfun]
  ext i
  rw [EuclideanSpace.gradient_apply]
  have hD := ((hasFDerivAt_q2Factor (k 0) 0 x).mul (hasFDerivAt_q2Factor (k 1) 1 x)).fderiv
  change fderiv ℝ (fun y : V => q2Factor (k 0) (y 0) * q2Factor (k 1) (y 1)) x = _ at hD
  rw [hD]
  fin_cases i <;>
    simp [EuclideanSpace.single, q2Grad, point_fst, point_snd, smul_eq_mul, mul_comm]

private def chartWork (t : ℝ) (e : Fin 2) (a : Fin 2) (k : LV) (x : V) : ℝ :=
  if a = 0 then (1 + t * refX e x) / 2 * (q2Grad k x) 0 -
    (t * (1 + x 1) / 4) * (q2Grad k x) 1 else (q2Grad k x) 1 / 2

private theorem recast_chartWork {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) (a : Fin 2) (k : LV) {x : V} (hx : x ∈ quadrilateralReferenceCell) :
    |(quadrilateralJacobian (trapezoidPairVertex t e) x).det| *
      eval x.ofLp (triangleGradientPolynomial
        (quadrilateralJacobian (trapezoidPairVertex t e) x)⁻¹
        (quadrilateralTensorPolynomial q2Axis k) a) = chartWork t e a k x := by
  let A := quadrilateralJacobian (trapezoidPairVertex t e) x
  have hA : 0 < A.det := (by norm_num : (0 : ℝ) < 1 / 8).trans_le
    (trapezoidPair_jacobian_margin ht e hx)
  rw [abs_of_pos hA, eval_triangleGradientPolynomial, gradient_q2Polynomial]
  change A.det * (A⁻¹.toEuclideanLin (q2Grad k x)) a = _
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.toEuclideanLin_smul_apply, PiLp.smul_apply,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  have hAmat : A = trapezoidJac t e x := trapezoidPair_jacobian t e x
  rw [hAmat, Matrix.adjugate_fin_two, Matrix.toEuclideanLin_apply]
  fin_cases a <;> simp [trapezoidJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two, chartWork] <;>
    ring

private theorem divergenceGauss_eq_simpson {t : ℝ}
    (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (e : Fin 2) (a : Fin 2) (k : LV) (i : Fin 4) :
    stokesBilinearQ2Q1DivergenceGauss (trapezoidPairVertex t e) a
      simpsonWeight rectangleSimpsonNode (quadrilateralVertexIndex i) k =
      -(∑ b : Fin 3, ∑ d : Fin 3, simpsonWeight b * simpsonWeight d *
        (quadrilateralShape i ![rectangleSimpsonNode b, rectangleSimpsonNode d] *
          chartWork t e a k (pt (rectangleSimpsonNode b) (rectangleSimpsonNode d)))) := by
  simp only [stokesBilinearQ2Q1DivergenceGauss, Matrix.of_apply, quadrilateralGaussRule_apply,
    eval_quadrilateralTensorPolynomial]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  have hx : pt (rectangleSimpsonNode b) (rectangleSimpsonNode d) ∈ quadrilateralReferenceCell := by
    intro j
    fin_cases j
    · exact simpson_nodes b
    · exact simpson_nodes d
  let x := pt (rectangleSimpsonNode b) (rectangleSimpsonNode d)
  let A := quadrilateralJacobian (trapezoidPairVertex t e) x
  change _ * (|A.det| * (quadrilateralShape i x.ofLp *
    eval x.ofLp (triangleGradientPolynomial A⁻¹ (quadrilateralTensorPolynomial q2Axis k) a))) =
    _ * (quadrilateralShape i x.ofLp * chartWork t e a k x)
  congr 1
  rw [mul_left_comm, recast_chartWork ht e a k hx]

private def localVelocity (e : Fin 2) (seam : Bool) : LV :=
  if seam then (if e = 0 then ![2,1] else ![0,1]) else ![1,1]

private def localRow (t : ℝ) (e : Fin 2) (seam : Bool) (a : Fin 2) : Fin 4 → ℝ :=
  if seam then
    if e = 0 then
      if a = 0 then ![1/18, (5-t)/18, (5+t)/18, 1/18]
      else ![0,1/9,-1/9,0]
    else
      if a = 0 then ![(-5-t)/18, -1/18, -1/18, (-5+t)/18]
      else ![1/9,0,0,-1/9]
  else
    if a = 0 then
      if e = 0 then ![(2-2*t)/9,-2/9,(-2+2*t)/9,2/9]
      else ![2/9,(-2-2*t)/9,-2/9,(2+2*t)/9]
    else ![2/9,2/9,-2/9,-2/9]

set_option maxHeartbeats 6000000 in
-- Evaluate the exact rational quadrature at the nine tensor nodes.
/-- The signed element rows for the center and shared midpoint agree with
their explicit rational expressions on the entire closed slope interval. -/
theorem trapezoidPair_localRows {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) (a : Fin 2) (seam : Bool) (i : Fin 4) :
    stokesBilinearQ2Q1DivergenceGauss (trapezoidPairVertex t e) a
      simpsonWeight rectangleSimpsonNode (quadrilateralVertexIndex i) (localVelocity e seam) =
      -localRow t e seam a i := by
  rw [divergenceGauss_eq_simpson ht]
  cases seam <;> fin_cases e <;> fin_cases a <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, simpsonWeight, rectangleSimpsonWeight, rectangleSimpsonNode,
      equation_1_26, chartWork, localVelocity, refX, leftX, q2Grad, q2Factor, q2FactorDiff,
      point_fst, point_snd, localRow] <;> ring

private def cornerEquiv : Fin 4 ≃ LP :=
  Equiv.ofBijective quadrilateralVertexIndex (by decide)

private def cornerLabel (e : Fin 2) : Fin 4 → Fin 6 :=
  if e = 0 then ![0, 1, 4, 5] else ![1, 2, 3, 4]

/-- The six pressure vertices, numbered cyclically along the outside of the patch. -/
def trapezoidPairPressureLabel (e : Fin 2) (r : LP) : Fin 6 :=
  cornerLabel e (cornerEquiv.symm r)

private theorem pressureLabel_corner (e : Fin 2) (i : Fin 4) :
    trapezoidPairPressureLabel e (cornerEquiv i) = cornerLabel e i := by
  simp [trapezoidPairPressureLabel]

private def selectedVelocity (e : Fin 2) (k : Fin 3) : Option LV :=
  if k = 2 then some (localVelocity e true)
  else if k = e.castSucc then some (localVelocity e false) else none

/-- The free scalar velocity nodes are the left center, the right center, and the common
side midpoint. Their labels are respectively 0, 1 and 2. -/
def trapezoidPairVelocityIncidence (e : Fin 2) (k : Fin 3) (r : LV) : Prop :=
  selectedVelocity e k = some r

private def cellRow (t : ℝ) (e a : Fin 2) (k : Fin 3) (i : Fin 4) : ℝ :=
  if k = 2 then localRow t e true a i
  else if k = e.castSucc then localRow t e false a i else 0

variable {D : Opens V} {M : PoissonConvexQuadrilateralMesh D (Fin 2)}
  (B : StokesQuadrilateralMacroelementBasis trapezoidPairPressureLabel
    trapezoidPairVelocityIncidence M)

private theorem basis_work {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hv : M.vertex = trapezoidPairVertex t) (u : Fin 6) (a : Fin 2) (k : Fin 3) :
    stokesPressureForm D (B.pressureBasis u) (B.velocityBasis (a, k)) =
      ∑ e : Fin 2, ∑ i : Fin 4, (if u = cornerLabel e i then 1 else 0) * cellRow t e a k i := by
  classical
  simp only [B.pressureBasis_eq, B.velocityBasis_eq]
  rw [stokesBilinearMacroelement_pressureDivergence_eq_gauss
    (fun _ : Unit => M) (fun _ => B.pressureNode) (fun _ => B.velocityNode)
    trapezoidPairPressureLabel trapezoidPairVelocityIncidence simpson_exact simpson_nodes
    (fun _ => B.pressureIncidence) (fun _ => B.velocityIncidence) () a u k]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hcorner (f : LP → ℝ) : ∑ r, f r = ∑ i : Fin 4, f (cornerEquiv i) :=
    (cornerEquiv.sum_comp f).symm
  simp only [hv, hcorner, pressureLabel_corner, trapezoidPairVelocityIncidence, selectedVelocity,
    cellRow]
  -- A cell contributes its shared midpoint row, its center row, or zero.
  by_cases hs : k = 2
  · simp only [hs, ite_true, Option.some.injEq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show cornerEquiv i = quadrilateralVertexIndex i from rfl,
        trapezoidPair_localRows ht]
      ring
  · by_cases hc : k = e.castSucc
    · have hne : e.castSucc ≠ (2 : Fin 3) := by
        fin_cases e <;> decide
      simp only [hc, hne, ite_false, ite_true, Option.some.injEq, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show cornerEquiv i = quadrilateralVertexIndex i from rfl,
          trapezoidPair_localRows ht]
        ring
    · simp [hs, hc]

private theorem pressure_work {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hv : M.vertex = trapezoidPairVertex t) (p : Fin 6 → ℝ) (a : Fin 2) (k : Fin 3) :
    stokesPressureForm D (∑ u, p u • (B.pressureBasis u : StokesPressure D))
        (B.velocityBasis (a, k)) =
      ∑ e : Fin 2, ∑ i : Fin 4, p (cornerLabel e i) * cellRow t e a k i := by
  let f : StokesPressure D →ₗ[ℝ] ℝ :=
    ((stokesPressureForm D).flip (B.velocityBasis (a, k) : StokesVelocity D)).toLinearMap
  change f (∑ u, p u • (B.pressureBasis u : StokesPressure D)) = _
  have hf (u : Fin 6) : f (B.pressureBasis u) =
      ∑ e : Fin 2, ∑ i : Fin 4, (if u = cornerLabel e i then 1 else 0) * cellRow t e a k i :=
    basis_work B ht hv u a k
  simp only [map_sum, map_smul, smul_eq_mul, hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem sum_pressure_basis [IsFiniteMeasure (volume.restrict (D : Set V))] :
    ∑ u, (B.pressureBasis u : StokesPressure D) = stokesConstantPressure D := by
  let : Fintype M.q1Assembly.nodes := Fintype.ofFinite _
  simp only [B.pressureBasis_eq]
  rw [B.pressureNode.sum_comp, stokesQuadrilateralQ1NodalPressure_sum]

private theorem constant_coefficients {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (p : Fin 6 → ℝ)
    (h : ∀ a k, ∑ e : Fin 2, ∑ i : Fin 4, p (cornerLabel e i) * cellRow t e a k i = 0) :
    ∀ u, p u = p 1 := by
  have hseam := h 1 2
  have hLy := h 1 0
  have hRy := h 1 1
  have hLx := h 0 0
  have hRx := h 0 1
  norm_num [Fin.sum_univ_succ, cornerLabel, cellRow, localRow] at hseam hLy hRy hLx hRx
  have h14 : p 4 = p 1 := by linarith only [hseam]
  have h05 : p 5 = p 0 := by linarith only [hLy, h14]
  have h23 : p 3 = p 2 := by linarith only [hRy, h14]
  rw [h14, h05] at hLx
  rw [h14, h23] at hRx
  have h01 : p 0 = p 1 := by
    have hprod : (2 - t) * (p 0 - p 1) = 0 := by linear_combination 9 / 2 * hLx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (by linarith only [ht.2]))
  have h21 : p 2 = p 1 := by
    have hprod : (2 + t) * (p 1 - p 2) = 0 := by linear_combination 9 / 2 * hRx
    exact (sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_left (by linarith only [ht.1]))).symm
  intro u
  fin_cases u
  · exact h01
  · rfl
  · exact h21
  · exact h23.trans h21
  · exact h14
  · exact h05.trans h01

private theorem constant_rows (t c : ℝ) (a : Fin 2) (k : Fin 3) :
    ∑ e : Fin 2, ∑ i : Fin 4, c * cellRow t e a k i = 0 := by
  fin_cases a <;> fin_cases k <;>
    norm_num [Fin.sum_univ_succ, cellRow, localRow] <;> ring

set_option maxHeartbeats 1200000 in
-- Expand the two actual physical nodal bases and use the explicit assembled rows.
/-- The enclosed trapezoid pair is stable at every slope in the closed interval:
the pressure nullspace of the three interior velocity hats is precisely the physical constants. -/
theorem trapezoidPair_macroelementStability
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (hv : M.vertex = trapezoidPairVertex t) :
    macroelementStability D B.velocitySpace B.pressureSpace := by
  rw [macroelementStability_iff]
  intro p
  constructor
  · rintro ⟨hp, hoff⟩
    let q : B.pressureSpace := ⟨p, hp⟩
    let z : Fin 6 → ℝ := B.pressureBasis.equivFun q
    have hq : ∑ u, z u • (B.pressureBasis u : StokesPressure D) = p := by
      have he := congrArg (fun p : B.pressureSpace => (p : StokesPressure D))
        (B.pressureBasis.sum_equivFun q)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, z] using he
    have hconst := constant_coefficients ht z (fun a k => by
      rw [← pressure_work B ht hv, hq]
      exact hoff (B.velocityBasis (a, k)))
    refine ⟨z 1, ?_⟩
    calc
      z 1 • stokesConstantPressure D =
          ∑ u, z 1 • (B.pressureBasis u : StokesPressure D) := by
        rw [← Finset.smul_sum, sum_pressure_basis B]
      _ = ∑ u, z u • (B.pressureBasis u : StokesPressure D) :=
        Finset.sum_congr rfl fun u _ => by rw [hconst u]
      _ = p := hq
  · rintro ⟨c, rfl⟩
    have hsum : c • stokesConstantPressure D =
        ∑ u, c • (B.pressureBasis u : StokesPressure D) := by
      rw [← sum_pressure_basis B, Finset.smul_sum]
    refine ⟨?_, ?_⟩
    · rw [hsum]
      exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ c (B.pressureBasis u).property
    · intro v
      let f : B.velocitySpace →ₗ[ℝ] ℝ :=
        (stokesPressureForm D (c • stokesConstantPressure D)).toLinearMap.comp
          B.velocitySpace.subtype
      have hf : f = 0 := B.velocityBasis.ext (fun ⟨a, k⟩ => by
        change stokesPressureForm D (c • stokesConstantPressure D)
          (B.velocityBasis (a, k)) = 0
        rw [hsum, pressure_work B ht hv]
        exact constant_rows t c a k)
      exact LinearMap.congr_fun hf v

/-- The complete normalized vertex class is the continuous image of the closed slope interval. -/
theorem trapezoidPairVertex_continuous : Continuous trapezoidPairVertex := by
  have hpt (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y) :
      Continuous (fun t => pt (x t) (y t)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact hx
    · exact hy
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  fin_cases i
  · exact hpt _ _ continuous_const continuous_const
  · exact hpt _ _ continuous_const continuous_const
  · exact hpt _ _ continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  · exact hpt _ _ continuous_const (continuous_const.add (continuous_id.mul continuous_const))

/-- The normalized geometry contains its limiting trapezoid pairs. -/
theorem trapezoidPairVertex_isCompact :
    IsCompact (trapezoidPairVertex '' Icc (-(1 / 2) : ℝ) (1 / 2)) :=
  isCompact_Icc.image trapezoidPairVertex_continuous

/-- One physical velocity test constant holds throughout the closed trapezoid family.
The family supplies actual fitted meshes and their enclosed nodal bases. Compactness
of the vertex data and stability at the retained limits follow from the slope condition. -/
theorem trapezoidPair_uniform_localDivergenceTest
    {Domain : Icc (-(1 / 2) : ℝ) (1 / 2) → Opens V}
    (mesh : ∀ t, PoissonConvexQuadrilateralMesh (Domain t) (Fin 2))
    [∀ t, IsFiniteMeasure (volume.restrict (Domain t : Set V))]
    (basis : ∀ t, StokesQuadrilateralMacroelementBasis trapezoidPairPressureLabel
      trapezoidPairVelocityIncidence (mesh t))
    (vertices : ∀ t, (mesh t).vertex = trapezoidPairVertex t) :
    ∃ β > 0, ∀ t, ∀ q : ↥((basis t).pressureSpace ⊓ stokesMeanZeroPressure (Domain t)),
      ∃ v : (basis t).velocitySpace,
        stokesVelocityGradientNorm (v : StokesVelocity (Domain t)) ≤ ‖q‖ ∧
        β * ‖q‖ ^ 2 ≤ stokesPressureForm (Domain t) (q : StokesPressure (Domain t)) v := by
  let : CompactSpace (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hvertex (e : Fin 2) : Continuous (fun t => (mesh t).vertex e) := by
    simp only [vertices]
    exact ((continuous_pi_iff.mp trapezoidPairVertex_continuous) e).comp continuous_subtype_val
  obtain ⟨β, hβ, htest⟩ := stokesBilinearMacroelement_uniform_localDivergenceTest mesh
    (fun t => (basis t).pressureNode) (fun t => (basis t).velocityNode)
    trapezoidPairPressureLabel trapezoidPairVelocityIncidence isCompact_univ
    (fun e => (hvertex e).continuousOn) (fun t => (basis t).pressureIncidence)
    (fun t => (basis t).velocityIncidence) (fun t => (basis t).velocitySpace)
    (fun t => (basis t).pressureSpace) (fun t => (basis t).velocityBasis)
    (fun t => (basis t).pressureBasis) (fun t => (basis t).pressureBasis_eq)
    (fun t => (basis t).velocityBasis_eq)
    (fun t _ => trapezoidPair_macroelementStability (basis t) t.property (vertices t))
  exact ⟨β, hβ, fun t => htest t (mem_univ t)⟩


private def xCoord : V →L[ℝ] ℝ := EuclideanSpace.proj 0
private def yCoord : V →L[ℝ] ℝ := EuclideanSpace.proj 1
private def roofCoord (t : ℝ) : V →L[ℝ] ℝ := yCoord - t • xCoord

private def closedRegion (t l r : ℝ) : Set V :=
  (xCoord ⁻¹' Icc l r) ∩ (yCoord ⁻¹' Ici 0) ∩ (roofCoord t ⁻¹' Iic 1)

private def openRegion (t l r : ℝ) : Set V :=
  (xCoord ⁻¹' Ioo l r) ∩ (yCoord ⁻¹' Ioi 0) ∩ (roofCoord t ⁻¹' Iio 1)

private theorem mem_closedRegion {t l r : ℝ} {x : V} :
    x ∈ closedRegion t l r ↔ x 0 ∈ Icc l r ∧ x 1 ∈ Icc 0 (1 + t * x 0) := by
  change ((l ≤ x 0 ∧ x 0 ≤ r) ∧ 0 ≤ x 1) ∧ x 1 - t * x 0 ≤ 1 ↔ _
  simp only [mem_Icc, sub_le_iff_le_add, and_assoc]

private theorem mem_openRegion {t l r : ℝ} {x : V} :
    x ∈ openRegion t l r ↔ x 0 ∈ Ioo l r ∧ x 1 ∈ Ioo 0 (1 + t * x 0) := by
  change ((l < x 0 ∧ x 0 < r) ∧ 0 < x 1) ∧ x 1 - t * x 0 < 1 ↔ _
  simp only [mem_Ioo, sub_lt_iff_lt_add, and_assoc]

private theorem interior_closedRegion (t l r : ℝ) :
    interior (closedRegion t l r) = openRegion t l r := by
  have hx : Function.Surjective xCoord := fun u => ⟨pt u 0, rfl⟩
  have hy : Function.Surjective yCoord := fun u => ⟨pt 0 u, rfl⟩
  have hz : Function.Surjective (roofCoord t) := fun u => ⟨pt 0 u, by
    change u - t * 0 = u
    ring⟩
  simp only [closedRegion, interior_inter, xCoord.interior_preimage hx,
    yCoord.interior_preimage hy, (roofCoord t).interior_preimage hz,
    interior_Icc, interior_Ici, interior_Iic, openRegion]

private theorem trapezoidPair_cell_eq {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) :
    quadrilateralCell (trapezoidPairVertex t e) = closedRegion t (leftX e) (leftX e + 1) := by
  ext y
  rw [mem_closedRegion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [trapezoidPair_elementMap]
    have hx0 := hx 0
    have hx1 := hx 1
    have hh := roof_lower ht e hx
    change -1 ≤ x 0 ∧ x 0 ≤ 1 at hx0
    change -1 ≤ x 1 ∧ x 1 ≤ 1 at hx1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · change leftX e ≤ leftX e + (1 + x 0) / 2
      linarith
    · change leftX e + (1 + x 0) / 2 ≤ leftX e + 1
      linarith
    · change 0 ≤ (1 + x 1) * (1 + t * refX e x) / 2
      exact div_nonneg (mul_nonneg (by linarith [hx1.1]) (by linarith)) (by norm_num)
    · change (1 + x 1) * (1 + t * refX e x) / 2 ≤ 1 + t * refX e x
      nlinarith [mul_nonneg (show 0 ≤ 1 - x 1 by linarith)
        (show 0 ≤ 1 + t * refX e x by linarith)]
  · rintro ⟨hx, hy⟩
    have hX : y 0 ∈ Icc (-1 : ℝ) 1 := by
      fin_cases e
      · exact ⟨by simpa [leftX] using hx.1, by have h := hx.2; norm_num [leftX] at h; linarith⟩
      · exact ⟨by have h := hx.1; norm_num [leftX] at h; linarith,
          by simpa [leftX] using hx.2⟩
    have hh : 0 < 1 + t * y 0 := by
      have hty : |t * y 0| ≤ (1 / 2 : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul (abs_le.mpr ht) (abs_le.mpr hX) (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
      linarith [(abs_le.mp hty).1]
    let x := pt (2 * (y 0 - leftX e) - 1) (2 * (y 1 / (1 + t * y 0)) - 1)
    have hx' : x ∈ quadrilateralReferenceCell := by
      intro j
      fin_cases j
      · change 2 * (y 0 - leftX e) - 1 ∈ Icc (-1 : ℝ) 1
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · change 2 * (y 1 / (1 + t * y 0)) - 1 ∈ Icc (-1 : ℝ) 1
        exact ⟨by linarith [div_nonneg hy.1 hh.le], by linarith [(div_le_one hh).mpr hy.2]⟩
    refine ⟨x, hx', ?_⟩
    have hxval : refX e x = y 0 := by
      change leftX e + (1 + (2 * (y 0 - leftX e) - 1)) / 2 = _
      ring
    rw [trapezoidPair_elementMap, hxval]
    ext j
    fin_cases j
    · rfl
    · change (1 + (2 * (y 1 / (1 + t * y 0)) - 1)) * (1 + t * y 0) / 2 = y 1
      field_simp
      ring

/-- The open physical domain between the flat bottom and sloping roof, with vertical ends. -/
def trapezoidPairDomain (t : ℝ) : Opens V :=
  ⟨openRegion t (-1) 1, interior_closedRegion t (-1) 1 ▸ isOpen_interior⟩

private theorem trapezoidPair_openCell_eq {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) :
    (quadrilateralOpenCell (trapezoidPairVertex t e) : Set V) =
      openRegion t (leftX e) (leftX e + 1) := by
  change interior (quadrilateralCell _) = _
  rw [trapezoidPair_cell_eq ht, interior_closedRegion]

private theorem trapezoidPair_cell_le {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) : quadrilateralOpenCell (trapezoidPairVertex t e) ≤ trapezoidPairDomain t := by
  intro x hx
  change x ∈ openRegion t (-1) 1
  change x ∈ (quadrilateralOpenCell (trapezoidPairVertex t e) : Set V) at hx
  rw [trapezoidPair_openCell_eq ht e, mem_openRegion] at hx
  rw [mem_openRegion]
  refine ⟨?_, hx.2⟩
  have hx' := hx.1
  fin_cases e <;> norm_num [leftX] at hx'
  · exact ⟨hx'.1, by linarith [hx'.2]⟩
  · exact ⟨by linarith [hx'.1], hx'.2⟩

private theorem cells_cover_closedRegion {t : ℝ}
    (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    (⋃ e : Fin 2, quadrilateralCell (trapezoidPairVertex t e)) = closedRegion t (-1) 1 := by
  ext x
  simp only [mem_iUnion, trapezoidPair_cell_eq ht, mem_closedRegion]
  constructor
  · rintro ⟨e, hx, hy⟩
    refine ⟨?_, hy⟩
    fin_cases e <;> norm_num [leftX] at hx
    · exact ⟨hx.1, by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], hx.2⟩
  · rintro ⟨hx, hy⟩
    by_cases hx0 : x 0 ≤ 0
    · exact ⟨0, by simpa [leftX] using And.intro hx.1 hx0, hy⟩
    · exact ⟨1, by simpa [leftX] using And.intro (le_of_not_ge hx0) hx.2, hy⟩

private theorem trapezoidPair_closure_eq_region {t : ℝ}
    (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    closure (trapezoidPairDomain t : Set V) = closedRegion t (-1) 1 := by
  have hunion := cells_cover_closedRegion ht
  apply Subset.antisymm
  · apply closure_minimal
    · intro x hx
      change x ∈ openRegion t (-1) 1 at hx
      rw [mem_openRegion] at hx
      exact mem_closedRegion.mpr ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.1.le, hx.2.2.le⟩
    · rw [← hunion]
      exact isClosed_iUnion_of_finite fun e => (compact_quadrilateralCell _).isClosed
  · rw [← hunion, iUnion_subset_iff]
    intro e
    rw [← closure_quadrilateralOpenCell (trapezoidPair_strictConvex ht e)]
    exact closure_mono (trapezoidPair_cell_le ht e)

private theorem trapezoidPair_domain_frontier {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    {x : V} :
    x ∈ frontier (trapezoidPairDomain t : Set V) ↔
      x ∈ closedRegion t (-1) 1 ∧
        (x 0 = -1 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 + t * x 0) := by
  rw [frontier, (trapezoidPairDomain t).isOpen.interior_eq, trapezoidPair_closure_eq_region ht]
  change x ∈ closedRegion t (-1) 1 ∧ x ∉ openRegion t (-1) 1 ↔ _
  rw [mem_closedRegion, mem_openRegion]
  constructor
  · rintro ⟨⟨hx, hy⟩, hn⟩
    use ⟨hx, hy⟩
    by_contra! h
    exact hn ⟨⟨lt_of_le_of_ne hx.1 h.1.symm, lt_of_le_of_ne hx.2 h.2.1⟩,
      lt_of_le_of_ne hy.1 h.2.2.1.symm, lt_of_le_of_ne hy.2 h.2.2.2⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun ⟨hx, hy⟩ => ?_⟩
    rcases h with h | h | h | h
    · exact hx.1.ne h.symm
    · exact hx.2.ne h
    · exact hy.1.ne h.symm
    · exact hy.2.ne h


private def edgePoint (t : ℝ) (e : Fin 2) (i : Fin 4) (s : ℝ) : V :=
  let l := leftX e
  ![pt (l + s) 0, pt (l + 1) (s * (1 + t * (l + 1))),
    pt (l + 1 - s) (1 + t * (l + 1 - s)), pt l ((1 - s) * (1 + t * l))] i

private theorem edgePoint_eq_lineMap (t : ℝ) (e : Fin 2) (i : Fin 4) (s : ℝ) :
    edgePoint t e i s =
      AffineMap.lineMap (trapezoidPairVertex t e i) (trapezoidPairVertex t e (i + 1)) s := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [edgePoint, trapezoidPairVertex, AffineMap.lineMap_apply_module',
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, point_fst, point_snd] <;> ring

private theorem edgePoint_mem (t : ℝ) (e : Fin 2) (i : Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    edgePoint t e i s ∈ segment ℝ (trapezoidPairVertex t e i)
      (trapezoidPairVertex t e (i + 1)) := by
  rw [edgePoint_eq_lineMap, segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

private theorem boundary_edge_subset {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) (i : Fin 4)
    (hexterior : i = 0 ∨ i = 2 ∨ (e = 0 ∧ i = 3) ∨ (e = 1 ∧ i = 1)) :
    segment ℝ (trapezoidPairVertex t e i) (trapezoidPairVertex t e (i + 1)) ⊆
      frontier (trapezoidPairDomain t : Set V) := by
  intro x hx
  have hc : x ∈ closure (trapezoidPairDomain t : Set V) := by
    apply closure_mono (trapezoidPair_cell_le ht e)
    rw [closure_quadrilateralOpenCell (trapezoidPair_strictConvex ht e)]
    exact quadrilateralEdge_subset_cell _ i hx
  rw [trapezoidPair_closure_eq_region ht] at hc
  rw [trapezoidPair_domain_frontier ht]
  refine ⟨hc, ?_⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, _, rfl⟩ := hx
  rw [← edgePoint_eq_lineMap]
  rcases hexterior with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by norm_num [edgePoint, leftX, point_fst]))

private theorem domain_boundary_faces {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (x : V) (hx : x ∈ frontier (trapezoidPairDomain t : Set V)) :
    ∃ (e : Fin 2) (i : Fin 4),
      x ∈ segment ℝ (trapezoidPairVertex t e i) (trapezoidPairVertex t e (i + 1)) ∧
      segment ℝ (trapezoidPairVertex t e i) (trapezoidPairVertex t e (i + 1)) ⊆
        frontier (trapezoidPairDomain t : Set V) := by
  obtain ⟨hc, hxlo | hxhi | hylo | hyhi⟩ := (trapezoidPair_domain_frontier ht).mp hx
  · have hp : 0 < 1 + t * x 0 := by rw [hxlo]; linarith [ht.2]
    have hy := (mem_closedRegion.mp hc).2
    let s := 1 - x 1 / (1 + t * x 0)
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [s]; linarith [(div_le_one hp).mpr hy.2],
        by dsimp [s]; linarith [div_nonneg hy.1 hp.le]⟩
    use 0, 3, ?_, boundary_edge_subset ht 0 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have heq : x = edgePoint t 0 3 s := by
      ext j
      fin_cases j
      · exact hxlo
      · change x 1 = (1 - s) * (1 + t * (-1))
        rw [← hxlo]
        dsimp [s]
        field_simp
        ring
    exact heq ▸ edgePoint_mem t 0 3 hs
  · have hp : 0 < 1 + t * x 0 := by rw [hxhi]; linarith [ht.1]
    have hy := (mem_closedRegion.mp hc).2
    let s := x 1 / (1 + t * x 0)
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 hp.le, (div_le_one hp).mpr hy.2⟩
    use 1, 1, ?_, boundary_edge_subset ht 1 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have heq : x = edgePoint t 1 1 s := by
      ext j
      fin_cases j
      · simpa [edgePoint, leftX, point_fst] using hxhi
      · change x 1 = s * (1 + t * (0 + 1))
        rw [show 1 + t * (0 + 1) = 1 + t * x 0 by simp [hxhi]]
        exact (div_mul_cancel₀ _ hp.ne').symm
    exact heq ▸ edgePoint_mem t 1 1 hs
  · have hx' := (mem_closedRegion.mp hc).1
    obtain ⟨e, he⟩ : ∃ e : Fin 2, x 0 ∈ Icc (leftX e) (leftX e + 1) := by
      by_cases h : x 0 ≤ 0
      · exact ⟨0, by simpa [leftX] using And.intro hx'.1 h⟩
      · exact ⟨1, by simpa [leftX] using And.intro (le_of_not_ge h) hx'.2⟩
    let s := x 0 - leftX e
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [s]; linarith [he.1], by dsimp [s]; linarith [he.2]⟩
    use e, 0, ?_, boundary_edge_subset ht e 0 (Or.inl rfl)
    have heq : x = edgePoint t e 0 s := by
      ext j
      fin_cases j
      · change x 0 = leftX e + (x 0 - leftX e)
        ring
      · exact hylo
    exact heq ▸ edgePoint_mem t e 0 hs
  · have hx' := (mem_closedRegion.mp hc).1
    obtain ⟨e, he⟩ : ∃ e : Fin 2, x 0 ∈ Icc (leftX e) (leftX e + 1) := by
      by_cases h : x 0 ≤ 0
      · exact ⟨0, by simpa [leftX] using And.intro hx'.1 h⟩
      · exact ⟨1, by simpa [leftX] using And.intro (le_of_not_ge h) hx'.2⟩
    let s := leftX e + 1 - x 0
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [s]; linarith [he.2], by dsimp [s]; linarith [he.1]⟩
    use e, 2, ?_, boundary_edge_subset ht e 2 (Or.inr (Or.inl rfl))
    have heq : x = edgePoint t e 2 s := by
      have heq' : leftX e + 1 - s = x 0 := by dsimp [s]; ring
      ext j
      fin_cases j
      · exact heq'.symm
      · change x 1 = 1 + t * (leftX e + 1 - s)
        rw [heq', hyhi]
    exact heq ▸ edgePoint_mem t e 2 hs

private theorem cells_disjoint {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    Pairwise fun e f : Fin 2 => Disjoint
      (quadrilateralOpenCell (trapezoidPairVertex t e) : Set V)
      (quadrilateralOpenCell (trapezoidPairVertex t f) : Set V) := by
  intro e f hne
  rw [trapezoidPair_openCell_eq ht, trapezoidPair_openCell_eq ht, disjoint_left]
  intro x hx hy
  have hX := (mem_openRegion.mp hx).1
  have hY := (mem_openRegion.mp hy).1
  fin_cases e <;> fin_cases f <;> try contradiction
  all_goals norm_num [leftX] at hX hY
  all_goals linarith [hX.1, hX.2, hY.1, hY.2]

private theorem shared_faces {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    {e f : Fin 2} (hne : e ≠ f) (x : V)
    (hx : x ∈ quadrilateralCell (trapezoidPairVertex t e) ∩
      quadrilateralCell (trapezoidPairVertex t f)) :
    ∃ a b : Fin 4,
      x ∈ segment ℝ (trapezoidPairVertex t e a) (trapezoidPairVertex t e (a + 1)) ∧
      trapezoidPairVertex t e a = trapezoidPairVertex t f (b + 1) ∧
      trapezoidPairVertex t e (a + 1) = trapezoidPairVertex t f b := by
  have hL := mem_closedRegion.mp (trapezoidPair_cell_eq ht e ▸ hx.1)
  have hR := mem_closedRegion.mp (trapezoidPair_cell_eq ht f ▸ hx.2)
  fin_cases e <;> fin_cases f <;> try contradiction
  all_goals norm_num [leftX] at hL hR
  · have hx0 : x 0 = 0 := le_antisymm hL.1.2 hR.1.1
    have hy : x 1 ∈ Icc (0 : ℝ) 1 := by simpa [hx0] using hL.2
    refine ⟨1, 3, ?_, ?_, ?_⟩
    · have heq : x = edgePoint t 0 1 (x 1) := by
        ext j
        fin_cases j <;> norm_num [edgePoint, leftX, point_fst, point_snd, hx0]
      exact heq ▸ edgePoint_mem t 0 1 hy
    · simp [trapezoidPairVertex, leftX]
    · simp [trapezoidPairVertex, leftX]
  · have hx0 : x 0 = 0 := le_antisymm hR.1.2 hL.1.1
    have hy : 1 - x 1 ∈ Icc (0 : ℝ) 1 := by
      have h : x 1 ∈ Icc (0 : ℝ) 1 := by simpa [hx0] using hL.2
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    refine ⟨3, 1, ?_, ?_, ?_⟩
    · have heq : x = edgePoint t 1 3 (1 - x 1) := by
        ext j
        fin_cases j <;> norm_num [edgePoint, leftX, point_fst, point_snd, hx0]
      exact heq ▸ edgePoint_mem t 1 3 hy
    · simp [trapezoidPairVertex, leftX]
    · simp [trapezoidPairVertex, leftX]

/-- Every slope in the compact class gives an actual face-to-face mesh of the trapezoid,
with one common whole side and no overlap of the cell interiors. -/
def trapezoidPairMesh {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    PoissonConvexQuadrilateralMesh (trapezoidPairDomain t) (Fin 2) where
  vertex := trapezoidPairVertex t
  strictConvex := trapezoidPair_strictConvex ht
  cell_le := trapezoidPair_cell_le ht
  closure_eq := (trapezoidPair_closure_eq_region ht).trans (cells_cover_closedRegion ht).symm
  cell_disjoint := cells_disjoint ht
  shared_faces := by
    intro e f hne x hx
    obtain ⟨a, b, hs, ha, hb⟩ := shared_faces ht hne x hx
    exact Or.inr ⟨a, b, hs, Or.inr ⟨ha, hb⟩⟩
  boundary_faces := domain_boundary_faces ht


section ConcreteNodes

variable {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))

local notation "P" => trapezoidPairMesh ht

private theorem q1Node_corner (e : Fin 2) (i : Fin 4) :
    (((P).q1Assembly.nodeIndex e (cornerEquiv i)) : V) = trapezoidPairVertex t e i := by
  change quadrilateralElementMap _ (poissonReferenceTensorNode _ (cornerEquiv i)) = _
  rw [show (P).vertex e = trapezoidPairVertex t e from rfl,
    PoissonRectangleNodalGrid.evenlySpaced_one_axis]
  change quadrilateralElementMap (trapezoidPairVertex t e)
    (quadrilateralReferenceVertex i) = _
  rw [trapezoidPair_elementMap]
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [trapezoidPairVertex, quadrilateralReferenceVertex, quadrilateralVertexIndex,
      q1Axis, refX, point_fst, point_snd]

private def pressureRep : Fin 6 → Fin 2 × Fin 4 :=
  ![(0, 0), (0, 1), (1, 1), (1, 2), (0, 2), (0, 3)]

private def pressureMap (u : Fin 6) : (P).q1Assembly.nodes :=
  (P).q1Assembly.nodeIndex (pressureRep u).1 (cornerEquiv (pressureRep u).2)

private theorem pressureMap_incidence (e : Fin 2) (r : LP) :
    (P).q1Assembly.nodeIndex e r = pressureMap ht (trapezoidPairPressureLabel e r) := by
  obtain ⟨i, rfl⟩ := cornerEquiv.surjective r
  apply Subtype.ext
  rw [pressureLabel_corner, pressureMap, q1Node_corner, q1Node_corner]
  fin_cases e <;> fin_cases i <;> norm_num [pressureRep, cornerLabel, trapezoidPairVertex, leftX]

private theorem pressureMap_inj : Function.Injective (pressureMap ht) := by
  intro a b h
  have hx := congrArg (fun z : (P).q1Assembly.nodes => (z : V) 0) h
  have hy := congrArg (fun z : (P).q1Assembly.nodes => (z : V) 1) h
  simp only [pressureMap, q1Node_corner] at hx hy
  have hlo := ht.1
  have hhi := ht.2
  change -(1 / 2 : ℝ) ≤ t at hlo
  change t ≤ (1 / 2 : ℝ) at hhi
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals norm_num [pressureRep, trapezoidPairVertex, leftX, point_fst] at hx
  all_goals norm_num [pressureRep, trapezoidPairVertex, leftX, point_snd] at hy
  all_goals linarith only [hlo, hhi, hy]

private def pressureNodeEquiv : Fin 6 ≃ (P).q1Assembly.nodes :=
  Equiv.ofBijective (pressureMap ht) ⟨pressureMap_inj ht, fun ⟨_, ⟨⟨e, r⟩, rfl⟩⟩ =>
    ⟨trapezoidPairPressureLabel e r, (pressureMap_incidence ht e r).symm⟩⟩

private def velocityRep : Fin 3 → Fin 2 × LV :=
  ![(0, ![1, 1]), (1, ![1, 1]), (0, ![2, 1])]

private def velocityMap (k : Fin 3) : (P).q2Assembly.nodes :=
  (P).q2Assembly.nodeIndex (velocityRep k).1 (velocityRep k).2

private def q2Node (t : ℝ) (e : Fin 2) (r : LV) : V :=
  let x := leftX e + (1 + q2Axis (r 0)) / 2
  pt x ((1 + q2Axis (r 1)) * (1 + t * x) / 2)

private theorem q2Node_eq (e : Fin 2) (r : LV) :
    ((P).q2Assembly.nodeIndex e r : V) = q2Node t e r := by
  change quadrilateralElementMap (trapezoidPairVertex t e)
    (WithLp.toLp 2 fun j => PoissonRectangleNodalGrid.evenlySpaced (k := 2)
      (by decide) |>.axis (r j)) = _
  simp only [PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  rw [trapezoidPair_elementMap]
  rfl

private theorem velocityMap_inj : Function.Injective (velocityMap ht) := by
  intro a b h
  have hx := congrArg (fun z : (P).q2Assembly.nodes => (z : V) 0) h
  simp only [velocityMap, q2Node_eq] at hx
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals norm_num [velocityRep, q2Node, q2Axis, leftX, point_fst] at hx

private def velocityNodeEmbedding : Fin 3 ↪ (P).q2Assembly.nodes :=
  ⟨velocityMap ht, velocityMap_inj ht⟩

private theorem velocityMap_incidence (e : Fin 2) (k : Fin 3) (r : LV) :
    velocityMap ht k = (P).q2Assembly.nodeIndex e r ↔ trapezoidPairVelocityIncidence e k r := by
  rw [Subtype.ext_iff]
  simp only [velocityMap, q2Node_eq, trapezoidPairVelocityIncidence, selectedVelocity]
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 3, r = ![a, b] := by
    refine ⟨r 0, r 1, ?_⟩
    funext i
    fin_cases i <;> rfl
  have hlo := ht.1
  have hhi := ht.2
  change -(1 / 2 : ℝ) ≤ t at hlo
  change t ≤ (1 / 2 : ℝ) at hhi
  fin_cases e <;> fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [velocityRep, q2Node, q2Axis, leftX, localVelocity]
  all_goals intro h
  all_goals have heq := congrArg (fun x : V => x 0) h
  all_goals norm_num [point_fst] at heq
  all_goals have heq' := congrArg (fun x : V => x 1) h
  all_goals norm_num [point_snd] at heq'
  all_goals linarith only [hlo, hhi, heq']

private theorem velocityMap_interior (k : Fin 3) :
    (velocityMap ht k : V) ∈ trapezoidPairDomain t := by
  change (velocityMap ht k : V) ∈ openRegion t (-1) 1
  rw [mem_openRegion, velocityMap, q2Node_eq]
  have hlo := ht.1
  have hhi := ht.2
  change -(1 / 2 : ℝ) ≤ t at hlo
  change t ≤ (1 / 2 : ℝ) at hhi
  fin_cases k
  all_goals norm_num [velocityRep, q2Node, q2Axis, leftX, point_fst, point_snd]
  all_goals (try constructor) <;> linarith only [hlo, hhi]

private theorem q2Node_free (e : Fin 2) (r : LV)
    (hr : ((P).q2Assembly.nodeIndex e r : V) ∈ trapezoidPairDomain t) :
    ∃ k : Fin 3, trapezoidPairVelocityIncidence e k r := by
  change ((P).q2Assembly.nodeIndex e r : V) ∈ openRegion t (-1) 1 at hr
  rw [mem_openRegion, q2Node_eq] at hr
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 3, r = ![a, b] := by
    refine ⟨r 0, r 1, ?_⟩
    funext i
    fin_cases i <;> rfl
  rcases hr with ⟨⟨hxl, hxr⟩, hyl, hyr⟩
  fin_cases e <;> fin_cases a <;> fin_cases b
  all_goals norm_num [q2Node, q2Axis, leftX, point_fst] at hxl
  all_goals norm_num [q2Node, q2Axis, leftX, point_fst] at hxr
  all_goals norm_num [q2Node, q2Axis, leftX, point_snd] at hyl
  all_goals norm_num [q2Node, q2Axis, leftX, point_fst, point_snd] at hyr
  all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- The free Q₂ nodes of the actual fitted pair are exactly its two centers and common midpoint. -/
def trapezoidPairFreeNodes : Fin 3 ≃ (P).q2Assembly.freeNodes :=
  Equiv.ofBijective
    (fun k => ⟨(velocityMap ht k : V), (velocityMap ht k).property,
      fun hn => by
        rw [frontier, (trapezoidPairDomain t).isOpen.interior_eq] at hn
        exact hn.2 (velocityMap_interior ht k)⟩)
    ⟨fun a b h => velocityMap_inj ht (Subtype.ext
      (congrArg (fun x : (P).q2Assembly.freeNodes => (x : V)) h)), by
      rintro ⟨x, ⟨⟨e, r⟩, rfl⟩, hfront⟩
      have hc := closure_mono ((P).cell_le e) ((P).q2Assembly.node_mem e r)
      have hd := (show ((P).q2Assembly.nodeIndex e r : V) ∈ trapezoidPairDomain t from by
        by_contra hn
        apply hfront
        rw [frontier, (trapezoidPairDomain t).isOpen.interior_eq]
        exact ⟨hc, hn⟩)
      obtain ⟨k, hk⟩ := q2Node_free ht e r hd
      exact ⟨k, Subtype.ext (congrArg (fun x : (P).q2Assembly.nodes => (x : V))
        ((velocityMap_incidence ht e k r).mpr hk))⟩⟩

open SobolevMultiIndex

local notation "H" => SobolevEuclidean 2 1 2 (trapezoidPairDomain t)

private theorem nodalSobolev_independent {Ω : Opens V} {I S J : Type*}
    [Finite I] [Finite S] [Fintype J]
    {part : AffineCellPartition Ω I S} (E : AffineNodalAssembly part J) :
    LinearIndependent ℝ (fun z : E.nodes =>
      E.sobolevInterpolate (by decide : 2 ≤ 2) 2 (E.nodeData (Pi.basisFun ℝ E.nodes z))) := by
  let : Fintype E.nodes := Fintype.ofFinite _
  let lin := (E.sobolevInterpolate (by decide : 2 ≤ 2) 2).comp E.nodeData
  have hinj : Function.Injective lin := by
    intro a b hab
    have he := (E.sobolevInterpolate_eq_iff_eqOn_nodes (by decide) 2 _ _).mp hab
    funext z
    exact (E.nodeData_at a z).symm.trans ((he z.property).trans (E.nodeData_at b z))
  exact (Pi.basisFun ℝ E.nodes).linearIndependent.map' lin (LinearMap.ker_eq_bot.mpr hinj)

private theorem pressureHats_independent :
    LinearIndependent ℝ (fun z : (P).q1Assembly.nodes =>
      stokesQuadrilateralQ1NodalPressure P z) := by
  let f : H →ₗ[ℝ] StokesPressure (trapezoidPairDomain t) :=
    (fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2
      (trapezoidPairDomain t) volume).toLinearMap
  have hinj : Function.Injective f := by
    intro a b hab
    apply ext_of_fn_ae_eq
    exact Filter.EventuallyEq.of_eq (congrArg (fun p : StokesPressure (trapezoidPairDomain t) =>
      (p : V → ℝ)) hab)
  have hi := (nodalSobolev_independent (P).q1Assembly).map' f (LinearMap.ker_eq_bot.mpr hinj)
  exact hi

private theorem velocityHats_independent :
    LinearIndependent ℝ (fun ak : Fin 2 × Fin 3 =>
      (PiLp.single 2 ak.1 (stokesQuadrilateralQ2NodalVelocity P (velocityMap ht ak.2)) :
        StokesVelocity (trapezoidPairDomain t))) := by
  have hs : LinearIndependent ℝ
      (fun k : Fin 3 => stokesQuadrilateralQ2NodalVelocity P (velocityMap ht k)) :=
    (nodalSobolev_independent (P).q2Assembly).comp _ (velocityMap_inj ht)
  exact (PiLp.linearIndependent_single 2 ℝ (fun (_ : Fin 2) k =>
    stokesQuadrilateralQ2NodalVelocity P (velocityMap ht k)) (fun _ => hs)).comp
      (fun ak : Fin 2 × Fin 3 => Sigma.mk ak.1 ak.2) (fun x y h =>
        Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin 2, Fin 3 => z.2) h))

set_option maxHeartbeats 1000000 in
-- The fields carry different submodule and assembly indices.
/-- The physical spaces of the fitted trapezoid pair are the spans of all Q₁ pressure hats and
the free Q₂ velocity hats in both components. -/
def trapezoidPairBasis :
    StokesQuadrilateralMacroelementBasis trapezoidPairPressureLabel
      trapezoidPairVelocityIncidence P where
  pressureNode := pressureNodeEquiv ht
  velocityNode := velocityNodeEmbedding ht
  pressureSpace := Submodule.span ℝ (range fun u =>
    stokesQuadrilateralQ1NodalPressure P (pressureNodeEquiv ht u))
  velocitySpace := Submodule.span ℝ (range fun ak : Fin 2 × Fin 3 =>
    (PiLp.single 2 ak.1 (stokesQuadrilateralQ2NodalVelocity P (velocityMap ht ak.2)) :
      StokesVelocity (trapezoidPairDomain t)))
  pressureBasis := Module.Basis.span
    ((pressureHats_independent ht).comp _ (pressureNodeEquiv ht).injective)
  velocityBasis := Module.Basis.span (velocityHats_independent ht)
  pressureIncidence := pressureMap_incidence ht
  velocityIncidence := velocityMap_incidence ht
  pressureBasis_eq := fun _ => Module.Basis.coe_span_apply _ _
  velocityBasis_eq := fun _ _ => Module.Basis.coe_span_apply _ _

/-- Each selected physical velocity hat is the zero-trace Sobolev realization of its free
nodal coordinate in the fitted assembly. -/
theorem trapezoidPair_velocityBasis_eq_freeBasis (a : Fin 2) (k : Fin 3) :
    ((trapezoidPairBasis ht).velocityBasis (a, k) : StokesVelocity (trapezoidPairDomain t)) =
      PiLp.single 2 a
        (((P).q2Assembly.basis (by decide) (trapezoidPairFreeNodes ht k)).val).val := by
  classical
  rw [(trapezoidPairBasis ht).velocityBasis_eq]
  congr 1
  let E := (P).q2Assembly
  let z := velocityMap ht k
  let zf := trapezoidPairFreeNodes ht k
  change E.sobolevInterpolate (by decide) 2 (E.nodeData (Pi.basisFun ℝ E.nodes z)) =
    (E.basis (by decide) zf).val.val
  rw [E.basis_apply, ← E.sobolevInterpolate_freeData]
  apply E.sobolevInterpolate_eq_of_node_eq
  intro x hx
  let xn : E.nodes := ⟨x, hx⟩
  have hzv : (z : V) = (zf : V) := rfl
  rw [show x = (xn : V) from rfl, E.nodeData_at, Pi.basisFun_apply]
  by_cases hf : x ∈ E.freeNodes
  · let xf : E.freeNodes := ⟨x, hf⟩
    have he : xn = z ↔ xf = zf := by
      simp only [Subtype.ext_iff]
      rw [hzv]
    rw [show (xn : V) = (xf : V) from rfl, E.freeData_at]
    by_cases hh : xn = z
    · rw [hh, he.mp hh, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hh, Pi.single_eq_of_ne (mt he.mpr hh)]
  · have hne : xn ≠ z := by
      intro hh
      have hxzf : x = (zf : V) := (congrArg (fun w : E.nodes => (w : V)) hh).trans hzv
      exact hf (hxzf.symm ▸ zf.property)
    rw [E.freeData_eqOn_zero _ hf, Pi.single_eq_of_ne hne]
    rfl

include ht in
/-- The physical trapezoid has finite area, including at the endpoint slopes. -/
theorem trapezoidPair_finiteMeasure :
    IsFiniteMeasure (volume.restrict (trapezoidPairDomain t : Set V)) :=
  isFiniteMeasure_restrict.mpr ((P).partition.bounded.measure_lt_top (μ := volume)).ne

end ConcreteNodes

/-- Lemma 3.7 on the concrete enclosed trapezoid family. The compact normalized geometry,
actual fitted meshes, and local stability over the entire slope interval are derived. -/
theorem trapezoidPair_concrete_uniform_localDivergenceTest :
    ∃ β > 0, ∀ (t : ℝ) (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)),
      let _ : IsFiniteMeasure (volume.restrict (trapezoidPairDomain t : Set V)) :=
        trapezoidPair_finiteMeasure ht
      ∀ q : ↥((trapezoidPairBasis ht).pressureSpace ⊓
        stokesMeanZeroPressure (trapezoidPairDomain t)),
        ∃ v : (trapezoidPairBasis ht).velocitySpace,
          stokesVelocityGradientNorm (v : StokesVelocity (trapezoidPairDomain t)) ≤ ‖q‖ ∧
          β * ‖q‖ ^ 2 ≤ stokesPressureForm (trapezoidPairDomain t)
            (q : StokesPressure (trapezoidPairDomain t)) v := by
  let Domain := fun t : Icc (-(1 / 2) : ℝ) (1 / 2) => trapezoidPairDomain t
  let : ∀ t, IsFiniteMeasure (volume.restrict (Domain t : Set V)) :=
    fun t => trapezoidPair_finiteMeasure t.property
  obtain ⟨β, hβ, h⟩ := trapezoidPair_uniform_localDivergenceTest
    (Domain := Domain) (fun t => trapezoidPairMesh t.property)
    (fun t => trapezoidPairBasis t.property) (fun _ => rfl)
  exact ⟨β, hβ, fun t ht => h ⟨t, ht⟩⟩


/-- Coordinate description of the actual closed cells in the fitted
trapezoid pair. -/
theorem trapezoidPair_closedCell_iff {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) (x : V) :
    x ∈ quadrilateralCell (trapezoidPairVertex t e) ↔
      x 0 ∈ Icc (if e = 0 then -1 else 0) (if e = 0 then 0 else 1) ∧
      x 1 ∈ Icc 0 (1 + t * x 0) := by
  rw [trapezoidPair_cell_eq ht, mem_closedRegion]
  fin_cases e <;> norm_num [leftX]

/-- Coordinate description of the physical open trapezoid cells. -/
theorem trapezoidPair_openCell_iff {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) (x : V) :
    x ∈ (quadrilateralOpenCell (trapezoidPairVertex t e) : Set V) ↔
      x 0 ∈ Ioo (if e = 0 then -1 else 0) (if e = 0 then 0 else 1) ∧
      x 1 ∈ Ioo 0 (1 + t * x 0) := by
  rw [trapezoidPair_openCell_eq ht, mem_openRegion]
  fin_cases e <;> norm_num [leftX]


/-- The flat side and sloping side of a physical cell are parametrized by
the full closed horizontal interval of that cell. -/
theorem trapezoidPair_horizontalSide_iff (t : ℝ) (e : Fin 2) (roof : Bool) (x : V) :
    let a : Fin 4 := if roof then 2 else 0
    x ∈ segment ℝ (trapezoidPairVertex t e a) (trapezoidPairVertex t e (a + 1)) ↔
      x 0 ∈ Icc (if e = 0 then -1 else 0) (if e = 0 then 0 else 1) ∧
      x 1 = if roof then 1 + t * x 0 else 0 := by
  let a : Fin 4 := if roof then 2 else 0
  have hr : leftX e + 1 = if e = 0 then 0 else 1 := by fin_cases e <;> norm_num [leftX]
  change _ ↔ x 0 ∈ Icc (leftX e) _ ∧ _
  rw [← hr, segment_eq_image_lineMap]
  simp only [mem_image, ← edgePoint_eq_lineMap]
  cases roof
  · constructor
    · rintro ⟨s, hs, rfl⟩
      change leftX e + s ∈ Icc (leftX e) (leftX e + 1) ∧ (0 : ℝ) = 0
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    · rintro ⟨hx, hy⟩
      refine ⟨x 0 - leftX e, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      ext j
      fin_cases j
      · change leftX e + (x 0 - leftX e) = x 0
        ring
      · exact hy.symm
  · constructor
    · rintro ⟨s, hs, rfl⟩
      change leftX e + 1 - s ∈ Icc (leftX e) (leftX e + 1) ∧
        1 + t * (leftX e + 1 - s) = 1 + t * (leftX e + 1 - s)
      exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
    · rintro ⟨hx, hy⟩
      refine ⟨leftX e + 1 - x 0, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      ext j
      fin_cases j
      · change leftX e + 1 - (leftX e + 1 - x 0) = x 0
        ring
      · change 1 + t * (leftX e + 1 - (leftX e + 1 - x 0)) = x 1
        simp only [hy, ite_true]
        ring

/-- The outer vertical side of either cell spans its full physical height. -/
theorem trapezoidPair_outerVerticalSide_iff {t : ℝ}
    (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (e : Fin 2) (x : V) :
    let a : Fin 4 := if e = 0 then 3 else 1
    let z : ℝ := if e = 0 then -1 else 1
    x ∈ segment ℝ (trapezoidPairVertex t e a) (trapezoidPairVertex t e (a + 1)) ↔
      x 0 = z ∧ x 1 ∈ Icc 0 (1 + t * z) := by
  have hL : 0 < 1 - t := by linarith [ht.2]
  have hR : 0 < 1 + t := by linarith [ht.1]
  simp only [segment_eq_image_lineMap, mem_image, ← edgePoint_eq_lineMap]
  fin_cases e
  · change (∃ s ∈ Icc (0 : ℝ) 1, edgePoint t 0 3 s = x) ↔
      x 0 = -1 ∧ x 1 ∈ Icc 0 (1 + t * (-1))
    rw [show 1 + t * (-1) = 1 - t by ring]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨rfl, ?_⟩
      change (1 - s) * (1 + t * (-1)) ∈ Icc 0 (1 - t)
      rw [show 1 + t * (-1) = 1 - t by ring]
      exact ⟨mul_nonneg (by linarith [hs.2]) hL.le,
        mul_le_of_le_one_left hL.le (by linarith [hs.1])⟩
    · rintro ⟨hx, hy⟩
      have h : x 1 / (1 - t) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hy.1 hL.le, (div_le_one hL).mpr hy.2⟩
      refine ⟨1 - x 1 / (1 - t), ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩
      ext j
      fin_cases j
      · exact hx.symm
      · change (1 - (1 - x 1 / (1 - t))) * (1 + t * (-1)) = x 1
        rw [show 1 + t * (-1) = 1 - t by ring,
          show 1 - (1 - x 1 / (1 - t)) = x 1 / (1 - t) by ring]
        exact div_mul_cancel₀ _ hL.ne'
  · change (∃ s ∈ Icc (0 : ℝ) 1, edgePoint t 1 1 s = x) ↔
      x 0 = 1 ∧ x 1 ∈ Icc 0 (1 + t * 1)
    simp only [mul_one]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨by norm_num [edgePoint, leftX, point_fst], ?_⟩
      change s * (1 + t * (leftX 1 + 1)) ∈ Icc 0 (1 + t)
      norm_num [leftX]
      exact ⟨mul_nonneg hs.1 hR.le, mul_le_of_le_one_left hR.le hs.2⟩
    · rintro ⟨hx, hy⟩
      refine ⟨x 1 / (1 + t), ⟨div_nonneg hy.1 hR.le, (div_le_one hR).mpr hy.2⟩, ?_⟩
      ext j
      fin_cases j
      · have hcoord : (edgePoint t 1 1 (x 1 / (1 + t))) 0 = 1 := by
          norm_num [edgePoint, leftX, point_fst]
        exact hcoord.trans hx.symm
      · change (x 1 / (1 + t)) * (1 + t * (leftX 1 + 1)) = x 1
        norm_num [leftX]
        exact div_mul_cancel₀ _ hR.ne'


/-- Both vertical sides of a fitted trapezoid are its full height at the
corresponding horizontal endpoint, including the internal side of the pair. -/
theorem trapezoidPair_verticalSide_iff {t : ℝ}
    (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (e : Fin 2) (right : Bool) (x : V) :
    let a : Fin 4 := if right then 1 else 3
    let z : ℝ := (if e = 0 then -1 else 0) + if right then 1 else 0
    x ∈ segment ℝ (trapezoidPairVertex t e a) (trapezoidPairVertex t e (a + 1)) ↔
      x 0 = z ∧ x 1 ∈ Icc 0 (1 + t * z) := by
  let z : ℝ := leftX e + if right then 1 else 0
  have hz : z ∈ Icc (-1 : ℝ) 1 := by
    cases right <;> fin_cases e <;> norm_num [z, leftX]
  have htz : |t * z| ≤ (1 / 2 : ℝ) := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_le.mpr ht) (abs_le.mpr hz) (abs_nonneg _) (by norm_num)
  have hH : 0 < 1 + t * z := by linarith [(abs_le.mp htz).1]
  change _ ↔ x 0 = z ∧ x 1 ∈ Icc 0 (1 + t * z)
  simp only [segment_eq_image_lineMap, mem_image, ← edgePoint_eq_lineMap]
  cases right
  · have hz0 : z = leftX e := by simp [z]
    rw [hz0] at hH ⊢
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨rfl, ?_⟩
      change (1 - s) * (1 + t * leftX e) ∈ Icc 0 (1 + t * leftX e)
      exact ⟨mul_nonneg (by linarith [hs.2]) hH.le,
        mul_le_of_le_one_left hH.le (by linarith [hs.1])⟩
    · rintro ⟨hx, hy⟩
      have h : x 1 / (1 + t * leftX e) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hy.1 hH.le, (div_le_one hH).mpr hy.2⟩
      refine ⟨1 - x 1 / (1 + t * leftX e), ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩
      ext j
      fin_cases j
      · exact hx.symm
      · change (1 - (1 - x 1 / (1 + t * leftX e))) * (1 + t * leftX e) = x 1
        rw [show 1 - (1 - x 1 / (1 + t * leftX e)) = x 1 / (1 + t * leftX e) by ring]
        exact div_mul_cancel₀ _ hH.ne'
  · have hz1 : z = leftX e + 1 := by simp [z]
    rw [hz1] at hH ⊢
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨rfl, ?_⟩
      change s * (1 + t * (leftX e + 1)) ∈ Icc 0 (1 + t * (leftX e + 1))
      exact ⟨mul_nonneg hs.1 hH.le, mul_le_of_le_one_left hH.le hs.2⟩
    · rintro ⟨hx, hy⟩
      refine ⟨x 1 / (1 + t * (leftX e + 1)),
        ⟨div_nonneg hy.1 hH.le, (div_le_one hH).mpr hy.2⟩, ?_⟩
      ext j
      fin_cases j
      · exact hx.symm
      · exact div_mul_cancel₀ _ hH.ne'

/-- The physical coordinates of an arbitrary point on a trapezoid chart. -/
theorem trapezoidPair_elementMap_coords (t : ℝ) (e : Fin 2) (x : V) :
    let s := (if e = 0 then -1 else 0) + (1 + x 0) / 2
    quadrilateralElementMap (trapezoidPairVertex t e) x 0 = s ∧
      quadrilateralElementMap (trapezoidPairVertex t e) x 1 = (1 + x 1) * (1 + t * s) / 2 := by
  rw [trapezoidPair_elementMap]
  exact ⟨rfl, rfl⟩

/-- The signed Simpson rule used for physical trapezoid velocity rows. -/
theorem trapezoidPair_simpson_exact :
    Quadrature.IsExactOnMeasure L (fun i => rectangleSimpsonWeight i / 3) rectangleSimpsonNode 3 :=
  simpson_exact

/-- The quadrature nodes used for the exact physical trapezoid rows lie in
the closed reference interval. -/
theorem trapezoidPair_simpson_nodes :
    ∀ i : Fin 3, rectangleSimpsonNode i ∈ Icc (-1 : ℝ) 1 := simpson_nodes

/-- Explicit center rows written in terms of the heights at the two
vertical sides of a cell. -/
theorem trapezoidPair_centerRows {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (e : Fin 2) (a : Fin 2) (i : Fin 4) :
    let h₀ := 1 + t * (if e = 0 then -1 else 0)
    let h₁ := 1 + t * (if e = 0 then 0 else 1)
    stokesBilinearQ2Q1DivergenceGauss (trapezoidPairVertex t e) a
      (fun j => rectangleSimpsonWeight j / 3) rectangleSimpsonNode
      (quadrilateralVertexIndex i) ![1, 1] =
      -(if a = 0 then ![2 * h₀ / 9, -2 * h₁ / 9, -2 * h₀ / 9, 2 * h₁ / 9]
        else ![2 / 9, 2 / 9, -2 / 9, -2 / 9]) i := by
  have h : stokesBilinearQ2Q1DivergenceGauss (trapezoidPairVertex t e) a
      simpsonWeight rectangleSimpsonNode (quadrilateralVertexIndex i) ![1, 1] =
        -localRow t e false a i := trapezoidPair_localRows ht e a false i
  change stokesBilinearQ2Q1DivergenceGauss _ _ simpsonWeight _ _ _ = _
  rw [h]
  fin_cases e <;> fin_cases a <;> fin_cases i <;> norm_num [localRow] <;> ring

set_option maxHeartbeats 6000000 in
-- The flat midpoint uses the exact nine-point physical tensor rule.
/-- The horizontal weak divergence row of the flat-side midpoint test
depends only on the two nodal pressures on that side. -/
theorem trapezoidPair_flatMidpointHorizontalRow {t : ℝ}
    (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (e : Fin 2) (i : Fin 4) :
    let h₀ := 1 + t * (if e = 0 then -1 else 0)
    let h₁ := 1 + t * (if e = 0 then 0 else 1)
    stokesBilinearQ2Q1DivergenceGauss (trapezoidPairVertex t e) 0
      (fun j => rectangleSimpsonWeight j / 3) rectangleSimpsonNode
      (quadrilateralVertexIndex i) ![1, 0] =
      -(![(h₀ + h₁) / 18, -(h₀ + h₁) / 18, 0, 0] : Fin 4 → ℝ) i := by
  change stokesBilinearQ2Q1DivergenceGauss _ _ simpsonWeight _ _ _ = _
  rw [divergenceGauss_eq_simpson ht]
  fin_cases e <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, simpsonWeight, rectangleSimpsonWeight, rectangleSimpsonNode,
      equation_1_26, chartWork, refX, leftX, q2Grad, q2Factor, q2FactorDiff,
      point_fst, point_snd] <;> ring


open SobolevMultiIndex

set_option maxHeartbeats 1200000 in
-- Build both actual nodal spans with their dependent Sobolev carriers.
/-- Labeled physical nodes of a fitted patch produce the corresponding
pressure span and vector velocity span with their actual nodal bases. -/
def StokesQuadrilateralMacroelementBasis.ofNodes {Ω : Opens V} {I ι κ : Type*}
    [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
    {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
    (p : ι ≃ M.q1Assembly.nodes) (v : κ ↪ M.q2Assembly.nodes)
    (hp : ∀ e i, M.q1Assembly.nodeIndex e i = p (π e i))
    (hv : ∀ e k r, v k = M.q2Assembly.nodeIndex e r ↔ adjacent e k r) :
    StokesQuadrilateralMacroelementBasis π adjacent M := by
  let S := SobolevEuclidean 2 1 2 Ω
  let f : S →ₗ[ℝ] StokesPressure Ω :=
    (fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume).toLinearMap
  have hf : Function.Injective f := by
    intro a b hab
    apply ext_of_fn_ae_eq
    exact Filter.EventuallyEq.of_eq (congrArg (fun z : StokesPressure Ω => (z : V → ℝ)) hab)
  have hP : LinearIndependent ℝ (fun i => stokesQuadrilateralQ1NodalPressure M (p i)) := by
    exact ((nodalSobolev_independent M.q1Assembly).map' f (LinearMap.ker_eq_bot.mpr hf)).comp
      _ p.injective
  have hV : LinearIndependent ℝ (fun k => stokesQuadrilateralQ2NodalVelocity M (v k)) :=
    (nodalSobolev_independent M.q2Assembly).comp _ v.injective
  let w (ak : Fin 2 × κ) : StokesVelocity Ω :=
    PiLp.single 2 ak.1 (stokesQuadrilateralQ2NodalVelocity M (v ak.2))
  have hw : LinearIndependent ℝ w := by
    exact (PiLp.linearIndependent_single 2 ℝ (fun (_ : Fin 2) k =>
      stokesQuadrilateralQ2NodalVelocity M (v k)) (fun _ => hV)).comp
        (fun ak : Fin 2 × κ => Sigma.mk ak.1 ak.2) (fun x y h =>
          Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin 2, κ => z.2) h))
  exact
    { pressureNode := p
      velocityNode := v
      pressureSpace := Submodule.span ℝ (range fun i => stokesQuadrilateralQ1NodalPressure M (p i))
      velocitySpace := Submodule.span ℝ (range w)
      pressureBasis := Module.Basis.span hP
      velocityBasis := Module.Basis.span hw
      pressureIncidence := hp
      velocityIncidence := hv
      pressureBasis_eq := fun _ => Module.Basis.coe_span_apply _ _
      velocityBasis_eq := fun _ _ => Module.Basis.coe_span_apply _ _ }

end
end ElmanSilvesterWathen.Chapter03
