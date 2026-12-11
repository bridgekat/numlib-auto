/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.MultivariateTaylor.Coord
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodAssembly

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical tangential midpoint rows on individual triangles

This module accompanies Chapter 3 of [elman2014finite]. The physical linear barycentric shape on a
cell.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01 EuclideanSpace
open MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Matrix RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} (T : Triangulation Ω)

/-- The physical linear barycentric shape on a cell. -/
def stokesTriangleLocalBarycentric (i : T.elems) (a : Fin 3) (x : V) : ℝ :=
  baryCoord a ((T.linearPart i).symm (x - i.val 0))

private theorem eval_reference_bary (a : Fin 3) (x : V) :
    eval (fun j => x j) (bary a) = baryCoord a x := by
  fin_cases a
  · change eval (fun j => x j) (1 - ∑ j : Fin 2, X j) = 1 - x 0 - x 1
    simp [Fin.sum_univ_two]
    ring
  · exact eval_X _
  · exact eval_X _

/-- The cell coordinates are the barycentric polynomials used in the verified rows. -/
theorem stokesTriangleLocalBarycentric_eq (i : T.elems) (a : Fin 3) :
    stokesTriangleLocalBarycentric T i a =
      stokesTriangleBarycentric (i.val 0) (i.val 1) (i.val 2) (T.li i) a := by
  funext x
  unfold stokesTriangleLocalBarycentric stokesTriangleBarycentric triangleMappedPolynomial
  rw [evalBasis_basisFun, eval_reference_bary]
  rfl

/-- A physical barycentric shape takes the Kronecker values at the cell vertices. -/
@[simp]
theorem stokesTriangleLocalBarycentric_vertex (i : T.elems) (a b : Fin 3) :
    stokesTriangleLocalBarycentric T i a (i.val b) = if a = b then 1 else 0 := by
  rw [stokesTriangleLocalBarycentric, ← T.affine_referenceTriangleVertex i b, T.affine_symm]
  exact baryCoord_apply_vertex a b

private def baryLinear (a : Fin 3) : V →L[ℝ] ℝ :=
  ![-(EuclideanSpace.proj 0 + EuclideanSpace.proj 1), EuclideanSpace.proj 0,
    EuclideanSpace.proj 1] a

private def baryDerivative (i : T.elems) (a : Fin 3) : V →L[ℝ] ℝ :=
  (baryLinear a).comp (T.linearPart i).symm.toContinuousLinearMap

private theorem localBary_hasFDerivAt (i : T.elems) (a : Fin 3) (x : V) :
    HasFDerivAt (stokesTriangleLocalBarycentric T i a) (baryDerivative T i a) x := by
  have he : stokesTriangleLocalBarycentric T i a =
      fun y => baryDerivative T i a (y - i.val 0) + baryCoord a 0 := by
    funext y
    fin_cases a <;>
      simp [stokesTriangleLocalBarycentric, baryDerivative, baryLinear, baryCoord]; ring
  rw [he]
  have h := (baryDerivative T i a).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const (i.val 0))
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    h.add_const (baryCoord a 0)

/-- The barycentric shape is smooth on the physical plane. -/
theorem stokesTriangleLocalBarycentric_contDiff (i : T.elems) (a : Fin 3) :
    ContDiff ℝ 1 (stokesTriangleLocalBarycentric T i a) := by
  convert T.contDiff_eval_symm i (bary a) using 1
  funext x
  exact (eval_reference_bary a _).symm

private theorem localBary_continuous (i : T.elems) (a : Fin 3) :
    Continuous (stokesTriangleLocalBarycentric T i a) :=
  continuous_iff_continuousAt.mpr fun x => (localBary_hasFDerivAt T i a x).continuousAt

private theorem localBary_tangent (i : T.elems) (a b j : Fin 3) :
    baryDerivative T i j (i.val b - i.val a) =
      (if j = b then 1 else 0) - (if j = a then 1 else 0) := by
  have h (a : Fin 3) : (T.linearPart i).symm (i.val a - i.val 0) =
      referenceTriangleVertex a := by
    nth_rw 1 [← T.affine_referenceTriangleVertex i a]
    exact T.affine_symm i _
  have hx : (T.linearPart i).symm (i.val b - i.val a) =
      referenceTriangleVertex b - referenceTriangleVertex a := by
    rw [← h b, ← h a, ← map_sub]
    congr 1
    abel
  change baryLinear j ((T.linearPart i).symm (i.val b - i.val a)) = _
  rw [hx, ← baryCoord_apply_vertex, ← baryCoord_apply_vertex]
  fin_cases j <;> simp [baryLinear, baryCoord, PiLp.sub_apply]; ring

/-- The physical scalar quadratic shape at an arbitrary side midpoint. -/
def stokesTriangleMidpointShape (i : T.elems) (a b : Fin 3) (x : V) : ℝ :=
  4 * (stokesTriangleLocalBarycentric T i a x * stokesTriangleLocalBarycentric T i b x)

/-- The reference quadratic midpoint basis function is the product
of the two endpoint barycentric coordinates, multiplied by four. -/
theorem quadraticTriangleShape_midpoint (a b : Fin 3) (hab : a ≠ b) (x : V) :
    quadraticTriangleShape (triangleP2MidpointIndex a b hab) x =
      4 * (baryCoord a x * baryCoord b x) := by
  unfold quadraticTriangleShape triangleP2MidpointIndex
  rw [Equiv.apply_symm_apply]
  simp only [p2Shape, map_mul, eval_C, map_prod, eval_reference_bary]
  change 4 * (∏ j ∈ ({a, b} : Finset (Fin 3)), baryCoord j x) = _
  rw [Finset.prod_insert (by simpa only [Finset.mem_singleton] using hab), Finset.prod_singleton]

private theorem localMidpoint_hasFDerivAt (i : T.elems) (a b : Fin 3) (x : V) :
    HasFDerivAt (stokesTriangleMidpointShape T i a b)
      ((4 : ℝ) • (stokesTriangleLocalBarycentric T i a x • baryDerivative T i b +
        stokesTriangleLocalBarycentric T i b x • baryDerivative T i a)) x :=
  ((localBary_hasFDerivAt T i a x).mul (localBary_hasFDerivAt T i b x)).const_mul 4

/-- Differentiating along the physical edge vector reduces the quadratic
midpoint shape to the difference of the two linear endpoint shapes. -/
theorem stokesTriangleMidpointShape_deriv_tangent (i : T.elems) {a b : Fin 3} (hab : a ≠ b)
    (x : V) :
    fderiv ℝ (stokesTriangleMidpointShape T i a b) x (i.val b - i.val a) =
      4 * (stokesTriangleLocalBarycentric T i a x - stokesTriangleLocalBarycentric T i b x) := by
  rw [(localMidpoint_hasFDerivAt T i a b x).fderiv]
  simp [smul_eq_mul,
    localBary_tangent T i, hab, hab.symm]
  ring

/-- Twice the physical area of the affine triangle. -/
def stokesTriangleTwiceArea (i : T.elems) : ℝ :=
  |(triangleJacobian (i.val 0) (i.val 1) (i.val 2)).det|

/-- The physical triangle area factor is strictly positive. -/
theorem stokesTriangleTwiceArea_pos (i : T.elems) : 0 < stokesTriangleTwiceArea T i := by
  let A := i.val 0
  let B := i.val 1
  let C := i.val 2
  have hchart : HasFDerivAt (triangleAffine A B C) (T.linearPart i).toContinuousLinearMap 0 := by
    rw [← T.affine_eq_triangleAffine i]
    exact (T.linearPart i).toContinuousLinearMap.hasFDerivAt.add_const A
  have hlinear := (triangleElementJacobian A B C 0).unique hchart
  have he := congrArg (fun f : V →L[ℝ] V => LinearMap.det f.toLinearMap) hlinear
  change LinearMap.det ((triangleJacobian A B C)ᵀ.toEuclideanLin) =
    LinearMap.det (T.linearPart i).toLinearEquiv.toLinearMap at he
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    Matrix.det_transpose] at he
  change 0 < |(triangleJacobian A B C).det|
  rw [he]
  exact abs_pos.mpr (LinearEquiv.isUnit_det' (T.linearPart i).toLinearEquiv).ne_zero

/-- Contracting the physical cell divergence row in the tangent direction gives
the endpoint pressure difference times one third of the physical area. -/
theorem stokesTriangleMidpoint_tangential_cell (i : T.elems)
    {a b : Fin 3} (hab : a ≠ b) (c : Fin 3 → ℝ) :
    (∫ x in T.K i, (∑ j, c j * stokesTriangleLocalBarycentric T i j x) *
      fderiv ℝ (stokesTriangleMidpointShape T i a b) x (i.val b - i.val a)) =
    stokesTriangleTwiceArea T i / 6 * (c a - c b) := by
  let f (j k : Fin 3) (x : V) := stokesTriangleLocalBarycentric T i j x *
    stokesTriangleLocalBarycentric T i k x
  have hf (j k : Fin 3) : IntegrableOn (f j k) (T.K i) :=
    (((localBary_continuous T i j).mul (localBary_continuous T i k)).continuousOn
      |>.integrableOn_compact (T.isBounded_K i).isCompact_closure).mono_set subset_closure
  have hmass (j k : Fin 3) : (∫ x in T.K i, f j k x) =
      stokesTriangleTwiceArea T i / 24 * (if j = k then 2 else 1) := by
    rw [show (∫ x in T.K i, f j k x) =
      triangleP1Mass (i.val 0) (i.val 1) (i.val 2) (T.li i) j k by
        simp only [f, stokesTriangleLocalBarycentric_eq]
        rfl, triangleP1Mass_eq]
    fin_cases j <;> fin_cases k <;> rfl
  have he (x : V) : (∑ j, c j * stokesTriangleLocalBarycentric T i j x) *
      fderiv ℝ (stokesTriangleMidpointShape T i a b) x (i.val b - i.val a) =
      ∑ j, (4 * c j) * (f j a x - f j b x) := by
    rw [stokesTriangleMidpointShape_deriv_tangent T i hab, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [f]; ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ
    (f := fun (j : Fin 3) (x : V) => (4 * c j) * (f j a x - f j b x))
    (fun j _ => ((hf j a).sub (hf j b)).const_mul (4 * c j))]
  simp_rw [integral_const_mul, integral_sub (hf _ a) (hf _ b), hmass]
  have hs (j : Fin 3) :
      4 * c j * (stokesTriangleTwiceArea T i / 24 * (if j = a then 2 else 1) -
        stokesTriangleTwiceArea T i / 24 * (if j = b then 2 else 1)) =
      (if j = a then stokesTriangleTwiceArea T i / 6 * c a else 0) -
        (if j = b then stokesTriangleTwiceArea T i / 6 * c b else 0) := by
    by_cases hja : j = a <;> by_cases hjb : j = b
    · exact (hab (hja.symm.trans hjb)).elim
    · simp [hja, hab]; ring
    · simp [hjb, hab.symm]; ring
    · simp [hja, hjb]
  simp only [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring



/-- The determinant factor is twice the Lebesgue measure of the open element. -/
theorem stokesTriangleTwiceArea_eq_measure (i : T.elems) :
    stokesTriangleTwiceArea T i = 2 * volume.real (T.K i) := by
  have h := triangleVolumeLoadQuadrature (k := 1) (r := 1)
    Quadrature.isExactOn_edgeMidpoint (i.val 0) (i.val 1) (i.val 2) (T.li i)
    (p := 1) (f := 1) (by simp) (by simp)
  simp only [triangleMappedPolynomial, evalBasis_basisFun, map_one, mul_one, integral_const,
    smul_eq_mul, Fin.sum_univ_three] at h
  rw [measureReal_restrict_apply_univ] at h
  change volume.real (T.K i) = _ at h
  rw [stokesTriangleTwiceArea]
  linarith only [h]

/-- The physical affine coordinates sum to one. -/
theorem stokesTriangleLocalBarycentric_sum (i : T.elems) (x : V) :
    ∑ j, stokesTriangleLocalBarycentric T i j x = 1 := by
  dsimp only [stokesTriangleLocalBarycentric]
  simp only [← eval_reference_bary]
  exact sum_bary _

private theorem integral_localBarycentric (i : T.elems) (a : Fin 3) :
    (∫ x in T.K i, stokesTriangleLocalBarycentric T i a x) =
      stokesTriangleTwiceArea T i / 6 := by
  have hprod (j : Fin 3) :
      IntegrableOn (fun x => stokesTriangleLocalBarycentric T i a x *
        stokesTriangleLocalBarycentric T i j x) (T.K i) :=
    (((localBary_continuous T i a).mul (localBary_continuous T i j)).continuousOn
      |>.integrableOn_compact (T.isBounded_K i).isCompact_closure).mono_set subset_closure
  calc
    _ = ∫ x in T.K i, ∑ j, stokesTriangleLocalBarycentric T i a x *
        stokesTriangleLocalBarycentric T i j x := by
      simp only [← Finset.mul_sum, stokesTriangleLocalBarycentric_sum, mul_one]
    _ = ∑ j, triangleP1Mass (i.val 0) (i.val 1) (i.val 2) (T.li i) a j := by
      rw [integral_finsetSum _ (fun j _ => hprod j)]
      simp only [stokesTriangleLocalBarycentric_eq]
      rfl
    _ = _ := by
      simp only [triangleP1Mass_apply, stokesTriangleTwiceArea, Fin.sum_univ_three]
      fin_cases a <;> norm_num <;> ring

/-- Subtracting one quarter from the opposite affine shape makes its physical
midpoint divergence moment vanish in every direction. -/
theorem stokesTriangleMidpoint_oppositeQuarter_integral (i : T.elems)
    {a b c : Fin 3} (hca : c ≠ a) (hcb : c ≠ b) (d : V) :
    (∫ x in T.K i, (stokesTriangleLocalBarycentric T i c x - 1 / 4) *
      fderiv ℝ (stokesTriangleMidpointShape T i a b) x d) = 0 := by
  let L := stokesTriangleLocalBarycentric T i
  let C (j : Fin 3) := baryDerivative T i j d
  have hint (j : Fin 3) : IntegrableOn (L j) (T.K i) :=
    (localBary_continuous T i j).continuousOn
      |>.integrableOn_compact (T.isBounded_K i).isCompact_closure
      |>.mono_set subset_closure
  have hprod (j : Fin 3) :
      IntegrableOn (fun x => (L c x - 1 / 4) * L j x) (T.K i) :=
    (((localBary_continuous T i c).sub continuous_const).mul
      (localBary_continuous T i j)).continuousOn
      |>.integrableOn_compact (T.isBounded_K i).isCompact_closure
      |>.mono_set subset_closure
  have hzero (j : Fin 3) (hcj : c ≠ j) :
      (∫ x in T.K i, (L c x - 1 / 4) * L j x) = 0 := by
    have hm : (∫ x in T.K i, L c x * L j x) = stokesTriangleTwiceArea T i / 24 := by
      rw [show (∫ x in T.K i, L c x * L j x) =
        triangleP1Mass (i.val 0) (i.val 1) (i.val 2) (T.li i) c j by
          simp only [L, stokesTriangleLocalBarycentric_eq]
          rfl, triangleP1Mass_apply]
      simp [stokesTriangleTwiceArea, hcj]
    simp_rw [sub_mul]
    rw [integral_sub, hm, integral_const_mul, integral_localBarycentric T i j]
    · ring
    · exact ((localBary_continuous T i c).mul (localBary_continuous T i j)).continuousOn
        |>.integrableOn_compact (T.isBounded_K i).isCompact_closure
        |>.mono_set subset_closure
    · exact (hint j).const_mul _
  calc
    _ = ∫ x in T.K i, (4 * C b) * ((L c x - 1 / 4) * L a x) +
        (4 * C a) * ((L c x - 1 / 4) * L b x) := by
      congr 1
      funext x
      rw [(localMidpoint_hasFDerivAt T i a b x).fderiv]
      simp only [smul_apply, add_apply, smul_eq_mul]
      change _ * (4 * (L a x * C b + L b x * C a)) = _
      ring
    _ = _ := by
      rw [integral_add ((hprod a).const_mul _) ((hprod b).const_mul _),
        integral_const_mul, integral_const_mul, hzero a hca, hzero b hcb]
      simp

/-- Along the vector from the opposite vertex to the start vertex, the derivative
of the midpoint shape integrates to two thirds of the physical determinant factor. -/
theorem stokesTriangleMidpoint_integral_fderiv_transverse (i : T.elems)
    {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (∫ x in T.K i, fderiv ℝ (stokesTriangleMidpointShape T i a b) x (i.val a - i.val c)) =
      2 * stokesTriangleTwiceArea T i / 3 := by
  have hd (x : V) :
      fderiv ℝ (stokesTriangleMidpointShape T i a b) x (i.val a - i.val c) =
        4 * stokesTriangleLocalBarycentric T i b x := by
    rw [(localMidpoint_hasFDerivAt T i a b x).fderiv]
    simp [smul_eq_mul, localBary_tangent T i, hab.symm, hca.symm, hcb.symm]
  simp_rw [hd]
  rw [integral_const_mul, integral_localBarycentric]
  ring

private theorem localBary_nonneg (i : T.elems) {x : V} (hx : x ∈ T.K i) (j : Fin 3) :
    0 ≤ stokesTriangleLocalBarycentric T i j x := by
  change x ∈ (T.Kopens i : Set V) at hx
  rw [← T.image_referenceTriangle i] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [stokesTriangleLocalBarycentric, T.affine_symm]
  exact (mem_referenceTriangle_iff_baryCoord_pos.mp hy j).le

/-- Each affine coordinate lies in the unit interval on the open cell. -/
theorem stokesTriangleLocalBarycentric_mem_unit (i : T.elems) {x : V}
    (hx : x ∈ T.K i) (j : Fin 3) : stokesTriangleLocalBarycentric T i j x ∈ Icc 0 1 := by
  refine ⟨localBary_nonneg T i hx j, ?_⟩
  rw [← stokesTriangleLocalBarycentric_sum T i x]
  exact Finset.single_le_sum (fun k _ => localBary_nonneg T i hx k) (Finset.mem_univ _)

private theorem norm_baryLinear_le (j : Fin 3) : ‖baryLinear j‖ ≤ 2 := by
  fin_cases j
  · change ‖-(EuclideanSpace.proj 0 + EuclideanSpace.proj 1 : V →L[ℝ] ℝ)‖ ≤ 2
    rw [norm_neg]
    have h₀ := EuclideanSpace.norm_proj_le (0 : Fin 2)
    have h₁ := EuclideanSpace.norm_proj_le (1 : Fin 2)
    exact (norm_add_le _ _).trans (by linarith)
  · exact (EuclideanSpace.norm_proj_le (0 : Fin 2)).trans (by norm_num)
  · exact (EuclideanSpace.norm_proj_le (1 : Fin 2)).trans (by norm_num)

/-- The physical midpoint derivative scales by the inverse affine map. -/
theorem stokesTriangleMidpointShape_fderiv_norm_le (i : T.elems) (a b : Fin 3)
    {x : V} (hx : x ∈ T.K i) :
    ‖fderiv ℝ (stokesTriangleMidpointShape T i a b) x‖ ≤
      16 * ‖(T.linearPart i).symm.toContinuousLinearMap‖ := by
  let L := (T.linearPart i).symm.toContinuousLinearMap
  have hd (j : Fin 3) : ‖baryDerivative T i j‖ ≤ 2 * ‖L‖ :=
    ((baryLinear j).opNorm_comp_le L).trans
      (mul_le_mul_of_nonneg_right (norm_baryLinear_le j) (norm_nonneg _))
  have h (j k : Fin 3) : ‖stokesTriangleLocalBarycentric T i j x • baryDerivative T i k‖ ≤
      2 * ‖L‖ := by
    obtain ⟨h₀, h₁⟩ := stokesTriangleLocalBarycentric_mem_unit T i hx j
    rw [norm_smul, Real.norm_of_nonneg h₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hd k)
  rw [(localMidpoint_hasFDerivAt T i a b x).fderiv, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (h a b) (h b a))) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)


private theorem referenceVertex_norm_le (a : Fin 3) : ‖referenceTriangleVertex a‖ ≤ (1 : ℝ) := by
  fin_cases a <;> norm_num [referenceTriangleVertex, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Uniform affine chart condition numbers bound edge length times the
inverse chart norm, independently of the cell size. -/
theorem stokesTriangle_edge_length_mul_inverse_le (i : T.elems) (a b : Fin 3)
    {κ : ℝ}
    (hκ : ‖(T.linearPart i).toContinuousLinearMap‖ *
      ‖(T.linearPart i).symm.toContinuousLinearMap‖ ≤ κ) :
    ‖i.val b - i.val a‖ * ‖(T.linearPart i).symm.toContinuousLinearMap‖ ≤ 2 * κ := by
  let L := (T.linearPart i).toContinuousLinearMap
  let S := (T.linearPart i).symm.toContinuousLinearMap
  have hvec : i.val b - i.val a = L (referenceTriangleVertex b - referenceTriangleVertex a) := by
    rw [← T.affine_referenceTriangleVertex i b, ← T.affine_referenceTriangleVertex i a, map_sub]
    dsimp only [L]
    abel
  have hnorm : ‖referenceTriangleVertex b - referenceTriangleVertex a‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (referenceVertex_norm_le b)
      (referenceVertex_norm_le a)).trans_eq (by norm_num))
  rw [hvec]
  change ‖L (referenceTriangleVertex b - referenceTriangleVertex a)‖ * ‖S‖ ≤ _
  calc
    _ ≤ (‖L‖ * 2) * ‖S‖ := mul_le_mul_of_nonneg_right
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))) (norm_nonneg _)
    _ = 2 * (‖L‖ * ‖S‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hκ (by norm_num)

end

end ElmanSilvesterWathen.Chapter03
