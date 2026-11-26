/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04

/-!
# Mapped basis functions for Stokes element matrices

The triangular Taylor–Hood pressure and velocity shapes are polynomials in the inverse
affine coordinates. Their physical derivatives, evaluated on the reference triangle, use
the inverse Jacobian in (1.40) of [elman2014finite]. A rule exact to degree two computes
both the local pressure mass and the signed component divergence entries. On a nondegenerate
parallelogram the tensor-product $Q_2$–$Q_1$ pair uses a rule exact to degree three per axis.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Filter Matrix MeasureTheory MvPolynomial
  TopologicalSpace
open scoped Gradient InnerProductSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "C₂" => Fin 2 → ℝ
local notation "P" => MvPolynomial (Fin 2) ℝ
local notation "b" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "coords" => WithLp.linearEquiv 2 ℝ C₂
local notation "P₂Index" => Fin (Fintype.card (SimplexLagrange.P2Index 2))

/-- The physical polynomial obtained by substituting $A^{-1}(y-c)$ into a reference
polynomial on the affine element $x \mapsto Ax+c$. -/
def stokesAffineMappedPolynomial (A : C₂ ≃ₗ[ℝ] C₂) (c : C₂) (p : P) : P :=
  bind₁ (Quadrature.affinePoly A.symm.toLinearMap (-A.symm c)) p

/-- Evaluating the physical polynomial evaluates the reference polynomial at the inverse
coordinates. -/
theorem eval_stokesAffineMappedPolynomial (A : C₂ ≃ₗ[ℝ] C₂) (c y : C₂) (p : P) :
    eval y (stokesAffineMappedPolynomial A c p) = eval (A.symm (y - c)) p := by
  rw [stokesAffineMappedPolynomial, ← Quadrature.eval_add_eq_eval_bind₁, map_sub, sub_eq_add_neg]
  rfl

/-- Inverse affine substitution preserves the upper bound on total degree. -/
theorem totalDegree_stokesAffineMappedPolynomial_le (A : C₂ ≃ₗ[ℝ] C₂) (c : C₂) (p : P) :
    (stokesAffineMappedPolynomial A c p).totalDegree ≤ p.totalDegree :=
  totalDegree_bind₁_le_of_totalDegree_le_one
    (Quadrature.totalDegree_affinePoly_le A.symm.toLinearMap (-A.symm c)) p

/-- The polynomial on the reference cell representing the derivative in the physical
coordinate $a$. Its coefficient on $\partial_j p$ is $(A^{-1})_{ja}$. -/
def stokesAffineComponentDerivative (A : C₂ ≃ₗ[ℝ] C₂) (p : P) (a : Fin 2) : P :=
  triangleGradientPolynomial (Matrix.of fun i j => A.symm (Pi.single i 1) j) p a

/-- The reference derivative polynomial evaluates to the sum of the reference partials
weighted by the corresponding inverse-Jacobian column. -/
theorem eval_stokesAffineComponentDerivative (A : C₂ ≃ₗ[ℝ] C₂) (p : P)
    (a : Fin 2) (x : C₂) :
    eval x (stokesAffineComponentDerivative A p a) =
      ∑ j, A.symm (Pi.single a 1) j * eval x (pderiv j p) := by
  simp [stokesAffineComponentDerivative, triangleGradientPolynomial]

private theorem eval_stokesAffineMappedPolynomial_forward (A : C₂ ≃ₗ[ℝ] C₂) (c x : C₂)
    (p : P) :
    eval (A x + c) (stokesAffineMappedPolynomial A c p) = eval x p := by
  rw [eval_stokesAffineMappedPolynomial, add_sub_cancel_right, LinearEquiv.symm_apply_apply]

private theorem fderiv_stokesAffineMappedPolynomial (A : C₂ ≃ₗ[ℝ] C₂) (c x : C₂)
    (p : P) (a : Fin 2) :
    fderiv ℝ (evalBasis b (stokesAffineMappedPolynomial A c p)) (WithLp.toLp 2 (A x + c))
        (EuclideanSpace.single a 1) =
      eval x (stokesAffineComponentDerivative A p a) := by
  let C := coords
  let B : V →L[ℝ] V := (C.trans (A.symm.trans C.symm)).toLinearMap.toContinuousLinearMap
  have he : evalBasis b (stokesAffineMappedPolynomial A c p) =
      (evalBasis b p) ∘ fun y => B (y - WithLp.toLp 2 c) := by
    funext y
    simp only [Function.comp_apply, evalBasis_basisFun, eval_stokesAffineMappedPolynomial]
    rfl
  let y : V := WithLp.toLp 2 (A x + c)
  have hy : B (y - WithLp.toLp 2 c) = WithLp.toLp 2 x := by
    change WithLp.toLp 2 (A.symm ((A x + c) - c)) = _
    rw [add_sub_cancel_right, LinearEquiv.symm_apply_apply]
  have hB : HasFDerivAt (fun z => B (z - WithLp.toLp 2 c)) B y := by
    simpa only [map_sub] using (B.hasFDerivAt (x := y)).sub_const (B (WithLp.toLp 2 c))
  have hd := (contDiff_evalBasis b p).differentiable (by simp) (B (y - WithLp.toLp 2 c))
  have hp := hd.hasFDerivAt
  change fderiv ℝ _ y _ = _
  rw [he, (hp.comp y hB).fderiv, ContinuousLinearMap.comp_apply, hy,
    eval_stokesAffineComponentDerivative]
  let L := fderiv ℝ (evalBasis b p) (WithLp.toLp 2 x)
  let Lc := L.toLinearMap.comp C.symm.toLinearMap
  change Lc (A.symm (Pi.single a 1)) = _
  rw [LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsingle : (fun i : Fin 2 => if j = i then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext i
    simp [Pi.single_apply, eq_comm]
  rw [smul_eq_mul, hsingle]
  change A.symm (Pi.single a 1) j * L (EuclideanSpace.single j 1) = _
  rw [show EuclideanSpace.single j (1 : ℝ) = b j from (basisFun_toBasis_apply j).symm,
    fderiv_evalBasis_apply_basis, evalBasis_basisFun, WithLp.ofLp_toLp]

variable {Ω : Opens V} (T : Triangulation Ω)

/-- The reference P₂ shape with the same index as the conforming triangular velocity basis. -/
def stokesTriangleP2Reference (j : P₂Index) : P :=
  SimplexLagrange.p2Shape ((Fintype.equivFin (SimplexLagrange.P2Index 2)).symm j)

private theorem triangleP1_eval (i : Fin 3) (x : V) :
    evalBasis b (SimplexLagrange.bary i) x = baryCoord i x := by
  fin_cases i
  · change eval (WithLp.ofLp x) (1 - ∑ j : Fin 2, X j) = 1 - x 0 - x 1
    simp [Fin.sum_univ_two]
    ring
  · exact eval_X 0
  · exact eval_X 1

private theorem triangleMappedPolynomial_eq_shape (e : T.elems) (p : P) (y : V) :
    evalBasis b (stokesAffineMappedPolynomial (stokesTriangleQuadratureMap T e)
      (WithLp.ofLp (e.val 0)) p) y =
        evalBasis b p ((T.linearPart e).symm (y - e.val 0)) := by
  simp only [evalBasis_basisFun, eval_stokesAffineMappedPolynomial]
  rfl

/-- For the concrete P₂ velocity shape on a triangle, each physical coordinate derivative
at the image of a reference point equals the reference polynomial with inverse-Jacobian
coefficients. This is (1.40) for each velocity component used in (3.41)–(3.42). -/
theorem stokesMappedBasisDerivatives (e : T.elems) (j : P₂Index) (a : Fin 2) (x : C₂) :
    fderiv ℝ (fun y => quadraticTriangleShape j ((T.linearPart e).symm (y - e.val 0)))
        (T.linearPart e (WithLp.toLp 2 x) + e.val 0) (EuclideanSpace.single a 1) =
      eval x (stokesAffineComponentDerivative (stokesTriangleQuadratureMap T e)
        (stokesTriangleP2Reference j) a) := by
  have hshape :
      (fun y => quadraticTriangleShape j ((T.linearPart e).symm (y - e.val 0))) =
        evalBasis b (stokesAffineMappedPolynomial (stokesTriangleQuadratureMap T e)
          (WithLp.ofLp (e.val 0)) (stokesTriangleP2Reference j)) :=
    funext fun y => (triangleMappedPolynomial_eq_shape T e _ y).symm
  rw [hshape]
  exact fderiv_stokesAffineMappedPolynomial _ _ _ _ _

local notation "M" => StokesElementPartition.ofTriangulation T
local notation "pNode" =>
  triangleGlobalNode T (ConformingTriangleElement.node (conformingTriangleP1 T))
local notation "vNode" =>
  triangleGlobalNode T (ConformingTriangleElement.node (conformingTriangleP2 T))

/-- The pressure nodal family obtained by taking the volume representatives of the
conforming triangular P₁ nodal basis. -/
def stokesTriangleP1PressureBasis (i : TriangleGlobalNode T (conformingTriangleP1 T).node) :
    StokesPressure Ω :=
  SobolevMultiIndex.weakDeriv (globalNodalBasis (conformingTriangleP1 T) i).val 0

private theorem triangleNodalBasis_ae_eq (e : T.elems) {k n : ℕ}
    (F : ConformingTriangleElement T k n) (j : Fin n) :
    SobolevMultiIndex.fn (globalNodalBasis F (triangleGlobalNode T F.node e j)).val
      =ᵐ[volume.restrict (T.K e)] fun y => F.shape j ((T.linearPart e).symm (y - e.val 0)) := by
  have h := T.fn_ae_eq_polySpaceRep 2 (globalNodalBasis F (triangleGlobalNode T F.node e j))
  refine (h.filter_mono (ae_mono (Measure.restrict_mono (T.K_subset e) le_rfl))).trans ?_
  filter_upwards [ae_restrict_mem (T.isOpen_K e).measurableSet] with y hy
  exact globalNodalBasis_on_incident_cell F e j (T.K_subset_closedK e hy)

private theorem trianglePressure_ae_eq (e : T.elems) (i : Fin 3) :
    (stokesTriangleP1PressureBasis T (pNode e i) : V → ℝ) =ᵐ[volume.restrict (T.K e)]
      evalBasis b (stokesAffineMappedPolynomial (stokesTriangleQuadratureMap T e)
        (WithLp.ofLp (e.val 0)) (SimplexLagrange.bary i)) := by
  rw [stokesTriangleP1PressureBasis, SobolevMultiIndex.weakDeriv_zero]
  refine (triangleNodalBasis_ae_eq T e (conformingTriangleP1 T) i).trans (.of_forall fun y => ?_)
  rw [triangleMappedPolynomial_eq_shape, triangleP1_eval]
  rfl

private theorem triangleVelocity_ae_eq (e : T.elems) (j : P₂Index) :
    SobolevMultiIndex.fn (globalNodalBasis (conformingTriangleP2 T) (vNode e j)).val
      =ᵐ[volume.restrict (T.K e)]
      evalBasis b (stokesAffineMappedPolynomial (stokesTriangleQuadratureMap T e)
        (WithLp.ofLp (e.val 0)) (stokesTriangleP2Reference j)) := by
  refine (triangleNodalBasis_ae_eq T e (conformingTriangleP2 T) j).trans (.of_forall fun y => ?_)
  exact (triangleMappedPolynomial_eq_shape T e _ y).symm

variable {K : Type*} [Fintype K] {w : K → ℝ} {x : K → C₂}

/-- A degree-two reference rule computes the physical triangular P₁ pressure mass entry.
The pressure values in the sum are the reference barycentric polynomials at the rule's
nodes, and the weights carry the absolute Jacobian determinant. -/
theorem stokesTriangleP1PressureMass_quadrature (e : T.elems) (i j : Fin 3)
    (hQ : IsExactOn (volume.restrict Quadrature.refTriangle) w x 2) :
    let A := stokesTriangleQuadratureMap T e
    stokesElementPressureMass M (stokesTriangleP1PressureBasis T) pNode e i j =
      ∑ l, (|LinearMap.det A.toLinearMap| * w l) *
        (eval (x l) (SimplexLagrange.bary i) * eval (x l) (SimplexLagrange.bary j)) := by
  dsimp only
  let A := stokesTriangleQuadratureMap T e
  let c := WithLp.ofLp (e.val 0)
  have hdeg (r : Fin 3) : (stokesAffineMappedPolynomial A c (SimplexLagrange.bary r)).totalDegree ≤
      1 := (totalDegree_stokesAffineMappedPolynomial_le _ _ _).trans
        (SimplexLagrange.totalDegree_bary r)
  rw [stokesElementPressureMass_quadrature M _ pNode e i j (hdeg i) (hdeg j)
    (trianglePressure_ae_eq T e i) (trianglePressure_ae_eq T e j) (stokesTriangleQuadrature T e hQ)]
  dsimp only [A, c]
  simp only [eval_stokesAffineMappedPolynomial_forward]

/-- A degree-two reference rule computes each physical triangular P₂–P₁ component
divergence entry of (3.41)–(3.42), using the cellwise weak derivative of the conforming
velocity basis and the pressure basis value. The sum includes the negative sign of the
Stokes divergence block and the absolute determinant scaling. -/
theorem stokesTriangleP2P1ComponentDivergence_quadrature (e : T.elems) (a : Fin 2)
    (i : Fin 3) (j : P₂Index) (hQ : IsExactOn (volume.restrict Quadrature.refTriangle) w x 2) :
    let A := stokesTriangleQuadratureMap T e
    stokesElementComponentDivergence M a (stokesTriangleP1PressureBasis T)
        (fun l => (globalNodalBasis (conformingTriangleP2 T) l).val) pNode vNode e i j =
      -(∑ l, (|LinearMap.det A.toLinearMap| * w l) *
        (eval (x l) (SimplexLagrange.bary i) *
          eval (x l) (stokesAffineComponentDerivative A (stokesTriangleP2Reference j) a))) := by
  dsimp only
  let A := stokesTriangleQuadratureMap T e
  let c := WithLp.ofLp (e.val 0)
  let p := stokesAffineMappedPolynomial A c (SimplexLagrange.bary i)
  let q := stokesAffineMappedPolynomial A c (stokesTriangleP2Reference j)
  have hp : p.totalDegree ≤ 1 := (totalDegree_stokesAffineMappedPolynomial_le _ _ _).trans
    (SimplexLagrange.totalDegree_bary i)
  have hq : q.totalDegree ≤ 2 := (totalDegree_stokesAffineMappedPolynomial_le _ _ _).trans
    (SimplexLagrange.totalDegree_p2Shape _)
  have hderiv (z : C₂) :
      eval (A z + c) (pderiv a q) =
        eval z (stokesAffineComponentDerivative A (stokesTriangleP2Reference j) a) := by
    have h := fderiv_evalBasis_apply_basis b q (WithLp.toLp 2 (A z + c)) a
    rw [basisFun_toBasis_apply,
      fderiv_stokesAffineMappedPolynomial A c z (stokesTriangleP2Reference j) a,
      evalBasis_basisFun, WithLp.ofLp_toLp] at h
    exact h.symm
  rw [stokesElementComponentDivergence_quadrature M a (stokesTriangleP1PressureBasis T)
    (fun l => (globalNodalBasis (conformingTriangleP2 T) l).val) pNode vNode e i j hp hq
    (trianglePressure_ae_eq T e i) (triangleVelocity_ae_eq T e j)
    (stokesTriangleQuadrature T e hQ)]
  dsimp only [p, A, c] at hderiv ⊢
  simp only [eval_stokesAffineMappedPolynomial_forward, hderiv]

section AffineQuadrilateral

local notation "μ" => OrthogonalPolynomial.legendreMeasure
local notation "q₁" => quadrilateralTensorPolynomial q1Axis
local notation "q₂" => quadrilateralTensorPolynomial q2Axis

variable {m : ℕ} {ω z : Fin m → ℝ}
variable (v : Fin 4 → V)
variable (hv : v 0 + v 2 = v 1 + v 3) (hJ : (quadrilateralJacobian v 0).det ≠ 0)

include hv hJ in
/-- A tensor rule exact to degree two on each axis integrates the physical $Q_1$ pressure
mass entry on a nondegenerate parallelogram, with the absolute determinant scaling. -/
theorem stokesAffineQ1PressureMass_quadrature (i j : Fin 2 → Fin 2)
    (hQ : Quadrature.IsExactOnMeasure μ ω z 2) :
    (∫ y in quadrilateralCell v,
      quadrilateralAffineMappedPolynomial v (q₁ i) y *
        quadrilateralAffineMappedPolynomial v (q₁ j) y) =
      |(quadrilateralJacobian v 0).det| *
        quadrilateralGaussRule ω z (fun x => eval x (q₁ i) * eval x (q₁ j)) :=
  quadrilateralAffineLoadGauss v hv hJ hQ
    (degreeOf_quadrilateralTensorPolynomial_le q1Axis_injective i)
    (degreeOf_quadrilateralTensorPolynomial_le q1Axis_injective j) le_rfl

private theorem degreeOf_component_le (J : Matrix (Fin 2) (Fin 2) ℝ) (p : P)
    (a i : Fin 2) : (triangleGradientPolynomial J p a).degreeOf i ≤ p.degreeOf i := by
  unfold triangleGradientPolynomial
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ =>
    (degreeOf_C_mul_le _ _ _).trans ?_)
  rw [degreeOf_le_iff]
  intro e he
  have hm := monomial_le_degreeOf i (add_single_mem_support_of_mem_support_pderiv he)
  rw [Finsupp.add_apply] at hm
  exact (Nat.le_add_right _ _).trans hm

include hv hJ in
private theorem fderiv_quadrilateralAffineMappedPolynomial (p : P) (a : Fin 2) (x : C₂) :
    fderiv ℝ (quadrilateralAffineMappedPolynomial v p)
        (quadrilateralElementMap v (WithLp.toLp 2 x)) (EuclideanSpace.single a 1) =
      eval x (triangleGradientPolynomial (quadrilateralJacobian v 0)⁻¹ p a) := by
  let y : V := WithLp.toLp 2 x
  have hd : Differentiable ℝ (quadrilateralAffineMappedPolynomial v p) :=
    ((contDiff_evalBasis b p).differentiable (by simp)).comp
      ((((quadrilateralJacobian v 0)ᵀ)⁻¹.toEuclideanLin.toContinuousLinearMap).differentiable.comp
        (differentiable_id.sub_const _))
  have hJy : (quadrilateralJacobian v y).det ≠ 0 := by
    rwa [quadrilateralJacobian_of_parallelogram v hv y]
  have hg := quadrilateralElement_gradient_inverse v y hJy (hd _)
  rw [quadrilateralAffineMappedPolynomial_pullback v hv hJ p,
    quadrilateralJacobian_of_parallelogram v hv y] at hg
  change fderiv ℝ _ (quadrilateralElementMap v y) _ = _
  rw [← inner_gradient_left, hg, EuclideanSpace.inner_single_right,
    ← eval_triangleGradientPolynomial]
  simp [y]

private theorem integral_referenceSquare_coordinates (g : V → ℝ) :
    (∫ y in quadrilateralReferenceCell, g y) =
      ∫ x in quadrilateralReferenceSquare, g (WithLp.toLp 2 x) := by
  let e := (MeasurableEquiv.toLp 2 C₂).symm
  exact (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb e.measurableEmbedding
    (fun x => g (WithLp.toLp 2 x)) quadrilateralReferenceSquare

include hv hJ in
/-- The signed $Q_2$–$Q_1$ component divergence entry on a nondegenerate parallelogram
is integrated exactly by tensor quadrature of axis degree three. The derivative of the
physical velocity shape pulls back to the inverse-Jacobian combination of the reference
partials, and the absolute determinant scales the integral. -/
theorem stokesAffineQ2Q1ComponentDivergence_quadrature
    (a : Fin 2) (i : Fin 2 → Fin 2) (j : Fin 2 → Fin 3)
    (hQ : Quadrature.IsExactOnMeasure μ ω z 3) :
    -(∫ y in quadrilateralCell v, quadrilateralAffineMappedPolynomial v (q₁ i) y *
      fderiv ℝ (quadrilateralAffineMappedPolynomial v (q₂ j)) y (EuclideanSpace.single a 1)) =
      -(|(quadrilateralJacobian v 0).det| * quadrilateralGaussRule ω z
        (fun x => eval x (q₁ i) *
          eval x (triangleGradientPolynomial (quadrilateralJacobian v 0)⁻¹ (q₂ j) a))) := by
  let d := triangleGradientPolynomial (quadrilateralJacobian v 0)⁻¹ (q₂ j) a
  have hdeg (k : Fin 2) : ((q₁ i) * d).degreeOf k ≤ 3 :=
    (degreeOf_mul_le _ _ _).trans (add_le_add
      (degreeOf_quadrilateralTensorPolynomial_le q1Axis_injective i k)
      ((degreeOf_component_le _ _ _ _).trans
        (degreeOf_quadrilateralTensorPolynomial_le q2Axis_injective j k)))
  rw [quadrilateralElement_integral v
    (quadrilateralAffineReferenceCoords_leftInverse v hv hJ).injective.injOn]
  simp only [quadrilateralJacobian_of_parallelogram v hv]
  rw [integral_const_mul, integral_referenceSquare_coordinates]
  have hp (x : C₂) : quadrilateralAffineMappedPolynomial v (q₁ i)
      (quadrilateralElementMap v (WithLp.toLp 2 x)) = eval x (q₁ i) := by
    simpa only [Function.comp_apply, evalBasis_basisFun, WithLp.ofLp_toLp] using
      congrFun (quadrilateralAffineMappedPolynomial_pullback v hv hJ (q₁ i)) (WithLp.toLp 2 x)
  simp only [hp, fderiv_quadrilateralAffineMappedPolynomial v hv hJ]
  rw [← show quadrilateralGaussRule ω z (fun x => eval x (q₁ i) * eval x d) =
      ∫ x in quadrilateralReferenceSquare, eval x (q₁ i) * eval x d by
    simpa only [map_mul] using quadrilateralGaussRule_exact hQ _ hdeg]

end AffineQuadrilateral

end

end ElmanSilvesterWathen.Chapter03
