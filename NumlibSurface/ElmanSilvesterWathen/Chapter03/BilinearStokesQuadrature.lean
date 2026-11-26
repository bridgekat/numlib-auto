/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralMappedShapes

/-! # Exact Stokes element quadrature on bilinear quadrilaterals

A strictly convex bilinear quadrilateral of either orientation admits exact tensor
Gauss integration of the pressure mass and the signed component divergence.
The absolute Jacobian determinant is affine on the reference cell. In the
divergence integral it combines with the inverse Jacobian to give the signed
adjugate, whose columns depend on the corresponding reference coordinate only.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Filter Matrix MeasureTheory MvPolynomial Set
open SobolevMultiIndex
open scoped Gradient

noncomputable section

local notation "V" => FlowSpace 2
local notation "C₂" => Fin 2 → ℝ
local notation "P" => MvPolynomial (Fin 2) ℝ
local notation "μ" => OrthogonalPolynomial.legendreMeasure
local notation "q₁" => quadrilateralTensorPolynomial q1Axis
local notation "q₂" => quadrilateralTensorPolynomial q2Axis

private def jacobianOrientation (v : Fin 4 → V) : ℝ :=
  if 0 < (quadrilateralJacobian v 0).det then 1 else -1

private theorem zero_mem_quadrilateralReferenceCell : (0 : V) ∈ quadrilateralReferenceCell := by
  intro i
  simp

private theorem abs_jacobian_eq {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
    {x : V} (hx : x ∈ quadrilateralReferenceCell) :
    |(quadrilateralJacobian v x).det| =
      jacobianOrientation v * (quadrilateralJacobian v x).det := by
  rcases quadrilateralJacobian_sign_of_convex_vertices hv with h | h
  · rw [abs_of_pos (h x hx), jacobianOrientation,
      ite_eq_left (h 0 zero_mem_quadrilateralReferenceCell), one_mul]
  · rw [abs_of_neg (h x hx), jacobianOrientation,
      ite_eq_right (h 0 zero_mem_quadrilateralReferenceCell).not_gt, neg_one_mul]

private def jacobianDetPolynomial (v : Fin 4 → V) : P :=
  C (quadrilateralJacobian v 0).det +
    X 0 * C ((quadrilateralJacobian v (EuclideanSpace.single 0 1)).det -
      (quadrilateralJacobian v 0).det) +
    X 1 * C ((quadrilateralJacobian v (EuclideanSpace.single 1 1)).det -
      (quadrilateralJacobian v 0).det)

private theorem eval_jacobianDetPolynomial (v : Fin 4 → V) (x : V) :
    eval x.ofLp (jacobianDetPolynomial v) = (quadrilateralJacobian v x).det := by
  simp [jacobianDetPolynomial, quadrilateralJacobian_det v x]

private theorem degreeOf_jacobianDetPolynomial (v : Fin 4 → V) (k : Fin 2) :
    (jacobianDetPolynomial v).degreeOf k ≤ 1 := by
  unfold jacobianDetPolynomial
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · apply (degreeOf_add_le _ _ _).trans
    apply max_le
    · simp [degreeOf_C]
    · exact (degreeOf_mul_C_le _ _ _).trans (by rw [degreeOf_X]; split <;> decide)
  · exact (degreeOf_mul_C_le _ _ _).trans (by rw [degreeOf_X]; split <;> decide)

private theorem integral_referenceSquare (g : V → ℝ) :
    (∫ y in quadrilateralReferenceCell, g y) =
      ∫ x in quadrilateralReferenceSquare, g (WithLp.toLp 2 x) := by
  let e := (MeasurableEquiv.toLp 2 C₂).symm
  exact (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb e.measurableEmbedding
    (fun x => g (WithLp.toLp 2 x)) quadrilateralReferenceSquare

private theorem gauss_congr_on_referenceCell {m : ℕ} {w z : Fin m → ℝ}
    (hz : ∀ i, z i ∈ Icc (-1 : ℝ) 1) {f g : C₂ → ℝ}
    (he : ∀ x : V, x ∈ quadrilateralReferenceCell → f x.ofLp = g x.ofLp) :
    quadrilateralGaussRule w z f = quadrilateralGaussRule w z g := by
  unfold quadrilateralGaussRule
  refine Finset.sum_congr rfl fun ij _ => ?_
  congr 1
  apply he (WithLp.toLp 2 ![z ij.1, z ij.2])
  intro j
  fin_cases j
  · exact hz ij.1
  · exact hz ij.2

/-- The $Q_1$ pressure mass matrix on a strictly convex bilinear quadrilateral is
integrated exactly by any tensor Gauss rule exact to degree three in each axis.
The determinant is evaluated at each quadrature point. -/
theorem stokesBilinearQ1PressureMass_quadrature {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (i j : Fin 2 → Fin 2)
    {m : ℕ} {w z : Fin m → ℝ} (hQ : Quadrature.IsExactOnMeasure μ w z 3)
    (hz : ∀ i, z i ∈ Icc (-1 : ℝ) 1) :
    (∫ y in quadrilateralCell v,
      quadrilateralMappedPolynomial hv (q₁ i) y * quadrilateralMappedPolynomial hv (q₁ j) y) =
      quadrilateralGaussRule w z (fun x => |(quadrilateralJacobian v (WithLp.toLp 2 x)).det| *
        (eval x (q₁ i) * eval x (q₁ j))) := by
  let p : P := C (jacobianOrientation v) * jacobianDetPolynomial v * q₁ i * q₁ j
  have hp (k : Fin 2) : p.degreeOf k ≤ 3 := by
    unfold p
    refine (degreeOf_mul_le _ _ _).trans (add_le_add ?_
      (degreeOf_quadrilateralTensorPolynomial_le q1Axis_injective j k))
    exact (degreeOf_mul_le _ _ _).trans (add_le_add
      ((degreeOf_C_mul_le _ _ _).trans (degreeOf_jacobianDetPolynomial v k))
      (degreeOf_quadrilateralTensorPolynomial_le q1Axis_injective i k))
  have he (x : V) (hx : x ∈ quadrilateralReferenceCell) :
      eval x.ofLp p = |(quadrilateralJacobian v x).det| *
        (eval x.ofLp (q₁ i) * eval x.ofLp (q₁ j)) := by
    dsimp only [p]
    rw [map_mul, map_mul, map_mul, MvPolynomial.eval_C, eval_jacobianDetPolynomial,
      abs_jacobian_eq hv hx]
    ring
  rw [quadrilateralElement_integral v (quadrilateralMap_injOn_of_convex_vertices hv),
    ← gauss_congr_on_referenceCell hz (f := fun x => eval x p)
      (by simpa only [WithLp.toLp_ofLp] using he), quadrilateralGaussRule_exact hQ p hp,
    ← integral_referenceSquare (fun x : V => eval x.ofLp p)]
  apply setIntegral_congr_fun isCompact_quadrilateralReferenceCell.isClosed.measurableSet
  intro x hx
  dsimp only
  rw [quadrilateralMappedPolynomial_pullback hv _ hx,
    quadrilateralMappedPolynomial_pullback hv _ hx, he x hx]

private def jacobianAdjugatePolynomial (v : Fin 4 → V) (a j : Fin 2) : P :=
  C ((quadrilateralJacobian v 0).adjugate a j) +
    X j * C ((quadrilateralJacobian v (EuclideanSpace.single j 1)).adjugate a j -
      (quadrilateralJacobian v 0).adjugate a j)

private theorem eval_jacobianAdjugatePolynomial (v : Fin 4 → V) (a j : Fin 2) (x : V) :
    eval x.ofLp (jacobianAdjugatePolynomial v a j) =
      (quadrilateralJacobian v x).adjugate a j := by
  fin_cases a <;> fin_cases j <;>
    simp [jacobianAdjugatePolynomial, Matrix.adjugate_fin_two, quadrilateralJacobian,
      EuclideanSpace.single, Fin.isValue] <;> ring

private theorem degreeOf_jacobianAdjugatePolynomial (v : Fin 4 → V) (a j k : Fin 2) :
    (jacobianAdjugatePolynomial v a j).degreeOf k ≤ if j = k then 1 else 0 := by
  unfold jacobianAdjugatePolynomial
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · simp [degreeOf_C]
  · apply (degreeOf_mul_C_le _ _ _).trans
    by_cases hj : j = k
    · subst k
      simp
    · simp [degreeOf_X, hj, Ne.symm hj]

private theorem degreeOf_adjugate_mul_pderiv (v : Fin 4 → V) (a j k : Fin 2)
    (p : P) (hp : p.degreeOf k ≤ 2) :
    (jacobianAdjugatePolynomial v a j * pderiv j p).degreeOf k ≤ 2 := by
  have h (e : Fin 2 →₀ ℕ) (he : e ∈ (pderiv j p).support) :
      e k + (if j = k then 1 else 0) ≤ 2 := by
    have hm := (monomial_le_degreeOf k
      (add_single_mem_support_of_mem_support_pderiv he)).trans hp
    simpa [Finsupp.single_apply] using hm
  refine (degreeOf_mul_le _ _ _).trans
    ((Nat.add_le_add_right (degreeOf_jacobianAdjugatePolynomial v a j k) _).trans ?_)
  by_cases hj : j = k
  · have hle : (pderiv j p).degreeOf k ≤ 1 := by
      apply degreeOf_le_iff.mpr
      intro e he
      have he' := h e he
      simp only [hj, ite_true] at he'
      omega
    simpa [hj] using Nat.add_le_add_left hle 1
  · have hle : (pderiv j p).degreeOf k ≤ 2 := by
      apply degreeOf_le_iff.mpr
      intro e he
      simpa [hj] using h e he
    simpa [hj] using hle

private def jacobianAdjugateGradient (v : Fin 4 → V) (p : P) (a : Fin 2) : P :=
  ∑ j, jacobianAdjugatePolynomial v a j * pderiv j p

private theorem eval_jacobianAdjugateGradient (v : Fin 4 → V) (p : P) (a : Fin 2) (x : V) :
    eval x.ofLp (jacobianAdjugateGradient v p a) =
      ((quadrilateralJacobian v x).adjugate.toEuclideanLin
        (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis p) x)) a := by
  rw [← eval_triangleGradientPolynomial]
  simp only [jacobianAdjugateGradient, triangleGradientPolynomial, map_sum, map_mul,
    MvPolynomial.eval_C, eval_jacobianAdjugatePolynomial]

private theorem degreeOf_jacobianAdjugateGradient (v : Fin 4 → V) (p : P) (a k : Fin 2)
    (hp : p.degreeOf k ≤ 2) :
    (jacobianAdjugateGradient v p a).degreeOf k ≤ 2 :=
  (degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun j _ => degreeOf_adjugate_mul_pderiv v a j k p hp)

private theorem jacobian_abs_mul_inv_apply {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {x : V} (hx : x ∈ quadrilateralReferenceCell)
    (g : V) (a : Fin 2) :
    |(quadrilateralJacobian v x).det| * ((quadrilateralJacobian v x)⁻¹.toEuclideanLin g) a =
      jacobianOrientation v * ((quadrilateralJacobian v x).adjugate.toEuclideanLin g) a := by
  have hd := quadrilateralJacobian_det_ne_zero_of_convex_vertices hv x hx
  rw [abs_jacobian_eq hv hx, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.toEuclideanLin_apply, Matrix.toEuclideanLin_apply, Matrix.smul_mulVec, PiLp.toLp_apply,
    Pi.smul_apply,
    smul_eq_mul, ← mul_assoc, mul_assoc (jacobianOrientation v), mul_inv_cancel₀ hd, mul_one]

/-- The signed divergence pairing of a physical biquadratic velocity
component and a bilinear pressure shape on a strictly convex bilinear
quadrilateral is exact under a degree-three tensor Gauss rule. The velocity
is represented by its weak $H^1$ derivative on the open cell. -/
theorem stokesBilinearQ2Q1ComponentDivergence_quadrature {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (a : Fin 2)
    (i : Fin 2 → Fin 2) (j : Fin 2 → Fin 3)
    (u : SobolevEuclidean 2 1 2 (quadrilateralOpenCell v))
    (hu : fn u =ᵐ[volume.restrict (quadrilateralOpenCell v : Set V)]
      quadrilateralMappedPolynomial hv (q₂ j))
    {m : ℕ} {w z : Fin m → ℝ} (hQ : Quadrature.IsExactOnMeasure μ w z 3)
    (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1) :
    -(∫ y in (quadrilateralOpenCell v : Set V),
        quadrilateralMappedPolynomial hv (q₁ i) y *
          weakDeriv u (MultiIndexLE.single a) y) =
      -quadrilateralGaussRule w z (fun x =>
        |(quadrilateralJacobian v (WithLp.toLp 2 x)).det| *
          (eval x (q₁ i) * eval x
            (triangleGradientPolynomial (quadrilateralJacobian v (WithLp.toLp 2 x))⁻¹
              (q₂ j) a))) := by
  let p : P := C (jacobianOrientation v) * q₁ i * jacobianAdjugateGradient v (q₂ j) a
  have hp (k : Fin 2) : p.degreeOf k ≤ 3 := (degreeOf_mul_le _ _ _).trans
    (add_le_add ((degreeOf_C_mul_le _ _ _).trans
      (degreeOf_quadrilateralTensorPolynomial_le q1Axis_injective i k))
      (degreeOf_jacobianAdjugateGradient v _ a k
        (degreeOf_quadrilateralTensorPolynomial_le q2Axis_injective j k)))
  let D := quadrilateralOpenCell v
  obtain ⟨U, hU, hEq, hGrad⟩ := quadrilateralMappedPolynomial_exists_contDiff hv (q₂ j)
  have hfn : fn u =ᵐ[volume.restrict (D : Set V)] U := hu.trans
    ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ hy => (hEq (interior_subset hy)).symm)
  have hd := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn D hU.contDiffOn hfn a
  have he (x : V) (hx : x ∈ quadrilateralReferenceCell) :
      eval x.ofLp p = |(quadrilateralJacobian v x).det| * (eval x.ofLp (q₁ i) *
        eval x.ofLp (triangleGradientPolynomial (quadrilateralJacobian v x)⁻¹ (q₂ j) a)) := by
    dsimp only [p]
    rw [map_mul, map_mul, MvPolynomial.eval_C, eval_jacobianAdjugateGradient,
      eval_triangleGradientPolynomial, ← mul_left_comm, jacobian_abs_mul_inv_apply hv hx]
    ring
  rw [← gauss_congr_on_referenceCell hz (f := fun x => eval x p)
      (by simpa only [WithLp.toLp_ofLp] using he), quadrilateralGaussRule_exact hQ p hp,
    ← integral_referenceSquare (fun x : V => eval x.ofLp p)]
  congr 1
  calc
    _ = ∫ y in (D : Set V), quadrilateralMappedPolynomial hv (q₁ i) y *
        fderiv ℝ U y (EuclideanSpace.single a 1) := by
      apply integral_congr_ae
      filter_upwards [hd] with y hy
      rw [hy]
    _ = ∫ y in quadrilateralCell v, quadrilateralMappedPolynomial hv (q₁ i) y *
        fderiv ℝ U y (EuclideanSpace.single a 1) := by
      rw [volume_restrict_quadrilateralOpenCell hv]
    _ = ∫ x in quadrilateralReferenceCell, eval x.ofLp p := by
      rw [quadrilateralElement_integral v (quadrilateralMap_injOn_of_convex_vertices hv)]
      apply setIntegral_congr_fun isCompact_quadrilateralReferenceCell.isClosed.measurableSet
      intro x hx
      dsimp only
      rw [quadrilateralMappedPolynomial_pullback hv _ hx, ← inner_gradient_left,
        EuclideanSpace.inner_single_right, hGrad x hx, he x hx, eval_triangleGradientPolynomial]
      simp

end

end ElmanSilvesterWathen.Chapter03
