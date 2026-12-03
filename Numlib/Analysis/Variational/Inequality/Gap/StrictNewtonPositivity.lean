/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.StrictMultipliers
import Numlib.Analysis.Variational.Inequality.Gap.TangentNewtonPositivity

/-!
# D-gap model positivity at a strictly complementary solution
-/

open Constrained ContinuousLinearMap Set

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {g : κ → E → ℝ} {F : E → E} {x : E} {a b : ℝ}

/-- For a strictly positive multiplier on the independent active constraints,
the two projection models use the same tangent space and unscaled Hessian.
Their D-gap gradient model is a symmetric positive definite singleton. -/
theorem gradientNewtonModels_eq_singleton_of_strictMultiplier
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (ha : 0 < a) (hab : a < b)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (J : Finset κ) (hJ : (J : Set κ) = activeSet g x)
    (hI : LinearIndependent ℝ (fun j : J => gradient (g j) x))
    (l : EuclideanSpace ℝ J) (hl : ∀ j, 0 < l j)
    (hstat : supportedGradientMap g J x l = -F x)
    (hD : (fderiv ℝ F x : E →ₗ[ℝ] E).IsCoercive) :
    ∃ M : E →L[ℝ] E, gradientNewtonModels hg hcv F a b x = {M} ∧
      (M : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  let D := fderiv ℝ F x
  let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap g J x
  let S := LinearMap.ker T.adjoint
  let H := (projectionNewtonMetric g J x l - LinearMap.id).toContinuousLinearMap
  have hH : H.IsPositive := by
    refine ⟨(projectionNewtonMetric_isSymmetric hg J x l).sub LinearMap.IsSymmetric.id, ?_⟩
    intro v
    change 0 ≤ inner ℝ (projectionNewtonMetric g J x l v - v) v
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_nonneg]
    have h := projectionNewtonMetric_isCoerciveWith_one hg hcv J x l (fun j => (hl j).le) v
    exact (one_mul _).symm.le.trans h
  let G (c : ℝ) := projectionNewtonMetric g J x (c⁻¹ • l)
  have hG (c : ℝ) (hc : 0 < c) : (G c).IsCoercive :=
    ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv J x (c⁻¹ • l)
      (fun j => mul_nonneg (inv_nonneg.mpr hc.le) (hl j).le)⟩
  have hT : Function.Injective T := (supportedGradientMap_injective_iff g J x).mpr hI
  let P (c : ℝ) (hc : 0 < c) := schurProjectionOperator (G c) (hG c hc) T hT
  have hFamily (c : ℝ) (hc : 0 < c) :
      projectionNewtonOperators hg hcv (projectedInput F c x) = {P c hc} :=
    projectionNewtonOperators_eq_singleton_of_strictMultiplier hg hcv hx J hJ hI l hl hstat hc
  have hMetric (c : ℝ) : G c = LinearMap.id + c⁻¹ • (H : E →ₗ[ℝ] E) := by
    have he : (H : E →ₗ[ℝ] E) =
        ∑ j : J, l j • (Optimization.hessianOperator (g j) x : E →ₗ[ℝ] E) := by
      change projectionNewtonMetric g J x l - LinearMap.id = _
      rw [projectionNewtonMetric, add_sub_cancel_left]
    rw [he]
    simp only [G, projectionNewtonMetric, PiLp.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum]
  have hTan (c : ℝ) (hc : 0 < c) : IsTangentProjectionModel H S c (P c hc) := by
    constructor
    · intro v
      exact (schurProjectionOperator_exists_multiplier (G c) (hG c hc) T hT v).choose_spec.2
    · intro v w hw
      obtain ⟨η, hPrimal, _⟩ := schurProjectionOperator_exists_multiplier (G c) (hG c hc) T hT v
      have hOrth : inner ℝ (T η) w = 0 := by
        rw [← T.adjoint_inner_right, show T.adjoint w = 0 from hw, inner_zero_right]
      change G c (P c hc v) + T η = v at hPrimal
      have he := congrArg (fun z : E => inner ℝ z w) hPrimal
      rw [inner_add_left, hOrth, add_zero] at he
      have hg' : G c (P c hc v) = P c hc v + c⁻¹ • H (P c hc v) :=
        congrArg (fun L : E →ₗ[ℝ] E => L (P c hc v)) (hMetric c)
      rw [hg', inner_add_left, real_inner_smul_left] at he
      have hh := congrArg (fun r : ℝ => c * r) he
      change c * (_ + c⁻¹ * _) = _ at hh
      rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hh
  have hPositive (c : ℝ) (hc : 0 < c) : (P c hc).IsPositive := by
    apply (projectionNewtonOperators_properties hg hcv (projectedInput F c x) (A := P c hc) ?_).1
    rw [hFamily c hc]
    exact mem_singleton _
  have hReg (c : ℝ) (hc : 0 < c) :
      regularizedGradientNewtonModels hg hcv F c x =
        {regularizedGradientNewtonModel c D (P c hc)} := by
    rw [regularizedGradientNewtonModels, hFamily c hc, image_singleton]
  have hb := ha.trans hab
  let M := regularizedGradientNewtonModel a D (P a ha) - regularizedGradientNewtonModel b D (P b hb)
  refine ⟨M, ?_, sub_regularizedGradientNewtonModel_isSymmetricCoercive_of_tangent ha hab hH
    hD (hTan a ha) (hTan b hb) (hPositive a ha) (hPositive b hb)⟩
  apply eq_singleton_iff_unique_mem.mpr
  constructor
  · exact ⟨_, (hReg a ha).symm ▸ mem_singleton _, _, (hReg b hb).symm ▸ mem_singleton _, rfl⟩
  · rintro N ⟨A, hA, B, hB, rfl⟩
    rw [hReg a ha, mem_singleton_iff] at hA
    rw [hReg b hb, mem_singleton_iff] at hB
    rw [hA, hB]

end DGap
