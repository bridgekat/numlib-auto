/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import Numlib.Analysis.InnerProductSpace.Coercive
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.Asymmetric
import Numlib.LinearAlgebra.Matrix.HermitianPart

/-!
# Square-root coordinates for asymmetric projection

The positive square root of the symmetric part of an asymmetric metric
provides the coordinate map for the splitting argument.
-/

open scoped InnerProductSpace Matrix MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isUnit_sqrt_hermitianPart (D : Matrix ι ι ℝ) (hD : (hermitianPart D).PosDef) :
    IsUnit (CFC.sqrt (hermitianPart D)) := by
  have hh : (0 : Matrix ι ι ℝ) ≤ hermitianPart D := hD.posSemidef.nonneg
  have he := CFC.sqrt_mul_sqrt_self (hermitianPart D) hh
  exact isUnit_of_mul_isUnit_left (he ▸ hD.isUnit)

/-- The coordinate map is the Euclidean operator of the positive square root
of the symmetric part of the asymmetric metric. -/
noncomputable def asymmetricProjectionFactor (D : Matrix ι ι ℝ)
    (hD : (hermitianPart D).PosDef) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  let S := CFC.sqrt (hermitianPart D)
  let hS := isUnit_sqrt_hermitianPart D hD
  (LinearEquiv.ofBijective S.toEuclideanLin ⟨
    fun x y he ↦ calc
      x = toEuclideanLin S⁻¹ (toEuclideanLin S x) :=
        (toEuclideanLin_nonsing_inv_mul_apply hS x).symm
      _ = toEuclideanLin S⁻¹ (toEuclideanLin S y) := congrArg (toEuclideanLin S⁻¹) he
      _ = y := toEuclideanLin_nonsing_inv_mul_apply hS y,
    fun x ↦ ⟨toEuclideanLin S⁻¹ x,
      toEuclideanLin_mul_nonsing_inv_apply hS x⟩⟩).toContinuousLinearEquiv

/-- The factor acts by multiplication by the positive square root. -/
theorem asymmetricProjectionFactor_apply (D : Matrix ι ι ℝ) (hD : (hermitianPart D).PosDef)
    (x : EuclideanSpace ℝ ι) :
    asymmetricProjectionFactor D hD x = toEuclideanLin (CFC.sqrt (hermitianPart D)) x := rfl

/-- The inverse factor acts by the inverse of the positive square root. -/
theorem asymmetricProjectionFactor_symm_apply (D : Matrix ι ι ℝ)
    (hD : (hermitianPart D).PosDef) (x : EuclideanSpace ℝ ι) :
    (asymmetricProjectionFactor D hD).symm x =
      toEuclideanLin (CFC.sqrt (hermitianPart D))⁻¹ x := by
  apply (asymmetricProjectionFactor D hD).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, asymmetricProjectionFactor_apply,
    toEuclideanLin_mul_nonsing_inv_apply (isUnit_sqrt_hermitianPart D hD)]

/-- The squared Euclidean norm in the new coordinates is the quadratic
form of the original metric. -/
theorem asymmetricProjectionFactor_quadratic (D : Matrix ι ι ℝ)
    (hD : (hermitianPart D).PosDef) (x : EuclideanSpace ℝ ι) :
    inner ℝ (toEuclideanCLM (n := ι) (𝕜 := ℝ) D x) x =
      ‖asymmetricProjectionFactor D hD x‖ ^ 2 := by
  let S := CFC.sqrt (hermitianPart D)
  have hS₀ : (0 : Matrix ι ι ℝ) ≤ S := CFC.sqrt_nonneg (hermitianPart D)
  have hS : Sᴴ = S := (nonneg_iff_posSemidef.mp hS₀).isHermitian
  have hSS : S * S = hermitianPart D :=
    CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg
  rw [asymmetricProjectionFactor_apply, ← real_inner_self_eq_norm_sq]
  change inner ℝ (toEuclideanLin D x) x = inner ℝ (toEuclideanLin S x) (toEuclideanLin S x)
  rw [← toEuclideanLin_conjTranspose_inner_left S, ← toEuclideanLin_mul_apply, hS, hSS]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, star_trivial]
  exact (dotProduct_mulVec_hermitianPart D (WithLp.ofLp x)).symm

private theorem asymmetricProjectionFactor_symm_adjoint (D : Matrix ι ι ℝ)
    (hD : (hermitianPart D).PosDef) :
    ((asymmetricProjectionFactor D hD).symm : EuclideanSpace ℝ ι →L[ℝ] _).adjoint =
      ((asymmetricProjectionFactor D hD).symm : EuclideanSpace ℝ ι →L[ℝ] _) := by
  let S := CFC.sqrt (hermitianPart D)
  have hS₀ : (0 : Matrix ι ι ℝ) ≤ S := CFC.sqrt_nonneg (hermitianPart D)
  have hS : S.IsHermitian := (nonneg_iff_posSemidef.mp hS₀).isHermitian
  let U : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (asymmetricProjectionFactor D hD).symm
  change U.adjoint = U
  apply LinearMap.IsSymmetric.clm_adjoint_eq
  have he : U.toLinearMap = toEuclideanLin S⁻¹ := by
    apply LinearMap.ext
    intro x
    exact asymmetricProjectionFactor_symm_apply D hD x
  change U.toLinearMap.IsSymmetric
  rw [he]
  exact isSymmetric_toEuclideanLin_iff.mpr hS.inv

/-- The transformed field is the original field conjugated by the inverse
positive square root, with the inverse applied on both sides. -/
theorem linearChangeVIField_asymmetricProjectionFactor (D : Matrix ι ι ℝ)
    (hD : (hermitianPart D).PosDef) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    linearChangeVIField (asymmetricProjectionFactor D hD) F x =
      toEuclideanLin (CFC.sqrt (hermitianPart D))⁻¹
        (F (toEuclideanLin (CFC.sqrt (hermitianPart D))⁻¹ x)) := by
  rw [linearChangeVIField, asymmetricProjectionFactor_symm_adjoint,
    ContinuousLinearEquiv.coe_coe, asymmetricProjectionFactor_symm_apply,
    asymmetricProjectionFactor_symm_apply]

/-- The skew part in the transformed coordinates is the original skew part
multiplied on both sides by the inverse positive square root. -/
theorem normalizedSkewPart_asymmetricProjectionFactor (D : Matrix ι ι ℝ)
    (hD : (hermitianPart D).PosDef) :
    normalizedSkewPart (asymmetricProjectionFactor D hD)
      (toEuclideanCLM (n := ι) (𝕜 := ℝ) D) =
      toEuclideanCLM (n := ι) (𝕜 := ℝ)
        ((CFC.sqrt (hermitianPart D))⁻¹ * (D - hermitianPart D) *
        (CFC.sqrt (hermitianPart D))⁻¹) := by
  let S := CFC.sqrt (hermitianPart D)
  have hS := isUnit_sqrt_hermitianPart D hD
  have hSS : S * S = hermitianPart D := CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg
  apply ContinuousLinearMap.ext
  intro x
  rw [normalizedSkewPart, asymmetricProjectionFactor_symm_adjoint, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, asymmetricProjectionFactor_symm_apply,
    asymmetricProjectionFactor_symm_apply]
  change toEuclideanLin S⁻¹ (toEuclideanLin D (toEuclideanLin S⁻¹ x)) - x =
    toEuclideanLin (S⁻¹ * (D - hermitianPart D) * S⁻¹) x
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, map_sub, LinearMap.sub_apply, map_sub]
  have hcancel :
      toEuclideanLin S⁻¹ (toEuclideanLin (hermitianPart D) (toEuclideanLin S⁻¹ x)) = x := by
    rw [← hSS, toEuclideanLin_mul_apply, toEuclideanLin_mul_nonsing_inv_apply hS,
      toEuclideanLin_nonsing_inv_mul_apply hS]
  rw [hcancel]

end Matrix
