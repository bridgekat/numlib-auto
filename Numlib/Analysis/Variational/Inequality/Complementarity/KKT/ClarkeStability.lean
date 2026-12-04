/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.EndpointStability
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.VertexJacobian
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.MixedBlockModels

/-!
# Nonsingularity of actual Clarke Jacobians and extended strong stability
-/

open Matrix Numlib.Optimization Set Topology

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

variable {G : EuclideanSpace ℝ (κ ⊕ ι) → EuclideanSpace ℝ κ}
  {H : EuclideanSpace ℝ (κ ⊕ ι) → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ (κ ⊕ ι)}

private noncomputable def operatorMatrix : (X →L[ℝ] X) →ₗ[ℝ] Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ where
  toFun A := Matrix.toEuclideanLin.symm A.toLinearMap
  map_add' A B := by
    change Matrix.toEuclideanLin.symm (A.toLinearMap + B.toLinearMap) = _
    rw [map_add]
  map_smul' c A := by
    change Matrix.toEuclideanLin.symm (c • A.toLinearMap) = _
    rw [map_smul]
    rfl

private theorem operatorMatrix_isUnit_iff (A : X →L[ℝ] X) :
    IsUnit (operatorMatrix A) ↔ IsUnit A := by
  let e := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (κ ⊕ ι) ℝ).toBasis
  have he : e (operatorMatrix A) = A.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  constructor
  · intro h
    apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    exact he ▸ h.map e.toRingEquiv
  · intro h
    have hLin := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp h
    rw [← he] at hLin
    have he' : e.toRingEquiv (operatorMatrix A) = e (operatorMatrix A) := rfl
    rw [← he'] at hLin
    simpa only [RingEquiv.symm_apply_apply] using hLin.map e.toRingEquiv.symm

private theorem operatorMatrix_weightedJacobian (w : ι → ℝ × ℝ) :
    operatorMatrix (weightedJacobian G H x w) = rowModel (mixedFieldJacobian G H x) w := by
  let M := mixedFieldJacobian G H x
  let B := assembleResidualRows (Sum.elim (fun i => (EuclideanSpace.proj i).comp (fderiv ℝ G x))
    (fun i => (EuclideanSpace.proj i).comp (fderiv ℝ H x)))
  have he (v : X) : M *ᵥ WithLp.ofLp v = WithLp.ofLp (B v) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v)
  apply Matrix.toEuclideanLin.injective
  change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  ext j
  change weightedJacobian G H x w v j = (rowModel M w *ᵥ WithLp.ofLp v) j
  rw [rowModel, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, he]
  simp only [Matrix.mulVec_diagonal, Pi.add_apply]
  cases j with
  | inl i => simp [weightedJacobian, B]
  | inr i =>
    simp [weightedJacobian, B]
    ring

/-- Extended strong stability using the full Jacobian of the smooth
free equations and the slack field. -/
def hasExtendedStrongStabilityAt (G : X → U) (H : X → V) (x : X) : Prop :=
  let g : ι → ℝ := fun i => -H x i
  let l : ι → ℝ := fun i => x (Sum.inr i)
  HasExtendedStrongStability (mixedFieldJacobian G H x) (positive g l) (biactive g l)
    (residual g l)

/-- Extended strong stability makes all admissible shifted-disk row models nonsingular. -/
theorem isUnit_model_of_extendedStrongStabilityAt
    (h : hasExtendedStrongStabilityAt G H x) {A : X →L[ℝ] X}
    (hA : A ∈ fischerBurmeisterModels G H x) : IsUnit A := by
  obtain ⟨w, hw, hfree, hcomp⟩ := hA
  have he : A = weightedJacobian G H x w := by
    apply ContinuousLinearMap.ext
    intro v
    ext i
    cases i with
    | inl i => exact hfree i v
    | inr i => exact hcomp i v
  rw [← operatorMatrix_isUnit_iff, he, operatorMatrix_weightedJacobian]
  exact isUnit_rowModel_of_extendedStrongStability h (fun i => by simpa using hw i)

/-- At a complementary point, nonsingularity of every shifted-disk
Fischer–Burmeister model implies extended strong stability. -/
theorem extendedStrongStabilityAt_of_all_models_isUnit
    (hComp : ∀ i, fischerBurmeister (x (Sum.inr i)) (H x i) = 0)
    (hUnit : ∀ A ∈ fischerBurmeisterModels G H x, IsUnit A) :
    hasExtendedStrongStabilityAt G H x := by
  let g : ι → ℝ := fun i => -H x i
  let l : ι → ℝ := fun i => x (Sum.inr i)
  change HasExtendedStrongStability (mixedFieldJacobian G H x) (positive g l)
    (biactive g l) (residual g l)
  apply extendedStrongStability_of_all_rowModels_isUnit
    (fun i => by simpa only [g, l, neg_neg] using hComp i)
  intro w hw
  rw [← operatorMatrix_weightedJacobian (G := G) (H := H) (x := x) w,
    operatorMatrix_isUnit_iff]
  exact hUnit _ ⟨w, fun i => by simpa only [g, l, neg_neg] using hw i,
    fun i v => rfl, fun i v => rfl⟩

/-- Extended strong stability makes the actual Clarke Jacobians nonsingular. -/
theorem isUnit_clarke_of_extendedStrongStabilityAt
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (h : hasExtendedStrongStabilityAt G H x)
    {D : Set X} (hx : x ∈ D) {A : X →L[ℝ] X}
    (hA : A ∈ clarkeJacobianWithin (mixedFischerBurmeisterResidual G H) D x) : IsUnit A :=
  isUnit_model_of_extendedStrongStabilityAt h
    (clarkeJacobianWithin_subset_fischerBurmeisterModels hG hH hx hA)

omit [Fintype κ] [DecidableEq κ] in
private theorem selectedWeights_of_complementarity {g l : ι → ℝ}
    (hg : ∀ i, g i = -H x i) (hl : ∀ i, l i = x (Sum.inr i))
    (hComp : ∀ i, fischerBurmeister (l i) (-g i) = 0)
    (J : Finset ι) (hJ : J ⊆ biactive g l) :
    selectWeights H x (↑(positive g l ∪ J) : Set ι) = vertexWeights (positive g l ∪ J) := by
  classical
  funext i
  by_cases hi : mixedResidualCoordinate H i x = 0
  · simp [selectWeights, hi, vertexWeights]
  · have hw := vertexWeights_admissible hComp J hJ i
    have he : (l i, -g i) = mixedResidualCoordinate H i x := by
      simp [hg i, hl i, mixedResidualCoordinate]
    rw [he] at hw
    simp only [selectWeights, ite_eq_right hi]
    exact (hw.2 hi).symm

private theorem positive_det_product_of_clarke_units
    {A B : X →L[ℝ] X} {R : X → X}
    (hC : ∀ J ∈ clarkeJacobianWithin R univ x, IsUnit J)
    (hA : A ∈ clarkeJacobianWithin R univ x) (hB : B ∈ clarkeJacobianWithin R univ x) :
    0 < (operatorMatrix A).det * (operatorMatrix B).det := by
  let f (t : ℝ) := (operatorMatrix ((1 - t) • A + t • B)).det
  have hPath : Continuous (fun t : ℝ => (1 - t) • A + t • B) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hM : Continuous (operatorMatrix : (X →L[ℝ] X) → Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun C : X →L[ℝ] X => Matrix.toEuclideanLin.symm C.toLinearMap i j)
    simp_rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_symm,
      LinearMap.toMatrix_apply]
    change Continuous (fun C : X →L[ℝ] X => C (EuclideanSpace.basisFun (κ ⊕ ι) ℝ j) i)
    exact (EuclideanSpace.proj i).continuous.comp (continuous_eval_const _)
  have hc : Continuous f := by
    unfold f
    exact (hM.comp hPath).matrix_det
  have hn (t : ℝ) (ht : t ∈ Icc 0 1) : f t ≠ 0 := by
    have hJ := convex_clarkeJacobianWithin hA hB (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hu := (operatorMatrix_isUnit_iff _).mpr (hC _ hJ)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have h0 : f 0 = (operatorMatrix A).det := by simp [f]
  have h1 : f 1 = (operatorMatrix B).det := by simp [f]
  rw [← h0, ← h1]
  rcases lt_or_gt_of_ne (hn 0 (by norm_num)) with h₀ | h₀
  · have h₁ : f 1 < 0 := by
      by_contra! hh
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h₀.le, hh⟩
      exact hn _ ht he
    exact mul_pos_of_neg_of_neg h₀ h₁
  · have h₁ : 0 < f 1 := by
      by_contra! hh
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn ⟨hh, h₀.le⟩
      exact hn _ ht he
    exact mul_pos h₀ h₁

/-- At a complementary KKT point, nonsingular Clarke Jacobians imply extended
strong stability. The all-slack vertex supplies a positive-slack direction
for all the remaining vertex limits. -/
theorem extendedStrongStabilityAt_of_all_clarke_isUnit
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hfree : ∀ z l, H (replaceMultipliers z l) = H z)
    (hComp : ∀ i, fischerBurmeister (x (Sum.inr i)) (H x i) = 0)
    (hC : ∀ J ∈ clarkeJacobianWithin (mixedFischerBurmeisterResidual G H) univ x, IsUnit J) :
    hasExtendedStrongStabilityAt G H x := by
  classical
  let A := weightedJacobian G H x (selectWeights H x univ)
  have hA : A ∈ clarkeJacobianWithin (mixedFischerBurmeisterResidual G H) univ x :=
    limitingJacobianWithin_subset_clarkeJacobianWithin (allSlack_mem_limitingJacobian hG hH hfree)
  let b : X := WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun _ => -1))
  let v := (Ring.inverse A) b
  have hv : A v = b := congrArg (fun E : X →L[ℝ] X => E b)
    (Ring.mul_inverse_cancel A (hC A hA))
  have hvpos (i : ι) (hi : mixedResidualCoordinate H i x = 0) :
      0 < fderiv ℝ H x v i := by
    have he := congrArg (fun z : X => z (Sum.inr i)) hv
    change (fischerBurmeisterLinear (selectWeights H x univ i))
      (v (Sum.inr i), fderiv ℝ H x v i) = -1 at he
    simp only [selectWeights, ite_eq_left hi, mem_univ, ite_true, fischerBurmeisterLinear_apply,
      zero_mul, neg_one_mul, zero_add] at he
    linarith only [he]
  let g : ι → ℝ := fun i => -H x i
  let l : ι → ℝ := fun i => x (Sum.inr i)
  have hComp' : ∀ i, fischerBurmeister (l i) (-g i) = 0 := by
    intro i
    simpa only [l, g, neg_neg] using hComp i
  change HasExtendedStrongStability (mixedFieldJacobian G H x)
    (positive g l) (biactive g l) (residual g l)
  refine extendedStrongStability_of_vertex_products hComp' fun J hJ J' hJ' => ?_
  have hVertex (I : Finset ι) (hI : I ⊆ biactive g l) :
      weightedJacobian G H x (vertexWeights (positive g l ∪ I)) ∈
        clarkeJacobianWithin (mixedFischerBurmeisterResidual G H) univ x := by
    rw [← selectedWeights_of_complementarity (fun _ => rfl) (fun _ => rfl) hComp' I hI]
    exact limitingJacobianWithin_subset_clarkeJacobianWithin
      (selectWeights_mem_limitingJacobian hG hH hfree v hvpos _)
  have h := positive_det_product_of_clarke_units hC (hVertex J hJ) (hVertex J' hJ')
  rwa [operatorMatrix_weightedJacobian, operatorMatrix_weightedJacobian] at h

omit [DecidableEq ι] in
/-- The constrained KKT slacks are independent of changes to the multiplier coordinates. -/
theorem slackField_replaceMultipliers {n e : Type*} [Fintype n] [Fintype e]
    (g : ι → EuclideanSpace ℝ n → ℝ) (z : EuclideanSpace ℝ ((n ⊕ e) ⊕ ι)) (l : ι → ℝ) :
    slackField g (replaceMultipliers z l) = slackField g z := rfl

end Complementarity.KKT
