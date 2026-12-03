/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.SchurModel
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness

/-!
# Orthant projection models and natural complementarity residual models
-/

open Constrained ContinuousLinearMap InnerProductSpace Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The linear inequalities for the nonnegative orthant. -/
noncomputable def orthantLinearConstraint (i : ι) (x : E) : ℝ := -x i

/-- Each orthant inequality is smooth. -/
theorem orthantLinearConstraint_contDiff (i : ι) : ContDiff ℝ 2 (orthantLinearConstraint i) :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.neg

omit [Fintype ι] in
/-- Each orthant inequality is convex. -/
theorem orthantLinearConstraint_convexOn (i : ι) : ConvexOn ℝ univ (orthantLinearConstraint i) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b _ _ _
  simp only [orthantLinearConstraint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- The coordinate inequalities give precisely the nonnegative orthant. -/
theorem inequalityFeasible_orthantLinearConstraint :
    inequalityFeasible (orthantLinearConstraint (ι := ι)) = nonnegOrthant ι := by
  ext x
  simp [inequalityFeasible, orthantLinearConstraint, mem_nonnegOrthant_iff]

variable [DecidableEq ι]

private theorem orthantLinearConstraint_gradient (i : ι) (x : E) :
    gradient (orthantLinearConstraint i) x = -EuclideanSpace.single i 1 := by
  have h : HasGradientAt (orthantLinearConstraint i) (-EuclideanSpace.single i 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have he : (toDual ℝ E) (-EuclideanSpace.single i 1) = -(EuclideanSpace.proj i) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [toDual_apply_apply, inner_neg_left, EuclideanSpace.inner_single_left]
      simp
    rw [he]
    exact (-(EuclideanSpace.proj i) : E →L[ℝ] ℝ).hasFDerivAt
  exact h.gradient

omit [DecidableEq ι] in
private theorem orthantLinearConstraint_hessian (i : ι) (x : E) :
    Optimization.hessianOperator (orthantLinearConstraint i) x = 0 := by
  classical
  rw [Optimization.hessianOperator, funext (orthantLinearConstraint_gradient i)]
  exact fderiv_const_apply (𝕜 := ℝ) (x := x) _

omit [DecidableEq ι] in
private theorem orthantProjection_apply (x : E) (i : ι) :
    bestApprox (inequalityFeasible orthantLinearConstraint) x i = max 0 (x i) := by
  rw [inequalityFeasible_orthantLinearConstraint, bestApprox_nonnegOrthant]

private theorem orthantSupportedGradientMap_apply (J : Finset ι) (p : E)
    (l : EuclideanSpace ℝ J) (i : ι) :
    supportedGradientMap orthantLinearConstraint J p l i =
      if hi : i ∈ J then -l ⟨i, hi⟩ else 0 := by
  rw [supportedGradientMap_apply]
  change (PiLp.projₗ 2 (fun _ : ι => ℝ) i : E →ₗ[ℝ] ℝ)
    (∑ j : J, l j • gradient (orthantLinearConstraint j.1) p) = _
  rw [map_sum]
  simp only [orthantLinearConstraint_gradient, map_smul, map_neg, smul_eq_mul]
  by_cases hi : i ∈ J
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
    · change l ⟨i, hi⟩ * -(EuclideanSpace.single i 1 : E) i = -l ⟨i, hi⟩
      rw [PiLp.single_eq_same, mul_neg_one]
    · intro j _ hj
      have hn : i ≠ j.1 := fun h => hj (Subtype.ext h.symm)
      change l j * -(EuclideanSpace.single j.1 1 : E) i = 0
      rw [PiLp.single_eq_of_ne 2 hn, neg_zero, mul_zero]
    · simp
  · rw [dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j _
    have hn : i ≠ j.1 := fun h => hi (h ▸ j.2)
    change l j * -(EuclideanSpace.single j.1 1 : E) i = 0
    rw [PiLp.single_eq_of_ne 2 hn, neg_zero, mul_zero]

omit [DecidableEq ι] in
private theorem orthantSupportedGradientMap_injective (J : Finset ι) (p : E) :
    Function.Injective (supportedGradientMap orthantLinearConstraint J p) := by
  classical
  intro l l' h
  ext j
  have he := congrArg (fun v : E => v j.1) h
  simpa only [orthantSupportedGradientMap_apply, dite_eq_left j.2, neg_inj] using he

omit [DecidableEq ι] in
/-- Orthant support blocks contain all strictly negative input coordinates
and contain only nonpositive input coordinates. -/
theorem mem_supportedProjectionBlocks_orthantLinearConstraint (x : E) (J : Finset ι) :
    J ∈ supportedProjectionBlocks orthantLinearConstraint x ↔
      (∀ i, x i < 0 → i ∈ J) ∧ (∀ i ∈ J, x i ≤ 0) := by
  classical
  let p := bestApprox (inequalityFeasible orthantLinearConstraint) x
  constructor
  · rintro ⟨_, l, hJ, _, hstat⟩
    constructor
    · intro i hi
      by_contra hn
      have h := congrArg (fun v : E => v i) hstat
      change supportedGradientMap orthantLinearConstraint J p l i = (x - p) i at h
      rw [orthantSupportedGradientMap_apply, dite_eq_right hn, PiLp.sub_apply,
        orthantProjection_apply, max_eq_left hi.le, sub_zero] at h
      exact hi.ne h.symm
    · intro i hi
      have h := mem_activeSet.mp (hJ hi)
      rw [orthantLinearConstraint, orthantProjection_apply, neg_eq_zero] at h
      exact (le_max_right 0 (x i)).trans_eq h
  · rintro ⟨hneg, hle⟩
    let l : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j => -x j)
    refine ⟨(supportedGradientMap_injective_iff _ _ _).mp
      (orthantSupportedGradientMap_injective _ _), l, ?_, ?_, ?_⟩
    · intro i hi
      apply mem_activeSet.mpr
      rw [orthantLinearConstraint, orthantProjection_apply, max_eq_left (hle i hi), neg_zero]
    · intro j
      exact neg_nonneg.mpr (hle j j.2)
    · ext i
      change supportedGradientMap orthantLinearConstraint J p l i = (x - p) i
      rw [orthantSupportedGradientMap_apply, PiLp.sub_apply, orthantProjection_apply]
      by_cases hi : i ∈ J
      · rw [dite_eq_left hi, max_eq_left (hle i hi)]
        simp [l]
      · rw [dite_eq_right hi, max_eq_right (le_of_not_gt (fun h => hi (hneg i h))), sub_self]

private theorem orthantProjectionModel_apply {x : E} {J : Finset ι} {l : EuclideanSpace ℝ J}
    (hl : IsSupportedProjectionMultiplier orthantLinearConstraint J x l)
    (hI : LinearIndependent ℝ (fun j : J => gradient (orthantLinearConstraint j.1)
      (bestApprox (inequalityFeasible orthantLinearConstraint) x))) (v : E) (i : ι) :
    let p := bestApprox (inequalityFeasible orthantLinearConstraint) x
    let G := projectionNewtonMetric orthantLinearConstraint J p l
    let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap orthantLinearConstraint J p
    let A := schurProjectionOperator G
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one orthantLinearConstraint_contDiff
        orthantLinearConstraint_convexOn J p l hl.2.1⟩ T
      ((supportedGradientMap_injective_iff orthantLinearConstraint J p).mpr hI)
    A v i = if i ∈ J then 0 else v i := by
  dsimp only
  let p := bestApprox (inequalityFeasible orthantLinearConstraint) x
  let G := projectionNewtonMetric orthantLinearConstraint J p l
  let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap orthantLinearConstraint J p
  let hG : G.IsCoercive := ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one
    orthantLinearConstraint_contDiff orthantLinearConstraint_convexOn J p l hl.2.1⟩
  let hT : Function.Injective T :=
    (supportedGradientMap_injective_iff orthantLinearConstraint J p).mpr hI
  let A := schurProjectionOperator G hG T hT
  change A v i = _
  obtain ⟨w, hg, ht⟩ := schurProjectionOperator_exists_multiplier G hG T hT v
  have hGid : G = LinearMap.id := by
    simp [G, projectionNewtonMetric, orthantLinearConstraint_hessian]
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi]
    let j : J := ⟨i, hi⟩
    have hsingle : T (EuclideanSpace.single j 1) = -EuclideanSpace.single i 1 := by
      change supportedGradientMap orthantLinearConstraint J p (EuclideanSpace.single j 1) = _
      rw [supportedGradientMap_apply, Finset.sum_eq_single j]
      · rw [PiLp.single_eq_same, one_smul, orthantLinearConstraint_gradient]
      · intro k _ hk
        rw [PiLp.single_eq_of_ne 2 hk, zero_smul]
      · simp
    have h := T.adjoint_inner_left (EuclideanSpace.single j (1 : ℝ)) (A v)
    change inner ℝ (T.adjoint (A v)) (EuclideanSpace.single j 1) =
      inner ℝ (A v) (T (EuclideanSpace.single j 1)) at h
    rw [ht, hsingle, inner_zero_left, inner_neg_right, EuclideanSpace.inner_single_right] at h
    simpa using h.symm
  · rw [ite_eq_right hi]
    have hAv : G (A v) = A v := congrArg (fun S : E →ₗ[ℝ] E => S (A v)) hGid
    have hg' : G (A v) + T w = v := hg
    rw [hAv] at hg'
    have h := congrArg (fun z : E => z i) hg'
    change (A v + T w) i = v i at h
    rw [PiLp.add_apply] at h
    change A v i + supportedGradientMap orthantLinearConstraint J p w i = v i at h
    rwa [orthantSupportedGradientMap_apply, dite_eq_right hi, add_zero] at h

/-- The orthant projector models are the diagonal coordinate projections
onto the complements of the supported blocks. -/
theorem mem_projectionNewtonOperators_orthantLinearConstraint (x : E) (A : E →L[ℝ] E) :
    A ∈ projectionNewtonOperators orthantLinearConstraint_contDiff
        orthantLinearConstraint_convexOn x ↔
      ∃ J : Finset ι, (∀ i, x i < 0 → i ∈ J) ∧ (∀ i ∈ J, x i ≤ 0) ∧
        ∀ v : E, ∀ i, A v i = if i ∈ J then 0 else v i := by
  constructor
  · rintro ⟨J, l, hI, hl, rfl⟩
    obtain ⟨hn, hp⟩ := (mem_supportedProjectionBlocks_orthantLinearConstraint x J).mp ⟨hI, l, hl⟩
    exact ⟨J, hn, hp, orthantProjectionModel_apply hl hI⟩
  · rintro ⟨J, hn, hp, hv⟩
    obtain ⟨hI, l, hl⟩ := (mem_supportedProjectionBlocks_orthantLinearConstraint x J).mpr ⟨hn, hp⟩
    refine ⟨J, l, hI, hl, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    ext i
    exact (hv v i).trans (orthantProjectionModel_apply hl hI v i).symm

/-- The natural residual Newton models have the identity row where the
coordinate is in the selected minimum branch and the field row elsewhere. -/
theorem mem_orthantNaturalNewtonModels (F : E → E) (x : E) (M : E →L[ℝ] E) :
    M ∈ (fun A : E →L[ℝ] E => ContinuousLinearMap.id ℝ E -
      A.comp (ContinuousLinearMap.id ℝ E - fderiv ℝ F x)) ''
      projectionNewtonOperators orthantLinearConstraint_contDiff orthantLinearConstraint_convexOn
        (x - F x) ↔
      ∃ J : Finset ι, (∀ i, x i < F x i → i ∈ J) ∧ (∀ i ∈ J, x i ≤ F x i) ∧
        ∀ v : E, ∀ i, M v i = if i ∈ J then v i else fderiv ℝ F x v i := by
  let I := ContinuousLinearMap.id ℝ E
  let D := fderiv ℝ F x
  have hf (A : E →L[ℝ] E) (J : Finset ι)
      (hA : ∀ v : E, ∀ i, A v i = if i ∈ J then 0 else v i) (v : E) (i : ι) :
      (I - A.comp (I - D)) v i = if i ∈ J then v i else D v i := by
    change (v - A (v - D v)) i = _
    rw [PiLp.sub_apply, hA]
    split_ifs
    · rw [sub_zero]
    · rw [PiLp.sub_apply, sub_sub_cancel]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨J, hn, hp, hA'⟩ := (mem_projectionNewtonOperators_orthantLinearConstraint _ _).mp hA
    exact ⟨J, fun i h => hn i (sub_neg.mpr h), fun i h => sub_nonpos.mp (hp i h), hf A J hA'⟩
  · rintro ⟨J, hn, hp, hM⟩
    obtain ⟨hI, l, hl⟩ := (mem_supportedProjectionBlocks_orthantLinearConstraint (x - F x) J).mpr
      ⟨fun i h => hn i (sub_neg.mp h), fun i h => sub_nonpos.mpr (hp i h)⟩
    let p := bestApprox (inequalityFeasible orthantLinearConstraint) (x - F x)
    let G := projectionNewtonMetric orthantLinearConstraint J p l
    let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap orthantLinearConstraint J p
    let A := schurProjectionOperator G
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one orthantLinearConstraint_contDiff
        orthantLinearConstraint_convexOn J p l hl.2.1⟩ T
      ((supportedGradientMap_injective_iff orthantLinearConstraint J p).mpr hI)
    refine ⟨A, ⟨J, l, hI, hl, rfl⟩, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    ext i
    exact (hf A J (orthantProjectionModel_apply hl hI) v i).trans (hM v i).symm

end Complementarity
