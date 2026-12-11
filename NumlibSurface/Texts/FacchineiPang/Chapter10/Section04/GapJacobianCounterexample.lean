/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian
import Numlib.Analysis.Calculus.FDeriv.Semismooth.DirectionalHessian
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewtonPositivity
import Numlib.Analysis.Variational.Inequality.Gap.AffineNewtonModels

/-!
# Failure of the limiting-Jacobian inclusion under C¹ smoothness
-/

open Constrained ContinuousLinearMap Filter Set Topology

namespace FacchineiPang.Chapter10

private noncomputable def oscillatingField (t : ℝ) : ℝ :=
  t + t ^ 3 * Real.sin t⁻¹

private noncomputable def oscillatingDerivative (t : ℝ) : ℝ :=
  1 + 3 * (t ^ 2 * Real.sin t⁻¹) - t * Real.cos t⁻¹

private theorem tendsto_pow_mul_of_abs_le_one {u : ℝ → ℝ} {k : ℕ}
    (hk : k ≠ 0) (hu : ∀ t, |u t| ≤ 1) :
    Tendsto (fun t => t ^ k * u t) (𝓝 0) (𝓝 0) := by
  refine squeeze_zero_norm (a := fun t : ℝ => ‖t ^ k‖) (fun t => ?_) ?_
  · rw [norm_mul, Real.norm_eq_abs (u t)]
    exact (mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _)).trans_eq (mul_one _)
  · have hc : Continuous (fun t : ℝ => ‖t ^ k‖) := (continuous_id.pow k).norm
    have h : Tendsto (fun t : ℝ => ‖t ^ k‖) (𝓝 0) (𝓝 ‖(0 : ℝ) ^ k‖) :=
      hc.continuousAt
    simpa only [zero_pow hk, norm_zero] using h

private theorem oscillatingField_hasDerivAt (t : ℝ) :
    HasDerivAt oscillatingField (oscillatingDerivative t) t := by
  by_cases ht : t = 0
  · subst t
    have h0 : HasDerivAt (fun t : ℝ => t ^ 3 * Real.sin t⁻¹) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h : Tendsto (fun t : ℝ => t ^ 2 * Real.sin t⁻¹) (𝓝[≠] 0) (𝓝 0) :=
        (tendsto_pow_mul_of_abs_le_one (k := 2) (by decide)
          (fun t => Real.abs_sin_le_one t⁻¹)).mono_left nhdsWithin_le_nhds
      refine h.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have hn : t ≠ 0 := ht
      rw [slope_def_field]
      norm_num
      field_simp
    have h := (hasDerivAt_id (0 : ℝ)).add h0
    rw [add_zero] at h
    change HasDerivAt oscillatingField 1 0 at h
    simpa [oscillatingDerivative] using h
  · have hInv := hasDerivAt_inv ht
    have hSin := (Real.hasDerivAt_sin t⁻¹).comp t hInv
    have h := (hasDerivAt_id t).add ((hasDerivAt_pow 3 t).mul hSin)
    have h' : HasDerivAt oscillatingField _ t := h
    convert h' using 1
    simp only [oscillatingDerivative, Function.comp_apply, Nat.reduceSub, Nat.cast_ofNat]
    field_simp
    ring

private theorem oscillatingField_contDiff_one : ContDiff ℝ 1 oscillatingField := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (oscillatingField_hasDerivAt t).differentiableAt, ?_⟩
  have he : deriv oscillatingField = oscillatingDerivative :=
    funext fun t => (oscillatingField_hasDerivAt t).deriv
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    have hSin := (tendsto_pow_mul_of_abs_le_one (k := 2) (by decide)
      (fun t => Real.abs_sin_le_one t⁻¹)).const_mul 3
    have hCos := tendsto_pow_mul_of_abs_le_one (k := 1) (by decide)
      (fun t => Real.abs_cos_le_one t⁻¹)
    change Tendsto oscillatingDerivative (𝓝 0) (𝓝 (oscillatingDerivative 0))
    unfold oscillatingDerivative
    simpa only [mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, sub_zero, pow_one] using ((tendsto_const_nhds (x := (1 : ℝ))).add hSin).sub hCos
  · have hi : ContinuousAt (fun t : ℝ => t⁻¹) t := continuousAt_id.inv₀ ht
    have hSin := Real.continuous_sin.continuousAt.comp hi
    have hCos := Real.continuous_cos.continuousAt.comp hi
    exact (continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_id.pow 2).mul hSin))).sub (continuousAt_id.mul hCos)

private theorem oscillatingDerivative_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscillatingDerivative
      (6 * t * Real.sin t⁻¹ - 4 * Real.cos t⁻¹ - t⁻¹ * Real.sin t⁻¹) t := by
  have hInv := hasDerivAt_inv ht
  have hSin := (Real.hasDerivAt_sin t⁻¹).comp t hInv
  have hCos := (Real.hasDerivAt_cos t⁻¹).comp t hInv
  have h := ((((hasDerivAt_pow 2 t).const_mul 3).mul hSin).const_add 1).sub
    ((hasDerivAt_id t).mul hCos)
  convert h using 1
  · funext y
    simp only [oscillatingDerivative, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, id_eq]
    ring
  · simp only [Function.comp_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp
    ring

private noncomputable def oscillatingSequence (k : ℕ) : ℝ :=
  (Real.pi / 2 + (k : ℝ) * (2 * Real.pi))⁻¹

private theorem oscillatingSequence_pos (k : ℕ) : 0 < oscillatingSequence k := by
  unfold oscillatingSequence
  positivity

private theorem oscillatingSequence_tendsto : Tendsto oscillatingSequence atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show 0 < 2 * Real.pi by positivity)
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_left (show 0 ≤ Real.pi / 2 by positivity)) h)

private theorem oscillatingSequence_sin (k : ℕ) : Real.sin (oscillatingSequence k)⁻¹ = 1 := by
  rw [oscillatingSequence, inv_inv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

private theorem oscillatingSequence_cos (k : ℕ) : Real.cos (oscillatingSequence k)⁻¹ = 0 := by
  rw [oscillatingSequence, inv_inv, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]

private theorem oscillatingProduct_hasDerivAt (k : ℕ) :
    HasDerivAt (fun t => oscillatingField t * oscillatingDerivative t)
      (11 * oscillatingSequence k ^ 2 + 15 * oscillatingSequence k ^ 4)
      (oscillatingSequence k) := by
  have hn := (oscillatingSequence_pos k).ne'
  have h := (oscillatingField_hasDerivAt _).mul (oscillatingDerivative_hasDerivAt hn)
  convert h using 1
  simp only [oscillatingField, oscillatingDerivative, oscillatingSequence_sin,
    oscillatingSequence_cos, mul_one, mul_zero, sub_zero]
  field_simp
  ring

private theorem oscillatingProduct_fderiv_tendsto :
    Tendsto (fun k => fderiv ℝ (fun t => oscillatingField t * oscillatingDerivative t)
      (oscillatingSequence k)) atTop (𝓝 0) := by
  have h : Tendsto (fun k => 11 * oscillatingSequence k ^ 2 + 15 * oscillatingSequence k ^ 4)
      atTop (𝓝 0) := by
    simpa using ((oscillatingSequence_tendsto.pow 2).const_mul (11 : ℝ)).add
      ((oscillatingSequence_tendsto.pow 4).const_mul (15 : ℝ))
  have he : (fun k => fderiv ℝ (fun t => oscillatingField t * oscillatingDerivative t)
      (oscillatingSequence k)) = fun k =>
        (11 * oscillatingSequence k ^ 2 + 15 * oscillatingSequence k ^ 4) •
          ContinuousLinearMap.id ℝ ℝ := by
    funext k
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_eq_smul_deriv v, (oscillatingProduct_hasDerivAt k).deriv]
    exact mul_comm _ _
  rw [he]
  simpa only [zero_smul] using h.smul_const (ContinuousLinearMap.id ℝ ℝ)

private theorem oscillatingProduct_limitingJacobian :
    (0 : ℝ →L[ℝ] ℝ) ∈ limitingJacobianWithin
      (fun t => oscillatingField t * oscillatingDerivative t) univ 0 :=
  ⟨oscillatingSequence,
    fun k => ⟨mem_univ _, (oscillatingProduct_hasDerivAt k).differentiableAt⟩,
    oscillatingSequence_tendsto, oscillatingProduct_fderiv_tendsto⟩

private theorem oscillatingField_fderiv (t : ℝ) :
    fderiv ℝ oscillatingField t = oscillatingDerivative t • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_eq_smul_deriv v, (oscillatingField_hasDerivAt t).deriv]
  exact mul_comm _ _

private def noConstraints : Fin 0 → ℝ → ℝ := fun j => j.elim0

private theorem noConstraints_feasible : inequalityFeasible noConstraints = univ := by
  ext t
  exact iff_of_true (fun j => j.elim0) (mem_univ t)

private theorem regularizedGradient_oscillatingField {c : ℝ} (hc : 0 < c) :
    gradient (RegularizedGap.value (inequalityFeasible noConstraints) (c • LinearMap.id)
      oscillatingField) = (fun t => c⁻¹ * (oscillatingField t * oscillatingDerivative t)) := by
  rw [noConstraints_feasible]
  funext t
  have hd := (oscillatingField_hasDerivAt t).differentiableAt.hasFDerivAt
  have h := (DGap.hasGradientAt_regularizedValue_id univ_nonempty isClosed_univ convex_univ
    hc hd).gradient
  rw [oscillatingField_fderiv, bestApprox_eq_self_of_mem convex_univ (mem_univ _)] at h
  refine h.trans ?_
  simp only [DGap.projectedInput, sub_sub_cancel, map_smulₛₗ, adjoint_id,
    starRingEnd_apply, star_trivial, sub_apply, smul_apply, id_apply, smul_eq_mul]
  field_simp
  ring

private theorem oscillatingField_solvesVI :
    IsVariationalInequalitySolution oscillatingField 0 0 (inequalityFeasible noConstraints) 0 := by
  rw [noConstraints_feasible]
  refine ⟨mem_univ _, fun y _ => ?_⟩
  simp [oscillatingField]

private theorem noConstraints_crcq : IsInequalityCRCQPoint noConstraints 0 := by
  refine ⟨fun j => j.elim0, Eventually.of_forall fun q J _ => ?_⟩
  have he : (fun j : J => gradient (noConstraints j) q) =
      (fun j : J => gradient (noConstraints j) 0) := by
    funext j
    exact j.1.elim0
  rw [he]

private theorem oscillatingField_models_nonempty (c x : ℝ) :
    (DGap.regularizedGradientNewtonModels (g := noConstraints) (fun j => j.elim0)
      (fun j => j.elim0) oscillatingField c x).Nonempty := by
  let z := DGap.projectedInput oscillatingField c x
  have hp : HasProjectionMultiplier noConstraints z := by
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, noConstraints_feasible,
      bestApprox_eq_self_of_mem convex_univ (mem_univ z), sub_self]
  exact (projectionNewtonOperators_nonempty_of_hasProjectionMultiplier
    (fun j => j.elim0) (fun j => j.elim0) hp).image _

/-- The limiting-Jacobian inclusion in **Proposition 10.4.4** of
[facchinei2003finite] fails for a C¹ field on the whole line. At the zero
solution the limiting Jacobian contains zero, while each corrected
regularized gradient model at the solution equals the identity. -/
theorem regularizedGradient_limitingJacobian_not_subset_models_of_contDiff_one :
    ∃ (g : Fin 0 → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
      (hcv : ∀ j, ConvexOn ℝ univ (g j)) (F : ℝ → ℝ), ContDiff ℝ 1 F ∧
      IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) 0 ∧
      IsInequalityCRCQPoint g 0 ∧
      (DGap.regularizedGradientNewtonModels hg hcv F 1 0).Nonempty ∧
      (0 : ℝ →L[ℝ] ℝ) ∈ limitingJacobianWithin
        (gradient (RegularizedGap.value (inequalityFeasible g) ((1 : ℝ) • LinearMap.id) F))
        univ 0 ∧
      (0 : ℝ →L[ℝ] ℝ) ∉ DGap.regularizedGradientNewtonModels hg hcv F 1 0 := by
  refine ⟨noConstraints, fun j => j.elim0, fun j => j.elim0,
    oscillatingField, oscillatingField_contDiff_one, oscillatingField_solvesVI,
    noConstraints_crcq, oscillatingField_models_nonempty 1 0, ?_, ?_⟩
  · rw [regularizedGradient_oscillatingField one_pos]
    simpa only [inv_one, one_mul] using oscillatingProduct_limitingJacobian
  · rintro ⟨A, -, hA⟩
    have hD : fderiv ℝ oscillatingField 0 = ContinuousLinearMap.id ℝ ℝ := by
      rw [oscillatingField_fderiv]
      simp [oscillatingDerivative]
    rw [hD, DGap.regularizedGradientNewtonModel, adjoint_id, one_smul, sub_self, zero_comp,
      add_zero] at hA
    have he := congrArg (fun B : ℝ →L[ℝ] ℝ => B 1) hA
    norm_num at he

private theorem dGapGradient_oscillatingField :
    gradient (DGap.value (inequalityFeasible noConstraints) LinearMap.id oscillatingField 1 2) =
      (fun t => (1 / 2 : ℝ) * (oscillatingField t * oscillatingDerivative t)) := by
  funext t
  let K := inequalityFeasible noConstraints
  have hK : K = univ := noConstraints_feasible
  have hne : K.Nonempty := by rw [hK]; exact univ_nonempty
  have hcl : IsClosed K := by rw [hK]; exact isClosed_univ
  have hcv : Convex ℝ K := by rw [hK]; exact convex_univ
  have ht := (oscillatingField_hasDerivAt t).differentiableAt.hasFDerivAt
  have h₁ := DGap.hasGradientAt_regularizedValue_id hne hcl hcv (one_pos : (0 : ℝ) < 1) ht
  have h₂ := DGap.hasGradientAt_regularizedValue_id hne hcl hcv (by norm_num : (0 : ℝ) < 2) ht
  let V₁ := RegularizedGap.value K ((1 : ℝ) • LinearMap.id) oscillatingField
  let V₂ := RegularizedGap.value K ((2 : ℝ) • LinearMap.id) oscillatingField
  change gradient (V₁ - V₂) t = _
  have he₁ : gradient V₁ t = (1 : ℝ)⁻¹ * (oscillatingField t * oscillatingDerivative t) :=
    congrFun (regularizedGradient_oscillatingField one_pos) t
  have he₂ : gradient V₂ t = (2 : ℝ)⁻¹ * (oscillatingField t * oscillatingDerivative t) :=
    congrFun (regularizedGradient_oscillatingField (by norm_num)) t
  rw [gradient_eq_deriv', deriv_sub h₁.differentiableAt h₂.differentiableAt,
    ← gradient_eq_deriv' (g := V₁), ← gradient_eq_deriv' (g := V₂),
    he₁, he₂]
  ring

private theorem oscillatingDGap_directionalGeneralizedHessian :
    (0 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) ∈ directionalGeneralizedHessianWithin
      (DGap.value (inequalityFeasible noConstraints) LinearMap.id oscillatingField 1 2)
      univ 0 1 := by
  let θ := DGap.value (inequalityFeasible noConstraints) LinearMap.id oscillatingField 1 2
  let f (t : ℝ) := oscillatingField t * oscillatingDerivative t
  let I := ContinuousLinearMap.id ℝ ℝ
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := (1 / 2 : ℝ) • I.smulRight I
  have he : fderiv ℝ θ = L ∘ f := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_eq_smul_deriv v, ← gradient_eq_deriv']
    change v * gradient θ t = _
    rw [show gradient θ t = (1 / 2 : ℝ) * f t from congrFun dGapGradient_oscillatingField t]
    change v * ((1 / 2 : ℝ) * f t) = (1 / 2 : ℝ) * (f t * v)
    ring
  have hD (k : ℕ) : DifferentiableAt ℝ (fderiv ℝ θ) (oscillatingSequence k) := by
    rw [he]
    exact L.differentiableAt.comp _ (oscillatingProduct_hasDerivAt k).differentiableAt
  have hE (k : ℕ) : fderiv ℝ (fderiv ℝ θ) (oscillatingSequence k) =
      L.comp (fderiv ℝ f (oscillatingSequence k)) := by
    rw [he]
    have hd := (oscillatingProduct_hasDerivAt k).differentiableAt.hasFDerivAt
    exact (L.hasFDerivAt.comp _ hd).fderiv
  have hlim : Tendsto (fun k => fderiv ℝ (fderiv ℝ θ) (oscillatingSequence k)) atTop (𝓝 0) := by
    simp_rw [hE]
    have hL := ((ContinuousLinearMap.compL ℝ ℝ ℝ (ℝ →L[ℝ] ℝ)) L).continuous
    simpa only [Function.comp_def, compL_apply, comp_zero, f] using
      hL.continuousAt.tendsto.comp oscillatingProduct_fderiv_tendsto
  have hJ : (0 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) ∈ limitingJacobianWithin (fderiv ℝ θ) univ 0 :=
    ⟨oscillatingSequence, fun k => ⟨mem_univ _, hD k⟩, oscillatingSequence_tendsto, hlim⟩
  refine ⟨limitingJacobianWithin_subset_clarkeJacobianWithin hJ, oscillatingSequence,
    fun k => fderiv ℝ (fderiv ℝ θ) (oscillatingSequence k),
    Eventually.of_forall fun k => (oscillatingSequence_pos k).ne',
    oscillatingSequence_tendsto, ?_, ?_, hlim⟩
  · have hs (k : ℕ) : ‖oscillatingSequence k - 0‖⁻¹ • (oscillatingSequence k - 0) = 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos (oscillatingSequence_pos k), smul_eq_mul,
        inv_mul_cancel₀ (oscillatingSequence_pos k).ne']
    simp only [hs, tendsto_const_nhds]
  · intro k
    apply limitingJacobianWithin_subset_clarkeJacobianWithin
    exact ⟨fun _ => oscillatingSequence k, fun _ => ⟨mem_univ _, hD k⟩,
      tendsto_const_nhds, tendsto_const_nhds⟩

/-- The positive directional Hessian claim in **Proposition 10.4.6(d)** of
[facchinei2003finite] fails under its C¹ hypothesis. The corrected D-gap
gradient models at the solution are positive definite for weights 1 and 2,
but the directional generalized Hessian in direction 1 contains zero. -/
theorem dGap_directionalHessian_zero_of_positive_models_of_contDiff_one :
    ∃ (g : Fin 0 → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
      (hcv : ∀ j, ConvexOn ℝ univ (g j)) (F : ℝ → ℝ), ContDiff ℝ 1 F ∧
      IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) 0 ∧
      IsInequalityCRCQPoint g 0 ∧
      (DGap.gradientNewtonModels hg hcv F 1 2 0).Nonempty ∧
      (∀ M ∈ DGap.gradientNewtonModels hg hcv F 1 2 0,
        (M : ℝ →ₗ[ℝ] ℝ).IsSymmetricCoercive) ∧
      (0 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) ∈ directionalGeneralizedHessianWithin
        (DGap.value (inequalityFeasible g) LinearMap.id F 1 2) univ 0 1 := by
  refine ⟨noConstraints, fun j => j.elim0, fun j => j.elim0, oscillatingField,
    oscillatingField_contDiff_one, oscillatingField_solvesVI,
    noConstraints_crcq, ?_, ?_, oscillatingDGap_directionalGeneralizedHessian⟩
  · obtain ⟨A, hA⟩ := oscillatingField_models_nonempty 1 0
    obtain ⟨B, hB⟩ := oscillatingField_models_nonempty 2 0
    exact ⟨A - B, A, hA, B, hB, rfl⟩
  · rintro M ⟨M₁, ⟨A, hA, rfl⟩, M₂, ⟨B, hB, rfl⟩, rfl⟩
    have hAp := (projectionNewtonOperators_properties _ _ _ hA).1
    have hBp := (projectionNewtonOperators_properties _ _ _ hB).2
    rw [oscillatingField_fderiv, show oscillatingDerivative 0 = 1 by simp [oscillatingDerivative],
      one_smul]
    refine DGap.sub_regularizedGradientNewtonModel_isSymmetricCoercive (one_pos : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) hAp (projectionNewtonOperators_properties _ _ _ hB).1
      hBp.1 (μ := 2) ?_ ?_
    · norm_num [ContinuousLinearMap.norm_id]
    · intro v
      change (2 : ℝ) * ‖v‖ ^ 2 ≤ inner ℝ
        ((ContinuousLinearMap.id ℝ ℝ + (ContinuousLinearMap.id ℝ ℝ).adjoint) v) v
      simp only [adjoint_id, add_apply, id_apply, inner_add_left, real_inner_self_eq_norm_sq,
        two_mul, le_refl]

/-- The directional Hessian conclusion of **Proposition 10.4.17(b)** of
[facchinei2003finite] needs the semismooth differentiability used by Proposition 10.3.10.
For an empty affine constraint system, the row kernel is the whole line and the field
Jacobian at the solution is the identity. Its D-gap nevertheless has zero in the
directional generalized Hessian in direction one. -/
theorem proposition_10_4_17_b_hessian_counterexample :
    ∃ (r : Fin 0 → ℝ) (b : Fin 0 → ℝ) (F : ℝ → ℝ),
      ContDiff ℝ 1 F ∧ IsVariationalInequalitySolution F 0 0
        (inequalityFeasible (affineInequalities r b)) 0 ∧
      (∀ J ∈ supportedProjectionBlocks (affineInequalities r b) (DGap.projectedInput F 1 0),
        ∀ v ∈ affineBlockKernel r J, v ≠ 0 →
          (affineBlockKernel r J).starProjection (fderiv ℝ F 0 v) ≠ 0) ∧
      (0 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) ∈ directionalGeneralizedHessianWithin
        (DGap.value (inequalityFeasible (affineInequalities r b)) LinearMap.id F 1 2) univ 0 1 := by
  let r : Fin 0 → ℝ := fun j => j.elim0
  let b : Fin 0 → ℝ := fun j => j.elim0
  have hg : affineInequalities r b = noConstraints := funext fun j => j.elim0
  refine ⟨r, b, oscillatingField, oscillatingField_contDiff_one, ?_, ?_, ?_⟩
  · rw [hg]
    exact oscillatingField_solvesVI
  · intro J _ v hv hne
    have hd : fderiv ℝ oscillatingField 0 = ContinuousLinearMap.id ℝ ℝ := by
      simp [oscillatingField_fderiv, oscillatingDerivative]
    rw [hd, ContinuousLinearMap.id_apply, Submodule.starProjection_eq_self_iff.mpr hv]
    exact hne
  · rw [hg]
    exact oscillatingDGap_directionalGeneralizedHessian

end FacchineiPang.Chapter10
