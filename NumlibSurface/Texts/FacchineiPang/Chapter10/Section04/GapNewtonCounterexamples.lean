/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton

/-!
# Counterexamples to two claims in the printed gap Newton proposition
-/

open Asymptotics Constrained ContinuousLinearMap Filter InnerProductSpace Metric Set
open scoped Topology

namespace FacchineiPang.Chapter10

private theorem singleton_crcq {κ : Type*} {g : κ → ℝ → ℝ}
    (hK : inequalityFeasible g = {0}) : IsInequalityCRCQPoint g 0 := by
  refine ⟨hK.symm ▸ mem_singleton 0, ?_⟩
  rw [hK, nhdsWithin_singleton]
  exact Filter.eventually_pure.mpr fun _ _ => rfl

private theorem bestApprox_singleton_zero (v : ℝ) : bestApprox ({0} : Set ℝ) v = 0 :=
  (bestApprox_mem (singleton_nonempty 0) isClosed_singleton (convex_singleton 0) v)

/-- Feasible-relative CRCQ alone does not ensure nonempty model families
in **Proposition 10.4.4** of [facchinei2003finite]. The single constraint
`t² ≤ 0` has zero gradient at its only feasible point. -/
theorem proposition_10_4_4_projection_models_can_be_empty :
    ∃ (g : Unit → ℝ → ℝ) (F : ℝ → ℝ)
      (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j)),
      ContDiff ℝ 1 F ∧ IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) 0 ∧
      IsInequalityCRCQPoint g 0 ∧ DGap.regularizedGradientNewtonModels hg hcv F 1 0 = ∅ := by
  let g (_ : Unit) (t : ℝ) := t ^ 2
  let F (_ : ℝ) := (1 : ℝ)
  have hg (j : Unit) : ContDiff ℝ 2 (g j) := contDiff_id.pow 2
  have hcv (j : Unit) : ConvexOn ℝ univ (g j) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    change (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2
    have he : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc
        _ = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = _ := by ring
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  have hK : inequalityFeasible g = {0} := by
    ext x
    change (∀ j : Unit, g j x ≤ 0) ↔ x = 0
    constructor
    · intro hx
      have : x ^ 2 ≤ 0 := hx ()
      nlinarith
    · rintro rfl j
      norm_num [g]
  have hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) 0 := by
    rw [isVariationalInequalitySolution_zero_zero_iff, hK]
    refine ⟨mem_singleton _, ?_⟩
    rintro y (rfl : y = 0)
    simp
  refine ⟨g, F, hg, hcv, contDiff_const, hx, singleton_crcq hK,
    Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro M ⟨A, hA, rfl⟩
  obtain ⟨J, l, _, hl, _⟩ := hA
  have he : bestApprox (inequalityFeasible g) (DGap.projectedInput F 1 0) = 0 := by
    rw [hK, bestApprox_singleton_zero]
  have hh := hl.2.2
  rw [he, supportedGradientMap_apply] at hh
  have hg₀ (j : Unit) : gradient (g j) 0 = 0 := by
    rw [gradient_eq_deriv']
    simp [g]
  have hz : ∑ j : J, l j • gradient (g j) 0 = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hg₀ (j : Unit), smul_zero]
  rw [hz] at hh
  norm_num [DGap.projectedInput, F] at hh

private noncomputable def oscillatingField (t : ℝ) := t ^ 3 * Real.sin t⁻¹

private noncomputable def oscillatingDerivative (t : ℝ) :=
  3 * t ^ 2 * Real.sin t⁻¹ - t * Real.cos t⁻¹

private theorem oscillatingField_hasDerivAt (t : ℝ) :
    HasDerivAt oscillatingField (oscillatingDerivative t) t := by
  by_cases ht : t = 0
  · subst t
    simp only [oscillatingDerivative, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
      sub_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hpow : Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => y ^ 2) := by fun_prop
      simpa using (hc.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have h : Tendsto (fun y : ℝ => y ^ 2 * Real.sin y⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      squeeze_zero_norm (fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg y)]
        exact mul_le_of_le_one_right (sq_nonneg y) (Real.abs_sin_le_one _)) hpow
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ 0 := hy
    rw [slope_def_field]
    simp only [oscillatingField, sub_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul]
    field_simp
  · have hs := (Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht)
    convert (((hasDerivAt_id t).pow 3).mul hs) using 1
    · funext y
      rfl
    · simp only [oscillatingDerivative, Function.comp_apply, Pi.pow_apply, id_eq]
      norm_num
      field_simp
      ring

private theorem oscillatingField_contDiff : ContDiff ℝ 1 oscillatingField := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (oscillatingField_hasDerivAt t).differentiableAt, ?_⟩
  have he : deriv oscillatingField = oscillatingDerivative :=
    funext fun t => (oscillatingField_hasDerivAt t).deriv
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    have h : Tendsto (fun y : ℝ => 3 * y ^ 2 + |y|) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => 3 * y ^ 2 + |y|) := by fun_prop
      simpa using hc.continuousAt.tendsto (x := (0 : ℝ))
    have hl : Tendsto oscillatingDerivative (𝓝 0) (𝓝 0) :=
      squeeze_zero_norm (fun y => by
        unfold oscillatingDerivative
        refine (norm_sub_le _ _).trans ?_
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg y),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact add_le_add (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))) h
    simpa [ContinuousAt, oscillatingDerivative] using hl
  · unfold oscillatingDerivative
    have hi := continuousAt_inv₀ ht
    fun_prop

private noncomputable def singletonLinearConstraint (j : Bool) (t : ℝ) : ℝ := if j then t else -t

private theorem singletonLinearConstraint_feasible :
    inequalityFeasible singletonLinearConstraint = {0} := by
  ext t
  change (∀ j, singletonLinearConstraint j t ≤ 0) ↔ t = 0
  constructor
  · intro h
    exact le_antisymm (h true) (neg_nonpos.mp (h false))
  · rintro rfl j
    cases j <;> simp [singletonLinearConstraint]

private theorem singletonLinearConstraint_contDiff (j : Bool) :
    ContDiff ℝ 2 (singletonLinearConstraint j) := by
  cases j
  · exact contDiff_id.neg
  · exact contDiff_id

private theorem singletonLinearConstraint_convex (j : Bool) :
    ConvexOn ℝ univ (singletonLinearConstraint j) := by
  cases j
  · exact (concaveOn_id convex_univ).neg
  · exact convexOn_id convex_univ

private noncomputable def oscillatingGapGradient (t : ℝ) :=
  4 * t ^ 3 * Real.sin t⁻¹ - t ^ 2 * Real.cos t⁻¹ - t

private theorem oscillatingGapGradient_hasDerivAt (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt oscillatingGapGradient
      (12 * t ^ 2 * Real.sin t⁻¹ - 6 * t * Real.cos t⁻¹ - Real.sin t⁻¹ - 1) t := by
  have hs := (Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht)
  have hc := (Real.hasDerivAt_cos t⁻¹).comp t (hasDerivAt_inv ht)
  convert (((((hasDerivAt_id t).pow 3).const_mul 4).mul hs).sub
    (((hasDerivAt_id t).pow 2).mul hc)).sub (hasDerivAt_id t) using 1
  · funext y
    simp only [oscillatingGapGradient, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq,
      Function.comp_apply]
  · simp only [Function.comp_apply, Pi.pow_apply, id_eq]
    norm_num
    field_simp
    ring

private theorem scalar_adjoint_apply (D : ℝ →L[ℝ] ℝ) (t : ℝ) :
    D.adjoint t = D 1 * t := by
  have h := D.adjoint_inner_left 1 t
  simpa [mul_comm] using h

/-- The printed limiting-Jacobian inclusion in **Proposition 10.4.4**
of [facchinei2003finite] can fail for a continuously differentiable field
even with affine constraints. -/
theorem proposition_10_4_4_limiting_regularizedJacobian_counterexample :
    ∃ (g : Bool → ℝ → ℝ) (F : ℝ → ℝ)
      (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j)),
      ContDiff ℝ 1 F ∧ IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) 0 ∧
      IsInequalityCRCQPoint g 0 ∧
      ¬ limitingJacobianWithin
        (gradient (RegularizedGap.value (inequalityFeasible g) LinearMap.id F)) univ 0 ⊆
          DGap.regularizedGradientNewtonModels hg hcv F 1 0 := by
  let g := singletonLinearConstraint
  let F := oscillatingField
  let V := RegularizedGap.value (inequalityFeasible g) LinearMap.id F
  have hK : inequalityFeasible g = {0} := singletonLinearConstraint_feasible
  have hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) 0 := by
    rw [isVariationalInequalitySolution_zero_zero_iff, hK]
    refine ⟨mem_singleton _, ?_⟩
    rintro y (rfl : y = 0)
    simp
  have hG : gradient V = oscillatingGapGradient := by
    ext t
    have hd := (oscillatingField_hasDerivAt t).hasFDerivAt
    have h := (DGap.hasGradientAt_regularizedValue_id (singleton_nonempty (0 : ℝ))
      isClosed_singleton (convex_singleton 0) zero_lt_one hd).gradient
    simp only [one_smul, bestApprox_singleton_zero, sub_zero] at h
    change gradient (RegularizedGap.value ({0} : Set ℝ) LinearMap.id F) t = _ at h
    change gradient (RegularizedGap.value (inequalityFeasible g) LinearMap.id F) t = _
    rw [hK, h, sub_apply, id_apply, scalar_adjoint_apply]
    rw [toSpanSingleton_apply_one]
    unfold oscillatingField oscillatingDerivative oscillatingGapGradient
    ring
  let u (k : ℕ) : ℝ := (Real.pi / 2 + k * (2 * Real.pi))⁻¹
  have hu (k : ℕ) : 0 < u k := by dsimp [u]; positivity
  have ht : Tendsto u atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun M => ?_)
    have hm : Tendsto (fun k : ℕ => (k : ℝ) * (2 * Real.pi)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi)
    filter_upwards [tendsto_atTop.1 hm (M - Real.pi / 2)] with k hk
    change M ≤ Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
    linarith
  have hs (k : ℕ) : Real.sin (u k)⁻¹ = 1 := by
    simp [u, Real.sin_add_nat_mul_two_pi]
  have hc (k : ℕ) : Real.cos (u k)⁻¹ = 0 := by
    simp [u, Real.cos_add_nat_mul_two_pi]
  let A : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (-2)
  refine ⟨g, F, singletonLinearConstraint_contDiff, singletonLinearConstraint_convex,
    oscillatingField_contDiff, hx, singleton_crcq hK, fun hsub => ?_⟩
  have hlim : A ∈ limitingJacobianWithin (gradient V) univ 0 := by
    rw [hG]
    refine ⟨u, fun k => ⟨mem_univ _,
      (oscillatingGapGradient_hasDerivAt _ (hu k).ne').differentiableAt⟩, ht, ?_⟩
    have he (k : ℕ) : fderiv ℝ oscillatingGapGradient (u k) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (12 * u k ^ 2 - 2) := by
      have hd := (oscillatingGapGradient_hasDerivAt _ (hu k).ne').hasFDerivAt.fderiv
      rw [hd, hs, hc]
      congr 1
      ring
    simp only [he]
    exact ((smulRightL ℝ ℝ ℝ ℝ ℝ
      (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt.tendsto.comp
      (by simpa using ((ht.pow 2).const_mul 12).sub_const 2))
  obtain ⟨P, hP, he⟩ := hsub hlim
  have hD : fderiv ℝ F 0 = 0 := by
    rw [(oscillatingField_hasDerivAt 0).hasFDerivAt.fderiv]
    simp [oscillatingDerivative]
  have hpos := (projectionNewtonOperators_properties singletonLinearConstraint_contDiff
    singletonLinearConstraint_convex (DGap.projectedInput F 1 0) hP).1
  have hp : 0 ≤ P 1 := by
    simpa using hpos.inner_nonneg_left (1 : ℝ)
  have he₁ := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
  have hA : A 1 = -2 := by simp [A]
  rw [hA] at he₁
  rw [hD] at he₁
  simp [DGap.regularizedGradientNewtonModel] at he₁
  linarith

private theorem oscillatingDerivative_hasDerivAt (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt oscillatingDerivative
      (6 * t * Real.sin t⁻¹ - 4 * Real.cos t⁻¹ - Real.sin t⁻¹ / t) t := by
  have hs := (Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht)
  have hc := (Real.hasDerivAt_cos t⁻¹).comp t (hasDerivAt_inv ht)
  convert ((((hasDerivAt_id t).pow 2).const_mul 3).mul hs).sub ((hasDerivAt_id t).mul hc) using 1
  · funext y
    simp only [oscillatingDerivative, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq,
      Function.comp_apply]
  · simp only [Function.comp_apply, Pi.pow_apply, id_eq]
    norm_num
    field_simp
    ring

private noncomputable def dgapField (t : ℝ) := 2 * t + oscillatingField t

private noncomputable def dgapFieldDeriv (t : ℝ) := 2 + oscillatingDerivative t

private theorem dgapField_hasDerivAt (t : ℝ) : HasDerivAt dgapField (dgapFieldDeriv t) t := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  exact hlin.add (oscillatingField_hasDerivAt t)

private theorem dgapField_contDiff : ContDiff ℝ 1 dgapField := by
  have hlin : ContDiff ℝ 1 (fun y : ℝ => 2 * y) := contDiff_const.mul contDiff_id
  exact hlin.add oscillatingField_contDiff

private noncomputable def dgapGradientOnPos (t : ℝ) :=
  dgapField t + (dgapFieldDeriv t - 1) * t - dgapFieldDeriv t * dgapField t / 4

private theorem dgapGradientOnPos_hasDerivAt (t : ℝ) (ht : t ≠ 0)
    (hs : Real.sin t⁻¹ = 1) (hc : Real.cos t⁻¹ = 0) :
    HasDerivAt dgapGradientOnPos ((3 : ℝ) / 2 + 25 / 4 * t ^ 2 - 15 / 4 * t ^ 4) t := by
  have h₁ := dgapField_hasDerivAt t
  have h₂ := (oscillatingDerivative_hasDerivAt t ht).const_add 2
  have hd : HasDerivAt dgapFieldDeriv
      (6 * t * Real.sin t⁻¹ - 4 * Real.cos t⁻¹ - Real.sin t⁻¹ / t) t := h₂
  convert (h₁.add ((hd.sub_const 1).mul (hasDerivAt_id t))).sub
    ((hd.mul h₁).div_const 4) using 1
  · funext y
    rfl
  · simp only [dgapField, dgapFieldDeriv, oscillatingField, oscillatingDerivative, hs, hc, mul_one,
      mul_zero, sub_zero, id_eq]
    field_simp
    ring

private theorem scalar_linear_apply (T : ℝ →L[ℝ] ℝ) (t : ℝ) : T t = t * T 1 := by
  simpa only [smul_eq_mul, mul_one] using T.map_smul t (1 : ℝ)

private theorem regularizedModel_apply_one (c : ℝ) (D P : ℝ →L[ℝ] ℝ) :
    DGap.regularizedGradientNewtonModel c D P 1 =
      D 1 + (D 1 - c) * (1 - (1 - c⁻¹ * D 1) * P 1) := by
  unfold DGap.regularizedGradientNewtonModel
  simp only [add_apply, comp_apply, sub_apply, smul_apply, id_apply, smul_eq_mul,
    scalar_adjoint_apply]
  rw [scalar_linear_apply P]
  ring

/-- The printed D-gap limiting-Jacobian inclusion in **Proposition 10.4.4**
of [facchinei2003finite] can also fail for a continuously differentiable
field on a half-line. -/
theorem proposition_10_4_4_limiting_dgapJacobian_counterexample :
    ∃ (g : Unit → ℝ → ℝ) (F : ℝ → ℝ)
      (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j)),
      ContDiff ℝ 1 F ∧ IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) 0 ∧
      IsInequalityCRCQPoint g 0 ∧
      ¬ limitingJacobianWithin
        (gradient (DGap.value (inequalityFeasible g) LinearMap.id F 1 4)) univ 0 ⊆
          DGap.gradientNewtonModels hg hcv F 1 4 0 := by
  let g (_ : Unit) (t : ℝ) := -t
  let F := dgapField
  let K := inequalityFeasible g
  let W := DGap.value K LinearMap.id F 1 4
  have hK : K = Ici 0 := by ext t; simp [K, g, inequalityFeasible]
  have h0 : (0 : ℝ) ∈ K := hK.symm ▸ mem_Ici.mpr le_rfl
  have hne : K.Nonempty := ⟨0, h0⟩
  have hcl : IsClosed K := hK.symm ▸ isClosed_Ici
  have hcvK : Convex ℝ K := hK.symm ▸ convex_Ici 0
  have hg (j : Unit) : ContDiff ℝ 2 (g j) := contDiff_id.neg
  have hcv (j : Unit) : ConvexOn ℝ univ (g j) := (concaveOn_id convex_univ).neg
  have hx : IsVariationalInequalitySolution F 0 0 K 0 := by
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨h0, fun y _ => ?_⟩
    simp [F, dgapField, oscillatingField]
  have hCRC : IsInequalityCRCQPoint g 0 := by
    refine ⟨h0, Eventually.of_forall fun y J _ => ?_⟩
    have he (t : ℝ) (j : Unit) : gradient (g j) t = -1 := by simp [g, gradient_eq_deriv']
    have he' : (fun j : J => gradient (g j) y) = fun j : J => gradient (g j) 0 :=
      funext fun j => (he y j).trans (he 0 j).symm
    rw [he']
  have hposGrad (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : gradient W t = dgapGradientOnPos t := by
    have hf : |oscillatingField t| ≤ t ^ 3 := by
      simp only [oscillatingField, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le 3)]
      exact mul_le_of_le_one_right (pow_nonneg ht.1.le 3) (Real.abs_sin_le_one _)
    have htcube : t ^ 3 < t := by
      have h := mul_pos ht.1 (sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide : (2 : ℕ) ≠ 0)))
      nlinarith
    have hS₁ : DGap.projectedInput F 1 t ≤ 0 := by
      dsimp [DGap.projectedInput, F, dgapField]
      norm_num
      linarith [(abs_le.mp hf).1]
    have hS₄ : 0 ≤ DGap.projectedInput F 4 t := by
      dsimp [DGap.projectedInput, F, dgapField]
      norm_num
      linarith [(abs_le.mp hf).2, ht.1]
    have hP₁ : bestApprox K (DGap.projectedInput F 1 t) = 0 := by
      refine (bestApprox_eq_iff hne hcl hcvK).mpr ⟨h0, ?_⟩
      intro v hv
      have hv' : 0 ≤ v := mem_Ici.mp (hK ▸ hv)
      simpa [mul_comm] using mul_nonpos_of_nonpos_of_nonneg hS₁ hv'
    have hP₄ : bestApprox K (DGap.projectedInput F 4 t) = DGap.projectedInput F 4 t :=
      bestApprox_eq_self_of_mem hcvK (hK.symm ▸ mem_Ici.mpr hS₄)
    have h₁ := DGap.hasGradientAt_regularizedValue_id hne hcl hcvK zero_lt_one
      (dgapField_hasDerivAt t).hasFDerivAt
    have h₂ := DGap.hasGradientAt_regularizedValue_id hne hcl hcvK
      (by norm_num : (0 : ℝ) < 4) (dgapField_hasDerivAt t).hasFDerivAt
    have hb := (hasGradientAt_iff_hasFDerivAt.mp h₁).sub (hasGradientAt_iff_hasFDerivAt.mp h₂)
    have hr : HasGradientAt W _ t :=
      hasGradientAt_iff_hasFDerivAt.mpr (by rw [map_sub]; exact hb)
    rw [hr.gradient, hP₁, hP₄]
    simp only [one_smul, sub_apply, id_apply, smul_apply, smul_eq_mul, sub_zero,
      scalar_adjoint_apply, toSpanSingleton_apply_one]
    unfold DGap.projectedInput dgapGradientOnPos
    change _ = F t + (dgapFieldDeriv t - 1) * t - dgapFieldDeriv t * F t / 4
    simp only [smul_eq_mul]
    ring
  let u (k : ℕ) : ℝ := (Real.pi / 2 + k * (2 * Real.pi))⁻¹
  have hu (k : ℕ) : u k ∈ Ioo (0 : ℝ) 1 := by
    have h : 1 < Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
      have hn : 0 ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_nonneg (Nat.cast_nonneg k) (by positivity)
      linarith [Real.pi_gt_three]
    exact ⟨by dsimp [u]; positivity, inv_lt_one_of_one_lt₀ h⟩
  have ht : Tendsto u atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun M => ?_)
    have hm : Tendsto (fun k : ℕ => (k : ℝ) * (2 * Real.pi)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi)
    filter_upwards [tendsto_atTop.1 hm (M - Real.pi / 2)] with k hk
    change M ≤ Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
    linarith
  have hd (k : ℕ) : HasDerivAt (gradient W)
      ((3 : ℝ) / 2 + 25 / 4 * u k ^ 2 - 15 / 4 * u k ^ 4) (u k) := by
    have he : gradient W =ᶠ[𝓝 (u k)] dgapGradientOnPos :=
      (show ∀ᶠ y in 𝓝 (u k), y ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhds (hu k).1 (hu k).2).mono
        fun y hy => hposGrad y hy
    exact he.hasDerivAt_iff.mpr (dgapGradientOnPos_hasDerivAt _ (hu k).1.ne'
      (by simp [u, Real.sin_add_nat_mul_two_pi]) (by simp [u, Real.cos_add_nat_mul_two_pi]))
  let A : ℝ →L[ℝ] ℝ := toSpanSingleton ℝ ((3 : ℝ) / 2)
  refine ⟨g, F, hg, hcv, dgapField_contDiff, hx, hCRC, fun hc => ?_⟩
  have hlim : A ∈ limitingJacobianWithin (gradient W) univ 0 := by
    refine ⟨u, fun k => ⟨mem_univ _, (hd k).differentiableAt⟩, ht, ?_⟩
    have he (k : ℕ) := (hd k).hasFDerivAt.fderiv
    simp only [he]
    have hlimD : Tendsto (fun k => (3 : ℝ) / 2 + 25 / 4 * u k ^ 2 - 15 / 4 * u k ^ 4)
        atTop (𝓝 ((3 : ℝ) / 2)) := by
      simpa using ((((ht.pow 2).const_mul (25 / 4)).const_add (3 / 2)).sub
        ((ht.pow 4).const_mul (15 / 4)))
    exact (smulRightL ℝ ℝ ℝ ℝ ℝ
      (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt.tendsto.comp hlimD
  obtain ⟨_, ⟨P, hp, rfl⟩, _, ⟨Q, hq, rfl⟩, he⟩ := hc hlim
  have hp₀ : 0 ≤ P 1 :=
    by simpa using (projectionNewtonOperators_properties hg hcv _ hp).1.inner_nonneg_left (1 : ℝ)
  have hq₁ : Q 1 ≤ 1 := by
    have h := (projectionNewtonOperators_properties hg hcv _ hq).2.2.inner_nonneg_left (1 : ℝ)
    simpa [sub_apply, id_apply, sub_nonneg] using h
  have hD : fderiv ℝ F 0 1 = 2 := by
    change fderiv ℝ dgapField 0 1 = 2
    simp [(dgapField_hasDerivAt 0).hasFDerivAt.fderiv, dgapFieldDeriv, oscillatingDerivative]
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
  change A 1 = (_ - _ : ℝ →L[ℝ] ℝ) 1 at h
  change toSpanSingleton ℝ ((3 : ℝ) / 2) 1 = _ at h
  rw [toSpanSingleton_apply_one, sub_apply, regularizedModel_apply_one,
    regularizedModel_apply_one, hD] at h
  norm_num at h
  linarith

end FacchineiPang.Chapter10
