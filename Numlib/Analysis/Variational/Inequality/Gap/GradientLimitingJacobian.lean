/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ActiveRays
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton

/-!
# Limiting Jacobians of gap gradients with smooth fields
-/

open Constrained ContinuousLinearMap Filter Metric Set Topology

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype κ]
  {g : κ → E → ℝ} {F : E → E} {a b c : ℝ} {x : E}

local notation "K" => inequalityFeasible g
local notation "V" => RegularizedGap.value (inequalityFeasible g) (c • LinearMap.id) F

omit [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype κ] in
private theorem gap_feasible_closed_convex
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j)) :
    IsClosed K ∧ Convex ℝ K := by
  have he : K = ⋂ j, {p | g j p ≤ 0} := by ext p; simp [inequalityFeasible]
  rw [he]
  exact ⟨isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const,
    convex_iInter fun j => by simpa using (hcv j).convex_le 0⟩

private theorem exists_supported_regularizedGradient_charts
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 2 F) (hc : 0 < c)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hCRCQ : IsInequalityCRCQPoint g x)
    (hm : ∀ᶠ u in 𝓝 (projectedInput F c x), HasProjectionMultiplier g u) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ k : ℕ, ∃ Q : Fin k → E → E,
      IsPiecewiseC1WithOn (gradient V) Q U ∧
        ∀ i, fderiv ℝ (Q i) x ∈ regularizedGradientNewtonModels hg hcv F c x := by
  classical
  let P := bestApprox K
  let S := projectedInput F c
  let D := fderiv ℝ F
  let I := ContinuousLinearMap.id ℝ E
  let B (y : E) := (D y).adjoint - c • I
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by decide)
  have hne : Set.Nonempty K := ⟨x, hx.1⟩
  obtain ⟨hcl, hcvK⟩ := gap_feasible_closed_convex hg hcv
  have hPx : P (S x) = x := by
    have hA := RegularizedGap.isCoercive_smul
      (isSymmetricCoercive_id (E := E)).isCoercive hc
    have h := (RegularizedGap.maximizer_eq_self_iff hne hcl hcvK hA F x).mpr hx
    change bestApprox K (x - c⁻¹ • F x) = x
    rw [← point_eq_bestApprox hne hcl hcvK hc]
    exact h
  have hC : IsInequalityCRCQPoint g (P (S x)) := by rwa [hPx]
  have hS : ContDiff ℝ 1 S := contDiff_id.sub (hF₁.const_smul c⁻¹)
  have hDS : HasFDerivAt S (I - c⁻¹ • D x) x :=
    (hasFDerivAt_id x).sub ((hF₁.differentiable one_ne_zero x).hasFDerivAt.const_smul c⁻¹)
  have hD : ContDiff ℝ 1 D := hF.fderiv_right (by decide)
  let adj : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.adjoint
  let LAdj := adj.toContinuousLinearEquiv.toContinuousLinearMap
  have hB : ContDiff ℝ 1 B := (hD.continuousLinearMap_comp LAdj).sub contDiff_const
  have hV (y : E) : gradient V y = F y + B y (y - P (S y)) :=
    (hasGradientAt_regularizedValue_id hne hcl hcvK hc
      (hF₁.differentiable one_ne_zero y).hasFDerivAt).gradient
  have hVc : Continuous (gradient V) := by
    have he : gradient V = fun y => F y + B y (y - P (S y)) := funext hV
    have hPc := (lipschitzWith_bestApprox hne hcl hcvK).continuous
    rw [he]
    exact hF.continuous.add (hB.continuous.clm_apply
      (continuous_id.sub (hPc.comp hS.continuous)))
  obtain ⟨l, q, ⟨hl, hq⟩, hsel⟩ := exists_supportedProjectionSelection_with_derivative hg hcv hC hm
  let J := supportedProjectionBlocks g (S x)
  let R (j : J) (y : E) := y - q j (S y)
  let Q (j : J) (y : E) := F y + B y (R j y)
  have hQa (j : J) : ContDiffAt ℝ 1 (Q j) x :=
    hF₁.contDiffAt.add (hB.contDiffAt.clm_apply
      (contDiffAt_id.sub ((hq j).1.comp x hS.contDiffAt)))
  have hQder (j : J) : fderiv ℝ (Q j) x ∈ regularizedGradientNewtonModels hg hcv F c x := by
    let A := schurProjectionOperator (projectionNewtonMetric g j.1 (P (S x)) (l j))
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv j.1 (P (S x)) (l j) (hl j).2.1⟩
      (supportedGradientMap g j.1 (P (S x))).toLinearMap
      ((supportedGradientMap_injective_iff g j.1 (P (S x))).mpr j.2.1)
    let N := I - A.comp (I - c⁻¹ • D x)
    have hA : A ∈ projectionNewtonOperators hg hcv (S x) := ⟨j.1, l j, j.2.1, hl j, rfl⟩
    have hqder : HasFDerivAt (q j) A (S x) := (hq j).2.2
    have hR : HasFDerivAt (R j) N x := (hasFDerivAt_id x).sub (hqder.comp x hDS)
    have hR₀ : R j x = 0 := sub_eq_zero.mpr ((hq j).2.1.trans hPx).symm
    have hb := (hB.differentiable one_ne_zero x).hasFDerivAt.clm_apply hR
    rw [hR₀, map_zero, add_zero] at hb
    have he : HasFDerivAt (Q j) (D x + (B x).comp N) x :=
      (hF₁.differentiable one_ne_zero x).hasFDerivAt.add hb
    exact ⟨A, hA, he.fderiv.symm⟩
  have hsel' : ∀ᶠ y in 𝓝 x, ∃ j : J, gradient V y = Q j y := by
    filter_upwards [hS.continuous.continuousAt.eventually hsel] with y hy
    obtain ⟨j, hj⟩ := hy
    refine ⟨j, ?_⟩
    rw [hV]
    exact congrArg (fun p => F y + B y (y - p)) hj
  have hQa' : ∀ᶠ y in 𝓝 x, ∀ j : J, ContDiffAt ℝ 1 (Q j) y :=
    eventually_all.mpr fun j => (hQa j).eventually (by decide)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hsel'.and hQa')
  let e := Fintype.equivFin J
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, _, Q ∘ e.symm, ?_, fun j => hQder (e.symm j)⟩
  refine ⟨⟨hVc.continuousOn, fun y hy => ?_⟩,
    fun j y hy => ((hball hy).2 (e.symm j)).contDiffWithinAt⟩
  obtain ⟨j, hj⟩ := (hball hy).1
  refine ⟨e j, ?_⟩
  change gradient V y = (Q ∘ e.symm) (e j) y
  simpa only [Function.comp_apply, e.symm_apply_apply] using hj

/-- The limiting Jacobians of the regularized gap gradient belong to the
supported model family for a twice continuously differentiable field
and locally existing projection multipliers. -/
theorem limitingJacobianWithin_regularizedGradient_subset_of_contDiff_two
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 2 F) (hc : 0 < c)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hCRCQ : IsInequalityCRCQPoint g x)
    (hm : ∀ᶠ u in 𝓝 (projectedInput F c x), HasProjectionMultiplier g u) :
    limitingJacobianWithin (gradient V) univ x ⊆ regularizedGradientNewtonModels hg hcv F c x := by
  obtain ⟨U, hU, hxU, _, Q, hQ, hD⟩ :=
    exists_supported_regularizedGradient_charts hg hcv hF hc hx hCRCQ hm
  rw [← limitingJacobianWithin_eq_univ_of_mem_nhds (hU.mem_nhds hxU),
    hQ.limitingJacobianWithin_eq hU hxU]
  rintro _ ⟨i, -, rfl⟩
  exact hD i

/-- Under the same conditions the limiting Jacobians of the D-gap
gradient belong to the differences of the supported gradient models. -/
theorem limitingJacobianWithin_gradient_subset_of_contDiff_two
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 2 F) (ha : 0 < a) (hab : a < b)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hCRCQ : IsInequalityCRCQPoint g x)
    (hm₁ : ∀ᶠ u in 𝓝 (projectedInput F a x), HasProjectionMultiplier g u)
    (hm₂ : ∀ᶠ u in 𝓝 (projectedInput F b x), HasProjectionMultiplier g u) :
    limitingJacobianWithin (gradient (value K LinearMap.id F a b)) univ x ⊆
      gradientNewtonModels hg hcv F a b x := by
  let V₁ := RegularizedGap.value K (a • LinearMap.id) F
  let V₂ := RegularizedGap.value K (b • LinearMap.id) F
  let W := value K LinearMap.id F a b
  have hb := ha.trans hab
  have hne : Set.Nonempty K := ⟨x, hx.1⟩
  obtain ⟨hcl, hcvK⟩ := gap_feasible_closed_convex hg hcv
  have hG : gradient W = gradient V₁ - gradient V₂ := by
    funext y
    have hd := (hF.differentiable (by decide) y).hasFDerivAt
    have h₁ := hasGradientAt_regularizedValue_id hne hcl hcvK ha hd
    have h₂ := hasGradientAt_regularizedValue_id hne hcl hcvK hb hd
    have he : HasGradientAt W (gradient V₁ y - gradient V₂ y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      have h₁' := hasGradientAt_iff_hasFDerivAt.mp h₁
      have h₂' := hasGradientAt_iff_hasFDerivAt.mp h₂
      rw [h₁.gradient, h₂.gradient]
      exact h₁'.sub h₂'
    exact he.gradient
  obtain ⟨U₁, hU₁, hx₁, k₁, Q₁, hQ₁, hD₁⟩ :=
    exists_supported_regularizedGradient_charts hg hcv hF ha hx hCRCQ hm₁
  obtain ⟨U₂, hU₂, hx₂, k₂, Q₂, hQ₂, hD₂⟩ :=
    exists_supported_regularizedGradient_charts hg hcv hF hb hx hCRCQ hm₂
  let U := U₁ ∩ U₂
  let Q (i : Fin k₁ × Fin k₂) := Q₁ i.1 - Q₂ i.2
  have hU : IsOpen U := hU₁.inter hU₂
  have hxU : x ∈ U := ⟨hx₁, hx₂⟩
  have hQ : IsPiecewiseC1WithOn (gradient W) Q U := by
    rw [hG]
    refine ⟨⟨(hQ₁.1.1.mono inter_subset_left).sub (hQ₂.1.1.mono inter_subset_right), ?_⟩,
      fun i => ((hQ₁.2 _).mono inter_subset_left).sub ((hQ₂.2 _).mono inter_subset_right)⟩
    intro y hy
    obtain ⟨i, hi⟩ := hQ₁.1.2 y hy.1
    obtain ⟨j, hj⟩ := hQ₂.1.2 y hy.2
    exact ⟨(i, j), congrArg₂ (· - ·) hi hj⟩
  change limitingJacobianWithin (gradient W) univ x ⊆ _
  rw [← limitingJacobianWithin_eq_univ_of_mem_nhds (hU.mem_nhds hxU),
    hQ.limitingJacobianWithin_eq hU hxU]
  rintro _ ⟨i, -, rfl⟩
  have hd₁ := ((hQ₁.2 i.1 x hx₁).contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt_one.hasFDerivAt
  have hd₂ := ((hQ₂.2 i.2 x hx₂).contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt_one.hasFDerivAt
  exact ⟨_, hD₁ i.1, _, hD₂ i.2, (hd₁.sub hd₂).fderiv⟩

end DGap
