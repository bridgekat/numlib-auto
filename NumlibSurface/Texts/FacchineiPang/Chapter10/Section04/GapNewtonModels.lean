/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.GradientLimitingJacobian
import Numlib.Analysis.Variational.Inequality.Gap.StrongGradientNewton
import Numlib.Nonlinear.Newton.UniformModelRemainder

/-!
# Newton models for the regularized and D-gap gradients
-/

open Asymptotics Constrained Filter Optimization Set Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The first-order gradient estimates in **Proposition 10.4.4** of
[facchinei2003finite]. The coefficient of the displacement in the
regularized gap gradient is the weight c, correcting the printed reciprocal.
The regularized model follows from the projector model and the D-gap model
is the difference of the two regularized models. -/
theorem proposition_10_4_4_first_order {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) {x : E}
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x) :
    (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∀ᶠ y in 𝓝 x, ∀ M ∈ DGap.regularizedGradientNewtonModels hg hcv F c y,
        let V := RegularizedGap.value (inequalityFeasible g) (c • LinearMap.id) F
        ‖gradient V y + M (x - y) - gradient V x‖ ≤ ε * ‖y - x‖) ∧
    (∀ a b : ℝ, 0 < a → a < b → ∀ ε > (0 : ℝ),
      ∀ᶠ y in 𝓝 x, ∀ M ∈ DGap.gradientNewtonModels hg hcv F a b y,
        let V := DGap.value (inequalityFeasible g) LinearMap.id F a b
        ‖gradient V y + M (x - y) - gradient V x‖ ≤ ε * ‖y - x‖) :=
  ⟨fun _ hc _ hε =>
    DGap.regularizedGradientNewtonModels_eventually_first_order hg hcv hF hc hx hCRCQ hε,
    fun _ _ ha hab _ hε => DGap.gradientNewtonModels_eventually_first_order
      hg hcv hF ha hab hx hCRCQ hε⟩

/-- The strong residual estimates in **Proposition 10.4.4** of
[facchinei2003finite]. The anchored derivative bounds suffice for
uniform quadratic errors of the regularized and D-gap gradient models. -/
theorem proposition_10_4_4_second_order {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) {x : E}
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x)
    (hD : (fun y => fderiv ℝ F y - fderiv ℝ F x) =O[𝓝 x] (fun y => y - x))
    (hH : ∀ j, (fun y => hessianOperator (g j) y - hessianOperator (g j) x) =O[𝓝 x]
      (fun y => y - x)) :
    (∀ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ y in 𝓝 x, ∀ M ∈ DGap.regularizedGradientNewtonModels hg hcv F c y,
        let V := RegularizedGap.value (inequalityFeasible g) (c • LinearMap.id) F
        ‖gradient V y + M (x - y) - gradient V x‖ ≤ C * ‖y - x‖ ^ 2) ∧
    (∀ a b : ℝ, 0 < a → a < b → ∃ C > (0 : ℝ),
      ∀ᶠ y in 𝓝 x, ∀ M ∈ DGap.gradientNewtonModels hg hcv F a b y,
        let V := DGap.value (inequalityFeasible g) LinearMap.id F a b
        ‖gradient V y + M (x - y) - gradient V x‖ ≤ C * ‖y - x‖ ^ 2) :=
  ⟨fun _ hc =>
    DGap.regularizedGradientNewtonModels_eventually_second_order hg hcv hF hc hx hCRCQ hD hH,
    fun _ _ ha hab => DGap.gradientNewtonModels_eventually_second_order
      hg hcv hF ha hab hx hCRCQ hD hH⟩

private theorem eventually_nonempty_regularizedModels {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : Continuous F) {x : E} {c : ℝ}
    (hm : ∀ᶠ u in 𝓝 (DGap.projectedInput F c x), HasProjectionMultiplier g u) :
    ∀ᶠ y in 𝓝 x, (DGap.regularizedGradientNewtonModels hg hcv F c y).Nonempty := by
  have hS : Continuous (DGap.projectedInput F c) :=
    continuous_id.sub (hF.const_smul c⁻¹)
  filter_upwards [hS.continuousAt.eventually hm] with y hy
  exact (projectionNewtonOperators_nonempty_of_hasProjectionMultiplier hg hcv hy).image _

private theorem eventually_nonempty_differenceModels {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    {x : E} {a b : ℝ}
    (h₁ : ∀ᶠ y in 𝓝 x, (DGap.regularizedGradientNewtonModels hg hcv F a y).Nonempty)
    (h₂ : ∀ᶠ y in 𝓝 x, (DGap.regularizedGradientNewtonModels hg hcv F b y).Nonempty) :
    ∀ᶠ y in 𝓝 x, (DGap.gradientNewtonModels hg hcv F a b y).Nonempty := by
  filter_upwards [h₁, h₂] with y hya hyb
  obtain ⟨A, hA⟩ := hya
  obtain ⟨B, hB⟩ := hyb
  exact ⟨A - B, ⟨A, hA, B, hB, rfl⟩⟩

private theorem approximationAt_of_clm_remainder {G : E → E} {A : E → Set (E →L[ℝ] E)} {x : E}
    (hne : ∀ᶠ y in 𝓝 x, (A y).Nonempty)
    (hR : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ M ∈ A y, ‖G y + M (x - y) - G x‖ ≤ ε * ‖y - x‖) :
    Newton.ApproximationAt G (fun y => (fun M : E →L[ℝ] E => (M : E → E)) '' A y) x := by
  apply Newton.approximationAt_of_eventually_norm_remainder_le
  · exact hne.mono fun _ hy => hy.image _
  · filter_upwards with y
    rintro _ ⟨M, _, rfl⟩
    exact map_zero M
  · intro ε hε
    filter_upwards [hR ε hε] with y hy
    rintro _ ⟨M, hM, rfl⟩
    exact hy M hM

/-- The first-order schemes in **Proposition 10.4.4** of
[facchinei2003finite] have nonempty model families under local projection
multiplier existence. -/
theorem proposition_10_4_4_approximationAt {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) {x : E} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x)
    (hm₁ : ∀ᶠ u in 𝓝 (DGap.projectedInput F a x), HasProjectionMultiplier g u)
    (hm₂ : ∀ᶠ u in 𝓝 (DGap.projectedInput F b x), HasProjectionMultiplier g u) :
    Newton.ApproximationAt
      (gradient (RegularizedGap.value (inequalityFeasible g) (a • LinearMap.id) F))
      (fun y => (fun M : E →L[ℝ] E => (M : E → E)) ''
        DGap.regularizedGradientNewtonModels hg hcv F a y) x ∧
    Newton.ApproximationAt
      (gradient (DGap.value (inequalityFeasible g) LinearMap.id F a b))
      (fun y => (fun M : E →L[ℝ] E => (M : E → E)) ''
        DGap.gradientNewtonModels hg hcv F a b y) x := by
  have hna := eventually_nonempty_regularizedModels hg hcv hF.continuous hm₁
  have hnb := eventually_nonempty_regularizedModels hg hcv hF.continuous hm₂
  obtain ⟨h₁, h₂⟩ := proposition_10_4_4_first_order hg hcv hF hx hCRCQ
  exact ⟨approximationAt_of_clm_remainder hna (h₁ a ha),
    approximationAt_of_clm_remainder (eventually_nonempty_differenceModels hg hcv hna hnb)
      (h₂ a b ha hab)⟩

/-- The strong schemes of **Proposition 10.4.4** of [facchinei2003finite].
Local projection multipliers ensure the model families are nonempty. -/
theorem proposition_10_4_4_strongApproximationAt {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) {x : E} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x)
    (hD : (fun y => fderiv ℝ F y - fderiv ℝ F x) =O[𝓝 x] (fun y => y - x))
    (hH : ∀ j, (fun y => hessianOperator (g j) y - hessianOperator (g j) x) =O[𝓝 x]
      (fun y => y - x))
    (hm₁ : ∀ᶠ u in 𝓝 (DGap.projectedInput F a x), HasProjectionMultiplier g u)
    (hm₂ : ∀ᶠ u in 𝓝 (DGap.projectedInput F b x), HasProjectionMultiplier g u) :
    Newton.StrongApproximationAt
      (gradient (RegularizedGap.value (inequalityFeasible g) (a • LinearMap.id) F))
      (fun y => (fun M : E →L[ℝ] E => (M : E → E)) ''
        DGap.regularizedGradientNewtonModels hg hcv F a y) x ∧
    Newton.StrongApproximationAt
      (gradient (DGap.value (inequalityFeasible g) LinearMap.id F a b))
      (fun y => (fun M : E →L[ℝ] E => (M : E → E)) ''
        DGap.gradientNewtonModels hg hcv F a b y) x := by
  have hna := eventually_nonempty_regularizedModels hg hcv hF.continuous hm₁
  have hnb := eventually_nonempty_regularizedModels hg hcv hF.continuous hm₂
  obtain ⟨h₁, h₂⟩ := proposition_10_4_4_second_order hg hcv hF hx hCRCQ hD hH
  constructor
  · obtain ⟨C, hC, hC'⟩ := h₁ a ha
    refine ⟨C, hC, ?_⟩
    filter_upwards [hna, hC'] with y hy hbound
    refine ⟨hy.image _, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨map_zero M, hbound M hM⟩
  · obtain ⟨C, hC, hC'⟩ := h₂ a b ha hab
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_nonempty_differenceModels hg hcv hna hnb, hC'] with y hne hbound
    refine ⟨hne.image _, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨map_zero M, hbound M hM⟩

/-- The limiting-Jacobian inclusions in **Proposition 10.4.4** of
[facchinei2003finite] hold for twice continuously differentiable fields
with locally existing projection multipliers. -/
theorem proposition_10_4_4_limitingJacobians_of_contDiff_two {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 2 F) {x : E} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x)
    (hm₁ : ∀ᶠ u in 𝓝 (DGap.projectedInput F a x), HasProjectionMultiplier g u)
    (hm₂ : ∀ᶠ u in 𝓝 (DGap.projectedInput F b x), HasProjectionMultiplier g u) :
    (limitingJacobianWithin
        (gradient (RegularizedGap.value (inequalityFeasible g) (a • LinearMap.id) F)) univ x ⊆
        DGap.regularizedGradientNewtonModels hg hcv F a x) ∧
    (limitingJacobianWithin
        (gradient (DGap.value (inequalityFeasible g) LinearMap.id F a b)) univ x ⊆
        DGap.gradientNewtonModels hg hcv F a b x) :=
  ⟨DGap.limitingJacobianWithin_regularizedGradient_subset_of_contDiff_two hg hcv hF ha hx hCRCQ hm₁,
    DGap.limitingJacobianWithin_gradient_subset_of_contDiff_two hg hcv hF ha hab hx hCRCQ hm₁ hm₂⟩

end FacchineiPang.Chapter10
