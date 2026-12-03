/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.StrongNewtonApproximation
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton

/-!
# Quadratic Newton residuals of Euclidean gap gradients
-/

open Asymptotics Constrained ContinuousLinearMap Filter Optimization Set Topology

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Finite κ]
  {g : κ → E → ℝ} {F : E → E} {x : E} {a b c : ℝ}

/-- The regularized gap gradient has a quadratic residual for every
supported Newton model when the derivative and constraint Hessians
satisfy anchored Lipschitz estimates. -/
theorem regularizedGradientNewtonModels_eventually_second_order
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) (hc : 0 < c)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x)
    (hD : (fun y => fderiv ℝ F y - fderiv ℝ F x) =O[𝓝 x] (fun y => y - x))
    (hH : ∀ j, (fun y => hessianOperator (g j) y - hessianOperator (g j) x) =O[𝓝 x]
      (fun y => y - x)) :
    let V := RegularizedGap.value (inequalityFeasible g) (c • LinearMap.id) F
    ∃ C > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ M ∈ regularizedGradientNewtonModels hg hcv F c y,
      ‖gradient V y + M (x - y) - gradient V x‖ ≤ C * ‖y - x‖ ^ 2 := by
  let K := inequalityFeasible g
  let P := bestApprox K
  let V := RegularizedGap.value K (c • LinearMap.id) F
  let S := projectedInput F c
  let D := fderiv ℝ F
  let I := ContinuousLinearMap.id ℝ E
  let B (y : E) : E →L[ℝ] E := (D y).adjoint - c • I
  let R (y : E) := y - P (S y)
  have hK : K = ⋂ j, {p | g j p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hKne : K.Nonempty := ⟨x, hx.1⟩
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hPx : P (S x) = x := by
    have hA := RegularizedGap.isCoercive_smul
      (isSymmetricCoercive_id (E := E)).isCoercive hc
    have h := (RegularizedGap.maximizer_eq_self_iff hKne hKcl hKcv hA F x).mpr hx
    change bestApprox K (x - c⁻¹ • F x) = x
    rw [← point_eq_bestApprox hKne hKcl hKcv hc]
    exact h
  have hRx : R x = 0 := by dsimp only [R]; rw [hPx, sub_self]
  have hC : IsInequalityCRCQPoint g (P (S x)) := by rwa [hPx]
  have hV (y : E) : gradient V y = F y + B y (R y) :=
    (hasGradientAt_regularizedValue_id hKne hKcl hKcv hc
      (hF.differentiable one_ne_zero y).hasFDerivAt).gradient
  have hS : ContDiff ℝ 1 S := contDiff_id.sub (hF.const_smul c⁻¹)
  have hDS (y : E) : fderiv ℝ S y = I - c⁻¹ • D y := by
    exact ((hasFDerivAt_id y).sub
      ((hF.differentiable one_ne_zero y).hasFDerivAt.const_smul c⁻¹)).fderiv
  obtain ⟨L, U, hU, hLip⟩ := hS.contDiffAt.exists_lipschitzOnWith (x := x)
  let C := ‖B x‖ + 1
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hB : Continuous B :=
    (ContinuousLinearMap.adjoint.continuous.comp (hF.continuous_fderiv one_ne_zero)).sub
      continuous_const
  have hBnear : ∀ᶠ y in 𝓝 x, ‖B y‖ < C :=
    hB.continuousAt.norm.tendsto.eventually_lt_const (by dsimp only [C]; linarith)
  have hDS' : (fun y => fderiv ℝ S y - fderiv ℝ S x) =O[𝓝 x] (fun y => y - x) := by
    refine (hD.const_smul_left (-c⁻¹)).congr_left (fun y => ?_)
    change (-c⁻¹) • (D y - D x) = fderiv ℝ S y - fderiv ℝ S x
    rw [hDS, hDS, neg_smul, smul_sub, sub_sub_sub_cancel_left, ← neg_sub, neg_neg]
  obtain ⟨CF, hCF, hFbound⟩ :=
    (hF.differentiable one_ne_zero).exists_eventually_norm_reversed_taylor_le_sq hD
  obtain ⟨CS, hCS, hSbound⟩ :=
    (hS.differentiable one_ne_zero).exists_eventually_norm_reversed_taylor_le_sq hDS'
  have hH' : ∀ j,
      (fun y => hessianOperator (g j) y - hessianOperator (g j) (P (S x))) =O[𝓝 (P (S x))]
        (fun y => y - P (S x)) := by simpa only [hPx] using hH
  obtain ⟨CP, hCP, hPbound⟩ := projectionNewtonOperators_eventually_second_order hg hcv hC hH'
  let C₀ := CP * ((L : ℝ) + 1) ^ 2 + CS
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨CF + C * C₀, by positivity, ?_⟩
  filter_upwards [hS.continuous.continuousAt.eventually hPbound, hBnear,
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU), hFbound, hSbound] with y hproject hBy hyU hFin hSin
  rintro M ⟨A, hA, rfl⟩
  let v := x - y
  let N := I - A.comp (I - c⁻¹ • D y)
  have hA_norm := (projectionNewtonOperators_properties hg hcv (S y) hA).2.1
  have hd : ‖S y - S x‖ ≤ ((L : ℝ) + 1) * ‖y - x‖ := by
    have h := hLip.dist_le_mul y hyU x (mem_of_mem_nhds hU)
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hY : ‖P (S y) + A (S x - S y) - P (S x)‖ ≤
      CP * ((L : ℝ) + 1) ^ 2 * ‖y - x‖ ^ 2 := by
    refine (hproject A hA).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hCP.le).trans_eq
      (by ring)
  have hRe : R y + N v - R x =
      -(P (S y) + A (S x - S y) - P (S x)) +
        A (S x - S y - fderiv ℝ S y v) := by
    dsimp only [R, N, v]
    rw [hDS]
    simp only [sub_apply, comp_apply, I, id_apply, map_sub]
    abel
  have hT : ‖A (S x - S y - fderiv ℝ S y v)‖ ≤ CS * ‖y - x‖ ^ 2 := by
    have hsign : S x - S y - fderiv ℝ S y v =
        -(S y + fderiv ℝ S y (x - y) - S x) := by dsimp only [v]; abel
    rw [hsign, map_neg, norm_neg]
    exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)).trans
      (by simpa only [one_mul] using hSin))
  have hR : ‖R y + N v - R x‖ ≤ C₀ * ‖y - x‖ ^ 2 := by
    rw [hRe]
    exact (norm_add_le _ _).trans ((add_le_add (by simpa only [norm_neg] using hY) hT).trans_eq
      (by dsimp [C₀]; ring))
  have hEq : gradient V y + regularizedGradientNewtonModel c (D y) A v - gradient V x =
      (F y + D y v - F x) + B y (R y + N v - R x) := by
    rw [hV, hV, hRx, map_zero, add_zero, sub_zero]
    change (F y + B y (R y)) + (D y + (B y).comp N) v - F x =
      (F y + D y v - F x) + B y (R y + N v)
    simp only [add_apply, comp_apply, map_add]
    abel
  change ‖gradient V y + regularizedGradientNewtonModel c (D y) A v - gradient V x‖ ≤ _
  rw [hEq]
  have hBout := ((B y).le_opNorm _).trans (mul_le_mul hBy.le hR (norm_nonneg _) hCpos.le)
  exact (norm_add_le _ _).trans ((add_le_add hFin hBout).trans_eq (by ring))

/-- Differences of the regularized gradient models give the quadratic
residual estimate for the D-gap gradient. -/
theorem gradientNewtonModels_eventually_second_order
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x)
    (hD : (fun y => fderiv ℝ F y - fderiv ℝ F x) =O[𝓝 x] (fun y => y - x))
    (hH : ∀ j, (fun y => hessianOperator (g j) y - hessianOperator (g j) x) =O[𝓝 x]
      (fun y => y - x)) :
    let V := value (inequalityFeasible g) LinearMap.id F a b
    ∃ C > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ M ∈ gradientNewtonModels hg hcv F a b y,
      ‖gradient V y + M (x - y) - gradient V x‖ ≤ C * ‖y - x‖ ^ 2 := by
  let K := inequalityFeasible g
  let V₁ := RegularizedGap.value K (a • LinearMap.id) F
  let V₂ := RegularizedGap.value K (b • LinearMap.id) F
  let V := value K LinearMap.id F a b
  have hK : K = ⋂ j, {p | g j p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hKne : K.Nonempty := ⟨x, hx.1⟩
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hb := ha.trans hab
  have hgrad (z : E) : gradient V z = gradient V₁ z - gradient V₂ z := by
    let hD := (hF.differentiable one_ne_zero z).hasFDerivAt
    let h₁ := hasGradientAt_regularizedValue_id hKne hKcl hKcv ha hD
    let h₂ := hasGradientAt_regularizedValue_id hKne hKcl hKcv hb hD
    have hh : HasGradientAt V (gradient V₁ z - gradient V₂ z) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      have h₁' := (hasGradientAt_iff_hasFDerivAt.mp h₁)
      have h₂' := (hasGradientAt_iff_hasFDerivAt.mp h₂)
      rw [h₁.gradient, h₂.gradient]
      exact h₁'.sub h₂'
    exact hh.gradient
  obtain ⟨CA, hCA, hA⟩ :=
    regularizedGradientNewtonModels_eventually_second_order hg hcv hF ha hx hCRCQ hD hH
  obtain ⟨CB, hCB, hB⟩ :=
    regularizedGradientNewtonModels_eventually_second_order hg hcv hF hb hx hCRCQ hD hH
  refine ⟨CA + CB, add_pos hCA hCB, ?_⟩
  filter_upwards [hA, hB] with y h₁ h₂
  rintro M ⟨A, hA, B, hB, rfl⟩
  have he : gradient V y + (A - B) (x - y) - gradient V x =
      (gradient V₁ y + A (x - y) - gradient V₁ x) -
        (gradient V₂ y + B (x - y) - gradient V₂ x) := by
    rw [sub_apply, hgrad y, hgrad x]
    abel
  change ‖gradient V y + (A - B) (x - y) - gradient V x‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (h₁ A hA) (h₂ B hB)).trans_eq (by ring))

end DGap
