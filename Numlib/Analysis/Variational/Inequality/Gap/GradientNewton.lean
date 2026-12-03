/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual

/-!
# First-order Newton models of Euclidean gap gradients
-/

open Asymptotics Constrained ContinuousLinearMap Filter Set Topology

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {g : κ → E → ℝ} {F : E → E} {K : Set E} {x : E} {a b c : ℝ}

/-- The input to the Euclidean projector at regularization weight c. -/
noncomputable def projectedInput (F : E → E) (c : ℝ) (y : E) : E :=
  y - c⁻¹ • F y

/-- For one projection model A, the regularized gradient model is
D + (D* − cI)(I − A(I − D/c)). -/
noncomputable def regularizedGradientNewtonModel (c : ℝ) (D A : E →L[ℝ] E) : E →L[ℝ] E :=
  D + (D.adjoint - c • ContinuousLinearMap.id ℝ E).comp
    (ContinuousLinearMap.id ℝ E - A.comp (ContinuousLinearMap.id ℝ E - c⁻¹ • D))

/-- The regularized gradient model family indexed by the projection models
at the scaled input. -/
noncomputable def regularizedGradientNewtonModels (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (F : E → E) (c : ℝ) (y : E) : Set (E →L[ℝ] E) :=
  regularizedGradientNewtonModel c (fderiv ℝ F y) ''
    projectionNewtonOperators hg hcv (projectedInput F c y)

/-- The D-gap gradient models are differences of independently chosen
regularized gradient models for the two weights. -/
noncomputable def gradientNewtonModels (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (F : E → E) (a b : ℝ) (y : E) : Set (E →L[ℝ] E) :=
  {M | ∃ A ∈ regularizedGradientNewtonModels hg hcv F a y,
    ∃ B ∈ regularizedGradientNewtonModels hg hcv F b y, M = A - B}

/-- In the usual metric the gradient uses the regularization weight c
on the displacement term. -/
theorem hasGradientAt_regularizedValue_id (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hc : 0 < c) {D : E →L[ℝ] E} (hF : HasFDerivAt F D x) :
    HasGradientAt (RegularizedGap.value K (c • LinearMap.id) F)
      (F x + (D.adjoint - c • ContinuousLinearMap.id ℝ E)
        (x - bestApprox K (projectedInput F c x))) x := by
  have hI := isSymmetricCoercive_id (E := E)
  have hd := RegularizedGap.hasGradientAt_value hne hcl hcv
    (RegularizedGap.isCoercive_smul hI.isCoercive hc)
    (RegularizedGap.isSymmetric_smul hI.isSymmetric c) hF
  change HasGradientAt _ (F x + D.adjoint (x - point hne hcl hcv hI.isCoercive hc F x) -
    c • (x - point hne hcl hcv hI.isCoercive hc F x)) x at hd
  rw [point_eq_bestApprox hne hcl hcv hc] at hd
  simpa only [projectedInput, sub_apply, smul_apply, id_apply, add_sub_assoc] using hd

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem eventually_norm_reversed_taylor_le {H : E → E}
    (hH : ContDiff ℝ 1 H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ‖H y + fderiv ℝ H y (x - y) - H x‖ ≤ ε * ‖y - x‖ := by
  let D := fderiv ℝ H
  have h := (hH.differentiable one_ne_zero x).hasFDerivAt.isLittleO
  have h₁ := isLittleO_iff.mp h (half_pos hε)
  have hD : ContinuousAt (fun y => D y - D x) x :=
    (hH.continuous_fderiv one_ne_zero).continuousAt.sub continuousAt_const
  have h₂ : ∀ᶠ y in 𝓝 x, ‖D y - D x‖ < ε / 2 :=
    hD.norm.tendsto.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  have he : H y + D y (x - y) - H x =
      (H y - H x - D x (y - x)) - (D y - D x) (y - x) := by
    simp only [sub_apply, map_sub]
    abel
  change ‖H y + D y (x - y) - H x‖ ≤ _
  rw [he]
  have hbound := ((D y - D x).le_opNorm (y - x)).trans
    (mul_le_mul_of_nonneg_right hy₂.le (norm_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add hy₁ hbound).trans_eq (by ring))

variable [Finite κ]

/-- The corrected regularized gradient models approximate to first order at
a VI solution that satisfies the inequality CRCQ. -/
theorem regularizedGradientNewtonModels_eventually_first_order
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) (hc : 0 < c)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x) {ε : ℝ} (hε : 0 < ε) :
    let V := RegularizedGap.value (inequalityFeasible g) (c • LinearMap.id) F
    ∀ᶠ y in 𝓝 x, ∀ M ∈ regularizedGradientNewtonModels hg hcv F c y,
      ‖gradient V y + M (x - y) - gradient V x‖ ≤ ε * ‖y - x‖ := by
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
  let δ := ε / (2 * C)
  have hδ : 0 < δ := by positivity
  have hδ' : 0 < δ / (2 * ((L : ℝ) + 1)) := by positivity
  have hPest := hS.continuous.continuousAt.eventually
    (projectionNewtonOperators_eventually_first_order hg hcv hC hδ')
  filter_upwards [hPest, hBnear, (show ∀ᶠ y in 𝓝 x, y ∈ U from hU),
    eventually_norm_reversed_taylor_le hF (half_pos hε),
    eventually_norm_reversed_taylor_le hS (half_pos hδ)] with y hproject hBy hyU hFin hSin
  rintro M ⟨A, hA, rfl⟩
  let v := x - y
  let N := I - A.comp (I - c⁻¹ • D y)
  have hA_norm := (projectionNewtonOperators_properties hg hcv (S y) hA).2.1
  have hd : ‖S y - S x‖ ≤ ((L : ℝ) + 1) * ‖y - x‖ := by
    have h := hLip.dist_le_mul y hyU x (mem_of_mem_nhds hU)
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hY : ‖P (S y) + A (S x - S y) - P (S x)‖ ≤ δ / 2 * ‖y - x‖ := by
    have h := (hproject A hA).trans (mul_le_mul_of_nonneg_left hd hδ'.le)
    refine h.trans_eq ?_
    have hh : δ / (2 * ((L : ℝ) + 1)) * ((L : ℝ) + 1) = δ / 2 := by
      have hL : (L : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [← mul_assoc, hh]
  have hRe : R y + N v - R x =
      -(P (S y) + A (S x - S y) - P (S x)) +
        A (S x - S y - fderiv ℝ S y v) := by
    dsimp only [R, N, v]
    rw [hDS]
    simp only [sub_apply, comp_apply, I, id_apply, map_sub]
    abel
  have hT : ‖A (S x - S y - fderiv ℝ S y v)‖ ≤ δ / 2 * ‖y - x‖ := by
    have hsign : S x - S y - fderiv ℝ S y v =
        -(S y + fderiv ℝ S y (x - y) - S x) := by dsimp only [v]; abel
    rw [hsign, map_neg, norm_neg]
    exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)).trans
      (by simpa only [one_mul] using hSin))
  have hR : ‖R y + N v - R x‖ ≤ δ * ‖y - x‖ := by
    rw [hRe]
    exact (norm_add_le _ _).trans ((add_le_add (by simpa only [norm_neg] using hY) hT).trans_eq
      (by ring))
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
  exact (norm_add_le _ _).trans ((add_le_add hFin hBout).trans_eq (by
    have he : C * δ = ε / 2 := by dsimp only [δ]; field_simp
    rw [← mul_assoc, he]
    ring))

/-- Differences of the corrected gradient models give the D-gap gradient
first-order estimate at a CRCQ VI solution. -/
theorem gradientNewtonModels_eventually_first_order
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x) {ε : ℝ} (hε : 0 < ε) :
    let V := value (inequalityFeasible g) LinearMap.id F a b
    ∀ᶠ y in 𝓝 x, ∀ M ∈ gradientNewtonModels hg hcv F a b y,
      ‖gradient V y + M (x - y) - gradient V x‖ ≤ ε * ‖y - x‖ := by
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
  filter_upwards [regularizedGradientNewtonModels_eventually_first_order hg hcv hF ha hx
      hCRCQ (half_pos hε), regularizedGradientNewtonModels_eventually_first_order hg hcv hF hb
      hx hCRCQ (half_pos hε)] with y h₁ h₂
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
