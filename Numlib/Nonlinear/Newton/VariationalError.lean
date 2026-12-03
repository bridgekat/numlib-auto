/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.UniformRemainder
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedLineSearch
import Numlib.Nonlinear.Order

/-!
# Local error estimates for Josephy Newton steps
-/

open Asymptotics Filter Metric Set
open scoped NNReal Topology

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E → E} {a u y : E} {K : Set E}

/-- The affine model difference has a base-point residual and a part
linear in the distance to the base point. -/
theorem norm_linearizedField_sub_le :
    ‖DGap.linearizedField F u y - DGap.linearizedField F a y‖ ≤
      ‖DGap.linearizedField F u a - F a‖ +
        ‖fderiv ℝ F u - fderiv ℝ F a‖ * ‖y - a‖ := by
  have he : DGap.linearizedField F u y - DGap.linearizedField F a y =
      (DGap.linearizedField F u a - F a) + (fderiv ℝ F u - fderiv ℝ F a) (y - a) := by
    simp only [DGap.linearizedField, sub_apply, map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((fderiv ℝ F u - fderiv ℝ F a).le_opNorm _))

/-- The affine model evaluated at the base point is first-order
accurate as the linearization point tends to the base point. -/
theorem eventually_norm_linearizedField_anchor_le
    (hF : ContDiffAt ℝ 1 F a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 a, ‖DGap.linearizedField F u a - F a‖ ≤ ε * ‖u - a‖ := by
  have hDer : ∀ᶠ u in 𝓝 a, ‖fderiv ℝ F u - fderiv ℝ F a‖ < ε / 2 := by
    have hc : ContinuousAt (fun u => ‖fderiv ℝ F u - fderiv ℝ F a‖) a :=
      ((hF.continuousAt_fderiv one_ne_zero).sub
        (continuousAt_const (y := fderiv ℝ F a))).norm
    exact hc.eventually_lt continuousAt_const
      (by simpa only [sub_self, norm_zero] using half_pos hε)
  have hrem := ((hF.differentiableAt one_ne_zero).hasFDerivAt.isLittleO.bound (half_pos hε))
  filter_upwards [hDer, hrem] with u hu hr
  have he : DGap.linearizedField F u a - F a =
      (F u - F a - fderiv ℝ F a (u - a)) - (fderiv ℝ F u - fderiv ℝ F a) (u - a) := by
    simp only [DGap.linearizedField, sub_apply, map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖F u - F a - fderiv ℝ F a (u - a)‖ + ‖(fderiv ℝ F u - fderiv ℝ F a) (u - a)‖ :=
      norm_sub_le _ _
    _ ≤ (ε / 2) * ‖u - a‖ + (ε / 2) * ‖u - a‖ :=
      add_le_add hr (((fderiv ℝ F u - fderiv ℝ F a).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)))
    _ = ε * ‖u - a‖ := by ring

/-- The affine model has a quadratic error at the base point if the
Jacobian is Lipschitz near the base point. -/
theorem eventually_norm_linearizedField_anchor_quadratic_le
    (hF : ContDiffAt ℝ 1 F a) {U : Set E} {L : NNReal} (hU : U ∈ 𝓝 a)
    (hL : LipschitzOnWith L (fderiv ℝ F) U) :
    ∀ᶠ u in 𝓝 a, ‖DGap.linearizedField F u a - F a‖ ≤ (L : ℝ) / 2 * ‖u - a‖ ^ 2 := by
  have hd : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 1 F x := hF.eventually (by norm_num)
  have hU' : ∀ᶠ x in 𝓝 a, x ∈ U := hU
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and hU')
  have ha := mem_ball_self (x := a) hr
  filter_upwards [ball_mem_nhds a hr] with u hu
  have hT := (convex_ball a r).norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le
    (fun x hx => ((hball x hx).1.differentiableAt one_ne_zero).hasFDerivAt) hu ha
    (C := (L : ℝ)) (fun x hx => (hL.norm_sub_le (hball x hx).2 (hball u hu).2))
  have hE : DGap.linearizedField F u a - F a = -(F a - F u - fderiv ℝ F u (a - u)) := by
    dsimp only [DGap.linearizedField]
    abel
  rw [hE, norm_neg]
  simpa only [norm_sub_rev a u] using hT

/-- The normalized base error tends to zero, including at base iterates
where both the numerator and denominator vanish. -/
theorem tendsto_linearizedField_anchor_ratio (hF : ContDiffAt ℝ 1 F a) :
    Tendsto (fun u => ‖DGap.linearizedField F u a - F a‖ / ‖u - a‖) (𝓝 a) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_norm_linearizedField_anchor_le hF (half_pos hε)] with u hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases he : u = a
  · simp [he, hε]
  · exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).mpr hu).trans_lt (half_lt_self hε)

/-- Nearby affine models are uniformly small perturbations of the base
affine model on each fixed bounded feasible ball. -/
theorem eventually_VIFieldPerturbationWithin_linearizedField
    (hF : ContDiffAt ℝ 1 F a) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 a, VIFieldPerturbationWithin K (DGap.linearizedField F a) a R ε
      (DGap.linearizedField F u) := by
  have hDer : ∀ᶠ u in 𝓝 a, ‖fderiv ℝ F u - fderiv ℝ F a‖ < (ε / 2) / R := by
    have hc : ContinuousAt (fun u => ‖fderiv ℝ F u - fderiv ℝ F a‖) a :=
      ((hF.continuousAt_fderiv one_ne_zero).sub
        (continuousAt_const (y := fderiv ℝ F a))).norm
    exact hc.eventually_lt continuousAt_const
      (by simpa only [sub_self, norm_zero] using div_pos (half_pos hε) hR)
  filter_upwards [eventually_norm_linearizedField_anchor_le hF zero_lt_one, hDer,
    ball_mem_nhds a (half_pos hε)] with u hu hD hdist
  refine ⟨continuous_const.add ((fderiv ℝ F u).continuous.comp
    (continuous_id.sub continuous_const)), fun y hy => ?_⟩
  have hY : ‖y - a‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hy.2
  have hE : ‖DGap.linearizedField F u a - F a‖ < ε / 2 := by
    rw [one_mul] at hu
    exact hu.trans_lt (by simpa only [mem_ball, dist_eq_norm] using hdist)
  have hL : ‖fderiv ℝ F u - fderiv ℝ F a‖ * ‖y - a‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hY (norm_nonneg _)).trans ((lt_div_iff₀ hR).mp hD).le
  exact norm_linearizedField_sub_le.trans_lt ((add_lt_add_of_lt_of_le hE hL).trans_eq (by ring))

variable [CompleteSpace E]

/-- A pointwise bound on the affine fields controls the difference of
their natural residuals by nonexpansiveness of the projector. -/
theorem norm_naturalMap_sub_naturalMap_le (hK : IsClosed K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (G H : E → E) (y : E) :
    ‖variationalInequalityNaturalMap K G y - variationalInequalityNaturalMap K H y‖ ≤
      ‖G y - H y‖ := by
  have h := (lipschitzWith_bestApprox hne hK hconv).norm_sub_le (y - H y) (y - G y)
  have he : y - H y - (y - G y) = G y - H y := by abel
  simpa only [variationalInequalityNaturalMap, sub_sub_sub_cancel_left,
    NNReal.coe_one, one_mul, he] using h

/-- The natural residual of the original problem is at most a constant
times distance to a local solution, whenever the field is locally Lipschitz. -/
theorem eventually_norm_naturalMap_le_norm_sub
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : ContDiffAt ℝ 1 F a)
    (ha : IsVariationalInequalitySolution F 0 0 K a) :
    ∃ C > (0 : ℝ), ∀ᶠ u in 𝓝 a,
      ‖variationalInequalityNaturalMap K F u‖ ≤ C * ‖u - a‖ := by
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha).1⟩
  have hP := lipschitzWith_bestApprox hne hK hconv
  obtain ⟨L, U, hU, hL⟩ := hF.exists_lipschitzOnWith
  have hU' : ∀ᶠ u in 𝓝 a, u ∈ U := hU
  have hN : LipschitzOnWith (1 + 1 * (1 + L)) (variationalInequalityNaturalMap K F) U :=
    (LipschitzWith.id.lipschitzOnWith).sub
      (hP.comp_lipschitzOnWith (LipschitzWith.id.lipschitzOnWith.sub hL))
  refine ⟨((1 + 1 * (1 + L) : NNReal) : ℝ), by positivity, ?_⟩
  filter_upwards [hU'] with u hu
  have haN := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp ha
  have h := hN.norm_sub_le hu (mem_of_mem_nhds hU)
  rw [haN, sub_zero] at h
  exact h

/-- A semistable affine VI gives an estimate for any nearby inexact
Josephy step, including trial points outside the feasible set. -/
theorem eventually_norm_sub_le_linearizedVI_residual
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : ContDiffAt ℝ 1 F a)
    (ha : IsVISemistableSolution K (DGap.linearizedField F a) a) :
    ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ u in 𝓝 a, ∀ y ∈ ball a R,
      ‖y - a‖ ≤ c * (‖variationalInequalityNaturalMap K (DGap.linearizedField F u) y‖ +
        ‖DGap.linearizedField F u a - F a‖) := by
  let A := DGap.linearizedField F a
  have hne := (isVariationalInequalitySolution_zero_zero_iff.mp ha.1).1
  have hAlip : LipschitzWith ‖fderiv ℝ F a‖₊ A := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : A x - A y = fderiv ℝ F a (x - y) := by
      simp only [A, DGap.linearizedField, map_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, he]
    exact (fderiv ℝ F a).le_opNorm _
  obtain ⟨c, hc, hEst⟩ :=
    (isVISemistableSolution_iff_eventually_norm_sub_le_mul_norm_naturalMap hK hconv
      hAlip.continuous ha.1 zero_lt_one hAlip.lipschitzOnWith).mp ha
  obtain ⟨R, hR, hEstR⟩ := Metric.eventually_nhds_iff_ball.mp hEst
  have hsmall : ∀ᶠ u in 𝓝 a, ‖fderiv ℝ F u - fderiv ℝ F a‖ < (2 * c)⁻¹ := by
    have hD := ((hF.continuousAt_fderiv one_ne_zero).sub
      (continuousAt_const (y := fderiv ℝ F a))).norm
    exact hD.eventually_lt continuousAt_const (by simp [hc])
  refine ⟨2 * c, by positivity, R, hR, ?_⟩
  filter_upwards [hsmall] with u hu y hy
  let R₀ := variationalInequalityNaturalMap K A y
  let R₁ := variationalInequalityNaturalMap K (DGap.linearizedField F u) y
  have hmap : ‖R₀ - R₁‖ ≤ ‖DGap.linearizedField F u a - F a‖ +
      ‖fderiv ℝ F u - fderiv ℝ F a‖ * ‖y - a‖ := by
    rw [norm_sub_rev R₀ R₁]
    exact (norm_naturalMap_sub_naturalMap_le hK hconv ⟨a, hne⟩ _ _ _).trans
      norm_linearizedField_sub_le
  have hbase : ‖y - a‖ ≤ c * ‖R₀‖ := hEstR y hy
  have hNorm : ‖R₀‖ ≤ ‖R₁‖ + ‖R₀ - R₁‖ := by
    rw [norm_sub_rev R₀ R₁]
    exact norm_le_norm_add_norm_sub R₁ R₀
  have hupper := hbase.trans (mul_le_mul_of_nonneg_left (hNorm.trans
    (add_le_add le_rfl hmap)) hc.le)
  have hc' : c * ‖fderiv ℝ F u - fderiv ℝ F a‖ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hu.le hc.le).trans_eq ?_
    field_simp
  have hscaled := mul_le_mul_of_nonneg_right hc' (norm_nonneg (y - a))
  change ‖y - a‖ ≤ 2 * c * (‖R₁‖ + ‖DGap.linearizedField F u a - F a‖)
  nlinarith only [hupper, hscaled]

end Newton
