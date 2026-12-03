/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.NewtonLineSearchLocal
import Numlib.Analysis.Variational.Inequality.Gap.ValueTrapezoid

/-!
# Full steps and superlinear local convergence of the D-gap Newton method
-/

open Constrained ContinuousLinearMap Filter LineSearch Set Topology

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Finite κ] {g : κ → E → ℝ} {F : E → E}
  {a b μ ρ p γ : ℝ} {x d : ℕ → E} {i : ℕ → ℕ} {y : E}

local notation "K" => inequalityFeasible g
local notation "θ" => value (inequalityFeasible g) LinearMap.id F a b

omit [Finite κ] in
private theorem exists_eventually_value_gradient_bounds
    (hF : ContDiff ℝ 1 F) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (ha : 0 < a) (hab : a < b) (hsol : IsVariationalInequalitySolution F 0 0 K y) :
    ∃ C > 0, ∀ᶠ z in 𝓝 y, θ z ≤ C * ‖z - y‖ ^ 2 ∧ ‖gradient θ z‖ ≤ C * ‖z - y‖ := by
  have hne : (K).Nonempty := ⟨y, hsol.1⟩
  have hI := isSymmetricCoercive_id (E := E)
  have hb := ha.trans hab
  let D := fderiv ℝ F
  let R (t : ℝ) (z : E) := z - bestApprox K (projectedInput F t z)
  obtain ⟨Lₐ, hLₐ, haR⟩ := exists_eventually_norm_residual_le (g := g) hF hcl hconv ha hsol
  obtain ⟨Lᵦ, hLᵦ, hbR⟩ := exists_eventually_norm_residual_le (g := g) hF hcl hconv hb hsol
  let L := ‖D y‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : ∀ᶠ z in 𝓝 y, ‖D z‖ < L :=
    (hF.continuous_fderiv one_ne_zero).norm.continuousAt.tendsto.eventually_lt_const
      (lt_add_one ‖D y‖)
  let C₁ := (b - a) / 2 * Lₐ ^ 2
  let C₂ := L * (Lₐ + Lᵦ) + a * Lₐ + b * Lᵦ
  have hC₁ : 0 ≤ C₁ := mul_nonneg (div_nonneg (sub_nonneg.mpr hab.le) (by norm_num)) (sq_nonneg _)
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁ + C₂, add_pos_of_nonneg_of_pos hC₁ hC₂, ?_⟩
  filter_upwards [haR, hbR, hD] with z hzₐ hzᵦ hzD
  change ‖R a z‖ ≤ _ at hzₐ
  change ‖R b z‖ ≤ _ at hzᵦ
  constructor
  · have he : residualNorm K F a z = ‖R a z‖ := rfl
    have h := (value_residualNorm_bounds hne hcl hconv ha hab F z).1.2
    rw [he] at h
    refine h.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hzₐ 2)
      (div_nonneg (sub_nonneg.mpr hab.le) (by norm_num))).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (sq_nonneg _)
  · have hG := (hasGradientAt_value hne hcl hconv hI.isCoercive hI.isSymmetric ha hb
      (hF.differentiable one_ne_zero z).hasFDerivAt).gradient
    rw [point_eq_bestApprox hne hcl hconv ha, point_eq_bestApprox hne hcl hconv hb] at hG
    have he : gradient θ z = (D z).adjoint (R a z - R b z) + (-a) • R a z + b • R b z := by
      let Pa := bestApprox K (projectedInput F a z)
      let Pb := bestApprox K (projectedInput F b z)
      rw [hG]
      change (D z).adjoint (Pb - Pa) + a • LinearMap.id (Pa - z) -
        b • LinearMap.id (Pb - z) = _
      have hr : Pb - Pa = R a z - R b z := by dsimp only [Pa, Pb, R]; abel
      have hra : Pa - z = -(R a z) := by dsimp only [Pa, R]; abel
      have hrb : Pb - z = -(R b z) := by dsimp only [Pb, R]; abel
      simp only [hr, LinearMap.id_apply, hra, hrb, smul_neg, neg_smul, sub_neg_eq_add]
    rw [he]
    have h₁ : ‖(D z).adjoint (R a z - R b z)‖ ≤ L * ((Lₐ + Lᵦ) * ‖z - y‖) := by
      refine ((D z).adjoint.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hzD.le ((norm_sub_le _ _).trans ((add_le_add hzₐ hzᵦ).trans_eq (by ring)))
        (norm_nonneg _) hL.le
    have h₂ : ‖(-a) • R a z‖ ≤ a * Lₐ * ‖z - y‖ := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos ha, mul_assoc]
      exact mul_le_mul_of_nonneg_left hzₐ ha.le
    have h₃ : ‖b • R b z‖ ≤ b * Lᵦ * ‖z - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_assoc]
      exact mul_le_mul_of_nonneg_left hzᵦ hb.le
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
      |>.trans ?_
    have heq : L * ((Lₐ + Lᵦ) * ‖z - y‖) + a * Lₐ * ‖z - y‖ + b * Lᵦ * ‖z - y‖ =
      C₂ * ‖z - y‖ := by dsimp [C₂]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (norm_nonneg _)

/-- With a strict spectral bound, the Armijo test eventually accepts unit
Newton steps for an Armijo parameter strictly below one half. -/
theorem NewtonLineSearchRun.eventually_unitStep
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)
    (hrun : NewtonLineSearchRun hg hcv F a b ρ p γ x d i)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hρ : 0 < ρ) (hp : 2 < p) (hγ : γ < 1 / 2)
    (hy : Tendsto x atTop (𝓝 y))
    (hsol : IsVariationalInequalitySolution F 0 0 K y) (hCRCQ : IsInequalityCRCQPoint g y)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    ∀ᶠ k in atTop, i k = 0 := by
  obtain ⟨m, hm, hcoer⟩ := exists_eventually_coercive_gradientNewtonModels hg hcv hF ha hab hμ hD
  obtain ⟨C, hC, hbounds⟩ := exists_eventually_value_gradient_bounds hF hcl hconv ha hab hsol
  let margin := 1 / 2 - γ
  have hmargin : 0 < margin := sub_pos.mpr hγ
  let B := m * margin / 8
  have hB : 0 < B := div_pos (mul_pos hm hmargin) (by norm_num)
  let δ := min (1 / 2) (B / C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hB hC)
  have hδh : δ ≤ 1 / 2 := min_le_left _ _
  have hδC : C * δ ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  have hN := DGap.NewtonLineSearchRun.eventually_eq_newton_and_trial_error_le
    hg hcv hF ha hab hrun hcl hconv hρ hp hy hsol hCRCQ hμ hD hδ
  have htrial : Tendsto (fun k => x k + d k) atTop (𝓝 y) := by
    have hzero : Tendsto (fun k => x k + d k - y) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k => δ * ‖x k - y‖) (hN.mono fun _ h => h.2) ?_
      have he : Tendsto (fun k => x k - y) atTop (𝓝 (y - y)) := hy.sub tendsto_const_nhds
      simpa only [sub_self, norm_zero, mul_zero] using he.norm.const_mul δ
    simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := y))
  have htrap := value_trapezoid_eventually hg hcv hF hcl hconv ha hab hsol hCRCQ hB
  filter_upwards [hN, hy.eventually hcoer, hy.eventually hbounds,
    htrial.eventually hbounds, hy.eventually htrap] with k hstep hco hb htrialB hT
  obtain ⟨⟨H, hH, hnew⟩, herr⟩ := hstep
  let v := x k - y
  let t := x k + d k - y
  let tval := θ (x k + d k)
  let q := -inner ℝ (gradient θ (x k)) (d k)
  have hdecomp : v = t - d k := by dsimp only [v, t]; abel
  have hdn : ‖v‖ / 2 ≤ ‖d k‖ := by
    have ht := (hdecomp ▸ norm_sub_le t (d k) : ‖v‖ ≤ ‖t‖ + ‖d k‖)
    have he := herr.trans (mul_le_mul_of_nonneg_right hδh (norm_nonneg _))
    change ‖t‖ ≤ 1 / 2 * ‖v‖ at he
    linarith only [ht, he]
  have hq : m * ‖d k‖ ^ 2 ≤ q := by
    dsimp only [q]
    rw [eq_neg_of_add_eq_zero_left hnew, inner_neg_left, neg_neg]
    exact hco H hH (d k)
  have hmarginq : 2 * B * ‖v‖ ^ 2 ≤ margin * q := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by norm_num)) hdn 2) hm.le
    have hh := mul_le_mul_of_nonneg_left (h.trans hq) hmargin.le
    exact hh.trans_eq' (by dsimp [B]; ring)
  have htb : tval ≤ B * ‖v‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) herr 2
    have hδsq : C * δ ^ 2 ≤ B := by
      have he : δ ^ 2 ≤ δ := by
        rw [sq]
        exact mul_le_of_le_one_left hδ.le (hδh.trans (by norm_num))
      exact (mul_le_mul_of_nonneg_left he hC.le).trans hδC
    exact (htrialB.1.trans (mul_le_mul_of_nonneg_left hs hC.le)).trans
      (by rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hδsq (sq_nonneg _))
  have hqt : |inner ℝ (gradient θ (x k)) t| ≤ B * ‖v‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have he := mul_le_mul hb.2 herr (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))
    exact he.trans ((by ring : (C * ‖v‖) * (δ * ‖v‖) = (C * δ) * ‖v‖ ^ 2).le.trans
      (mul_le_mul_of_nonneg_right hδC (sq_nonneg _)))
  have hθ := (abs_le.mp (hT H hH)).1
  change -(B * ‖v‖ ^ 2) ≤ 2 * θ (x k) - inner ℝ (gradient θ (x k)) v at hθ
  have he : inner ℝ (gradient θ (x k)) v = inner ℝ (gradient θ (x k)) t + q := by
    rw [hdecomp, inner_sub_right, sub_eq_add_neg]
  rw [he] at hθ
  have hA : tval ≤ θ (x k) - γ * q := by
    dsimp only [margin] at hmarginq
    linarith only [hmarginq, htb, hθ, (abs_le.mp hqt).1]
  have htest : DiniArmijo θ γ (-fderiv ℝ θ (x k) (d k)) (x k) (d k) (dyadicStep 0) := by
    rw [← inner_gradient_left]
    simpa only [DiniArmijo, dyadicStep, pow_zero, one_smul, mul_one] using hA
  exact Nat.eq_zero_of_le_zero ((hrun.leastIndex k).2 htest)

/-- For Armijo parameters below one half, the actual safeguarded Newton
iterates attain the superlinear error bound of their full trials. -/
theorem NewtonLineSearchRun.eventually_superlinear
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)
    (hrun : NewtonLineSearchRun hg hcv F a b ρ p γ x d i)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hρ : 0 < ρ) (hp : 2 < p) (hγ : γ < 1 / 2)
    (hy : Tendsto x atTop (𝓝 y))
    (hsol : IsVariationalInequalitySolution F 0 0 K y) (hCRCQ : IsInequalityCRCQPoint g y)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ‖x (k + 1) - y‖ ≤ δ * ‖x k - y‖ := by
  have hunit := DGap.NewtonLineSearchRun.eventually_unitStep hg hcv hF ha hab hrun hcl hconv
    hρ hp hγ hy hsol hCRCQ hμ hD
  have hN := DGap.NewtonLineSearchRun.eventually_eq_newton_and_trial_error_le
    hg hcv hF ha hab hrun hcl hconv hρ hp hy hsol hCRCQ hμ hD hδ
  filter_upwards [hunit, hN] with k hk hstep
  simpa only [hrun.next, hk, dyadicStep, pow_zero, one_smul] using hstep.2

end DGap
